# -*- coding: utf-8 -*-
"""
Corridas pelo WhatsApp — passageiro profissional + admin do motorista.

- Passageiro: embarque/paradas/destino, distância, valor, pagamento,
  mensagem enxuta no WhatsApp, corrida ativa na tela, Pix QR, histórico.
- Motorista: registro (dados do carro + foto do veículo) e login com
  senha guardada só como hash; admin separado em /motorista_admin exige
  login depois do registro. Passageiro sem login e sem Admin na tela.
- Corridas salvas no MongoDB (MONGO_URI) ou, sem Mongo, em arquivo local
  de demonstração (corridas_local.json), com aviso na tela do admin.
"""
import csv
import html as html_lib
import functools
import hashlib
import hmac
import io
import json
import math
import os
import re
import secrets
import threading
import time
import unicodedata
import uuid
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

from flask import Flask, Response, jsonify, redirect, render_template, request, send_from_directory, session, url_for

BASE_DIR = Path(__file__).resolve().parent


def _carregar_env():
    """Lê .env ao lado do app.py (sem depender de biblioteca).

    Aceita BOM, prefixo export e aspas. Variável já presente no ambiente
    com valor de verdade (ex.: painel do Render) tem prioridade; variável
    vazia NÃO bloqueia o valor do .env.
    """
    env_path = BASE_DIR / ".env"
    if not env_path.exists():
        return
    for linha in env_path.read_text(encoding="utf-8-sig").splitlines():
        linha = linha.strip()
        if linha.startswith("export "):
            linha = linha[7:].strip()
        if not linha or linha.startswith("#") or "=" not in linha:
            continue
        chave, valor = linha.split("=", 1)
        chave, valor = chave.strip(), valor.strip()
        if len(valor) >= 2 and valor[0] == valor[-1] and valor[0] in "\"'":
            valor = valor[1:-1]
        if not os.getenv(chave, "").strip():
            os.environ[chave] = valor


_carregar_env()

app = Flask(__name__)


def _secret_key() -> str:
    """SECRET_KEY do ambiente ou gerada e guardada local (fora do zip)."""
    if os.getenv("SECRET_KEY"):
        return os.getenv("SECRET_KEY")
    caminho = BASE_DIR / ".secret_key"
    if caminho.exists():
        return caminho.read_text(encoding="utf-8").strip()
    chave = secrets.token_hex(32)
    caminho.write_text(chave, encoding="utf-8")
    return chave


app.config["SECRET_KEY"] = _secret_key()
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)
app.config["MAX_CONTENT_LENGTH"] = 52 * 1024 * 1024  # vídeo da entrega até 50 MB
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"

CONFIG_PATH = Path(os.getenv("CONFIG_PATH", BASE_DIR / "config_store.json"))
RIDES_LOCAL_PATH = Path(os.getenv("RIDES_LOCAL_PATH", BASE_DIR / "corridas_local.json"))
TRANSACOES_LOCAL_PATH = Path(os.getenv("TRANSACOES_LOCAL_PATH", BASE_DIR / "transacoes_mp_local.json"))
GOOGLE_CONSUMO_LOCAL_PATH = Path(os.getenv("GOOGLE_CONSUMO_LOCAL_PATH", BASE_DIR / "google_consumo_local.json"))
CLOUDINARY_CONSUMO_LOCAL_PATH = Path(os.getenv("CLOUDINARY_CONSUMO_LOCAL_PATH", BASE_DIR / "cloudinary_consumo_local.json"))
# MONGO_URI é o nome oficial; MONGODB_URI/MONGO_URL aceitos como apelido
# (muita gente copia do Atlas com esse nome e o sistema ignorava).
MONGO_URI = (os.getenv("MONGO_URI") or os.getenv("MONGODB_URI")
             or os.getenv("MONGO_URL") or "").strip()


def _banco_da_uri(uri: str) -> str:
    """Nome do banco no caminho da URI (mongodb+srv://.../meubanco?...)."""
    try:
        caminho = urllib.parse.urlparse(uri).path.strip("/")
        return urllib.parse.unquote(caminho.split("/")[0]) if caminho else ""
    except Exception:
        return ""


# Prioridade: MONGO_DB explícito > banco escrito na URI > padrão.
# (Antes ignorava o banco da URI: salvava em corridas_whatsapp e o dono
# procurava no banco da URI, achando que não salvava nada.)
MONGO_DB = (os.getenv("MONGO_DB", "").strip() or _banco_da_uri(MONGO_URI)
            or "corridas_whatsapp")
PASSAGEIROS_LOCAL_PATH = Path(os.getenv(
    "PASSAGEIROS_LOCAL_PATH", BASE_DIR / "passageiros_local.json"))
PUSH_LOCAL_PATH = Path(os.getenv("PUSH_LOCAL_PATH", BASE_DIR / "push_assinaturas_local.json"))
MOTORISTAS_LOCAL_PATH = Path(os.getenv("MOTORISTAS_LOCAL_PATH", BASE_DIR / "motoristas_local.json"))
COBRANCAS_LOCAL_PATH = Path(os.getenv("COBRANCAS_LOCAL_PATH", BASE_DIR / "cobrancas_local.json"))
# Motorista principal (dono original do sistema). Contratados têm id próprio
# e NUNCA enxergam dados um do outro nem do principal (isolamento no servidor).
MOTORISTA_PRINCIPAL_ID = "principal"
LIMITE_CONTRATADOS = 3
TAXA_SERVICO_POR_CONTRATADO = 1.0  # % por motorista cadastrado (3 = 3%)


class BancoIndisponivel(RuntimeError):
    """MONGO_URI configurado mas o MongoDB não respondeu.

    Em produção NÃO cai silencioso para JSON fingindo que salvou: a rota
    responde 503 com o motivo (sem expor a URI/senha).
    """
# Preço FIXO da compra da credencial/configuração Cloudinary (serviço por
# fora). Não é campo editável no painel nem variável de ambiente.
PRECO_COMPRA_CLOUDINARY = 25.00

DEFAULT_CONFIG = {
    # Sistema nasce VAZIO: nenhum dado de teste/exemplo que possa
    # interferir. WhatsApp, tarifas e veículo só existem depois do
    # registro/configuração real do motorista.
    "whatsapp": "",
    "preco_km": 0.0,
    "taxa_base": 0.0,
    "google_maps_api_key": os.getenv("GOOGLE_MAPS_API_KEY", "").strip(),
    "veiculo": {"modelo": "", "placa": "", "cor": "", "ano": ""},
    "motorista": {"nome": "", "whatsapp": "", "cpf": "", "senha_hash": "", "foto_veiculo": "", "foto_veiculo_url": "", "foto_perfil": "", "foto_perfil_url": ""},
    # Segurança do passageiro: motorista escolhe exigir documento (frente
    # e verso, só Cloudinary, nunca WhatsApp) ou não exigir assumindo o
    # termo de responsabilidade (aceite registrado com data e nome).
    "seguranca_passageiro": {"exigir_documento": False, "termo_aceito_em": "", "termo_aceito_por": ""},
    "endereco_publico": (os.getenv("CORRIDAS_BASE_URL") or os.getenv("BASE_URL") or "").strip(),
    "pix": {"chave": "", "nome": "", "cidade": "", "ativo": False},
    "mercadopago": {
        "access_token": "", "public_key": "", "refresh_token": "",
        "user_id": "", "expiracao": "", "ativo": False,
        # URLs do servidor do William (wfsvp) — configuráveis no painel.
        "webhook_url": "https://wfsvp.onrender.com/checkout_preference/notificacoes",
        "success_url": "https://wfsvp.onrender.com/success",
        "failure_url": "https://wfsvp.onrender.com/recusado",
        "parcelas": 1,
    },
    # Taxas MP por método: estimativas EDITÁVEIS (preencha com as da sua
    # conta; o sistema não afirma taxa oficial fixa). Comissão marketplace
    # padrão 5%, editável, SOMENTE sobre recebimento pelo Mercado Pago:
    # nunca sobre dinheiro nem sobre Pix pela chave própria do motorista.
    "financeiro": {
        "taxa_mercadopago_percent": 4.99,
        "taxa_mp_pix_percent": 0.99,
        "taxa_mp_credito_percent": 4.99,
        "taxa_mp_debito_percent": 3.99,
        "comissao_marketplace_percent": 5.0,
        "combustivel_preco": 0.0, "consumo_km_litro": 0.0,
        # Outros gastos do veículo (óleo, manutenção...): lista opcional
        # {descricao, valor, data} lançada no card Consumo.
        "outros_gastos": [],
    },
    # Limite/crédito do Google: valores que VOCÊ configura conferindo o
    # Google Cloud Console (o sistema não afirma o limite oficial).
    "google_consumo": {
        "limite_chamadas_mes": 0,
        "credito_usd": 0.0,
        "custo_estimado_chamada_usd": 0.0,
    },
    "google_status": {"testado": False, "ok": False, "mensagem": "", "em": ""},
    # Cloudinary: cloud name + upload preset UNSIGNED para upload direto.
    # api_key/api_secret são SÓ do servidor (usage API p/ consumo e limite
    # oficiais): vêm do .env ou do upload do .txt e NUNCA vão ao navegador
    # (painel só mostra api_key mascarada e se o secret está configurado).
    "cloudinary": {
        "cloud_name": os.getenv("CLOUDINARY_CLOUD_NAME", "").strip(),
        "upload_preset": os.getenv("CLOUDINARY_UPLOAD_PRESET", "").strip(),
        "api_key": os.getenv("CLOUDINARY_API_KEY", "").strip(),
        "api_secret": os.getenv("CLOUDINARY_API_SECRET", "").strip(),
    },
    # Limite/consumo do Cloudinary NÃO são configurados pelo motorista:
    # vêm da usage API da própria conta (diferente do Google).
    # Serviço por fora (configuração/credencial) vendido pelo dono do
    # sistema. O access_token_loja fica SÓ no .env (ACCESS_TOKEN_LOJA),
    # nunca neste arquivo, no zip ou na tela.
    "servico_configuracao": {
        "whatsapp_compra": re.sub(r"\D", "", os.getenv("LOJA_WHATSAPP", "16991759685")),
        "preco": PRECO_COMPRA_CLOUDINARY,  # fixo R$ 25,00, sem campo editável
        "mensagem": os.getenv(
            "LOJA_MENSAGEM_COMPRA",
            "Olá! Quero comprar a configuração/credencial Cloudinary do sistema de corridas por R$ 25,00. Como funciona?"),
    },
    # Alertas para o motorista (ex.: passageiro se cadastrou sem
    # Cloudinary configurado). Ficam registrados até resolver.
    "alertas_motorista": [],
    "mp_ultima_sincronizacao": {"em": "", "buscadas": 0, "novas": 0, "atualizadas": 0},
    "espera": {"minutos_gratis": 3, "taxa_minuto": 0.50},
    "taxa_cancelamento": 3.90,
    # Preço dinâmico automático por horário de pico: o motorista cadastra
    # faixas (dias da semana + hora início/fim + acréscimo em R$ fixo ou
    # %) e o sistema aplica sozinho na hora da corrida. Vem DESLIGADO e
    # sem nenhuma faixa: nada muda até o motorista cadastrar e ligar.
    "dinamico": {"ativo": False, "faixas": []},
}

_lock = threading.RLock()


def _copia(obj):
    return json.loads(json.dumps(obj))


def _config_salva() -> dict:
    """Configuração gravada: MongoDB (produção) ou JSON local (demo)."""
    if MONGO_URI:
        col = _colecao_nome("configuracao")  # levanta BancoIndisponivel
        doc = col.find_one({"id": "principal"}, {"_id": 0})
        if doc:
            doc.pop("id", None)
            return doc
        # Migração única: registro real que ficou no JSON local sobe
        # para o Mongo na primeira leitura (demo vazia não migra).
        if CONFIG_PATH.exists():
            try:
                local = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            except (json.JSONDecodeError, OSError):
                local = {}
            if (local.get("motorista") or {}).get("senha_hash"):
                print("[mongo] migrando configuração/motorista do JSON "
                      "local para o MongoDB", flush=True)
                col.replace_one({"id": "principal"},
                                {**local, "id": "principal"}, upsert=True)
                return local
        return {}
    if CONFIG_PATH.exists():
        try:
            return json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            return {}
    return {}


def _placa_norm(placa) -> str:
    return re.sub(r"[^A-Z0-9]", "", str(placa or "").upper())


def _motorista_id_sessao() -> str:
    try:
        return str(session.get("motorista_id") or "")
    except Exception:
        return ""


def _docs_motoristas() -> list:
    """Todos os motoristas (principal + contratados). O principal nasce da
    configuração legada (coleção configuracao / config_store.json)."""
    col = _colecao_nome("motoristas")
    if col is not None:
        docs = list(col.find({}, {"_id": 0}))
    else:
        docs = _json_local_lista(MOTORISTAS_LOCAL_PATH)
    if not any(d.get("id") == MOTORISTA_PRINCIPAL_ID for d in docs):
        docs.insert(0, {"id": MOTORISTA_PRINCIPAL_ID, "principal_id": "",
                        "comissao_percentual": 0.0, "convites": [],
                        "config": _config_salva()})
    return docs


def _doc_motorista(motorista_id: str) -> dict | None:
    for doc in _docs_motoristas():
        if doc.get("id") == motorista_id:
            return doc
    return None


def _salvar_doc_motorista(doc: dict) -> None:
    col = _colecao_nome("motoristas")
    if col is not None:
        with _lock:
            col.replace_one({"id": doc["id"]}, _copia(doc), upsert=True)
        return
    with _lock:
        docs = [d for d in _json_local_lista(MOTORISTAS_LOCAL_PATH)
                if d.get("id") != doc["id"]]
        docs.append(_copia(doc))
        _salvar_json_local_lista(MOTORISTAS_LOCAL_PATH, docs)


def _motorista_por_placa(placa: str) -> dict | None:
    alvo = _placa_norm(placa)
    if not alvo:
        return None
    for doc in _docs_motoristas():
        cfg = doc.get("config") or {}
        if _placa_norm((cfg.get("veiculo") or {}).get("placa")) == alvo \
                and (cfg.get("motorista") or {}).get("senha_hash"):
            return doc
    return None


def _contratados_de(principal_id: str) -> list:
    return [d for d in _docs_motoristas()
            if d.get("principal_id") == principal_id]


def _principal_equipe(motorista_id: str) -> str:
    doc = _doc_motorista(motorista_id) or {}
    return doc.get("principal_id") or motorista_id or MOTORISTA_PRINCIPAL_ID


def _equipe_ids(motorista_id: str) -> list:
    principal = _principal_equipe(motorista_id)
    return [principal] + [d["id"] for d in _contratados_de(principal)]


def _nome_motorista(motorista_id: str) -> str:
    cfg = load_config(motorista_id)
    return str((cfg.get("motorista") or {}).get("nome") or "Motorista")


def load_config(motorista_id: str | None = None) -> dict:
    """Config DO motorista pedido (ou do logado na sessão, ou principal).

    Isolamento: quem está logado só carrega a própria config; a placa na
    URL do passageiro só escolhe de quem é a corrida, nunca libera dado
    de outro motorista no painel."""
    mid = motorista_id or _motorista_id_sessao() or MOTORISTA_PRINCIPAL_ID
    doc = _doc_motorista(mid)
    if doc is None:
        mid = MOTORISTA_PRINCIPAL_ID
        doc = _doc_motorista(mid) or {"config": _config_salva()}
    cfg = _copia(DEFAULT_CONFIG)
    data = doc.get("config") or {}
    if data:
        for chave, valor in data.items():
            if isinstance(valor, dict) and isinstance(cfg.get(chave), dict):
                cfg[chave].update(valor)
            else:
                cfg[chave] = valor
    if os.getenv("GOOGLE_MAPS_API_KEY", "").strip():
        cfg["google_maps_api_key"] = os.getenv("GOOGLE_MAPS_API_KEY", "").strip()
    if os.getenv("CLOUDINARY_CLOUD_NAME", "").strip():
        cfg.setdefault("cloudinary", {})["cloud_name"] = os.getenv("CLOUDINARY_CLOUD_NAME", "").strip()
    if os.getenv("CLOUDINARY_UPLOAD_PRESET", "").strip():
        cfg.setdefault("cloudinary", {})["upload_preset"] = os.getenv("CLOUDINARY_UPLOAD_PRESET", "").strip()
    if os.getenv("CLOUDINARY_API_KEY", "").strip():
        cfg.setdefault("cloudinary", {})["api_key"] = os.getenv("CLOUDINARY_API_KEY", "").strip()
    if os.getenv("CLOUDINARY_API_SECRET", "").strip():
        cfg.setdefault("cloudinary", {})["api_secret"] = os.getenv("CLOUDINARY_API_SECRET", "").strip()
    if os.getenv("LOJA_WHATSAPP", "").strip():
        cfg.setdefault("servico_configuracao", {})["whatsapp_compra"] = re.sub(
            r"\D", "", os.getenv("LOJA_WHATSAPP", ""))
    if os.getenv("LOJA_MENSAGEM_COMPRA", "").strip():
        cfg.setdefault("servico_configuracao", {})["mensagem"] = os.getenv(
            "LOJA_MENSAGEM_COMPRA", "").strip()
    cfg.setdefault("servico_configuracao", {})["preco"] = PRECO_COMPRA_CLOUDINARY
    # WhatsApp do motorista = WhatsApp que recebe as corridas: um só,
    # sincronizado (dado real já salvo em qualquer um dos dois vale).
    whats_motorista = re.sub(r"\D", "", str(
        (cfg.get("motorista") or {}).get("whatsapp") or ""))
    whats_corrida = re.sub(r"\D", "", str(cfg.get("whatsapp") or ""))
    whats_final = whats_corrida or whats_motorista
    cfg["whatsapp"] = whats_final
    cfg.setdefault("motorista", {})["whatsapp"] = whats_final
    cfg.pop("cloudinary_consumo", None)
    cfg["_motorista_id"] = mid
    cfg["_principal_id"] = doc.get("principal_id") or ""
    cfg["_comissao_percentual"] = float(doc.get("comissao_percentual") or 0)
    return cfg


def save_config(cfg: dict) -> None:
    """Salva SÓ na conta do motorista dono da config (cfg['_motorista_id']
    ou sessão). Principal também grava na config legada (compatibilidade)."""
    mid = cfg.get("_motorista_id") or _motorista_id_sessao() or MOTORISTA_PRINCIPAL_ID
    limpa = {k: v for k, v in _copia(cfg).items() if not k.startswith("_")}
    doc = _doc_motorista(mid) or {"id": mid, "principal_id": "",
                                  "comissao_percentual": 0.0, "convites": []}
    doc["config"] = limpa
    _salvar_doc_motorista(doc)
    if mid == MOTORISTA_PRINCIPAL_ID:
        if MONGO_URI:
            col = _colecao_nome("configuracao")
            with _lock:
                col.replace_one({"id": "principal"},
                                {**limpa, "id": "principal"}, upsert=True)
        else:
            with _lock:
                CONFIG_PATH.write_text(json.dumps(limpa, ensure_ascii=False, indent=2),
                                       encoding="utf-8")


# ---------------------------------------------------------------- motorista
def hash_senha(senha: str) -> str:
    sal = secrets.token_bytes(16)
    derivado = hashlib.pbkdf2_hmac("sha256", senha.encode("utf-8"), sal, 240_000)
    return f"pbkdf2_sha256$240000${sal.hex()}${derivado.hex()}"


def conferir_senha(senha: str, guardado: str) -> bool:
    try:
        _, iteracoes, sal_hex, hash_hex = str(guardado or "").split("$")
        derivado = hashlib.pbkdf2_hmac(
            "sha256", senha.encode("utf-8"), bytes.fromhex(sal_hex), int(iteracoes))
        return hmac.compare_digest(derivado.hex(), hash_hex)
    except (ValueError, TypeError):
        return False


def motorista_registrado(cfg: dict | None = None) -> bool:
    cfg = cfg or load_config()
    return bool((cfg.get("motorista") or {}).get("senha_hash"))


def motorista_logado() -> bool:
    return bool(session.get("motorista") and session.get("motorista_id"))


def mascarar_cpf(cpf: str) -> str:
    digitos = re.sub(r"\D", "", str(cpf or ""))
    if len(digitos) != 11:
        return ""
    return f"***.{digitos[3:6]}.{digitos[6:9]}-**"


def exigir_documento_passageiro(cfg: dict) -> bool:
    return bool((cfg.get("seguranca_passageiro") or {}).get("exigir_documento"))


_alertas_lock = threading.RLock()


def alertas_ativos(cfg: dict) -> list:
    return [a for a in (cfg.get("alertas_motorista") or [])
            if isinstance(a, dict) and not a.get("resolvido")]


def registrar_alerta_motorista(tipo: str, mensagem: str, contexto: str = "") -> dict:
    """Registra alerta visível no painel, sem duplicar o mesmo problema."""
    with _alertas_lock:
        cfg = load_config()
        alertas = [a for a in (cfg.get("alertas_motorista") or []) if isinstance(a, dict)]
        agora_txt = iso(agora()) if "agora" in globals() else datetime.now(timezone.utc).isoformat()
        for alerta in alertas:
            if (not alerta.get("resolvido") and alerta.get("tipo") == tipo
                    and alerta.get("contexto", "") == contexto):
                alerta["ocorrencias"] = int(alerta.get("ocorrencias") or 1) + 1
                alerta["atualizado_em"] = agora_txt
                alerta["mensagem"] = mensagem
                cfg["alertas_motorista"] = alertas[-50:]
                save_config(cfg)
                return alerta
        alerta = {
            "id": secrets.token_hex(6), "tipo": tipo, "contexto": contexto,
            "mensagem": mensagem, "criado_em": agora_txt,
            "atualizado_em": agora_txt, "ocorrencias": 1, "resolvido": False,
        }
        alertas.append(alerta)
        cfg["alertas_motorista"] = alertas[-50:]
        save_config(cfg)
        return alerta


def resolver_alertas_motorista(tipo: str | None = None, alerta_id: str = "") -> int:
    with _alertas_lock:
        cfg = load_config()
        resolvidos = 0
        for alerta in cfg.get("alertas_motorista") or []:
            if not isinstance(alerta, dict) or alerta.get("resolvido"):
                continue
            if alerta_id and alerta.get("id") != alerta_id:
                continue
            if tipo and alerta.get("tipo") != tipo:
                continue
            alerta["resolvido"] = True
            alerta["resolvido_em"] = datetime.now(timezone.utc).isoformat()
            resolvidos += 1
        if resolvidos:
            save_config(cfg)
        return resolvidos


def servico_configuracao_admin(cfg: dict) -> dict:
    servico = cfg.get("servico_configuracao") or {}
    whatsapp = re.sub(r"\D", "", str(servico.get("whatsapp_compra") or ""))
    numero = whatsapp if whatsapp.startswith("55") or not whatsapp else "55" + whatsapp
    mensagem = str(servico.get("mensagem") or "").strip()
    token_loja = os.getenv("ACCESS_TOKEN_LOJA", "").strip()
    return {
        "whatsapp_compra": whatsapp,
        "preco": PRECO_COMPRA_CLOUDINARY, "preco_fixo": True,
        "mensagem": mensagem,
        "link_compra": (f"https://wa.me/{numero}?text={urllib.parse.quote(mensagem)}"
                        if numero else ""),
        # Só status/máscara: o token da loja fica no .env do servidor.
        "access_token_loja_configurado": bool(token_loja),
        "access_token_loja_mascarado": mascarar(token_loja) if "mascarar" in globals() else "",
    }


def proteger_admin(func):
    """APIs do admin exigem login do motorista (depois do registro)."""
    @functools.wraps(func)
    def embrulho(*args, **kwargs):
        if not motorista_logado() or not _doc_motorista(_motorista_id_sessao()):
            if not motorista_registrado(load_config(MOTORISTA_PRINCIPAL_ID)):
                return jsonify({"ok": False, "erro": "Registre o motorista primeiro.",
                                "redirect": "/motorista/registro"}), 401
            return jsonify({"ok": False, "erro": "Faça login para continuar.",
                            "redirect": "/motorista/login"}), 401
        return func(*args, **kwargs)
    return embrulho


UPLOADS_DIR = Path(os.getenv("UPLOADS_DIR", BASE_DIR / "uploads"))


def salvar_foto_veiculo(arquivo) -> str:
    """Valida a imagem, reduz e salva como foto-veiculo.jpg. Retorna nome."""
    from PIL import Image, ImageOps

    try:
        img = Image.open(arquivo.stream)
        img.verify()
        arquivo.stream.seek(0)
        img = ImageOps.exif_transpose(Image.open(arquivo.stream)).convert("RGB")
    except Exception:
        raise ValueError("Arquivo não é uma imagem válida. Envie foto JPG ou PNG do veículo.")
    img.thumbnail((1200, 1200))
    UPLOADS_DIR.mkdir(parents=True, exist_ok=True)
    nome = "foto-veiculo.jpg"
    img.save(UPLOADS_DIR / nome, "JPEG", quality=85)
    return nome


def _imagem_jpeg_bytes(arquivo, maximo=1200) -> bytes:
    from PIL import Image, ImageOps
    try:
        img = Image.open(arquivo.stream); img.verify(); arquivo.stream.seek(0)
        img = ImageOps.exif_transpose(Image.open(arquivo.stream)).convert("RGB")
    except Exception:
        raise ValueError("Arquivo não é uma imagem válida. Envie foto JPG ou PNG.")
    img.thumbnail((maximo, maximo))
    buf = io.BytesIO(); img.save(buf, "JPEG", quality=85)
    return buf.getvalue()


def enviar_cloudinary_servidor(cfg, conteudo: bytes, nome: str,
                               resource_type: str = "image",
                               content_type: str = "image/jpeg") -> str:
    url, _erro = enviar_cloudinary_detalhe(cfg, conteudo, nome,
                                           resource_type, content_type)
    return url


def enviar_cloudinary_detalhe(cfg, conteudo: bytes, nome: str,
                              resource_type: str = "image",
                              content_type: str = "image/jpeg"):
    """Upload unsigned pelo servidor. Retorna (secure_url, erro).

    erro != "" explica POR QUE não subiu (não configurado, preset
    errado, preset signed, conta errada...) — nunca falha em silêncio:
    quem chama mostra o motivo na tela e o log guarda a resposta."""
    cl = cloudinary_config(cfg) if "cloudinary_config" in globals() else {}
    if not cl.get("ativo"):
        faltando = []
        if not cl.get("cloud_name"):
            faltando.append("cloud_name")
        if not cl.get("upload_preset"):
            faltando.append("upload_preset (unsigned)")
        return "", ("Cloudinary não configurado: falta "
                    + " e ".join(faltando) + " no painel (card Cloudinary) "
                    "ou no .env do servidor.")
    boundary = "----corridas" + secrets.token_hex(8)
    partes = []
    for campo, valor in (("upload_preset", cl["upload_preset"]),
                         ("folder", "corridas")):
        partes.append(f"--{boundary}\r\nContent-Disposition: form-data; "
                      f'name="{campo}"\r\n\r\n{valor}\r\n'.encode())
    partes.append(f"--{boundary}\r\nContent-Disposition: form-data; "
                  f'name="file"; filename="{nome}"\r\n'
                  f"Content-Type: {content_type}\r\n\r\n".encode()
                  + conteudo + b"\r\n")
    partes.append(f"--{boundary}--\r\n".encode())
    req = urllib.request.Request(
        f"https://api.cloudinary.com/v1_1/{urllib.parse.quote(cl['cloud_name'])}/{resource_type}/upload",
        data=b"".join(partes), method="POST",
        headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            dados = json.loads(resp.read().decode("utf-8"))
        url = str(dados.get("secure_url") or "")
        if url and not validar_url_cloudinary(url, cfg):
            tipo = "video" if resource_type == "video" else "foto"
            registrar_consumo_cloudinary(tipo, len(conteudo))
            print(f"[cloudinary] upload OK ({resource_type}): {url}", flush=True)
            return url, ""
        erro = (f"Cloudinary respondeu sem URL válida: "
                f"{str(dados)[:300]}")
        print(f"[cloudinary] upload pelo servidor falhou: {erro}", flush=True)
        return "", erro
    except urllib.error.HTTPError as exc:
        corpo = ""
        try:
            corpo = exc.read().decode("utf-8", "ignore")[:500]
        except Exception:
            pass
        motivo = corpo
        try:
            motivo = (json.loads(corpo).get("error") or {}).get(
                "message") or corpo
        except Exception:
            pass
        erro = (f"Cloudinary recusou o upload (HTTP {exc.code}): {motivo}. "
                "Confira cloud_name e se o upload_preset existe e é "
                "UNSIGNED no console do Cloudinary.")
        print(f"[cloudinary] upload pelo servidor falhou: {erro} "
              f"corpo={corpo}", flush=True)
        return "", erro
    except Exception as exc:
        erro = f"Falha de rede ao subir pro Cloudinary: {exc}"
        print(f"[cloudinary] upload pelo servidor falhou: {erro}", flush=True)
        return "", erro


def salvar_imagem(cfg, arquivo, nome_local: str, pasta_local: str = ""):
    """Imagem -> Cloudinary (se configurado) senão arquivo local.
    Retorna (url_cloudinary, nome_local, onde, erro_cloudinary)."""
    conteudo = _imagem_jpeg_bytes(arquivo)
    # Cópia local SEMPRE (reserva): se a URL do Cloudinary morrer ou a
    # config mudar, a rota /foto-* ainda serve a foto do servidor.
    pasta = UPLOADS_DIR / pasta_local if pasta_local else UPLOADS_DIR
    pasta.mkdir(parents=True, exist_ok=True)
    (pasta / nome_local).write_bytes(conteudo)
    url, erro = enviar_cloudinary_detalhe(cfg, conteudo, nome_local)
    if url:
        return url, nome_local, "cloudinary", ""
    return "", nome_local, "local", erro


VIDEO_ENTREGA_MAX = 50 * 1024 * 1024
VIDEO_EXTENSOES = {".mp4": "video/mp4", ".webm": "video/webm", ".mov": "video/quicktime",
                   ".3gp": "video/3gpp", ".m4v": "video/x-m4v"}


def validar_video_entrega(arquivo) -> str:
    """Confere o vídeo obrigatório da entrega. Retorna a extensão ou levanta ValueError."""
    if arquivo is None or not (arquivo.filename or "").strip():
        raise ValueError("É entrega: grave ou envie o vídeo do que vai enviar. Sem vídeo não confirma.")
    ext = Path(arquivo.filename).suffix.lower()
    if ext not in VIDEO_EXTENSOES:
        raise ValueError("Envie um vídeo válido (MP4, WebM, MOV ou 3GP) do que vai enviar.")
    arquivo.stream.seek(0, 2)
    tamanho = arquivo.stream.tell()
    arquivo.stream.seek(0)
    if tamanho == 0:
        raise ValueError("O vídeo veio vazio. Grave de novo o que vai enviar.")
    if tamanho > VIDEO_ENTREGA_MAX:
        raise ValueError("Vídeo muito grande (máx. 50 MB). Grave um vídeo curto, de até 2 minutos.")
    return ext


def salvar_video_entrega(arquivo, ride_id: int, ext: str) -> str:
    pasta = UPLOADS_DIR / "entregas"
    pasta.mkdir(parents=True, exist_ok=True)
    nome = f"corrida-{ride_id}-{secrets.token_hex(6)}{ext}"
    arquivo.stream.seek(0)
    arquivo.save(pasta / nome)
    return nome


def validar_url_cloudinary(url: str, cfg: dict) -> str:
    """Aceita só URL https do Cloudinary da conta configurada."""
    url = str(url or "").strip()
    cl = cloudinary_config(cfg) if "cloudinary_config" in globals() else {}
    if not cl.get("ativo"):
        return "Cloudinary não configurado pelo motorista."
    partes = urllib.parse.urlparse(url)
    if partes.scheme != "https" or partes.hostname != "res.cloudinary.com":
        return "URL inválida (não é do Cloudinary)."
    if f"/{cl['cloud_name']}/" not in partes.path:
        return "URL não é da conta Cloudinary configurada."
    return ""


def endereco_do_qr(cfg: dict) -> tuple[str, bool]:
    """(endereço que vai no QR do carro, é_temporário)."""
    endereco = (cfg.get("endereco_publico") or "").strip().rstrip("/")
    if not endereco:
        endereco = request.host_url.rstrip("/")
    if not re.match(r"https?://", endereco):
        endereco = "https://" + endereco
    host = urllib.parse.urlparse(endereco).hostname or ""
    temporario = (
        host in ("localhost", "127.0.0.1", "0.0.0.0")
        or host.endswith((".ngrok-free.app", ".ngrok.io", ".trycloudflare.com", ".local"))
        or bool(re.fullmatch(r"(10|192\.168|172\.(1[6-9]|2\d|3[01]))\..*", host))
    )
    placa = _placa_norm((cfg.get("veiculo") or {}).get("placa"))
    return endereco + (f"/{placa}" if placa else "/?entrar=passageiro"), temporario


# ---------------------------------------------------------------- Mongo/local
_mongo_col = None
_mongo_db = None
_mongo_erro = ""
_migrado_local = False

COLECOES_MONGO = ("configuracao", "corridas", "passageiros",
                  "transacoes_mp", "google_consumo", "cloudinary_consumo",
                  "push_assinaturas", "motoristas", "cobrancas")

# Campo único CERTO de cada coleção. Antes _colecao_nome criava índice
# único em "id" para TODAS, mas push_assinaturas e passageiros salvavam
# sem "id": o 1º documento entrava com id null e o 2º estourava
# DuplicateKeyError E11000 (id_1 dup key {id: null}) — era o 500 do
# POST /api/push/assinar no aparelho do dono.
_INDICE_UNICO_POR_COLECAO = {
    "configuracao": "id", "corridas": "id", "passageiros": "telefone",
    "transacoes_mp": "id", "google_consumo": "id",
    "cloudinary_consumo": "id", "push_assinaturas": "endpoint",
    "motoristas": "id", "cobrancas": "id",
}
_indices_prontos: set = set()


def _corrigir_indices_e_ids(db) -> None:
    """Migração automática (roda na subida, idempotente, não apaga dado válido).

    - push_assinaturas/passageiros: remove o índice único errado id_1,
      deduplica por endpoint/telefone (fica o mais recente) e cria o
      índice único certo (endpoint/telefone).
    - Todas as coleções: documento com id null/ausente ganha id único
      (passageiro usa o telefone), sem apagar assinatura válida.
    """
    for nome in COLECOES_MONGO:
        col = db[nome]
        try:
            if nome == "passageiros":
                # Mesmo telefone com/sem +55 = mesma pessoa: mescla os
                # duplicados (fica o mais completo/recente, sem perder
                # foto/documento/pagamento) e grava telefone canônico.
                grupos: dict = {}
                for doc in col.find({}):
                    tel = normalizar_telefone(doc.get("telefone"))
                    if tel:
                        grupos.setdefault(tel, []).append(doc)
                for tel, docs in grupos.items():
                    docs.sort(key=lambda d: (
                        _documento_completo(d.get("documento")),
                        bool(d.get("foto_perfil_url")),
                        bool(d.get("pagamento_preferido")),
                        str(d.get("atualizado_em") or "")), reverse=True)
                    mesclado: dict = {}
                    for doc in reversed(docs):
                        for chave_doc, valor in doc.items():
                            if chave_doc != "_id" and valor not in ("", None, {}, []):
                                mesclado[chave_doc] = valor
                    mesclado.update({"id": tel, "telefone": tel})
                    col.delete_many({"_id": {"$in": [d["_id"] for d in docs]}})
                    col.insert_one(mesclado)
                    if len(docs) > 1:
                        print(f"[mongo] passageiros: {len(docs)} cadastros "
                              f"do mesmo telefone mesclados em 1", flush=True)
            chave = {"push_assinaturas": "endpoint",
                     "passageiros": "telefone"}.get(nome)
            if chave:
                vistos: dict = {}
                for doc in col.find({}):
                    valor = doc.get(chave)
                    if not valor:
                        continue
                    anterior = vistos.get(valor)
                    if anterior is None:
                        vistos[valor] = doc
                    elif str(doc.get("atualizado_em") or "") >= \
                            str(anterior.get("atualizado_em") or ""):
                        col.delete_one({"_id": anterior["_id"]})
                        vistos[valor] = doc
                    else:
                        col.delete_one({"_id": doc["_id"]})
            preenchidos = 0
            for doc in col.find({"$or": [{"id": None},
                                         {"id": {"$exists": False}}]}):
                novo = (str(doc["telefone"]) if nome == "passageiros"
                        and doc.get("telefone") else uuid.uuid4().hex)
                if col.find_one({"id": novo, "_id": {"$ne": doc["_id"]}}):
                    novo = uuid.uuid4().hex
                col.update_one({"_id": doc["_id"]}, {"$set": {"id": novo}})
                preenchidos += 1
            if nome in ("push_assinaturas", "passageiros"):
                # id não é a identidade nessas coleções: duplicado ganha novo
                vistos_id: set = set()
                for doc in col.find({}):
                    if doc.get("id") in vistos_id:
                        col.update_one({"_id": doc["_id"]},
                                       {"$set": {"id": uuid.uuid4().hex}})
                    else:
                        vistos_id.add(doc.get("id"))
                try:
                    col.drop_index("id_1")
                    print(f"[mongo] índice errado id_1 removido de "
                          f"'{nome}'", flush=True)
                except Exception:
                    pass
            campo = _INDICE_UNICO_POR_COLECAO[nome]
            col.create_index(campo, unique=True)
            _indices_prontos.add(nome)
            if preenchidos:
                print(f"[mongo] '{nome}': {preenchidos} documento(s) com "
                      f"id null/ausente corrigido(s)", flush=True)
        except Exception as exc:
            print(f"[mongo] correção de índices de '{nome}' falhou: "
                  f"{_erro_mongo_curto(exc)}", flush=True)


def _erro_mongo_curto(exc: Exception) -> str:
    """Motivo legível sem vazar URI/senha."""
    texto = str(exc)
    if MONGO_URI:
        texto = texto.replace(MONGO_URI, "***")
    texto = re.sub(r"mongodb(\+srv)?://[^\s'\"]+", "mongodb://***", texto)
    return texto[:200]


def _conectar_mongo():
    """Banco Mongo conectado ou None (só quando NÃO há MONGO_URI).

    Com MONGO_URI presente e falha de conexão, levanta BancoIndisponivel:
    produção não salva em JSON fingindo que salvou no Mongo.
    """
    global _mongo_col, _mongo_db, _mongo_erro
    if not MONGO_URI:
        return None
    if _mongo_db is not None:
        return _mongo_db
    try:
        from pymongo import MongoClient

        cliente = MongoClient(MONGO_URI, serverSelectionTimeoutMS=5000)
        cliente.admin.command("ping")
        _mongo_db = cliente[MONGO_DB]
        _mongo_col = _mongo_db["corridas"]
        _corrigir_indices_e_ids(_mongo_db)
        _mongo_col.create_index("passageiro.telefone")
        _mongo_erro = ""
        print(f"[mongo] conectado: banco '{MONGO_DB}' "
              f"(coleções: {', '.join(COLECOES_MONGO)})", flush=True)
        _migrar_json_local_para_mongo()
        _corrigir_indices_e_ids(_mongo_db)  # ids do que acabou de migrar
        return _mongo_db
    except BancoIndisponivel:
        raise
    except Exception as exc:
        _mongo_db = None
        _mongo_col = None
        _mongo_erro = _erro_mongo_curto(exc)
        print(f"[mongo] ERRO ao conectar no banco '{MONGO_DB}': "
              f"{_mongo_erro}", flush=True)
        raise BancoIndisponivel(
            "MONGO_URI configurado, mas o MongoDB não respondeu "
            f"({_mongo_erro}). Nada foi salvo em JSON. Confira a URI, "
            "usuário/senha e o acesso de rede (IP liberado) no Atlas."
        ) from exc


def _migrar_json_local_para_mongo() -> None:
    """Sobe dados reais que ficaram nos JSON locais (coleção vazia)."""
    global _migrado_local
    if _migrado_local or _mongo_db is None:
        return
    _migrado_local = True
    fontes = (("corridas", RIDES_LOCAL_PATH),
              ("transacoes_mp", TRANSACOES_LOCAL_PATH),
              ("google_consumo", GOOGLE_CONSUMO_LOCAL_PATH),
              ("cloudinary_consumo", CLOUDINARY_CONSUMO_LOCAL_PATH),
              ("passageiros", PASSAGEIROS_LOCAL_PATH))
    for nome, caminho in fontes:
        try:
            if not caminho.exists():
                continue
            itens = json.loads(caminho.read_text(encoding="utf-8"))
            if not isinstance(itens, list) or not itens:
                continue
            col = _mongo_db[nome]
            if col.count_documents({}) > 0:
                continue
            col.insert_many([dict(i) for i in itens if isinstance(i, dict)])
            print(f"[mongo] migrados {len(itens)} registro(s) de "
                  f"{caminho.name} para a coleção '{nome}'", flush=True)
        except Exception as exc:
            print(f"[mongo] migração de {caminho.name} falhou: "
                  f"{_erro_mongo_curto(exc)}", flush=True)


def _colecao():
    if not MONGO_URI:
        return None
    _conectar_mongo()
    return _mongo_col


def banco_info() -> dict:
    if not MONGO_URI:
        return {"tipo": "local", "banco": "", "colecoes": [],
                "aviso": "Modo demonstração local: sem MONGO_URI, os dados "
                         "ficam em arquivos JSON neste servidor."}
    try:
        _conectar_mongo()
    except BancoIndisponivel as exc:
        return {"tipo": "erro", "banco": MONGO_DB,
                "colecoes": list(COLECOES_MONGO), "aviso": str(exc)}
    return {"tipo": "mongodb", "banco": MONGO_DB,
            "colecoes": list(COLECOES_MONGO),
            "aviso": f"MongoDB conectado — banco '{MONGO_DB}'."}


def _rides_local() -> list:
    if RIDES_LOCAL_PATH.exists():
        try:
            return json.loads(RIDES_LOCAL_PATH.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            return []
    return []


def _salvar_rides_local(rides: list) -> None:
    RIDES_LOCAL_PATH.write_text(json.dumps(rides, ensure_ascii=False, indent=2), encoding="utf-8")


def listar_corridas(motorista_id: str | None = None) -> list:
    col = _colecao()
    if col is not None:
        rides = list(col.find({}, {"_id": 0}).sort("criado_em_ts", -1))
    else:
        rides = sorted(_rides_local(), key=lambda r: r.get("criado_em_ts", 0), reverse=True)
    if motorista_id:
        # Corrida antiga sem motorista_id é do principal.
        rides = [r for r in rides
                 if (r.get("motorista_id") or MOTORISTA_PRINCIPAL_ID) == motorista_id]
    return rides


def obter_corrida(ride_id) -> dict | None:
    try:
        ride_id = int(ride_id)
    except (TypeError, ValueError):
        return None
    col = _colecao()
    if col is not None:
        return col.find_one({"id": ride_id}, {"_id": 0})
    for ride in _rides_local():
        if ride.get("id") == ride_id:
            return ride
    return None


def salvar_corrida(ride: dict) -> dict:
    col = _colecao()
    if col is not None:
        col.replace_one({"id": ride["id"]}, ride, upsert=True)
        return ride
    with _lock:
        rides = _rides_local()
        for i, atual in enumerate(rides):
            if atual.get("id") == ride["id"]:
                rides[i] = ride
                break
        else:
            rides.append(ride)
        _salvar_rides_local(rides)
    return ride


def proximo_id() -> int:
    rides = listar_corridas()
    return (max((r.get("id", 0) for r in rides), default=0) + 1)


def _colecao_nome(nome: str):
    """Coleção Mongo qualquer ou None (só sem MONGO_URI = modo local)."""
    if not MONGO_URI:
        return None
    db = _conectar_mongo()  # levanta BancoIndisponivel se não conectar
    col = db[nome]
    if nome not in _indices_prontos:
        try:
            col.create_index(_INDICE_UNICO_POR_COLECAO.get(nome, "id"),
                             unique=True)
            _indices_prontos.add(nome)
        except Exception as exc:
            print(f"[mongo] índice de '{nome}' não criado: "
                  f"{_erro_mongo_curto(exc)}", flush=True)
    return col


def _json_local_lista(caminho: Path) -> list:
    if caminho.exists():
        try:
            dados = json.loads(caminho.read_text(encoding="utf-8"))
            return dados if isinstance(dados, list) else []
        except (json.JSONDecodeError, OSError):
            return []
    return []


def _salvar_json_local_lista(caminho: Path, itens: list) -> None:
    caminho.write_text(json.dumps(itens, ensure_ascii=False, indent=2), encoding="utf-8")


def _upsert_local(caminho: Path, item: dict) -> bool:
    """True se é novo, False se atualizou existente (id único)."""
    with _lock:
        itens = _json_local_lista(caminho)
        for i, atual in enumerate(itens):
            if str(atual.get("id")) == str(item.get("id")):
                itens[i] = item
                _salvar_json_local_lista(caminho, itens)
                return False
        itens.append(item)
        _salvar_json_local_lista(caminho, itens)
        return True


# ------------------------------------------------- consumo Google Maps
# Contador INTERNO: registra cada chamada que ESTE sistema faz ao Google
# (geocoding e directions). Places não é chamado pelo sistema e o mapa da
# tela é Leaflet/OpenStreetMap (não consome Google), por isso esses dois
# contadores existem mas ficam zerados, com aviso na tela. O consumo
# OFICIAL é o do Google Cloud Console.
TIPOS_CONSUMO_GOOGLE = ("geocoding", "directions", "places", "mapa_estimado")


def _hoje_brasilia() -> str:
    return datetime.now(timezone(timedelta(hours=-3))).strftime("%Y-%m-%d")


def registrar_consumo_google(tipo: str, quantidade: int = 1) -> None:
    if tipo not in TIPOS_CONSUMO_GOOGLE or quantidade <= 0:
        return
    hoje = _hoje_brasilia()
    try:
        col = _colecao_nome("google_consumo")
        if col is not None:
            col.update_one(
                {"id": hoje},
                {"$inc": {tipo: quantidade, "total": quantidade},
                 "$set": {"data": hoje, "atualizado_em": iso(agora())}},
                upsert=True)
            return
        with _lock:
            dias = _json_local_lista(GOOGLE_CONSUMO_LOCAL_PATH)
            dia = next((d for d in dias if d.get("id") == hoje), None)
            if dia is None:
                dia = {"id": hoje, "data": hoje, "geocoding": 0, "directions": 0,
                       "places": 0, "mapa_estimado": 0, "total": 0}
                dias.append(dia)
            dia[tipo] = int(dia.get(tipo) or 0) + quantidade
            dia["total"] = int(dia.get("total") or 0) + quantidade
            dia["atualizado_em"] = iso(agora())
            _salvar_json_local_lista(GOOGLE_CONSUMO_LOCAL_PATH, dias)
    except Exception as exc:
        print(f'[mongo] contador Google não salvou: {_erro_mongo_curto(exc)}', flush=True)


def listar_consumo_google() -> list:
    col = _colecao_nome("google_consumo")
    if col is not None:
        return list(col.find({}, {"_id": 0}).sort("data", -1))
    return sorted(_json_local_lista(GOOGLE_CONSUMO_LOCAL_PATH),
                  key=lambda d: d.get("data", ""), reverse=True)


def resumo_consumo_google(cfg: dict) -> dict:
    hoje = _hoje_brasilia()
    mes = hoje[:7]
    dias = listar_consumo_google()
    do_mes = [d for d in dias if str(d.get("data", "")).startswith(mes)]
    totais = {t: sum(int(d.get(t) or 0) for d in do_mes) for t in TIPOS_CONSUMO_GOOGLE}
    total = sum(totais.values())
    conf = cfg.get("google_consumo") or {}
    limite = int(conf.get("limite_chamadas_mes") or 0)
    credito = float(conf.get("credito_usd") or 0)
    custo_chamada = float(conf.get("custo_estimado_chamada_usd") or 0)
    estimado_usd = round(total * custo_chamada, 4)
    percent = round(total * 100 / limite, 1) if limite > 0 else None
    if limite <= 0:
        alerta, alerta_texto = "sem_limite", (
            "Nenhum limite configurado: informe o limite/crédito que você "
            "conferiu no Google Cloud Console para o alerta funcionar.")
    elif percent >= 100:
        alerta, alerta_texto = "limite", (
            "Limite configurado atingido neste mês. Confira o consumo "
            "oficial e a cobrança no Google Cloud Console.")
    elif percent >= 80:
        alerta, alerta_texto = "atencao", (
            "Atenção: você já usou 80% ou mais do limite configurado. "
            "Confira o consumo oficial no Google Cloud Console.")
    else:
        alerta, alerta_texto = "ok", "Dentro do limite que você configurou."
    if credito > 0 and estimado_usd >= credito and alerta == "ok":
        alerta, alerta_texto = "limite", (
            "Estimativa de custo atingiu o crédito configurado. Confira "
            "o valor oficial no Google Cloud Console.")
    status = cfg.get("google_status") or {}
    return {
        "mes": mes,
        "totais_mes": totais,
        "total_mes": total,
        "limite_chamadas_mes": limite,
        "percentual_limite": percent,
        "credito_usd": credito,
        "custo_estimado_chamada_usd": custo_chamada,
        "custo_estimado_mes_usd": estimado_usd,
        "credito_restante_estimado_usd": round(credito - estimado_usd, 4) if credito else None,
        "alerta": alerta,
        "alerta_texto": alerta_texto,
        "historico_diario": [
            {"data": d.get("data"), **{t: int(d.get(t) or 0) for t in TIPOS_CONSUMO_GOOGLE},
             "total": int(d.get("total") or 0)} for d in dias[:31]],
        "api_ativa": bool(status.get("ok")) if status.get("testado") else None,
        "ultimo_teste": status,
        "aviso": ("Contador interno do sistema (chamadas feitas por ele). "
                  "O consumo oficial, o limite grátis e a cobrança são os "
                  "do Google Cloud Console — confira lá. Places não é "
                  "chamado por este sistema e o mapa da tela é "
                  "OpenStreetMap, por isso ficam zerados."),
    }


# ------------------------------------------- consumo Cloudinary
# Contador INTERNO/estimado dos uploads que passam pelo sistema
# (vídeo da entrega e fotos/documentos). Consumo e limite OFICIAIS vêm
# da usage API da conta Cloudinary — motorista não configura limite.
TIPOS_CONSUMO_CLOUDINARY = ("video", "foto", "documento")
BYTES_ESTIMADOS_CLOUDINARY = {"video": 10 * 1024 * 1024,
                              "foto": 512 * 1024,
                              "documento": 512 * 1024}


def registrar_consumo_cloudinary(tipo: str, bytes_estimados: int = 0,
                                 quantidade: int = 1) -> None:
    if tipo not in TIPOS_CONSUMO_CLOUDINARY or quantidade <= 0:
        return
    try:
        bytes_estimados = int(bytes_estimados or 0)
    except (TypeError, ValueError):
        bytes_estimados = 0
    if bytes_estimados <= 0:
        bytes_estimados = BYTES_ESTIMADOS_CLOUDINARY[tipo] * quantidade
    bytes_estimados = min(bytes_estimados, 60 * 1024 * 1024 * quantidade)
    hoje = _hoje_brasilia()
    campo = {"video": "videos", "foto": "fotos", "documento": "documentos"}[tipo]
    try:
        col = _colecao_nome("cloudinary_consumo")
        if col is not None:
            col.update_one(
                {"id": hoje},
                {"$inc": {"uploads": quantidade, campo: quantidade,
                          "bytes_estimados": bytes_estimados},
                 "$set": {"data": hoje, "atualizado_em": iso(agora())}},
                upsert=True)
            return
        with _lock:
            dias = _json_local_lista(CLOUDINARY_CONSUMO_LOCAL_PATH)
            dia = next((d for d in dias if d.get("id") == hoje), None)
            if dia is None:
                dia = {"id": hoje, "data": hoje, "uploads": 0, "videos": 0,
                       "fotos": 0, "documentos": 0, "bytes_estimados": 0}
                dias.append(dia)
            dia["uploads"] = int(dia.get("uploads") or 0) + quantidade
            dia[campo] = int(dia.get(campo) or 0) + quantidade
            dia["bytes_estimados"] = int(dia.get("bytes_estimados") or 0) + bytes_estimados
            dia["atualizado_em"] = iso(agora())
            _salvar_json_local_lista(CLOUDINARY_CONSUMO_LOCAL_PATH, dias)
    except Exception as exc:
        print(f'[mongo] contador Cloudinary não salvou: {_erro_mongo_curto(exc)}', flush=True)


def listar_consumo_cloudinary() -> list:
    col = _colecao_nome("cloudinary_consumo")
    if col is not None:
        return list(col.find({}, {"_id": 0}).sort("data", -1))
    return sorted(_json_local_lista(CLOUDINARY_CONSUMO_LOCAL_PATH),
                  key=lambda d: d.get("data", ""), reverse=True)


_CLOUDINARY_USAGE_CACHE = {"chave": "", "em": 0.0, "dados": None}


def buscar_usage_cloudinary(cfg: dict) -> dict:
    """Consumo/limite OFICIAIS da usage API do Cloudinary.

    GET /v1_1/<cloud_name>/usage com Basic auth api_key:api_secret, só no
    servidor. Sem credencial com acesso, disponivel=False e o painel
    mostra o contador interno estimado (sem pedir limite ao motorista:
    limite vem da API/conta, diferente do Google).
    """
    cl = cfg.get("cloudinary") or {}
    cloud_name = str(cl.get("cloud_name") or "").strip()
    api_key = str(cl.get("api_key") or "").strip()
    api_secret = str(cl.get("api_secret") or "").strip()
    if not (cloud_name and api_key and api_secret):
        return {"disponivel": False, "motivo": "sem_credencial_usage",
                "mensagem": ("Limite e consumo oficiais vêm da API da sua "
                             "conta Cloudinary. Para puxar daqui, configure "
                             "api_key e api_secret no .env do servidor ou "
                             "suba o .txt com eles — o secret nunca aparece "
                             "na tela.")}
    chave_cache = cloud_name + "|" + api_key
    agora_ts = time.time()
    if (_CLOUDINARY_USAGE_CACHE["chave"] == chave_cache
            and agora_ts - _CLOUDINARY_USAGE_CACHE["em"] < 600
            and _CLOUDINARY_USAGE_CACHE["dados"]):
        return _CLOUDINARY_USAGE_CACHE["dados"]
    import base64
    base_api = (os.getenv("CLOUDINARY_API_BASE")
                or "https://api.cloudinary.com").rstrip("/")
    req = urllib.request.Request(
        f"{base_api}/v1_1/{urllib.parse.quote(cloud_name)}/usage",
        headers={"Authorization": "Basic " + base64.b64encode(
            f"{api_key}:{api_secret}".encode()).decode()})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            bruto = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return {"disponivel": False, "motivo": "erro_api",
                "mensagem": ("Não consegui puxar o consumo da API do "
                             "Cloudinary agora. Confira a credencial no "
                             "servidor; o contador interno estimado segue "
                             "abaixo.")}
    metricas = {}
    for nome in ("credits", "transformations", "objects", "bandwidth",
                 "storage", "requests", "resources", "derived_resources"):
        item = bruto.get(nome)
        if isinstance(item, dict) and ("usage" in item or "limit" in item):
            metricas[nome] = {"usage": item.get("usage"),
                              "limit": item.get("limit"),
                              "used_percent": item.get("used_percent")}
    percentuais = [float(m["used_percent"]) for m in metricas.values()
                   if isinstance(m.get("used_percent"), (int, float))]
    dados = {"disponivel": True, "plano": bruto.get("plan", ""),
             "atualizado_em": bruto.get("last_updated", ""),
             "metricas": metricas,
             "percentual_limite": round(max(percentuais), 1) if percentuais else None}
    _CLOUDINARY_USAGE_CACHE.update(
        {"chave": chave_cache, "em": agora_ts, "dados": dados})
    return dados


def resumo_consumo_cloudinary(cfg: dict) -> dict:
    hoje = _hoje_brasilia()
    mes = hoje[:7]
    dias = listar_consumo_cloudinary()
    do_mes = [d for d in dias if str(d.get("data", "")).startswith(mes)]
    totais = {campo: sum(int(d.get(campo) or 0) for d in do_mes)
              for campo in ("uploads", "videos", "fotos", "documentos",
                            "bytes_estimados")}
    mb = round(totais["bytes_estimados"] / (1024 * 1024), 2)
    oficial = buscar_usage_cloudinary(cfg)
    percent = oficial.get("percentual_limite") if oficial.get("disponivel") else None
    if not oficial.get("disponivel"):
        alerta, alerta_texto = "sem_api", oficial.get("mensagem", "")
    elif percent is not None and percent >= 100:
        alerta, alerta_texto = "limite", (
            "Limite da sua conta Cloudinary atingido, segundo a API. "
            "Confira o plano no console do Cloudinary.")
    elif percent is not None and percent >= 80:
        alerta, alerta_texto = "atencao", (
            f"Atenção: consumo oficial do Cloudinary em "
            f"{str(percent).replace('.', ',')}% do limite da conta (API).")
    else:
        alerta, alerta_texto = "ok", (
            "Consumo e limite oficiais puxados da API da sua conta "
            "Cloudinary.")
    return {
        "mes": mes, "totais_mes": totais, "mb_estimado_mes": mb,
        "oficial_api": oficial, "percentual_limite": percent,
        "alerta": alerta, "alerta_texto": alerta_texto,
        "historico_diario": [
            {"data": d.get("data"), "uploads": int(d.get("uploads") or 0),
             "videos": int(d.get("videos") or 0),
             "fotos": int(d.get("fotos") or 0),
             "documentos": int(d.get("documentos") or 0),
             "mb_estimado": round(int(d.get("bytes_estimados") or 0) / (1024 * 1024), 2)}
            for d in dias[:31]],
        "aviso": ("Limite e consumo oficiais vêm da API da conta "
                  "Cloudinary — o motorista não configura limite aqui "
                  "(diferente do Google). O contador de uploads do mês é "
                  "interno/estimado, dos envios feitos pelo sistema."),
    }


# ------------------------------------------- transações Mercado Pago
def listar_transacoes_mp(motorista_id=None) -> list:
    col = _colecao_nome("transacoes_mp")
    if col is not None:
        itens = list(col.find({}, {"_id": 0}).sort("data", -1))
    else:
        itens = sorted(_json_local_lista(TRANSACOES_LOCAL_PATH),
                       key=lambda t: t.get("data", ""), reverse=True)
    if motorista_id:
        itens = [t for t in itens
                 if (t.get("motorista_id") or MOTORISTA_PRINCIPAL_ID) == motorista_id]
    return itens


def salvar_transacao_mp(transacao: dict) -> bool:
    """Upsert pelo id da transação. True se nova (sem duplicar)."""
    transacao.setdefault("motorista_id",
                         _motorista_id_sessao() or MOTORISTA_PRINCIPAL_ID)
    col = _colecao_nome("transacoes_mp")
    if col is not None:
        existe = col.find_one({"id": transacao["id"]}, {"_id": 1}) is not None
        col.replace_one({"id": transacao["id"]}, transacao, upsert=True)
        return not existe
    return _upsert_local(TRANSACOES_LOCAL_PATH, transacao)


def _foto_url_aceita(url: str) -> bool:
    """URL de foto que pode persistir: rota local nossa ou Cloudinary
    https. NÃO exige Cloudinary configurado agora — senão foto já
    subida era apagada do Mongo ao registrar de novo (bug da foto
    que sumia ao recarregar). blob:/data: nunca persiste."""
    url = str(url or "").strip()
    if url.startswith("/foto-perfil-passageiro/") or url.startswith("/foto-"):
        return True
    partes = urllib.parse.urlparse(url)
    return partes.scheme == "https" and partes.hostname == "res.cloudinary.com"


def normalizar_telefone(valor) -> str:
    """Telefone BR canônico: só DDD+número (10/11 dígitos).

    "+55 16 99725-6280", "(16) 99725-6280" e "016997256280" são a
    MESMA pessoa — sem isso o mesmo passageiro virava dois cadastros.
    """
    digitos = re.sub(r"\D", "", str(valor or ""))
    if digitos.startswith("55") and len(digitos) in (12, 13):
        digitos = digitos[2:]
    if digitos.startswith("0") and len(digitos) in (11, 12):
        digitos = digitos[1:]
    return digitos


def _documento_completo(documento) -> bool:
    doc = documento or {}
    return bool(doc.get("frente_url") and doc.get("verso_url"))


def _perfil_passageiro_publico(salvo: dict) -> dict:
    """Dados que voltam pro aparelho ao reconhecer o telefone.

    Documento NÃO volta como URL (quem sabe o telefone não pode baixar
    o documento do outro): volta só se já está salvo; o servidor puxa
    as URLs do banco na hora da corrida.
    """
    doc = salvo.get("documento") or {}
    return {
        "encontrado": bool(salvo),
        "nome": salvo.get("nome") or "",
        "telefone": normalizar_telefone(salvo.get("telefone")),
        "foto_perfil_url": salvo.get("foto_perfil_url") or "",
        "pagamento_preferido": salvo.get("pagamento_preferido") or "",
        "documento_salvo": _documento_completo(doc),
        "documento_pendente": bool(doc.get("pendente"))
        and not _documento_completo(doc),
    }


def buscar_passageiro(telefone: str) -> dict:
    telefone = normalizar_telefone(telefone)
    if not telefone:
        return {}
    # Variantes antigas já gravadas (+55) também são reconhecidas.
    variantes = [telefone, "55" + telefone]
    col = _colecao_nome("passageiros")
    if col is not None:
        achados = [d for d in (col.find_one({"telefone": v}, {"_id": 0})
                               for v in variantes) if d]
    else:
        achados = [a for a in _json_local_lista(PASSAGEIROS_LOCAL_PATH)
                   if normalizar_telefone(a.get("telefone")) == telefone]
    if not achados:
        return {}
    # Mais completo/recente primeiro (duplicado antigo não esconde dado).
    achados.sort(key=lambda d: (
        _documento_completo(d.get("documento")),
        bool(d.get("foto_perfil_url")), bool(d.get("pagamento_preferido")),
        str(d.get("atualizado_em") or "")), reverse=True)
    mesclado: dict = {}
    for doc in reversed(achados):
        for chave, valor in doc.items():
            if valor not in ("", None, {}, []):
                mesclado[chave] = valor
    mesclado["telefone"] = telefone
    mesclado["id"] = telefone
    return mesclado


def salvar_passageiro(nome: str, telefone: str, documento=None,
                      foto_perfil_url: str = "",
                      pagamento_preferido: str = "") -> dict:
    """Upsert por telefone normalizado: mesmo telefone NUNCA duplica.

    Campo vazio não apaga o que já estava salvo (foto/documento/
    pagamento voltam ao reentrar); documento pendente não sobrescreve
    documento completo já enviado.
    """
    telefone = normalizar_telefone(telefone)
    if not telefone:
        return {}
    existente = buscar_passageiro(telefone)
    registro = {**existente, "id": telefone, "telefone": telefone,
                "atualizado_em": iso(agora()),
                "criado_em": existente.get("criado_em") or iso(agora())}
    if str(nome or "").strip():
        registro["nome"] = str(nome).strip()
    if documento and (_documento_completo(documento)
                      or not _documento_completo(existente.get("documento"))):
        registro["documento"] = documento
    if foto_perfil_url:
        registro["foto_perfil_url"] = foto_perfil_url
    if pagamento_preferido in ("Dinheiro", "Pix", "Mercado Pago"):
        registro["pagamento_preferido"] = pagamento_preferido
    col = _colecao_nome("passageiros")
    if col is not None:
        col.replace_one({"telefone": telefone}, registro, upsert=True)
        # Remove variante antiga com +55 do mesmo telefone, se houver.
        col.delete_many({"telefone": "55" + telefone})
        return registro
    with _lock:
        itens = [a for a in _json_local_lista(PASSAGEIROS_LOCAL_PATH)
                 if normalizar_telefone(a.get("telefone")) != telefone]
        itens.append({"nome": "", **registro})
        _salvar_json_local_lista(PASSAGEIROS_LOCAL_PATH, itens)
    return registro


# ---------------------------------------------------------------- utilidades
def agora() -> datetime:
    return datetime.now(timezone.utc)


def iso(dt: datetime) -> str:
    return dt.isoformat()


def dinheiro(v) -> float:
    return round(float(v or 0), 2)


def mascarar(valor: str) -> str:
    valor = str(valor or "")
    if len(valor) <= 4:
        return "••••" if valor else ""
    return "••••" + valor[-4:]


def http_json(url: str, timeout=8):
    req = urllib.request.Request(url, headers={"User-Agent": "corridas-flask/1.0", "Accept-Language": "pt-BR"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def haversine_km(a, b) -> float:
    r = 6371.0
    rad = math.radians
    dlat, dlng = rad(b["lat"] - a["lat"]), rad(b["lng"] - a["lng"])
    h = math.sin(dlat / 2) ** 2 + math.cos(rad(a["lat"])) * math.cos(rad(b["lat"])) * math.sin(dlng / 2) ** 2
    return r * 2 * math.atan2(math.sqrt(h), math.sqrt(1 - h))


# ---------------------------------------------------------------- Pix BR Code
def _tlv(campo: str, valor: str) -> str:
    return f"{campo}{len(valor):02d}{valor}"


def _crc16(payload: str) -> str:
    crc = 0xFFFF
    for byte in payload.encode("utf-8"):
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return f"{crc:04X}"


def _sem_acento(texto: str, limite: int) -> str:
    texto = unicodedata.normalize("NFKD", str(texto or ""))
    texto = "".join(c for c in texto if not unicodedata.combining(c))
    texto = re.sub(r"[^A-Za-z0-9 ]", "", texto).strip().upper()
    return (texto or "MOTORISTA")[:limite]


def normalizar_chave_pix(chave: str):
    """Retorna (chave_limpa, erro). Telefone ganha +55; CPF/CNPJ só dígitos."""
    chave = str(chave or "").strip()
    if not chave:
        return "", "Informe a chave Pix."
    if "@" in chave:
        if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", chave):
            return "", "E-mail da chave Pix inválido."
        return chave.lower(), ""
    digitos = re.sub(r"\D", "", chave)
    if len(digitos) in (10, 11) and not chave.startswith("+"):
        # pode ser telefone (DDD+numero) ou CPF (11 digitos): 11 digitos
        # começando com DDD válido e 9 no terceiro dígito = celular
        if len(digitos) == 11 and digitos[2] == "9":
            return "+55" + digitos, ""
        if len(digitos) == 10:
            return "+55" + digitos, ""
    if chave.startswith("+"):
        if len(digitos) < 12 or len(digitos) > 13:
            return "", "Telefone da chave Pix inválido. Use DDD + número."
        return "+" + digitos, ""
    if len(digitos) == 11:
        if not _cpf_valido(digitos):
            return "", "CPF da chave Pix inválido (dígitos verificadores não conferem)."
        return digitos, ""
    if len(digitos) == 14:
        if not _cnpj_valido(digitos):
            return "", "CNPJ da chave Pix inválido (dígitos verificadores não conferem)."
        return digitos, ""
    if re.fullmatch(r"[0-9a-fA-F-]{32,36}", chave):
        return chave.lower(), ""
    return "", "Chave Pix não reconhecida. Use telefone com DDD, CPF, CNPJ, e-mail ou chave aleatória."


def _cpf_valido(cpf: str) -> bool:
    if len(set(cpf)) == 1:
        return False
    for tamanho in (9, 10):
        soma = sum(int(cpf[i]) * (tamanho + 1 - i) for i in range(tamanho))
        resto = (soma * 10) % 11
        if resto == 10:
            resto = 0
        if resto != int(cpf[tamanho]):
            return False
    return True


def _cnpj_valido(cnpj: str) -> bool:
    if len(set(cnpj)) == 1:
        return False
    for tamanho, pesos in ((12, [5, 4, 3, 2, 9, 8, 7, 6, 5, 4, 3, 2]),
                           (13, [6, 5, 4, 3, 2, 9, 8, 7, 6, 5, 4, 3, 2])):
        soma = sum(int(cnpj[i]) * pesos[i] for i in range(tamanho))
        resto = soma % 11
        digito = 0 if resto < 2 else 11 - resto
        if digito != int(cnpj[tamanho]):
            return False
    return True


def payload_pix(chave: str, nome: str, cidade: str, valor=None, txid: str = "***") -> str:
    """valor=None gera QR sem valor (conferência da chave)."""
    conta = _tlv("00", "br.gov.bcb.pix") + _tlv("01", chave)
    payload = (
        _tlv("00", "01")
        + _tlv("26", conta)
        + _tlv("52", "0000")
        + _tlv("53", "986")
        + (_tlv("54", f"{float(valor):.2f}") if valor else "")
        + _tlv("58", "BR")
        + _tlv("59", _sem_acento(nome, 25))
        + _tlv("60", _sem_acento(cidade, 15))
        + _tlv("62", _tlv("05", re.sub(r"[^A-Za-z0-9]", "", txid)[:25] or "***"))
        + "6304"
    )
    return payload + _crc16(payload)


# ---------------------------------------------------------------- mapas
def _cidade_do_texto(texto: str) -> str:
    partes = [p.strip() for p in str(texto or "").split(",") if p.strip()]
    return partes[-1] if len(partes) > 1 else ""


def geocodificar_google(texto: str, chave: str):
    url = "https://maps.googleapis.com/maps/api/geocode/json?" + urllib.parse.urlencode(
        {"address": texto, "key": chave, "language": "pt-BR", "region": "br"})
    registrar_consumo_google("geocoding")
    data = http_json(url)
    if data.get("status") == "OK" and data.get("results"):
        r = data["results"][0]
        loc = r["geometry"]["location"]
        return {"lat": loc["lat"], "lng": loc["lng"], "nome": r.get("formatted_address", texto)}
    return None


_GEOCODE_CACHE = {}


def geocodificar_osm(texto: str, dica_cidade: str = ""):
    """Busca o endereço sem martelar o serviço: uma consulta por vez,
    resultado guardado em cache e nova tentativa só se limitar."""
    base = str(texto or "").strip()
    if not base:
        return None
    chave_cache = base.lower()
    if chave_cache in _GEOCODE_CACHE:
        return _GEOCODE_CACHE[chave_cache]
    consulta = base
    if dica_cidade and dica_cidade.lower() not in base.lower():
        consulta = f"{base}, {dica_cidade}"
    if "brasil" not in consulta.lower():
        consulta = f"{consulta}, Brasil"
    url = "https://nominatim.openstreetmap.org/search?" + urllib.parse.urlencode(
        {"format": "json", "limit": 5, "countrycodes": "br", "q": consulta})
    data = None
    for tentativa in range(3):
        try:
            data = http_json(url, timeout=12)
            break
        except Exception:
            if tentativa < 2:
                time.sleep(1.5 * (tentativa + 1))
    if not data:
        # Última tentativa: sem o número da casa, que às vezes
        # faz o serviço não reconhecer a rua.
        sem_numero = re.sub(r"\b\d{1,6}\b", "", consulta).strip(" ,-")
        if sem_numero and sem_numero.lower() != consulta.lower():
            url2 = "https://nominatim.openstreetmap.org/search?" + urllib.parse.urlencode(
                {"format": "json", "limit": 5, "countrycodes": "br", "q": sem_numero})
            try:
                data = http_json(url2, timeout=12)
            except Exception:
                data = None
    if not data:
        return None
    escolhido = data[0]
    if dica_cidade:
        for item in data:
            if dica_cidade.lower() in (item.get("display_name") or "").lower():
                escolhido = item
                break
    achado = {
        "lat": float(escolhido["lat"]),
        "lng": float(escolhido["lon"]),
        "nome": ", ".join((escolhido.get("display_name") or base).split(",")[:3]).strip(),
    }
    _GEOCODE_CACHE[chave_cache] = achado
    return achado


def geocodificar(texto: str, cfg: dict, dica_cidade: str = ""):
    chave = (cfg.get("google_maps_api_key") or "").strip()
    if chave:
        try:
            achado = geocodificar_google(texto, chave)
            if achado:
                return achado, "google"
        except Exception:
            pass
    achado = geocodificar_osm(texto, dica_cidade)
    return achado, "openstreetmap"


def rota_osrm(pontos: list):
    """Rota real pelas ruas/estradas (OSRM): km, minutos do roteador e
    geometria completa seguindo a via — nunca linha reta."""
    coords = ";".join(f"{p['lng']},{p['lat']}" for p in pontos)
    url = f"https://router.project-osrm.org/route/v1/driving/{coords}?overview=full&geometries=geojson"
    data = None
    for tentativa in range(2):  # uma repetição: falha de rede não vira reta
        try:
            data = http_json(url, timeout=10)
            break
        except Exception:
            if tentativa == 1:
                raise
    rota = (data.get("routes") or [None])[0]
    if not rota:
        return None
    geometria = rota.get("geometry", {}).get("coordinates", []) or []
    return {
        "distancia_km": round(rota["distance"] / 1000, 1),
        "duracao_min": max(1, round(rota["duration"] / 60)),
        "geometria": geometria,
        "rota_aproximada": len(geometria) < 3,
    }


def _decodificar_polyline(texto: str) -> list:
    """Polyline codificada do Google -> [[lng, lat], ...] (igual OSRM)."""
    pontos, lat, lng, i = [], 0, 0, 0
    while i < len(texto or ""):
        for eixo in ("lat", "lng"):
            resultado = deslocamento = 0
            while True:
                if i >= len(texto):
                    return pontos
                byte = ord(texto[i]) - 63
                i += 1
                resultado |= (byte & 0x1F) << deslocamento
                deslocamento += 5
                if byte < 0x20:
                    break
            delta = ~(resultado >> 1) if resultado & 1 else resultado >> 1
            if eixo == "lat":
                lat += delta
            else:
                lng += delta
        pontos.append([lng / 1e5, lat / 1e5])
    return pontos


def rota_google(pontos: list, chave: str):
    origem = f"{pontos[0]['lat']},{pontos[0]['lng']}"
    destino = f"{pontos[-1]['lat']},{pontos[-1]['lng']}"
    params = {"origin": origem, "destination": destino, "key": chave, "language": "pt-BR", "mode": "driving"}
    if len(pontos) > 2:
        params["waypoints"] = "|".join(f"{p['lat']},{p['lng']}" for p in pontos[1:-1])
    url = "https://maps.googleapis.com/maps/api/directions/json?" + urllib.parse.urlencode(params)
    registrar_consumo_google("directions")
    data = http_json(url)
    if data.get("status") != "OK" or not data.get("routes"):
        return None
    legs = data["routes"][0].get("legs", [])
    distancia = sum(leg["distance"]["value"] for leg in legs) / 1000
    duracao = sum(leg["duration"]["value"] for leg in legs) / 60
    # Geometria de verdade seguindo as ruas (antes vinha vazia e a tela
    # desenhava linha reta entre embarque e destino).
    geometria = _decodificar_polyline(
        (data["routes"][0].get("overview_polyline") or {}).get("points", ""))
    return {"distancia_km": round(distancia, 1),
            "duracao_min": max(1, round(duracao)),
            "geometria": geometria,
            "rota_aproximada": len(geometria) < 3}


# ------------------------------------------------------- preço dinâmico
# Automático por horário de pico (fuso de Brasília, UTC-3, igual ao
# resto do sistema). Sem mapa: é card no painel do motorista. Faixa que
# cruza a meia-noite (ex.: 22h-02h) vale da noite do dia marcado até a
# madrugada do dia seguinte.
FUSO_BRASILIA = timezone(timedelta(hours=-3))
DIAS_SEMANA_ROTULOS = ("seg", "ter", "qua", "qui", "sex", "sáb", "dom")


def _hora_minutos(texto, permitir_24=False):
    """'17:30' -> 1050. Inválido -> None. Fim pode ser '24:00'."""
    m = re.fullmatch(r"(\d{1,2}):(\d{2})", str(texto or "").strip())
    if not m:
        return None
    hora, minuto = int(m.group(1)), int(m.group(2))
    if minuto > 59 or hora > 24 or (hora == 24 and (minuto or not permitir_24)):
        return None
    return hora * 60 + minuto


def _rotulo_acrescimo(tipo: str, valor: float) -> str:
    if tipo == "percent":
        txt = f"{float(valor):.2f}".rstrip("0").rstrip(".").replace(".", ",")
        return f"+{txt}%"
    return "+R$ " + f"{float(valor):.2f}".replace(".", ",")


def normalizar_faixas_dinamico(faixas):
    """Valida as faixas vindas do painel. Retorna (lista, erro)."""
    if not isinstance(faixas, list):
        return [], "Faixas de horário inválidas."
    if len(faixas) > 20:
        return [], "Máximo de 20 faixas de horário de pico."
    limpas = []
    for i, faixa in enumerate(faixas):
        if not isinstance(faixa, dict):
            return [], f"Faixa {i + 1} inválida."
        try:
            dias = sorted({int(d) for d in (faixa.get("dias") or [])})
        except (TypeError, ValueError):
            dias = []
        if not dias or any(d < 0 or d > 6 for d in dias):
            return [], f"Faixa {i + 1}: marque pelo menos um dia da semana."
        inicio = str(faixa.get("inicio") or "").strip()
        fim = str(faixa.get("fim") or "").strip()
        ini_min = _hora_minutos(inicio)
        fim_min = _hora_minutos(fim, permitir_24=True)
        if ini_min is None or fim_min is None:
            return [], f"Faixa {i + 1}: hora de início/fim inválida (use HH:MM)."
        if ini_min == fim_min:
            return [], f"Faixa {i + 1}: início e fim não podem ser a mesma hora."
        tipo = "percent" if str(faixa.get("tipo") or "").strip() == "percent" else "fixo"
        try:
            valor = float(str(faixa.get("valor")).replace(",", "."))
        except (TypeError, ValueError):
            valor = 0.0
        teto = 300.0 if tipo == "percent" else 500.0
        if valor <= 0 or valor > teto:
            unidade = "%" if tipo == "percent" else "R$"
            return [], f"Faixa {i + 1}: acréscimo tem que ser maior que zero (máx. {teto:g} {unidade})."
        limpas.append({
            "id": str(faixa.get("id") or secrets.token_hex(4))[:16],
            "nome": str(faixa.get("nome") or "").strip()[:40] or "Horário de pico",
            "dias": dias,
            "inicio": f"{ini_min // 60:02d}:{ini_min % 60:02d}",
            "fim": f"{fim_min // 60:02d}:{fim_min % 60:02d}",
            "tipo": tipo,
            "valor": dinheiro(valor),
            "ativo": bool(faixa.get("ativo", True)),
        })
    return limpas, ""


def _faixas_vigentes(cfg: dict, momento: datetime | None = None) -> list:
    """Faixas ativas valendo no momento (Brasília), cruzando meia-noite."""
    dinamico = cfg.get("dinamico") or {}
    if not dinamico.get("ativo"):
        return []
    agora_br = (momento or agora()).astimezone(FUSO_BRASILIA)
    dia = agora_br.weekday()  # seg=0 ... dom=6
    minutos = agora_br.hour * 60 + agora_br.minute
    vigentes = []
    for faixa in dinamico.get("faixas") or []:
        if not isinstance(faixa, dict) or not faixa.get("ativo", True):
            continue
        ini = _hora_minutos(faixa.get("inicio"))
        fim = _hora_minutos(faixa.get("fim"), permitir_24=True)
        dias = faixa.get("dias") or []
        if ini is None or fim is None or ini == fim:
            continue
        if ini < fim:
            vale = dia in dias and ini <= minutos < fim
        else:  # cruza a meia-noite: noite do dia marcado + madrugada seguinte
            vale = (dia in dias and minutos >= ini) or \
                   ((dia - 1) % 7 in dias and minutos < fim)
        if vale:
            vigentes.append(faixa)
    return vigentes


def info_dinamico(cfg: dict, valor_base=None, momento: datetime | None = None):
    """Dinâmico valendo agora, ou None fora do pico/desligado.

    Com valor_base conhecido, o acréscimo é calculado e, se mais de uma
    faixa valer ao mesmo tempo, vale a de MAIOR acréscimo (não soma).
    Sem valor_base (distância a confirmar), acréscimo fixo já é
    conhecido; o em % fica None até o valor ser combinado.
    """
    vigentes = _faixas_vigentes(cfg, momento)
    if not vigentes:
        return None
    melhor, melhor_acrescimo = None, None
    for faixa in vigentes:
        tipo = "percent" if faixa.get("tipo") == "percent" else "fixo"
        valor = float(faixa.get("valor") or 0)
        if valor_base is not None:
            acrescimo = dinheiro(valor_base * valor / 100) if tipo == "percent" \
                else dinheiro(valor)
        else:
            acrescimo = dinheiro(valor) if tipo == "fixo" else None
        if melhor is None or (acrescimo is not None and
                              (melhor_acrescimo is None or acrescimo > melhor_acrescimo)):
            melhor, melhor_acrescimo = faixa, acrescimo
    tipo = "percent" if melhor.get("tipo") == "percent" else "fixo"
    valor = float(melhor.get("valor") or 0)
    if melhor_acrescimo is not None and melhor_acrescimo <= 0:
        return None
    return {
        "nome": melhor.get("nome") or "Horário de pico",
        "tipo": tipo,
        "valor": dinheiro(valor),
        "acrescimo": melhor_acrescimo,
        "rotulo": _rotulo_acrescimo(tipo, valor),
        "inicio": melhor.get("inicio") or "",
        "fim": melhor.get("fim") or "",
        "dias": melhor.get("dias") or [],
    }


def _amostrar_geometria(geometria: list, maximo: int = 600) -> list:
    limpa = [[round(float(c[0]), 6), round(float(c[1]), 6)]
             for c in geometria
             if isinstance(c, (list, tuple)) and len(c) >= 2]
    if len(limpa) <= maximo:
        return limpa
    passo = (len(limpa) - 1) / (maximo - 1)
    return [limpa[round(i * passo)] for i in range(maximo)]


def calcular_rota(pontos_texto: list, cfg: dict) -> dict:
    """pontos_texto: [{texto, lat?, lng?}] na ordem embarque→paradas→destino."""
    # Dica de cidade: usa a cidade escrita em qualquer outro ponto.
    dicas = [_cidade_do_texto(p.get("texto", "")) for p in pontos_texto]
    pontos, provedor = [], "openstreetmap"
    falhou = False
    for i, ponto in enumerate(pontos_texto):
        texto = str(ponto.get("texto") or "").strip()
        if ponto.get("lat") is not None and ponto.get("lng") is not None:
            pontos.append({"texto": texto, "lat": float(ponto["lat"]), "lng": float(ponto["lng"]), "nome": texto})
            continue
        dica = next((d for j, d in enumerate(dicas) if j != i and d), "")
        try:
            achado, prov = geocodificar(texto, cfg, dica)
        except Exception:
            achado, prov = None, "manual"
        if not achado:
            # Geolocalização/API falhou num ponto: NÃO trava e NÃO joga
            # fora as coordenadas dos outros pontos (GPS do passageiro,
            # destino achado etc.) — o mapa dos dois lados desenha o
            # que tiver coordenada. Distância/valor: a confirmar.
            falhou = True
            pontos.append({"texto": texto, "nome": texto})
            continue
        provedor = prov
        pontos.append({"texto": texto, "lat": achado["lat"], "lng": achado["lng"], "nome": achado["nome"]})
    if falhou:
        return {"ok": True, "a_confirmar": True, "pontos": pontos,
                "provedor": "manual", "distancia_km": None,
                "duracao_min": None, "geometria": [], "valor": 0,
                "valor_base": 0, "dinamico": info_dinamico(cfg),
                "aviso": "Não consegui localizar o endereço nas APIs agora. "
                         "A corrida vai mesmo assim com o endereço digitado; "
                         "distância e valor ficam a confirmar com o motorista."}
    rota = None
    chave = (cfg.get("google_maps_api_key") or "").strip()
    if chave:
        try:
            rota = rota_google(pontos, chave)
            if rota:
                provedor = "google"
        except Exception:
            rota = None
    if not rota:
        try:
            rota = rota_osrm(pontos)
            if rota:
                provedor = "openstreetmap"
        except Exception:
            rota = None
    elif len(rota.get("geometria") or []) < 3:
        # Google deu km/min mas sem traço: busca o traço no OSRM para o
        # mapa seguir as ruas, mantendo km/min do Google.
        try:
            traco = rota_osrm(pontos)
            if traco and len(traco.get("geometria") or []) >= 3:
                rota["geometria"] = traco["geometria"]
                rota["rota_aproximada"] = False
        except Exception:
            pass
    aviso = ""
    if not rota:
        # Roteador não respondeu: distância estimada em linha reta e
        # SEM tempo inventado — a tela avisa rota aproximada.
        distancia = sum(haversine_km(pontos[i], pontos[i + 1]) for i in range(len(pontos) - 1)) * 1.3
        rota = {"distancia_km": round(distancia, 1), "duracao_min": None,
                "geometria": [], "rota_aproximada": True}
        aviso = ("Rota aproximada: o roteador não respondeu agora, então "
                 "a distância é estimada e o tempo fica a confirmar.")
    valor_base = dinheiro(cfg["taxa_base"] + rota["distancia_km"] * cfg["preco_km"])
    # Preço dinâmico automático: se agora cair numa faixa de pico ativa,
    # o acréscimo entra no valor e vai separado para a tela/mensagem.
    dinamico = info_dinamico(cfg, valor_base)
    valor = dinheiro(valor_base + ((dinamico or {}).get("acrescimo") or 0))
    return {"ok": True, "a_confirmar": False, "pontos": pontos,
            "provedor": provedor, "valor": valor, "valor_base": valor_base,
            "dinamico": dinamico, "aviso": aviso, **rota}


def testar_chave_google(chave: str) -> dict:
    if not chave:
        return {"ok": False, "mensagem": "Nenhuma chave salva. Sem chave, o sistema usa OpenStreetMap."}
    url = "https://maps.googleapis.com/maps/api/geocode/json?" + urllib.parse.urlencode(
        {"address": "Avenida Paulista, São Paulo", "key": chave, "language": "pt-BR"})
    registrar_consumo_google("geocoding")
    try:
        data = http_json(url)
    except Exception as exc:
        return {"ok": False, "mensagem": f"Não consegui falar com o Google agora: {exc}"}
    status = data.get("status")
    if status == "OK":
        return {"ok": True, "mensagem": "Chave do Google ativa e respondendo."}
    erro = (data.get("error_message") or "").lower()
    if "billing" in erro or status == "REQUEST_DENIED" and "billing" in erro:
        msg = "O Google recusou a chave: o faturamento (billing) do projeto no Google Cloud não está ativado. Ative o faturamento ou siga com OpenStreetMap."
    elif status == "REQUEST_DENIED":
        msg = "O Google recusou a chave. Confira se a Geocoding API e a Directions API estão ativadas e se a chave não está restrita para outro site."
    elif status == "OVER_QUERY_LIMIT":
        msg = "Limite de uso da chave do Google atingido por enquanto."
    else:
        msg = f"O Google respondeu: {status}. {data.get('error_message') or ''}".strip()
    return {"ok": False, "mensagem": msg, "status_google": status}


_eta_cache = {}


def eta_minutos(origem: dict, destino: dict):
    """Tempo estimado motorista→alvo, com cache curto; cai para estimativa."""
    chave = (round(origem["lat"], 3), round(origem["lng"], 3), round(destino["lat"], 3), round(destino["lng"], 3))
    agora_ts = time.time()
    if chave in _eta_cache and agora_ts - _eta_cache[chave][0] < 20:
        return _eta_cache[chave][1]
    # ETA só do roteador (duração real da via). Sem resposta do OSRM,
    # None: a tela mostra aguardando, nunca um tempo inventado lento
    # (era daí que saía "78 min" para 23 km de rodovia).
    minutos = None
    try:
        rota = rota_osrm([origem, destino])
        if rota:
            minutos = rota["duracao_min"]
    except Exception:
        minutos = None
    _eta_cache[chave] = (agora_ts, minutos)
    return minutos


# ---------------------------------------------------------------- corridas
STATUS_ATIVOS = ("solicitada", "aceita", "aguardando", "em_andamento")


def espera_atual(ride: dict, cfg: dict) -> dict:
    segundos = int(ride.get("espera_segundos") or 0)
    if ride.get("status") == "aguardando" and ride.get("espera_inicio_ts"):
        segundos = max(0, int(time.time() - ride["espera_inicio_ts"]))
    gratis = int(cfg["espera"].get("minutos_gratis", 3)) * 60
    excedente_min = math.ceil(max(0, segundos - gratis) / 60) if segundos > gratis else 0
    valor = dinheiro(excedente_min * float(cfg["espera"].get("taxa_minuto", 0.5)))
    return {"segundos": segundos, "gratis_segundos": gratis, "valor": valor}


def total_corrida(ride: dict, cfg: dict) -> float:
    if ride.get("status") == "cancelada":
        return dinheiro(ride.get("taxa_cancelamento") or 0)
    espera = espera_atual(ride, cfg)["valor"] if ride.get("status") in ("aguardando", "em_andamento") else dinheiro(ride.get("valor_espera") or 0)
    return dinheiro((ride.get("valor_corrida") or 0) + espera)


def _loc_passageiro_valida(dados) -> dict | None:
    """GPS do passageiro: só lat/lng dentro do mapa, nada inventado."""
    if not isinstance(dados, dict):
        return None
    try:
        lat, lng = float(dados["lat"]), float(dados["lng"])
    except (KeyError, TypeError, ValueError):
        return None
    if not (-90 <= lat <= 90 and -180 <= lng <= 180) or (lat == 0 and lng == 0):
        return None
    loc = {"lat": lat, "lng": lng,
           "atualizado_em": iso(agora()), "atualizado_em_ts": time.time()}
    try:
        precisao = float(dados.get("precisao_m") or 0)
        if precisao > 0:
            loc["precisao_m"] = round(precisao)
    except (TypeError, ValueError):
        pass
    return loc


def estado_valor(ride: dict) -> str:
    """Valor da corrida: definido, ou a confirmar em duas etapas —
    motorista envia o valor que vai cobrar e o passageiro confirma.
    Sem valor definido/confirmedo NUNCA se cobra (Pix/MP/finalizar)."""
    if dinheiro(ride.get("valor_corrida") or 0) > 0:
        return "confirmado" if ride.get("valor_confirmado_em") else "definido"
    if dinheiro(ride.get("valor_proposto_motorista") or 0) > 0:
        return "aguardando_passageiro"
    return "aguardando_motorista"


def erro_cobranca_sem_valor(ride: dict, cfg: dict) -> str:
    estado = estado_valor(ride)
    if estado == "aguardando_motorista":
        return ("Valor ainda a confirmar: o motorista precisa enviar o "
                "valor que vai cobrar antes de gerar cobrança. "
                "Não se cobra sem valor.")
    if estado == "aguardando_passageiro":
        valor = dinheiro(ride.get("valor_proposto_motorista") or 0)
        return (f"Aguardando o passageiro confirmar o valor de "
                f"R$ {valor:.2f}".replace(".", ",") +
                " enviado pelo motorista. Só depois gera a cobrança.")
    if total_corrida(ride, cfg) <= 0:
        return "Valor da corrida inválido: não se cobra sem valor."
    return ""


def erro_aceitar_sem_valor(ride: dict) -> str:
    """Corrida a confirmar NÃO se aceita sem valor concordado.

    Fluxo obrigatório: motorista envia o valor que vai cobrar ->
    passageiro concorda -> só então aparece/libera o Aceitar.
    Valor calculado normalmente (definido) aceita direto."""
    estado = estado_valor(ride)
    if estado == "aguardando_motorista":
        return ("Antes de aceitar, envie o valor que você vai cobrar: "
                "a distância/valor ficou a confirmar e corrida sem "
                "valor não se aceita.")
    if estado == "aguardando_passageiro":
        valor = dinheiro(ride.get("valor_proposto_motorista") or 0)
        return (f"Aguardando o passageiro concordar com o valor de "
                f"R$ {valor:.2f}".replace(".", ",") +
                ". Só depois que ele concordar libera o Aceitar.")
    return ""


def _texto_curto(valor, limite=120) -> str:
    return str(valor or "").strip()[:limite]


def _normalizar_codigo_entrega(codigo) -> str:
    return re.sub(r"[^A-Za-z0-9]", "", str(codigo or "")).upper()


def _hash_codigo_entrega(ride_codigo: str, codigo: str) -> str:
    # Só o hash fica salvo: o motorista nunca vê o código, só confere
    # o que quem recebeu passar para ele na hora de finalizar.
    return hashlib.sha256(
        f"{ride_codigo}:{_normalizar_codigo_entrega(codigo)}".encode("utf-8")
    ).hexdigest()


def _detalhes_enderecos(ride: dict) -> dict:
    paradas = ride.get("paradas") or []
    detalhes = ride.get("paradas_detalhes") or []
    return {
        "embarque_numero": ride.get("embarque_numero") or "",
        "embarque_referencia": ride.get("embarque_referencia") or "",
        "destino_numero": ride.get("destino_numero") or "",
        "destino_referencia": ride.get("destino_referencia") or "",
        "paradas_detalhes": [
            {"numero": _texto_curto((detalhes[i] or {}).get("numero"), 30)
             if i < len(detalhes) and isinstance(detalhes[i], dict) else "",
             "referencia": _texto_curto((detalhes[i] or {}).get("referencia"))
             if i < len(detalhes) and isinstance(detalhes[i], dict) else ""}
            for i in range(len(paradas))],
    }


TEMPO_ACEITE_SEGUNDOS = 300  # 5 minutos para o motorista aceitar


def _expirar_solicitada(ride: dict) -> dict:
    """Solicitada há mais de 5 min sem aceite: cancela sozinha."""
    if ride.get("status") != "solicitada":
        return ride
    criado_ts = float(ride.get("criado_em_ts") or 0)
    if not criado_ts or time.time() - criado_ts <= TEMPO_ACEITE_SEGUNDOS:
        return ride
    ride["status"] = "cancelada"
    ride["cancelado_por"] = "tempo"
    ride["cancelamento_motivo"] = "Motorista não aceitou em 5 minutos"
    ride["taxa_cancelamento"] = 0
    ride["taxa_cancelamento_pendente"] = False
    ride["atualizado_em"] = iso(agora())
    salvar_corrida(ride)
    enviar_push("motorista", "", "Corrida cancelada por tempo",
                f"Corrida #{ride['id']} cancelou: ninguém aceitou em 5 minutos.",
                "/motorista_admin?secao=corridas", ride_id=ride["id"],
                motorista_id=ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    enviar_push("passageiro", (ride.get("passageiro") or {}).get("telefone", ""),
                "Corrida cancelada",
                "O motorista não aceitou em 5 minutos e a corrida foi cancelada.",
                "/", ride_id=ride["id"])
    return ride


def corrida_publica(ride: dict, cfg: dict, admin: bool = False) -> dict:
    espera = espera_atual(ride, cfg)
    passageiro = dict(ride.get("passageiro") or {})
    documento_pendente = bool((passageiro.get("documento") or {}).get("pendente"))
    if not admin:
        # Documento de identificação NUNCA volta para a tela pública do
        # passageiro nem para o histórico: só o motorista logado vê.
        passageiro.pop("documento", None)
    dados = {
        "id": ride["id"],
        "criado_em": ride.get("criado_em"),
        "criado_em_ts": ride.get("criado_em_ts") or 0,
        "expira_em_ts": (float(ride.get("criado_em_ts") or 0)
                         + TEMPO_ACEITE_SEGUNDOS)
                        if ride.get("status") == "solicitada" else 0,
        "passageiro": passageiro,
        "embarque": ride.get("embarque"),
        "paradas": ride.get("paradas") or [],
        "destino": ride.get("destino"),
        **_detalhes_enderecos(ride),
        # Entrega: quem recebe (nome/contato) o motorista vê; o CÓDIGO
        # nunca vai para o painel — só "tem código" para ele pedir.
        "entrega_recebedor_nome": ride.get("entrega_recebedor_nome") or "",
        "entrega_recebedor_telefone": ride.get("entrega_recebedor_telefone") or "",
        "entrega_codigo_ativo": bool(ride.get("entrega_codigo_hash")),
        "entrega_codigo_confirmado_em": ride.get("entrega_codigo_confirmado_em") or "",
        "pontos": ride.get("pontos") or [],
        "geometria": ride.get("geometria") or [],
        "rota_aproximada": bool(ride.get("rota_aproximada"))
        or len(ride.get("geometria") or []) < 3,
        "distancia_km": ride.get("distancia_km"),
        "duracao_min": ride.get("duracao_min"),
        "valor_corrida": ride.get("valor_corrida"),
        "valor_base": ride.get("valor_base"),
        "valor_dinamico": ride.get("valor_dinamico") or 0,
        "dinamico": ride.get("dinamico") or None,
        "valor_espera": espera["valor"] if ride.get("status") in ("aguardando", "em_andamento") else ride.get("valor_espera", 0),
        "espera_segundos": espera["segundos"],
        "espera_gratis_segundos": espera["gratis_segundos"],
        "taxa_cancelamento": ride.get("taxa_cancelamento", 0),
        "valor_total": total_corrida(ride, cfg),
        "pagamento": ride.get("pagamento"),
        "tipo": ride.get("tipo") or "corrida",
        "video_entrega": bool(ride.get("video_entrega") or ride.get("video_url_externa")
                              or ride.get("video_origem") == "whatsapp"),
        "video_origem": ride.get("video_origem") or ("local" if ride.get("video_entrega") else ""),
        "video_pendente_configuracao": bool(ride.get("video_pendente_configuracao")),
        "documento_pendente": documento_pendente,
        "metodo_mp": ride.get("metodo_mp") or "",
        "distancia_a_confirmar": bool(ride.get("distancia_a_confirmar")),
        "endereco_confirmado": bool(ride.get("endereco_confirmado")),
        "avaliacao": ride.get("avaliacao") or None,
        "status": ride.get("status"),
        "cancelado_por": ride.get("cancelado_por", ""),
        "veiculo": ride.get("veiculo"),
        "pix": ride.get("pix") or {},
        "mercadopago": ride.get("mercadopago") or {},
        "motorista_loc": ride.get("motorista_loc"),
        # Localização do passageiro: motorista logado vê sempre; o
        # próprio passageiro vê enquanto a corrida está ativa.
        "passageiro_loc": (ride.get("passageiro_loc")
                           if admin or ride.get("status") in STATUS_ATIVOS
                           else None),
        "passageiro_loc_status": ride.get("passageiro_loc_status") or "",
        "valor_proposto_motorista": dinheiro(
            ride.get("valor_proposto_motorista") or 0),
        "valor_estado": estado_valor(ride),
        "valor_confirmado_em": ride.get("valor_confirmado_em") or "",
        "valor_recusado_em": ride.get("valor_recusado_em") or "",
        "motorista_id": ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID,
        "equipe_principal_id": ride.get("equipe_principal_id") or _principal_equipe(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID),
        "aceito_por_id": ride.get("aceito_por_id") or "",
        "aceito_por_nome": ride.get("aceito_por_nome") or "",
        "aceito_em": ride.get("aceito_em") or "",
        "aceito_em_ts": ride.get("aceito_em_ts") or 0,
        "cancelamento_gratis_ate_ts": (ride.get("aceito_em_ts") + 120) if ride.get("aceito_em_ts") else 0,
        "taxa_cancelamento_pendente": bool(ride.get("taxa_cancelamento_pendente")),
        "taxa_cancelamento_paga_em": ride.get("taxa_cancelamento_paga_em") or "",
        "placa_rota": ride.get("placa_rota") or "",
        "eta_min": None,
        "eta_alvo": "",
    }
    loc = ride.get("motorista_loc")
    pontos = ride.get("pontos") or []
    if loc and pontos and ride.get("status") in ("aceita", "aguardando", "em_andamento"):
        alvo = pontos[-1] if ride.get("status") == "em_andamento" else pontos[0]
        dados["eta_alvo"] = "destino" if ride.get("status") == "em_andamento" else "embarque"
        try:
            dados["eta_min"] = eta_minutos(loc, alvo)
        except Exception:
            dados["eta_min"] = None
    if admin:
        # Cálculo no card do motorista: quanto o passageiro paga, taxas,
        # comissão, combustível estimado e quanto sobra pra ele.
        dados["calculo"] = {"bruto": dados["valor_total"],
                            **financeiro_corrida(ride, cfg,
                                                 dados["valor_total"])}
        dados["atualizado_em"] = ride.get("atualizado_em")
        if ride.get("video_url_externa"):
            dados["video_url"] = ride["video_url_externa"]
        elif ride.get("video_entrega"):
            dados["video_url"] = f"/api/admin/corridas/{ride['id']}/video"
        else:
            dados["video_url"] = ""
    return dados


def gerar_cobranca_pix(ride: dict, cfg: dict, valor: float, motivo: str) -> dict:
    if dinheiro(valor) <= 0:
        return {"ok": False, "erro": "Não se cobra sem valor: defina/confirme o valor antes de gerar o Pix."}
    pix_cfg = cfg.get("pix") or {}
    chave, erro = normalizar_chave_pix(pix_cfg.get("chave", ""))
    if erro or not pix_cfg.get("ativo"):
        return {"ok": False, "erro": "Configure e ative sua chave Pix no painel do motorista (Pagamentos) antes de gerar cobrança."}
    payload = payload_pix(chave, pix_cfg.get("nome") or "Motorista", pix_cfg.get("cidade") or "Brasil",
                          valor, txid=f"CORRIDA{ride['id']}")
    ride["pix"] = {
        "payload": payload, "valor": dinheiro(valor), "motivo": motivo,
        "gerado_em": iso(agora()), "confirmado_em": "",
    }
    return {"ok": True}


def cloudinary_config(cfg: dict) -> dict:
    cl = cfg.get("cloudinary") or {}
    cloud_name = str(cl.get("cloud_name") or "").strip()
    preset = str(cl.get("upload_preset") or "").strip()
    return {"cloud_name": cloud_name, "upload_preset": preset,
            "ativo": bool(cloud_name and preset)}


def status_cloudinary(cfg: dict) -> dict:
    """Status honesto pro painel: ativo? falta o quê? última URL salva?"""
    cl = cloudinary_config(cfg)
    faltando = []
    if not cl["cloud_name"]:
        faltando.append("cloud_name")
    if not cl["upload_preset"]:
        faltando.append("upload_preset (unsigned)")
    mot = cfg.get("motorista") or {}
    ultimas = []
    for rotulo, url in (("Foto de perfil do motorista", mot.get("foto_perfil_url")),
                        ("Foto do veículo", mot.get("foto_veiculo_url"))):
        if url:
            ultimas.append({"tipo": rotulo, "url": url, "onde": "configuracao/motoristas"})
    try:
        for ride in listar_corridas(cfg.get("_motorista_id"))[-30:]:
            if ride.get("video_url_externa"):
                ultimas.append({"tipo": f"Vídeo da entrega (corrida {ride.get('id')})",
                                "url": ride["video_url_externa"], "onde": "corridas.video_url_externa"})
            doc = (ride.get("passageiro") or {}).get("documento") or {}
            if doc.get("frente_url"):
                ultimas.append({"tipo": f"Documento frente (corrida {ride.get('id')})",
                                "url": doc["frente_url"], "onde": "corridas.passageiro.documento.frente_url"})
            if doc.get("verso_url"):
                ultimas.append({"tipo": f"Documento verso (corrida {ride.get('id')})",
                                "url": doc["verso_url"], "onde": "corridas.passageiro.documento.verso_url"})
            foto_p = (ride.get("passageiro") or {}).get("foto_perfil_url") or ""
            if foto_p.startswith("https://res.cloudinary.com/"):
                ultimas.append({"tipo": f"Foto do passageiro (corrida {ride.get('id')})",
                                "url": foto_p, "onde": "corridas.passageiro.foto_perfil_url"})
    except Exception as exc:
        print(f"[cloudinary] status: não listou corridas: {exc}", flush=True)
    return {"ativo": cl["ativo"], "cloud_name": cl["cloud_name"],
            "upload_preset": cl["upload_preset"], "faltando": faltando,
            "ultimas_urls": ultimas[-6:],
            "ultimo_teste": cfg.get("cloudinary_ultimo_teste") or {}}


def migrar_fotos_locais_cloudinary(cfg: dict) -> dict:
    """Cloudinary acabou de ativar: sobe fotos que estavam locais
    (perfil/veículo do motorista e perfis de passageiros) e grava a
    URL no Mongo. Best-effort com log; nunca apaga o arquivo local."""
    resultado = {"migradas": 0, "erros": []}
    if not cloudinary_config(cfg).get("ativo"):
        return resultado
    mot = cfg.setdefault("motorista", {})
    mudou = False
    for campo_nome, campo_url in (("foto_perfil", "foto_perfil_url"),
                                  ("foto_veiculo", "foto_veiculo_url")):
        nome = mot.get(campo_nome) or ""
        if nome and not mot.get(campo_url):
            caminho = UPLOADS_DIR / nome
            if caminho.exists():
                url, erro = enviar_cloudinary_detalhe(
                    cfg, caminho.read_bytes(), nome)
                if url:
                    mot[campo_url] = url; mudou = True
                    resultado["migradas"] += 1
                else:
                    resultado["erros"].append(erro)
    if mudou:
        save_config(cfg)
    pasta = UPLOADS_DIR / "perfis"
    if pasta.exists():
        for caminho in sorted(pasta.glob("passageiro-*.jpg")):
            telefone = re.sub(r"\D", "", caminho.stem)
            if not telefone:
                continue
            col = _colecao_nome("passageiros")
            atual = (col.find_one({"telefone": telefone}, {"_id": 0})
                     if col is not None else None) or {}
            if str(atual.get("foto_perfil_url") or "").startswith(
                    "https://res.cloudinary.com/"):
                continue
            url, erro = enviar_cloudinary_detalhe(
                cfg, caminho.read_bytes(), caminho.name)
            if url:
                salvar_passageiro(atual.get("nome") or "", telefone, None, url)
                resultado["migradas"] += 1
            else:
                resultado["erros"].append(erro)
    if resultado["migradas"] or resultado["erros"]:
        print(f"[cloudinary] migração de fotos locais: {resultado}", flush=True)
    return resultado


def resumo_avaliacoes(motorista_id=None) -> dict:
    notas = [int((r.get("avaliacao") or {}).get("estrelas") or 0)
             for r in listar_corridas(motorista_id) if (r.get("avaliacao") or {}).get("estrelas")]
    return {"media": round(sum(notas) / len(notas), 1) if notas else None,
            "total": len(notas)}


def _url_foto_motorista(cfg: dict, campo_url: str, campo_nome: str, rota: str) -> str:
    """URL da foto do motorista/veículo: Cloudinary se houver; senão
    rota local COM a placa — sem a placa, a página /ABC333 buscava a
    foto do motorista principal e quebrava/errada."""
    mot = cfg.get("motorista") or {}
    if mot.get(campo_url):
        return mot[campo_url]
    if not mot.get(campo_nome):
        return ""
    placa = _placa_norm((cfg.get("veiculo") or {}).get("placa"))
    return rota + (f"?placa={placa}" if placa else "")


def config_publica(cfg: dict) -> dict:
    pix_cfg = cfg.get("pix") or {}
    mp = cfg.get("mercadopago") or {}
    if not (mp.get("ativo") and mp.get("access_token")):
        for doc in _docs_motoristas():
            mp_outro = ((doc.get("config") or {}).get("mercadopago") or {})
            if mp_outro.get("ativo") and mp_outro.get("access_token"):
                mp = mp_outro
                break
    return {
        "whatsapp": cfg["whatsapp"],
        "preco_km": cfg["preco_km"],
        "taxa_base": cfg["taxa_base"],
        "veiculo": cfg["veiculo"],
        "google_ativo": bool((cfg.get("google_maps_api_key") or "").strip()),
        "pix_ativo": bool(pix_cfg.get("ativo") and pix_cfg.get("chave")),
        "mercadopago_ativo": bool(mp.get("ativo") and mp.get("access_token")),
        # Public key é pública: o navegador usa no SDK p/ gerar o device id.
        "mercadopago_public_key": mp.get("public_key", "") if mp.get("ativo") else "",
        "espera": cfg["espera"],
        "taxa_cancelamento": cfg["taxa_cancelamento"],
        # Preço dinâmico: passageiro vê se está valendo agora (selo na
        # tela) antes de pedir; o acréscimo exato vem no cálculo da rota.
        "dinamico_ativo": bool((cfg.get("dinamico") or {}).get("ativo")),
        "dinamico_agora": info_dinamico(cfg),
        # Cloud name + preset unsigned são públicos por desenho do
        # Cloudinary; api_secret NUNCA vai para o navegador.
        "cloudinary": cloudinary_config(cfg),
        "exigir_documento_passageiro": exigir_documento_passageiro(cfg),
        "motorista_nome": (cfg.get("motorista") or {}).get("nome", ""),
        "avaliacao_motorista": resumo_avaliacoes(cfg.get("_motorista_id")),
        "foto_veiculo": _url_foto_motorista(cfg, "foto_veiculo_url", "foto_veiculo", "/foto-veiculo"),
        "motorista_foto_perfil": _url_foto_motorista(cfg, "foto_perfil_url", "foto_perfil", "/foto-perfil-motorista"),
        "push_disponivel": push_disponivel(),
        "motorista_id": cfg.get("_motorista_id", ""),
        "placa_rota": _placa_norm((cfg.get("veiculo") or {}).get("placa")),
    }


def config_admin(cfg: dict) -> dict:
    dados = config_publica(cfg)
    pix_cfg = cfg.get("pix") or {}
    mp = cfg.get("mercadopago") or {}
    dados["cloudinary"] = {
        **cloudinary_config(cfg),
        "api_key_mascarada": mascarar((cfg.get("cloudinary") or {}).get("api_key", "")),
        "api_secret_configurado": bool((cfg.get("cloudinary") or {}).get("api_secret")),
    }
    dados.update({
        "google_maps_api_key_mascarada": mascarar(cfg.get("google_maps_api_key") or ""),
        "pix": {"chave": pix_cfg.get("chave", ""), "nome": pix_cfg.get("nome", ""),
                "cidade": pix_cfg.get("cidade", ""), "ativo": bool(pix_cfg.get("ativo"))},
        "mercadopago": {
            "access_token": mascarar(mp.get("access_token", "")),
            "public_key": mascarar(mp.get("public_key", "")),
            "refresh_token": mascarar(mp.get("refresh_token", "")),
            "user_id": mp.get("user_id", ""),
            "expiracao": mp.get("expiracao", ""),
            "ativo": bool(mp.get("ativo")),
            "webhook_url": mp.get("webhook_url") or DEFAULT_CONFIG["mercadopago"]["webhook_url"],
            "success_url": mp.get("success_url") or DEFAULT_CONFIG["mercadopago"]["success_url"],
            "failure_url": mp.get("failure_url") or DEFAULT_CONFIG["mercadopago"]["failure_url"],
            "parcelas": 1,
        },
        "financeiro": {**cfg["financeiro"],
                       "taxa_mp_pix_percent": taxas_financeiro(cfg)["pix"],
                       "taxa_mp_credito_percent": taxas_financeiro(cfg)["credit_card"],
                       "taxa_mp_debito_percent": taxas_financeiro(cfg)["debit_card"]},
        "dinamico": {
            "ativo": bool((cfg.get("dinamico") or {}).get("ativo")),
            "faixas": (cfg.get("dinamico") or {}).get("faixas") or [],
            "agora": info_dinamico(cfg),
        },
        "google_consumo_config": cfg.get("google_consumo") or {},
        "google_status": cfg.get("google_status") or {},
        "mp_ultima_sincronizacao": cfg.get("mp_ultima_sincronizacao") or {},
        "banco": banco_info(),
        "motorista": {
            "nome": (cfg.get("motorista") or {}).get("nome", ""),
            "whatsapp": (cfg.get("motorista") or {}).get("whatsapp", ""),
            "cpf_mascarado": mascarar_cpf((cfg.get("motorista") or {}).get("cpf", "")),
            "foto_veiculo": _url_foto_motorista(cfg, "foto_veiculo_url", "foto_veiculo", "/foto-veiculo"),
            "foto_perfil": _url_foto_motorista(cfg, "foto_perfil_url", "foto_perfil", "/foto-perfil-motorista"),
        },
        "seguranca_passageiro": cfg.get("seguranca_passageiro") or {},
        "alertas_motorista": alertas_ativos(cfg),
        "servico_configuracao": servico_configuracao_admin(cfg),
        "cloudinary_consumo": resumo_consumo_cloudinary(cfg),
        "cloudinary_status": status_cloudinary(cfg),
        "endereco_publico": cfg.get("endereco_publico", ""),
        # URL principal (raiz "/") já preenchida para o QR do carro:
        # endereço definitivo salvo, ou o endereço atual deste servidor.
        "endereco_principal": ((cfg.get("endereco_publico") or "").strip().rstrip("/") + "/")
        if (cfg.get("endereco_publico") or "").strip() else request.host_url,
        # QR de conferência SEM valor, para o motorista conferir a chave.
        "pix_qr_conferencia": (
            payload_pix(pix_cfg["chave"], pix_cfg.get("nome") or "Motorista",
                        pix_cfg.get("cidade") or "Brasil", None, txid="CONFERENCIA")
            if pix_cfg.get("ativo") and pix_cfg.get("chave") else ""
        ),
    })
    return dados



# ------------------------------------------------- notificação push (PWA)
# Web Push com VAPID. Chaves: VAPID_PUBLIC_KEY/VAPID_PRIVATE_KEY/
# VAPID_SUBJECT no .env (produção) ou geradas e guardadas no arquivo
# .vapid.json ao lado do app.py (fora do zip, como a .secret_key).
# Sem permissão/sem suporte, som+vibração+polling continuam valendo.
_vapid_cache = {}
_push_ultimos_resultados = []


def _vapid_chaves() -> tuple:
    pub = os.getenv("VAPID_PUBLIC_KEY", "").strip()
    priv = os.getenv("VAPID_PRIVATE_KEY", "").strip()
    if pub and priv:
        return pub, priv
    if _vapid_cache.get("pub"):
        return _vapid_cache["pub"], _vapid_cache["priv"]
    # VAPID guardado no MongoDB: no Render o disco é efêmero e o arquivo
    # .vapid.json sumia a cada deploy/restart — a chave mudava e TODAS as
    # assinaturas antigas morriam em silêncio (permissão dada, nada chegava).
    try:
        col = _colecao_nome("configuracao")
        if col is not None:
            doc = col.find_one({"id": "vapid"}, {"_id": 0})
            if doc and doc.get("public_key") and doc.get("private_key"):
                _vapid_cache.update(pub=doc["public_key"], priv=doc["private_key"])
                return doc["public_key"], doc["private_key"]
    except Exception:
        pass
    caminho = BASE_DIR / ".vapid.json"
    if caminho.exists():
        try:
            dados = json.loads(caminho.read_text(encoding="utf-8"))
            if dados.get("public_key") and dados.get("private_key"):
                _vapid_cache.update(pub=dados["public_key"], priv=dados["private_key"])
                return dados["public_key"], dados["private_key"]
        except (json.JSONDecodeError, OSError):
            pass
    try:
        import base64 as _b64
        from cryptography.hazmat.primitives import serialization
        from cryptography.hazmat.primitives.asymmetric import ec
        chave = ec.generate_private_key(ec.SECP256R1())
        priv_bytes = chave.private_numbers().private_value.to_bytes(32, "big")
        pub_bytes = chave.public_key().public_bytes(
            serialization.Encoding.X962,
            serialization.PublicFormat.UncompressedPoint)
        pub = _b64.urlsafe_b64encode(pub_bytes).decode().rstrip("=")
        priv = _b64.urlsafe_b64encode(priv_bytes).decode().rstrip("=")
        try:
            col = _colecao_nome("configuracao")
            if col is not None:
                col.replace_one({"id": "vapid"},
                                {"id": "vapid", "public_key": pub,
                                 "private_key": priv}, upsert=True)
        except Exception:
            pass
        try:
            caminho.write_text(json.dumps(
                {"public_key": pub, "private_key": priv}), encoding="utf-8")
        except OSError:
            pass
        _vapid_cache.update(pub=pub, priv=priv)
        return pub, priv
    except Exception as exc:
        print(f"[push] sem VAPID: {exc}", flush=True)
        return "", ""


def push_disponivel() -> bool:
    try:
        import pywebpush  # noqa: F401
    except Exception:
        return False
    pub, priv = _vapid_chaves()
    return bool(pub and priv)


def _push_assinaturas() -> list:
    col = _colecao_nome("push_assinaturas")
    if col is not None:
        return list(col.find({}, {"_id": 0}))
    return _json_local_lista(PUSH_LOCAL_PATH)


def _salvar_push_assinatura(item: dict) -> None:
    """Upsert por endpoint, sempre com id único (preserva o existente)."""
    col = _colecao_nome("push_assinaturas")
    if col is not None:
        existente = col.find_one({"endpoint": item["endpoint"]},
                                 {"_id": 0, "id": 1}) or {}
        item = {**item, "id": existente.get("id") or item.get("id")
                or uuid.uuid4().hex}
        col.replace_one({"endpoint": item["endpoint"]}, item, upsert=True)
        return
    with _lock:
        atuais = _json_local_lista(PUSH_LOCAL_PATH)
        existente = next((i for i in atuais
                          if i.get("endpoint") == item["endpoint"]), {})
        item = {**item, "id": existente.get("id") or item.get("id")
                or uuid.uuid4().hex}
        itens = [i for i in atuais if i.get("endpoint") != item["endpoint"]]
        itens.append(item)
        _salvar_json_local_lista(PUSH_LOCAL_PATH, itens)


def _remover_push_assinatura(endpoint: str) -> None:
    try:
        col = _colecao_nome("push_assinaturas")
        if col is not None:
            col.delete_one({"endpoint": endpoint})
            return
        with _lock:
            itens = [i for i in _json_local_lista(PUSH_LOCAL_PATH)
                     if i.get("endpoint") != endpoint]
            _salvar_json_local_lista(PUSH_LOCAL_PATH, itens)
    except Exception:
        pass


def _vapid_subject() -> str:
    subject = os.getenv("VAPID_SUBJECT", "").strip()
    if subject.startswith(("mailto:", "https://")):
        return subject
    base = (os.getenv("CORRIDAS_BASE_URL") or os.getenv("BASE_URL") or "").strip()
    if base.startswith("https://"):
        return base.rstrip("/")
    return "https://corridas-dg3u.onrender.com"


def _token_push_motorista(motorista_id: str) -> str:
    """Token assinado p/ o push daquele motorista entrar sem senha.

    Assinado com o hash da senha dele (guardado no banco, estável mesmo
    quando o Render reinicia e troca a SECRET_KEY). Vale 30 dias; trocar
    a senha invalida os tokens antigos.
    """
    doc = _doc_motorista(motorista_id) or {}
    senha_hash = ((doc.get("config") or {}).get("motorista") or {}).get("senha_hash", "")
    if not senha_hash:
        return ""
    exp = int(time.time()) + 30 * 24 * 3600
    base = f"{motorista_id}:{exp}"
    assinatura = hmac.new(senha_hash.encode(), base.encode(),
                          hashlib.sha256).hexdigest()
    return f"{base}:{assinatura}"


@app.route("/motorista/entrar-push")
def motorista_entrar_push():
    """Clique na notificação push: entra direto, sem digitar senha."""
    token = str(request.args.get("token") or "")
    destino = str(request.args.get("next") or "/motorista_admin")
    if not destino.startswith("/motorista_admin"):
        destino = "/motorista_admin"
    partes = token.split(":")
    if len(partes) == 3:
        motorista_id, exp_txt, assinatura = partes
        doc = _doc_motorista(motorista_id) or {}
        motorista = (doc.get("config") or {}).get("motorista") or {}
        senha_hash = motorista.get("senha_hash", "")
        esperado = hmac.new(senha_hash.encode(),
                            f"{motorista_id}:{exp_txt}".encode(),
                            hashlib.sha256).hexdigest() if senha_hash else ""
        try:
            valido = bool(esperado) and int(exp_txt) > int(time.time()) \
                and hmac.compare_digest(assinatura, esperado)
        except ValueError:
            valido = False
        if valido:
            session.permanent = True
            session["motorista"] = (re.sub(r"\D", "", str(motorista.get("cpf") or ""))
                                    or re.sub(r"\D", "", str(motorista.get("whatsapp") or "")))
            session["motorista_id"] = motorista_id
            return redirect(destino)
    return redirect("/motorista/login")


def _enviar_push_sync(papel, telefone, titulo, corpo, url="/", icone="",
                      ride_id=None, motorista_id=None) -> list:
    """Envia de verdade e devolve resultado por aparelho (p/ status/teste)."""
    resultados = []
    try:
        from pywebpush import WebPushException, webpush
    except Exception as exc:
        print(f"[push] pywebpush indisponível: {exc}", flush=True)
        return [{"ok": False, "erro": "pywebpush indisponível no servidor"}]
    pub, priv = _vapid_chaves()
    if not (pub and priv):
        print("[push] sem chaves VAPID", flush=True)
        return [{"ok": False, "erro": "sem chaves VAPID no servidor"}]
    if papel == "motorista" and motorista_id:
        token = _token_push_motorista(motorista_id)
        if token:
            url = ("/motorista/entrar-push?token=" + urllib.parse.quote(token)
                   + "&next=" + urllib.parse.quote(url, safe=""))
    payload = json.dumps({
        "titulo": titulo, "corpo": corpo, "url": url,
        "icone": icone or "/static/icons/icon-192.png",
        "corrida_id": ride_id}, ensure_ascii=False)
    for item in _push_assinaturas():
        if item.get("papel") != papel:
            continue
        if papel == "motorista" and motorista_id:
            dono = item.get("motorista_id") or MOTORISTA_PRINCIPAL_ID
            if dono != motorista_id:
                continue
        if papel == "passageiro" and telefone and \
                normalizar_telefone(item.get("telefone")) != normalizar_telefone(telefone):
            continue
        try:
            webpush(subscription_info=item["subscription"], data=payload,
                    vapid_private_key=priv,
                    vapid_claims={"sub": _vapid_subject()}, timeout=10,
                    ttl=3600, headers={"Urgency": "high"})
            resultados.append({"ok": True, "endpoint": str(item.get("endpoint"))[-24:]})
        except WebPushException as exc:
            status = getattr(getattr(exc, "response", None), "status_code", 0)
            print(f"[push] recusado ({status}) papel={papel}: {exc}", flush=True)
            resultados.append({"ok": False, "status": status,
                               "erro": str(exc)[:160]})
            if status in (404, 410):
                _remover_push_assinatura(item.get("endpoint", ""))
        except Exception as exc:
            print(f"[push] erro papel={papel}: {exc}", flush=True)
            resultados.append({"ok": False, "erro": str(exc)[:160]})
    if not resultados:
        print(f"[push] nenhuma assinatura para papel={papel} "
              f"motorista={motorista_id} telefone={telefone}", flush=True)
        resultados = [{"ok": False, "erro": "nenhuma assinatura neste aparelho/usuário"}]
    _push_ultimos_resultados[:] = [{"papel": papel, "quando": iso(agora()), **r} for r in resultados][-10:]
    print(f"[push] resultado papel={papel}: {resultados}", flush=True)
    return resultados


def enviar_push(papel: str, telefone: str, titulo: str, corpo: str,
                url: str = "/", icone: str = "", ride_id=None,
                motorista_id=None) -> int:
    threading.Thread(
        target=_enviar_push_sync,
        args=(papel, telefone, titulo, corpo, url, icone, ride_id, motorista_id),
        daemon=True).start()
    return 1


def notificar_push_motorista(ride: dict, cfg: dict) -> None:
    pas = ride.get("passageiro") or {}
    valor = ride.get("valor_corrida") or 0
    valor_txt = (f"R$ {valor:.2f}".replace(".", ",") if valor > 0
                 else "valor a confirmar — envie o valor que vai cobrar")
    corpo = (f"{pas.get('nome','Passageiro')} · {ride.get('embarque','')} → "
             f"{ride.get('destino','')} · {valor_txt} · {ride.get('pagamento','')}")
    for mid in _equipe_ids(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID):
        enviar_push("motorista", "",
                    "🚖 Nova corrida" if ride.get("tipo") != "entrega" else "📦 Nova entrega",
                    corpo, f"/motorista_admin?secao=corridas&corrida={ride['id']}",
                    icone=pas.get("foto_perfil_url") or "", ride_id=ride["id"],
                    motorista_id=mid)


def notificar_push_passageiro(ride: dict, acao: str, cfg: dict) -> None:
    textos = {
        "aceitar": ("✅ Motorista aceitou sua corrida",
                    "Ele já está a caminho do embarque."),
        "cheguei": ("📍 Motorista chegou",
                    "Ele está esperando no local de embarque."),
        "confirmar-pagamento-finalizar": ("🏁 Corrida finalizada",
                    "Pagamento confirmado. Obrigado! Avalie o motorista no app."),
        "cancelar-motorista": ("Corrida cancelada",
                    "O motorista cancelou. Peça outra corrida quando quiser."),
        "gerar-pix": ("💚 Pix gerado",
                    "O QR Code do Pix está na tela da sua corrida."),
        "enviar-valor": ("💰 Motorista enviou o valor da corrida",
                         "Valor: R$ " + f"{dinheiro(ride.get('valor_proposto_motorista') or 0):.2f}".replace(".", ",")
                         + ". Abra o app e confirme antes de pagar."),
    }
    titulo, corpo = textos.get(acao, ("Sua corrida", "Veja a atualização no app."))
    foto = (cfg.get("motorista") or {}).get("foto_perfil_url") or ""
    enviar_push("passageiro", (ride.get("passageiro") or {}).get("telefone", ""),
                titulo, corpo, "/", icone=foto, ride_id=ride["id"])



@app.route("/api/push/chave-publica")
def api_push_chave():
    pub, _priv = _vapid_chaves()
    return jsonify({"ok": bool(pub), "chave_publica": pub,
                    "disponivel": push_disponivel()})


@app.route("/api/push/assinar", methods=["POST"])
def api_push_assinar():
    dados = request.get_json(force=True, silent=True) or {}
    papel = str(dados.get("papel") or "").strip().lower()
    sub = dados.get("subscription") or {}
    endpoint = str(sub.get("endpoint") or "").strip()
    if papel not in ("motorista", "passageiro") or not endpoint.startswith("https://"):
        return jsonify({"ok": False, "erro": "Assinatura push inválida."}), 400
    if papel == "motorista" and not motorista_logado():
        return jsonify({"ok": False, "erro": "Faça login para ativar notificações."}), 401
    try:
        _salvar_push_assinatura({
            "id": uuid.uuid4().hex,
            "endpoint": endpoint, "papel": papel,
            "motorista_id": _motorista_id_sessao() if papel == "motorista" else "",
            "telefone": normalizar_telefone(dados.get("telefone")),
            "subscription": sub, "atualizado_em": iso(agora())})
    except BancoIndisponivel:
        raise
    except Exception as exc:
        print(f"[push] ERRO ao assinar papel={papel}: "
              f"{_erro_mongo_curto(exc)}", flush=True)
        return jsonify({"ok": False,
                        "erro": "Não consegui salvar a assinatura de "
                                "notificação no servidor. Tente de novo; "
                                "se persistir, veja o log do servidor."}), 503
    return jsonify({"ok": True})


@app.route("/api/push/status")
def api_push_status():
    """Mostra se ESTE aparelho/usuário está assinado de verdade no servidor."""
    papel = str(request.args.get("papel") or "motorista").strip().lower()
    telefone = normalizar_telefone(request.args.get("telefone"))
    pub, _priv = _vapid_chaves()
    minhas = []
    for item in _push_assinaturas():
        if item.get("papel") != papel:
            continue
        if papel == "motorista":
            if not motorista_logado():
                return jsonify({"ok": False, "erro": "Faça login."}), 401
            if (item.get("motorista_id") or MOTORISTA_PRINCIPAL_ID) != _motorista_id_sessao():
                continue
        if papel == "passageiro" and telefone and \
                normalizar_telefone(item.get("telefone")) != telefone:
            continue
        minhas.append({"endpoint_final": str(item.get("endpoint"))[-24:],
                       "atualizado_em": item.get("atualizado_em", "")})
    return jsonify({"ok": True, "disponivel": push_disponivel(),
                    "chave_publica": pub, "assinaturas": len(minhas),
                    "aparelhos": minhas,
                    "ultimos_resultados": _push_ultimos_resultados,
                    "vapid_fingerprint": __import__("hashlib").sha256(pub.encode()).hexdigest()[:12] if pub else "",
                    "subject": _vapid_subject()})


@app.route("/api/push/testar", methods=["POST"])
def api_push_testar():
    dados = request.get_json(force=True, silent=True) or {}
    papel = str(dados.get("papel") or "motorista").strip().lower()
    if papel == "motorista" and not motorista_logado():
        return jsonify({"ok": False, "erro": "Faça login para testar."}), 401
    resultados = _enviar_push_sync(
        papel, normalizar_telefone(dados.get("telefone")),
        "🔔 Teste de notificação",
        "Se você viu isto, o push está funcionando neste aparelho.",
        "/motorista_admin?secao=corridas" if papel == "motorista" else "/",
        motorista_id=_motorista_id_sessao() if papel == "motorista" else None)
    enviados = sum(1 for r in resultados if r.get("ok"))
    return jsonify({"ok": enviados > 0, "enviados": enviados,
                    "resultados": resultados,
                    "erro": "" if enviados else
                    "Nenhum aparelho recebeu. Ative as notificações de novo "
                    "neste aparelho e teste outra vez."})


@app.route("/api/push/desassinar", methods=["POST"])
def api_push_desassinar():
    dados = request.get_json(force=True, silent=True) or {}
    _remover_push_assinatura(str(dados.get("endpoint") or ""))
    return jsonify({"ok": True})



# --------------------------------------- contratar motorista / comissões
# Principal contrata até 3, cobra % de cada corrida deles. Cobrança diária
# automática com os dados das corridas do dia + serviço de 1% por
# contratado para o principal (3 contratados = 3%).
def _cobrancas() -> list:
    col = _colecao_nome("cobrancas")
    if col is not None:
        return list(col.find({}, {"_id": 0}).sort("data", -1))
    return sorted(_json_local_lista(COBRANCAS_LOCAL_PATH),
                  key=lambda c: c.get("data", ""), reverse=True)


def _salvar_cobranca(item: dict) -> None:
    col = _colecao_nome("cobrancas")
    if col is not None:
        with _lock:
            col.replace_one({"id": item["id"]}, _copia(item), upsert=True)
        return
    with _lock:
        itens = [c for c in _json_local_lista(COBRANCAS_LOCAL_PATH)
                 if c.get("id") != item["id"]]
        itens.append(_copia(item))
        _salvar_json_local_lista(COBRANCAS_LOCAL_PATH, itens)


def _data_brasilia(ts) -> str:
    return datetime.fromtimestamp(
        ts or 0, timezone(timedelta(hours=-3))).strftime("%Y-%m-%d")


def _resumo_motorista(doc: dict) -> dict:
    cfg = load_config(doc["id"])
    hoje = _hoje_brasilia()
    rides = listar_corridas(doc["id"])
    finalizadas = [r for r in rides if r.get("status") == "finalizada"]
    def soma(lista):
        return dinheiro(sum(total_corrida(r, cfg) for r in lista))
    hoje_rides = [r for r in finalizadas
                  if _data_brasilia(r.get("criado_em_ts")) == hoje]
    pct = float(doc.get("comissao_percentual") or 0)
    return {
        "id": doc["id"],
        "nome": (cfg.get("motorista") or {}).get("nome", ""),
        "whatsapp": (cfg.get("motorista") or {}).get("whatsapp", ""),
        "placa": (cfg.get("veiculo") or {}).get("placa", ""),
        "placa_rota": _placa_norm((cfg.get("veiculo") or {}).get("placa")),
        "veiculo": cfg.get("veiculo") or {},
        "foto_perfil": (cfg.get("motorista") or {}).get("foto_perfil_url") or "",
        "comissao_percentual": pct,
        "online": bool(doc.get("online_em_ts")
                       and time.time() - float(doc["online_em_ts"]) < 120),
        "corridas_hoje": len(hoje_rides),
        "faturamento_hoje": soma(hoje_rides),
        "comissao_hoje": dinheiro(soma(hoje_rides) * pct / 100),
        "corridas_total": len(finalizadas),
        "faturamento_total": soma(finalizadas),
        "comissao_total": dinheiro(soma(finalizadas) * pct / 100),
        "corridas": [{
            "id": r["id"], "data": _data_brasilia(r.get("criado_em_ts")),
            "criado_em": r.get("criado_em"), "status": r.get("status"),
            "passageiro": (r.get("passageiro") or {}).get("nome", ""),
            "embarque": r.get("embarque", ""), "destino": r.get("destino", ""),
            "valor": dinheiro(total_corrida(r, cfg)),
            "pagamento": r.get("pagamento", ""),
            "comissao": dinheiro(total_corrida(r, cfg) * pct / 100),
        } for r in rides[:50]],
    }


def gerar_cobrancas_diarias(incluir_hoje: bool = False) -> int:
    """Fecha os dias passados: 1 cobrança de comissão por contratado/dia
    (com todas as corridas do dia) + 1 de serviço (1% por contratado)
    para o principal. Idempotente: não duplica dia já cobrado."""
    hoje = _hoje_brasilia()
    existentes = {(c.get("tipo"), c.get("principal_id"),
                   c.get("motorista_id"), c.get("data"))
                  for c in _cobrancas()}
    criadas = 0
    for doc in _docs_motoristas():
        contratados = _contratados_de(doc["id"])
        if not contratados:
            continue
        por_dia_servico = {}
        for contratado in contratados:
            cfg = load_config(contratado["id"])
            pct = float(contratado.get("comissao_percentual") or 0)
            dias = {}
            for ride in listar_corridas(contratado["id"]):
                if ride.get("status") != "finalizada":
                    continue
                dia = _data_brasilia(ride.get("criado_em_ts"))
                if dia > hoje or (dia == hoje and not incluir_hoje):
                    continue
                valor = dinheiro(total_corrida(ride, cfg))
                dias.setdefault(dia, []).append({
                    "id": ride["id"], "criado_em": ride.get("criado_em"),
                    "passageiro": (ride.get("passageiro") or {}).get("nome", ""),
                    "embarque": ride.get("embarque", ""),
                    "destino": ride.get("destino", ""),
                    "valor": valor, "pagamento": ride.get("pagamento", ""),
                    "comissao": dinheiro(valor * pct / 100)})
                por_dia_servico[dia] = dinheiro(
                    por_dia_servico.get(dia, 0)
                    + valor * TAXA_SERVICO_POR_CONTRATADO / 100)
            for dia, corridas_dia in dias.items():
                chave = ("comissao", doc["id"], contratado["id"], dia)
                if chave in existentes:
                    continue
                bruto = dinheiro(sum(c["valor"] for c in corridas_dia))
                _salvar_cobranca({
                    "id": f"com-{contratado['id']}-{dia}", "tipo": "comissao",
                    "principal_id": doc["id"], "motorista_id": contratado["id"],
                    "motorista_nome": (cfg.get("motorista") or {}).get("nome", ""),
                    "placa": (cfg.get("veiculo") or {}).get("placa", ""),
                    "data": dia, "corridas": corridas_dia,
                    "total_bruto": bruto, "comissao_percentual": pct,
                    "total": dinheiro(bruto * pct / 100),
                    "status": "pendente", "criado_em": iso(agora())})
                criadas += 1
        for dia, valor_servico in por_dia_servico.items():
            chave = ("servico", doc["id"], doc["id"], dia)
            if chave in existentes or valor_servico <= 0:
                continue
            _salvar_cobranca({
                "id": f"srv-{doc['id']}-{dia}", "tipo": "servico",
                "principal_id": doc["id"], "motorista_id": doc["id"],
                "data": dia, "contratados": len(contratados),
                "percentual_total": dinheiro(
                    len(contratados) * TAXA_SERVICO_POR_CONTRATADO),
                "total": valor_servico, "status": "pendente",
                "criado_em": iso(agora())})
            criadas += 1
    return criadas


@app.route("/api/admin/contratar/convite", methods=["POST"])
@proteger_admin
def api_admin_convite():
    eu = _motorista_id_sessao()
    if len(_contratados_de(eu)) >= LIMITE_CONTRATADOS:
        return jsonify({"ok": False, "erro":
                        f"Limite de {LIMITE_CONTRATADOS} motoristas contratados atingido."}), 400
    dados = request.get_json(force=True, silent=True) or {}
    try:
        pct = float(str(dados.get("comissao_percentual") or 0).replace(",", "."))
    except (TypeError, ValueError):
        pct = -1
    if pct < 0 or pct > 100:
        return jsonify({"ok": False, "erro": "Informe sua % de comissão (0 a 100)."}), 400
    doc = _doc_motorista(eu)
    token = secrets.token_urlsafe(18)
    doc.setdefault("convites", []).append({
        "token": token, "comissao_percentual": pct,
        "criado_em": iso(agora()), "usado_por": ""})
    _salvar_doc_motorista(doc)
    link = request.host_url.rstrip("/") + f"/motorista/registro?convite={token}"
    return jsonify({"ok": True, "link_convite": link,
                    "comissao_percentual": pct})


@app.route("/api/admin/contratados")
@proteger_admin
def api_admin_contratados():
    eu = _motorista_id_sessao()
    gerar_cobrancas_diarias()
    contratados = [_resumo_motorista(d) for d in _contratados_de(eu)]
    cobrancas = [c for c in _cobrancas()
                 if c.get("principal_id") == eu]
    minhas = [c for c in _cobrancas()
              if c.get("tipo") == "comissao" and c.get("motorista_id") == eu]
    return jsonify({
        "ok": True, "contratados": contratados,
        "limite": LIMITE_CONTRATADOS,
        "servico_percentual_total": dinheiro(
            len(contratados) * TAXA_SERVICO_POR_CONTRATADO),
        "cobrancas": cobrancas, "minhas_cobrancas": minhas,
        "comissao_que_pago_percentual":
            float((_doc_motorista(eu) or {}).get("comissao_percentual") or 0),
    })


@app.route("/api/admin/cobrancas/gerar", methods=["POST"])
@proteger_admin
def api_admin_gerar_cobrancas():
    criadas = gerar_cobrancas_diarias(incluir_hoje=True)
    return jsonify({"ok": True, "criadas": criadas})


@app.route("/api/admin/cobrancas/<cobranca_id>/paga", methods=["POST"])
@proteger_admin
def api_admin_cobranca_paga(cobranca_id):
    eu = _motorista_id_sessao()
    for cob in _cobrancas():
        if cob.get("id") == cobranca_id and cob.get("principal_id") == eu:
            cob["status"] = "paga"
            cob["paga_em"] = iso(agora())
            _salvar_cobranca(cob)
            return jsonify({"ok": True})
    return jsonify({"ok": False, "erro": "Cobrança não encontrada."}), 404


@app.route("/api/admin/localizacao", methods=["POST"])
@proteger_admin
def api_admin_presenca():
    """Presença online do motorista (mapa do passageiro vê o carrinho)."""
    dados = request.get_json(force=True, silent=True) or {}
    doc = _doc_motorista(_motorista_id_sessao())
    try:
        doc["localizacao"] = {"lat": float(dados["lat"]),
                              "lng": float(dados["lng"])}
    except (KeyError, TypeError, ValueError):
        return jsonify({"ok": False, "erro": "Localização inválida."}), 400
    doc["online_em_ts"] = time.time() if dados.get("online", True) else 0
    _salvar_doc_motorista(doc)
    return jsonify({"ok": True})


@app.route("/api/mapa/online")
def api_mapa_online():
    """Carrinhos online + passageiros com corrida ativa (fluxo no mapa).
    Só dados públicos: nome, placa, veículo, foto, posição e status."""
    motoristas = []
    for doc in _docs_motoristas():
        loc = doc.get("localizacao") or {}
        cfg = load_config(doc["id"])
        if not (cfg.get("motorista") or {}).get("senha_hash"):
            continue
        online = bool(loc.get("lat") and time.time() - float(doc.get("online_em_ts") or 0) <= 120)
        motoristas.append({
            "nome": (cfg.get("motorista") or {}).get("nome", "Motorista"),
            "contratado": bool(doc.get("principal_id")),
            "online": online,
            "placa": (cfg.get("veiculo") or {}).get("placa", ""),
            "placa_rota": _placa_norm((cfg.get("veiculo") or {}).get("placa")),
            "veiculo": cfg.get("veiculo") or {},
            "foto_perfil": (cfg.get("motorista") or {}).get("foto_perfil_url") or "",
            "avaliacao": resumo_avaliacoes(doc["id"]),
            "lat": loc.get("lat") if online else None, "lng": loc.get("lng") if online else None})
    passageiros = []
    for ride in listar_corridas():
        if ride.get("status") not in STATUS_ATIVOS:
            continue
        pontos = ride.get("pontos") or []
        alvo = pontos[0] if pontos else {}
        if alvo.get("lat") is None:
            continue
        nome = str((ride.get("passageiro") or {}).get("nome") or "Passageiro")
        passageiros.append({
            "nome": nome.split()[0], "status": ride.get("status"),
            "foto_perfil": (ride.get("passageiro") or {}).get("foto_perfil_url") or "",
            "lat": alvo["lat"], "lng": alvo["lng"]})
    return jsonify({"ok": True, "motoristas": motoristas,
                    "passageiros": passageiros})



# ---------------------------------------------------------------- SEO
# Google/redes sociais/IAs: sitemap, robots, llms.txt e meta tags.
# Só páginas públicas entram; painel, API e dados privados ficam fora.
SEO_BASE_PADRAO = "https://corridas-dg3u.onrender.com"
SEO_DESCRICAO = (
    "Peça corrida ou entrega pelo WhatsApp: informe embarque, paradas e "
    "destino, veja distância e valor antes de chamar e pague com Pix, "
    "cartão ou dinheiro. Sistema para passageiro e motorista, com mapa, "
    "QR Code do carro e acompanhamento da corrida."
)
SEO_KEYWORDS = (
    "corrida pelo WhatsApp, pedir corrida, motorista de aplicativo, "
    "entrega pelo WhatsApp, transporte particular, corrida com Pix, "
    "QR Code do carro, sistema para motorista, passageiro"
)


def _seo_base_url() -> str:
    """Base pública: CORRIDAS_BASE_URL/BASE_URL > host atual > domínio dele."""
    configurada = (os.getenv("CORRIDAS_BASE_URL")
                   or os.getenv("BASE_URL") or "").strip().rstrip("/")
    if configurada:
        if not re.match(r"https?://", configurada):
            configurada = "https://" + configurada
        return configurada
    try:
        host = (request.headers.get("X-Forwarded-Host")
                or request.host or "").split(",")[0].strip()
        proto = (request.headers.get("X-Forwarded-Proto")
                 or request.scheme or "https").split(",")[0].strip()
        if host:
            return f"{proto}://{host}".rstrip("/")
    except Exception:
        pass
    return SEO_BASE_PADRAO


def _seo_url(caminho: str = "/") -> str:
    if not caminho.startswith("/"):
        caminho = "/" + caminho
    return _seo_base_url() + caminho


def _seo_contexto() -> dict:
    caminho = request.path or "/"
    # Canonical sem query (convite/token nunca vai para Google/redes).
    if caminho != "/" and caminho.endswith("/"):
        caminho = caminho.rstrip("/")
    titulo = "Corridas — peça corrida ou entrega pelo WhatsApp"
    descricao = SEO_DESCRICAO
    robots = "index,follow,max-image-preview:large,max-snippet:-1"
    if caminho == "/motorista/registro":
        titulo = "Registro do motorista — Corridas"
        descricao = (
            "Cadastre-se como motorista no Corridas para receber corridas e "
            "entregas pelo WhatsApp, configurar veículo, tarifas, Pix, "
            "Mercado Pago, QR Code do carro e acompanhar pagamentos.")
    elif caminho == "/motorista/login":
        titulo = "Login do motorista — Corridas"
        descricao = (
            "Entre no painel do motorista do Corridas para ver corridas, "
            "entregas, pagamentos, relatório financeiro e configurações.")
    elif caminho == "/motorista_admin":
        titulo = "Painel do motorista — Corridas"
        descricao = (
            "Painel privado do motorista do Corridas: corridas, entregas, "
            "pagamentos, consumo do veículo e configurações.")
        robots = "noindex,nofollow"
    else:
        placa = ""
        if request.view_args:
            placa = str(request.view_args.get("placa") or "")
        placa = placa or str(request.args.get("placa") or "")
        if placa:
            try:
                doc = _motorista_por_placa(placa)
            except Exception:
                doc = None
            if doc:
                cfg = doc.get("config") or {}
                nome = str((cfg.get("motorista") or {}).get("nome") or "").strip()
                veiculo = cfg.get("veiculo") or {}
                carro = " ".join(str(veiculo.get(k) or "").strip()
                                  for k in ("modelo", "cor") if veiculo.get(k))
                placa_fmt = str(veiculo.get("placa") or placa).strip().upper()
                titulo = (f"Corrida com {nome} — Corridas" if nome
                          else "Pedir corrida — Corridas")
                partes = ["Peça corrida ou entrega pelo WhatsApp"]
                if nome:
                    partes.append(f"com {nome}")
                if carro:
                    partes.append(f"({carro}, placa {placa_fmt})")
                descricao = (
                    " ".join(partes) + ". Veja distância e valor antes de "
                    "chamar e pague com Pix, cartão ou dinheiro.")
                caminho = "/" + _placa_norm(placa_fmt)
    canonical = _seo_url(caminho)
    imagem = _seo_url("/static/og-corridas.png")
    json_ld = {
        "@context": "https://schema.org",
        "@graph": [
            {
                "@type": "WebSite",
                "@id": _seo_url("/#website"),
                "url": _seo_url("/"),
                "name": "Corridas",
                "description": SEO_DESCRICAO,
                "inLanguage": "pt-BR",
            },
            {
                "@type": "WebApplication",
                "@id": _seo_url("/#app"),
                "url": canonical,
                "name": "Corridas",
                "description": descricao,
                "applicationCategory": "TravelApplication",
                "operatingSystem": "Web, Android, iOS",
                "browserRequirements": "Requer navegador com JavaScript",
                "inLanguage": "pt-BR",
                "image": imagem,
                "featureList": [
                    "Pedido de corrida pelo WhatsApp",
                    "Entrega com vídeo do item enviado",
                    "Mapa, distância e valor antes de chamar",
                    "Pagamento com Pix, cartão ou dinheiro",
                    "QR Code do carro para o passageiro",
                    "Painel do motorista com corridas e pagamentos",
                    "Avaliação do motorista após a corrida",
                ],
                "audience": [
                    {"@type": "Audience", "audienceType": "Passageiros"},
                    {"@type": "Audience", "audienceType": "Motoristas"},
                ],
            },
        ],
    }
    return {"seo": {
        "title": titulo,
        "description": descricao,
        "keywords": SEO_KEYWORDS,
        "canonical": canonical,
        "image": imagem,
        "robots": robots,
        "json_ld": json_ld,
    }}


app.context_processor(_seo_contexto)


@app.route("/robots.txt")
def robots_txt():
    linhas = [
        "# Corridas — páginas públicas liberadas; painel/API/dados privados fora.",
        "User-agent: *",
        "Allow: /$",
        "Allow: /motorista/registro",
        "Allow: /motorista/login",
        "Allow: /static/",
        "Disallow: /api/",
        "Disallow: /motorista_admin",
        "Disallow: /foto-perfil-passageiro/",
        "Disallow: /*?convite=",
        "Disallow: /*?token=",
        "",
        f"Sitemap: {_seo_url('/sitemap.xml')}",
        "",
    ]
    return Response("\n".join(linhas), mimetype="text/plain; charset=utf-8")


@app.route("/sitemap.xml")
def sitemap_xml():
    paginas = [
        ("/", "daily", "1.0"),
        ("/motorista/registro", "monthly", "0.8"),
        ("/motorista/login", "monthly", "0.6"),
    ]
    try:
        docs = _docs_motoristas()
    except Exception:
        docs = []
    placas = []
    for doc in docs:
        cfg = doc.get("config") or {}
        if not (cfg.get("motorista") or {}).get("senha_hash"):
            continue
        placa = _placa_norm((cfg.get("veiculo") or {}).get("placa"))
        if placa and re.fullmatch(r"[A-Z]{3}\d[A-Z0-9]\d{2}", placa) \
                and placa not in placas:
            placas.append(placa)
    paginas.extend((f"/{placa}", "daily", "0.9") for placa in sorted(placas))
    itens = []
    for caminho, frequencia, prioridade in paginas:
        itens.append(
            "  <url>\n"
            f"    <loc>{html_lib.escape(_seo_url(caminho))}</loc>\n"
            f"    <changefreq>{frequencia}</changefreq>\n"
            f"    <priority>{prioridade}</priority>\n"
            "  </url>")
    xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(itens) + "\n</urlset>\n")
    return Response(xml, mimetype="application/xml; charset=utf-8")


@app.route("/llms.txt")
def llms_txt():
    base = _seo_base_url()
    texto = f"""# Corridas

> Sistema web brasileiro para pedir corrida ou entrega pelo WhatsApp, com tela do passageiro, painel do motorista, mapa, cálculo de distância e valor, pagamento e QR Code do carro.

## Para quem é

- Passageiros que querem chamar um motorista conhecido informando embarque, paradas e destino.
- Motoristas que recebem corridas e entregas, configuram tarifas e acompanham pagamentos e relatório financeiro.
- Motoristas principais que contratam até 3 motoristas e acompanham somente as corridas e o faturamento de quem contrataram.

## Como funciona

1. O passageiro informa embarque, até 4 paradas e destino, ou usa o endereço público do motorista pela placa do carro.
2. O sistema mostra mapa, distância e valor estimado antes do pedido.
3. O pedido é enviado ao motorista pelo WhatsApp e também fica registrado no painel.
4. O pagamento pode ser dinheiro, Pix próprio do motorista ou Mercado Pago, conforme a configuração do motorista.
5. Entregas podem exigir vídeo do item enviado para o motorista conferir antes de aceitar.
6. Depois da corrida finalizada, o passageiro pode avaliar o motorista.

## Páginas públicas

- [Pedir corrida ou entrega]({base}/)
- [Registro do motorista]({base}/motorista/registro)
- [Login do motorista]({base}/motorista/login)
- [Sitemap]({base}/sitemap.xml)

## Privacidade e limites

Painel do motorista, APIs, documentos, dados de passageiros, corridas e informações financeiras são privados e não fazem parte deste arquivo nem do sitemap. Valores, disponibilidade, veículo e formas de pagamento dependem da configuração de cada motorista.
"""
    return Response(texto, mimetype="text/plain; charset=utf-8")


# ---------------------------------------------------------------- páginas
@app.route("/manifest.json")
def manifest():
    return app.send_static_file("manifest.json")


@app.route("/sw.js")
def service_worker():
    resp = app.send_static_file("sw.js")
    resp.headers["Service-Worker-Allowed"] = "/"
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/")
def passageiro():
    placa = request.args.get("placa") or ""
    doc = _motorista_por_placa(placa) if placa else None
    cfg = load_config(doc["id"]) if doc else load_config(MOTORISTA_PRINCIPAL_ID)
    return render_template("passageiro.html", config=config_publica(cfg))


@app.route("/<placa>")
def passageiro_placa(placa):
    """Endereço do motorista pela placa: /ABC333 cai naquele motorista.

    A placa só escolhe de quem é a corrida. Painel/dados continuam
    blindados por login: mexer no endereço não libera dado de outro."""
    if not re.fullmatch(r"[A-Za-z]{3}-?\d[A-Za-z0-9]\d{2}", placa or ""):
        return Response("Página não encontrada.", status=404)
    doc = _motorista_por_placa(placa)
    if not doc:
        return Response("Motorista não encontrado nesta placa.", status=404)
    return render_template("passageiro.html",
                           config=config_publica(load_config(doc["id"])))


@app.route("/motorista_admin")
def motorista_admin():
    if not motorista_logado():
        if not motorista_registrado(load_config(MOTORISTA_PRINCIPAL_ID)):
            return redirect(url_for("motorista_registro"))
        return redirect(url_for("motorista_login"))
    cfg = load_config()
    return render_template("motorista_admin.html", config=config_admin(cfg))


@app.route("/motorista/registro")
def motorista_registro():
    # A tela abre mesmo se já houver motorista: ela avisa que já existe
    # cadastro e manda para o login, sem liberar outro registro por fora.
    convite = str(request.args.get("convite") or "").strip()
    return render_template(
        "motorista_auth.html", modo="registro", convite=convite,
        ja_registrado=(motorista_registrado(load_config(MOTORISTA_PRINCIPAL_ID))
                       and not convite))


@app.route("/motorista/login")
def motorista_login():
    # Abre mesmo sem cadastro: a aba Registrar fica no topo do card.
    if motorista_logado():
        return redirect(url_for("motorista_admin"))
    return render_template("motorista_auth.html", modo="login",
                           ja_registrado=True)


# ---------------------------------------------------------------- Vio (CNH/CRLV)
@app.route("/api/motorista/vio/ler", methods=["POST"])
def api_motorista_vio_ler():
    """Le QR Code Vio (CNH/CRLV) via vio.api.br. Chave so do ambiente.
    Uma chamada por clique, sem repetir o POST: cada leitura custa."""
    chave = (os.getenv("VIO_API_KEY") or os.getenv("VIO_API") or "").strip()
    if not chave:
        return jsonify({"ok": False, "erro": "Falta VIO_API_KEY no ambiente do servidor."}), 503
    dados = request.get_json(force=True, silent=True) or {}
    imagem = str(dados.get("image") or "")
    if not imagem.startswith("data:") or ";base64," not in imagem:
        return jsonify({"ok": False, "erro": "Envie a foto ou PDF do documento."}), 400
    if len(imagem) > 14_000_000:
        return jsonify({"ok": False, "erro": "Arquivo grande demais. Envie foto menor."}), 413
    cab = {"X-API-Key": chave, "Content-Type": "application/json"}
    def _vio_chamar(metodo, url, corpo_json=None):
        req = urllib.request.Request(
            url, method=metodo, headers=cab,
            data=json.dumps(corpo_json).encode() if corpo_json is not None else None)
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                return resp.status, json.loads(resp.read().decode() or "{}")
        except urllib.error.HTTPError as exc:
            try:
                return exc.code, json.loads(exc.read().decode() or "{}")
            except Exception:
                return exc.code, {}
    try:
        status_http, corpo = _vio_chamar("POST", "https://vio.api.br/api/qrcode/read",
                                         {"image": imagem})
    except Exception:
        return jsonify({"ok": False, "erro": "Sem conexão com a Vio agora. Tente de novo."}), 502
    if status_http in (401, 403):
        return jsonify({"ok": False, "erro": "Chave da Vio recusada. Confira a VIO_API_KEY."}), 502
    if status_http == 402:
        return jsonify({"ok": False, "erro": "Saldo da Vio acabou."}), 402
    if status_http >= 400:
        return jsonify({"ok": False, "erro": "A Vio recusou o documento. Confira a foto do QR Code."}), 422
    resultado = corpo
    rid = corpo.get("id")
    # processamento assincrono: consulta o resultado ate completar
    for _ in range(15):
        if str(resultado.get("status") or "").lower() in ("completed", "failed", "error"):
            break
        if not rid:
            break
        time.sleep(2)
        try:
            _s, resultado = _vio_chamar("GET", f"https://vio.api.br/api/qrcode/result/{rid}")
        except Exception:
            continue
    if str(resultado.get("status") or "").lower() != "completed":
        return jsonify({"ok": False, "erro": "A Vio ainda está lendo ou não achou QR Code no documento."}), 422
    doc = resultado.get("vio_result") or {}
    if not doc:
        return jsonify({"ok": False, "erro": "QR Code lido, mas sem dados do documento."}), 422
    # guarda a resposta inteira no Mongo, igual ao webhook: se algo
    # sair da tela, ja esta salvo e nao precisa chamar a Vio de novo
    try:
        col = _colecao_nome("vio_webhooks")
        if col is not None:
            col.insert_one({
                "id": uuid.uuid4().hex,
                "recebido_em": datetime.now(timezone.utc).isoformat(),
                "origem": "leitura",
                "resultado_id": str(resultado.get("id") or rid or ""),
                "status": str(resultado.get("status") or ""),
                "dados": resultado,
            })
    except Exception:
        pass
    # foto do titular, se a Vio incluir no resultado
    foto_titular = ""
    def _achar_foto(obj):
        if isinstance(obj, dict):
            for k, v in obj.items():
                kl = str(k).lower()
                if any(t in kl for t in ("foto", "photo", "imagem_titular")) \
                        and isinstance(v, str) and len(v) > 200:
                    return v
                achou = _achar_foto(v)
                if achou:
                    return achou
        elif isinstance(obj, list):
            for item in obj:
                achou = _achar_foto(item)
                if achou:
                    return achou
        return ""
    foto_titular = _achar_foto(resultado)
    if foto_titular and not foto_titular.startswith(("data:", "http")):
        foto_titular = "data:image/jpeg;base64," + foto_titular
    return jsonify({"ok": True, "documento": doc,
                    "qr_type": resultado.get("qr_type") or "",
                    "foto_titular": foto_titular})


@app.route("/webhook/verificar/dados/", methods=["GET", "POST"])
@app.route("/webhook/verificar/dados", methods=["GET", "POST"])
def webhook_vio_verificar_dados():
    """Webhook da Vio (vio.api.br): recebe o resultado da leitura
    do documento e guarda no Mongo (colecao vio_webhooks).
    GET responde ok (teste da URL). POST salva o corpo recebido.
    Nao gasta leitura: so recebe o que a Vio mandar."""
    if request.method == "GET":
        return jsonify({"ok": True, "webhook": "vio"}), 200
    corpo = request.get_json(force=True, silent=True)
    if corpo is None:
        corpo = {"bruto": request.get_data(as_text=True)[:8000]}
    doc = {
        "id": uuid.uuid4().hex,
        "recebido_em": datetime.now(timezone.utc).isoformat(),
        "resultado_id": str(corpo.get("id") or "") if isinstance(corpo, dict) else "",
        "status": str(corpo.get("status") or "") if isinstance(corpo, dict) else "",
        "dados": corpo,
    }
    try:
        col = _colecao_nome("vio_webhooks")
        if col is not None:
            col.insert_one(doc)
    except Exception:
        pass
    _salvar_log_app("info", "Webhook Vio recebido",
                    f"id={doc['resultado_id']} status={doc['status']}")
    return jsonify({"ok": True}), 200


# ---------------------------------------------------------------- Ativacao
PRECO_ATIVACAO = float(os.getenv("PRECO_ATIVACAO") or "0.50")


def _token_loja_ativacao():
    token = os.getenv("ACCESS_TOKEN_LOJA", "").strip()
    if token:
        return token
    try:
        cfg = load_config(MOTORISTA_PRINCIPAL_ID)
        return str((cfg.get("mercadopago") or {}).get("access_token") or "").strip()
    except Exception:
        return ""


def _chave_ativacao_valida(chave):
    chave = str(chave or "").strip().upper()
    if not chave:
        return False
    try:
        col = _colecao_nome("ativacoes")
        if col is not None:
            return bool(col.find_one({"chave": chave, "status": "approved"}))
    except Exception:
        pass
    return False


@app.route("/ativacao")
def ativacao_tela():
    return ATIVACAO_HTML


@app.route("/api/ativacao/comprar", methods=["POST"])
def api_ativacao_comprar():
    dados = request.get_json(force=True, silent=True) or {}
    nome = str(dados.get("nome") or "").strip()
    whatsapp = re.sub(r"\D", "", str(dados.get("whatsapp") or ""))
    token = _token_loja_ativacao()
    if not token:
        return jsonify({"ok": False, "erro": "Pagamento ainda não configurado no servidor."}), 503
    compra_id = "ativacao-" + secrets.token_hex(8)
    base = (os.getenv("CORRIDAS_BASE_URL") or request.host_url).rstrip("/")
    preferencia = {
        "items": [{"id": "ativacao-motorista", "title": "Ativação do motorista",
                   "quantity": 1, "currency_id": "BRL",
                   "unit_price": round(PRECO_ATIVACAO, 2)}],
        "external_reference": compra_id,
        "back_urls": {"success": base + "/ativacao?compra=" + compra_id,
                      "failure": base + "/ativacao?compra=" + compra_id,
                      "pending": base + "/ativacao?compra=" + compra_id},
        "auto_return": "approved",
        "payment_methods": {"installments": 1,
                            "excluded_payment_types": [{"id": "ticket"}, {"id": "atm"}]},
        "metadata": {"tipo": "ativacao_motorista", "nome": nome, "whatsapp": whatsapp},
    }
    req = urllib.request.Request(
        "https://api.mercadopago.com/checkout/preferences",
        data=json.dumps(preferencia).encode(), method="POST",
        headers={"Authorization": "Bearer " + token,
                 "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            corpo = json.loads(resp.read().decode() or "{}")
    except Exception:
        return jsonify({"ok": False, "erro": "Não consegui abrir o pagamento agora."}), 502
    link = corpo.get("init_point") or ""
    if not link:
        return jsonify({"ok": False, "erro": "Pagamento não abriu. Tente de novo."}), 502
    try:
        col = _colecao_nome("ativacoes")
        if col is not None:
            col.insert_one({"compra_id": compra_id, "nome": nome,
                            "whatsapp": whatsapp, "status": "pending",
                            "preco": PRECO_ATIVACAO, "chave": "",
                            "criado_em": datetime.now(timezone.utc).isoformat()})
    except Exception:
        pass
    return jsonify({"ok": True, "link": link, "compra_id": compra_id,
                    "preco": PRECO_ATIVACAO})


@app.route("/api/ativacao/status/<compra_id>")
def api_ativacao_status(compra_id):
    col = None
    try:
        col = _colecao_nome("ativacoes")
    except Exception:
        col = None
    doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    if doc and doc.get("status") == "approved" and doc.get("chave"):
        return jsonify({"ok": True, "status": "approved", "chave": doc["chave"]})
    token = _token_loja_ativacao()
    if not token:
        return jsonify({"ok": True, "status": "pending"})
    url = ("https://api.mercadopago.com/v1/payments/search"
           f"?external_reference={compra_id}&sort=date_created&criteria=desc")
    req = urllib.request.Request(url, headers={"Authorization": "Bearer " + token})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            corpo = json.loads(resp.read().decode() or "{}")
    except Exception:
        return jsonify({"ok": True, "status": "pending"})
    aprovado = None
    for pag in corpo.get("results") or []:
        if str(pag.get("status") or "") == "approved":
            aprovado = pag
            break
    if not aprovado:
        return jsonify({"ok": True, "status": "pending"})
    chave = "ATIV-" + "-".join(secrets.token_hex(2).upper() for _ in range(4))
    if col is not None:
        col.update_one({"compra_id": compra_id},
                       {"$set": {"status": "approved", "chave": chave,
                                 "pagamento_id": str(aprovado.get("id") or ""),
                                 "aprovado_em": datetime.now(timezone.utc).isoformat()}},
                       upsert=True)
    return jsonify({"ok": True, "status": "approved", "chave": chave})


ATIVACAO_HTML = """<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Comprar ativação — App de Corridas do Motorista</title>
<meta name="description" content="Compre a ativação do app de corridas e receba sua chave na hora, sem sair da tela. Chave sem validade, pagamento único via Mercado Pago.">
<meta property="og:title" content="Comprar ativação — App de Corridas do Motorista">
<meta property="og:description" content="Ative seu app de corridas: pague e receba a chave de ativação na hora. Sem validade, pagamento único.">
<meta property="og:type" content="website">
<style>
*{box-sizing:border-box}body{background:#070708;color:#fff;font-family:system-ui;margin:0}
.topo{background:linear-gradient(180deg,#1a1a05,#070708);padding:38px 20px 8px;text-align:center}
.topo .carro{font-size:64px;line-height:1}
.topo h1{font-size:31px;margin:14px 0 8px;line-height:1.15}
.topo h1 b{color:#ffd400}
.topo p{color:#aab2c0;font-size:16px;line-height:1.55;max-width:560px;margin:0 auto}
.wrap{max-width:640px;margin:0 auto;padding:18px 16px 44px}
h2{font-size:20px;margin:30px 0 12px}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:12px}
@media(max-width:520px){.grid{grid-template-columns:1fr}}
.card{background:#14161b;border:1px solid #262a33;border-radius:18px;padding:18px}
.card .ico{font-size:30px}
.card h3{margin:10px 0 6px;font-size:16.5px}
.card p{margin:0;color:#9aa3b2;font-size:14px;line-height:1.55}
.passo{display:flex;gap:14px;background:#14161b;border:1px solid #262a33;border-radius:18px;padding:16px;margin-bottom:12px}
.passo .n{flex:0 0 38px;height:38px;border-radius:50%;background:#ffd400;color:#111;font-weight:800;
 display:flex;align-items:center;justify-content:center;font-size:18px}
.passo h3{margin:2px 0 4px;font-size:16px}
.passo p{margin:0;color:#9aa3b2;font-size:14px;line-height:1.55}
.compra{background:linear-gradient(180deg,#1c1a08,#14161b);border:1.5px solid #ffd400;
 border-radius:20px;padding:24px 20px;margin-top:30px;text-align:center}
.compra .preco{font-size:52px;font-weight:800;color:#ffd400;line-height:1}
.compra .unico{color:#9aa3b2;font-size:14px;margin:8px 0 4px}
.compra ul{text-align:left;color:#cfd6e2;font-size:15px;line-height:1.9;margin:14px 6px;padding-left:22px}
input{width:100%;background:#0c0e12;border:1px solid #2c3242;color:#fff;border-radius:12px;
 padding:15px;font-size:16px;margin-top:10px}
button{width:100%;margin-top:16px;background:#ffd400;color:#111;border:0;border-radius:14px;
 padding:17px;font-size:18px;font-weight:800;cursor:pointer}
button:disabled{opacity:.5}
.chave{background:#0c0e12;border:1.8px dashed #57c46a;border-radius:14px;padding:18px;text-align:center;
 font-family:monospace;font-size:19px;font-weight:700;word-break:break-all;margin-top:16px}
#msg{color:#aab2c0;font-size:14.5px;margin-top:14px;line-height:1.55}
a{color:#ffd400}
.rodape{text-align:center;color:#6b7382;font-size:12.5px;margin-top:28px;line-height:1.6}
</style></head><body>
<div class="topo">
<img src="data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAKAAAACXCAYAAACSsFA4AAABCGlDQ1BJQ0MgUHJvZmlsZQAAeJxjYGA8wQAELAYMDLl5JUVB7k4KEZFRCuwPGBiBEAwSk4sLGHADoKpv1yBqL+viUYcLcKakFicD6Q9ArFIEtBxopAiQLZIOYWuA2EkQtg2IXV5SUAJkB4DYRSFBzkB2CpCtkY7ETkJiJxcUgdT3ANk2uTmlyQh3M/Ck5oUGA2kOIJZhKGYIYnBncAL5H6IkfxEDg8VXBgbmCQixpJkMDNtbGRgkbiHEVBYwMPC3MDBsO48QQ4RJQWJRIliIBYiZ0tIYGD4tZ2DgjWRgEL7AwMAVDQsIHG5TALvNnSEfCNMZchhSgSKeDHkMyQx6QJYRgwGDIYMZAKbWPz9HbOBQAABewklEQVR42u39Z4ytW3rfif2etd60Y+V08rnn3HvPzR3YDM0mpxlERQ6UMwgJGMmADWsAfZgxYNggDMOe8ZexPTYMjTCgZI1HozAK5GgYxGaz2WQPO7L7dt9878mhctjxTWs9/rDeXVXndlNkUxTZfU8t4EVV7dq1a1ft/37i//k/oqrKd8BRwCmo99TjA3wxQQCDgijl0R6+zmktbiBiAEExECfYzgKYGGPAcHa+m070h/nLy7JgOtzHbT9Aj+5R7L9DSk518BBTHBFZJUnAWCUqB6Al9FYAg1NwXvFRm2jlGq6KsZ11osWraHsdOktEWRcbx2ev8nfwkT9IC6hAPjxi+OgW1d2vojtfheF7dMY7tO0Ya6aYWKCTIrFFrUGSxqxZA1EEx09XQASiFt5YmI4RUnzdwieXqQrFmA669CJ6/hWyhauY9jxyZiKfPABWdc1w6y6Hb30B8+6naR29Tcs/JM0qkiRFWhZtG0giSGI0EbAWIoNYcwxeFQ3AA4zMgNlDTR+vBcYooiBRHx0+Qqf7uCmoW0aiDeres5iNj2HXX8L2lppHOjsfWABOxwN23/4ak7d/hejeZ5krN8nikqQtJN02moImgmnH+NhCbDCJDUAzgrcGcYo4j3pFtQ5gVEEEjDGI7aDZCj4xiAiGCMWj5TYYj3oLeYWXAjdxMJ1D7Tpm+QfRc99PungNiZIzJHyQAJhPJ2x+/XMcfv6f0t76PKvZPv1MMZ2MupNCKyZqZ/gEpGUhzvDqwNW4sqYaTihHOflIqYsxUiqmMhhRVBVVj8ECSi2Cph2yhS5xZx6bxcT9Gtsz2FaKGouoQWODClApUVlSjzyu6iDtjyIX/yR2+TmMPYsXv6sB6L1n891v8OjT/4jszi+ykh4y3xGSfgdtA+0M2jG+ZSCxqIdiWlFuDtCtAeWoxnshSSekqSVO1pEWSOxRG2NNDNahxqEe1CveA3WMTqcUQ2U69dRFHhKXuYz03CLpRo/Wyhy+nWAig3hQFCqPHxXoNMKl3wtrnyRa/Qg2PrOI33UAPNzd5u5n/znVl/87lv1dlhcsacsStS3aa0O/Bd0EnxrqcUFx75Bqa0g5GhPbhG6vS9xP8V2HS0usSYjoUtsCtYpYxUqFphneplA5jHgQRcRhsNQmosZgC4uMYLpbMdqcUORjbAr98yu0riySnFtAWwmq4COLqSpkMKLOO/joB7DrP4pduoGcWcTvfAB6VW5++bM8/IX/F8uHX2C1k9PtJSS9FOYSpN9Cuy0kiSiOJgzv7lA/yumLYNcikq5ibBTitVkhTwwYgxjBi6DWgFXEWCRbxCOYugIzQXEoCSIgRlAJP47EiLEAuFqZ7lS4mwXT7SPsnKX9wgbxs+eR+QiRuAGzgUGNP7I4PoRZ/+NEKzeQs2zlOxOAk8mY137+H5N/7r/hnDxguetp9zKiuQQWEnS5hWYp+aBk+t4eZueIdjfGzFskrRAM1iQhGzWKGoPYUF5RsUgUAIWNUBNBnCK2jdcKqyVQ4DEhzpOmLNN8QE5u8yZFjFAbjy8r6oc54zcHaFHTemGd9ktrmKUOvt2GOAUn+J0JftMj3Z8gvvwnMe3+GVq+kwC4//AOv/XP/2uSN/4FF3oDlha6pC0hmk8wiym61sVVltHbm8jOiFYmyLwS2xptAAYRRkL2ilGwJlhBBDEGIvAWkBYStdEowwh4P0akBBxKjBpBRBBzAkIw4XMDSAJi0MiDtfgYpKgoH1SM3t4lH5UsX9kg/Z7z+PMrSGcVpAXTEWwfUB2uw7k/R7r84pk1/E4A4KM77/Laz/wf6Wz+KhuLJQvdjG4nxSwn1CttZCFmsj2lenuPtnFEPU8UKYKgRvANYIKvNAEz1gQANs00sRaNhdoIxvYRI4i0QXKQKVAjGJDo1OMJGAkPq6Zx3+E2IwHU3ggC4U0QG7x66vuO6Ve20bIifWWN5MNXMWtXIVpGKOFoh/peSc2HSa//WaLszBr+oQHw0Z13+Po/+D+weP/fcn7VMN+LabVjdLEFG32qlmV4ewf76Ihu1yKZ4qmxWIwEAKoNVk9mrrYpKqsRVAxiQgFaowxHCxN5vK+wYsA4EAdGAwCNxc+s6AyADbi9mQHSNHGhASMo4XMPqNVQADctxm/vUn5ll7hlyT5+meiZG5juRVQSfHmEv/se1cFl4ut/g3Tx8hl6/qABuH3rTb783/7vWN7+Nc6vxyy0ItKOgZUWemEBxXL0xju0p56sF+OMC/ZMTlmoxs0KICZYPGmSDhUB0QDQKEFNC6IIdUVz/yokKyKItQgCxqKN6w2AnoGuuX12NS5aZz7UhLgTsYiNcMbiE9A8YvCVh/DGHulLKyTf+wrJ6jMQdXCqsPk2+R1PcvVvkay9fIagPygAbt15ly/9vf+MzsNPc20jYWEuIksFu5ShV5YpXE3x1gO6VY5JDGoV01i6GUBClmsQoibuAy/afG4bl6yQtPA2acogNaHaMgXbAMgaxAYehTZuViS4VmZZc9TEgA0gfdM5AY4to4kaEM9iUiNUFrSV4m7l5J++SdQ3pJ94HvPUy5jsPAbQozfJ75REy3+V+Nz3nbX0/j3O76o1Pzjc5/P/8P9MevfTXFhJ6LYMmXVEiymcW6D0SvXWfbpFSZQkqFeM+VYvixLS2tNvgdm3KhCHJineRnhmiUqMShXup6ce530/zjd969T7SiS07Zo4cBYPqpgAVmMbsBpELFp70ist+n/9JaTbZvKLX6H+4v8Ch+8Aiul/mPSZ89S7/4DJO7+Ien+GpN/j+R3pWMV0wlf+2f+b+J2f59ySZ77laKVgejG61KNUcG/cpls7JAalxlgJmawc10TAGJBTTBYEPIgq2FA2URIgxYsNSYkvcT7HmBpFEY2bnzXHD6MzoOvMksnJfWYZsWiwttBY2xBnziykzty/ESIxWNf8eFKT/cfXKL/ep/rse5hHh0SfOEBWP4GmL5I+06N4+/9H/tYB2bN/MTzm2fn9s4AKfO2X/xmPfvm/Ya09YaEN3UhJ2jGyMU/ZSynvbtGqS4xxjTUKBNIm0mdWmAsusmG26OxSREMyoSZGoxSkhmoMxRFSDbC+RrzFuZA8SJNwKIQsV3jcqgqn6oGCICelE2nuamiy6gA6jQwaW4gtRBaJogAmaxGjtD52kfQ/foHJgz2KX/k89aNPge5D9gKtGz8C7pfI3/0f8d8Z3N4PjgW8/9ar3PzZ/5qNZJ+VfkovNSTdDFnp4uba5A82aY1GiNFv5QxPIVnx6kFnVii8UGK0sYwRroR8WmG9RfMxGE+UGsRaSCySxMfu9NuLcmmsMY8lQQGEDd3LWiSyJ6UhEdSEDNkkMSoQ3VigPfc9DP71q7R+9dfJfqjEXPpzEL9E/GyX+r3PUdzKaF39U5wVC38fADgdHfGVf/b/IN75BqvnYzqtCNN26LyBtTZ+a5vu9gEiiqqAmibb1GB9NDBX0PC1UwUNMZaIQWJhUimjvRHxaIqWKdKO0dgRRw41FWVR46MSsSlJ3Cf2LfKlElKwcYwQYX3DHVSPRxvv28Saqs1z4jjZwBC6LTYK2bYxYE9n6FEgvwoY8ccuXVRIN/r0/uLHqP7pN6g/83ncj1nijf8EtZ8gutyhvvnzTG9D6+pPniHr3weACrz2qX/NwZd/kWcWYuY6EZGtiVsx5twc02KK2donUY8iwZ2akCXILNdQHxgnMxfcxGmSGiblkIP3phQPIubnO3SeWSW9cgnaDnd0F90bUOzB7q5lfxwxLSrEHNFdHLHOMt3FDioGoxViwTg5DvnUzMo+M3dsgsUVEAsaEUBpQ0ZOA0CxNNlzU5dEG2toEG8QDM450sU+9q98gum//E3Mr34JfrxFvP6/wrdeRq7X8O4vUWyukq5/3xm6fq8A3Hzvdd7+uf8PK3LAUj+hlUDWtkTrc7hei/qN23RKH9pkquEF0xCX6czyAd6H0aFwW6j3HTwYsfXOlF42z6U/coXk5esUPcveg3c5+Pom+29us/OoJJ8YxmXMRCzWxlSVAV+z+KUH9C9FXH/5IueeX0SMw9cjYhsF1yonsV0AWHCn2CbitRZs1HzPBusXGTSW4I6NNG+jplaJbW6LEBujPsLMtbB/7kep/8dPYz/zq8iPtZHFv4mNX4GrBZP3/gmmtUY8d+UMYd8uAJ1zvPaL/wR5+A1WLxjamSONhWgxRc/NkT/aoX1UIGKDkWisDCpQa4idRNGGJKCqKBVgeXBrytGDisvfc5WFn/goRb/D3S+9yr1fu8m7r+7y6JHnYAQjFawRoqggjlLSlkNij7EJe3FE+prn4e17XHh9ixf+o2dZuHoeJlvYhtCgRjEGVBwqisGeFLuxAXxRuDQyEM+o/ye1HiHCy+w2i2oEEgUke2j1Muo/8yPk//IzRF/+t/DxBej+FKb9MTpX9iju/3fY7O9g0rO23bcFwEfvvs7WF36Ohban1xJaRom7LeTCElXl8Jv7SO3wxmCi2XhkE281rteLouLxPlgjT8rtd8cUOwnX/8gVOj/xCjv37/PWP/oytz83YmcLtp1lb2IZOaGUMI7ZMQn9NCVup2SxYlG81hR1xfbQUr1nqI9e59mPnWfj409h3DZZlQMGtXHgCjYtPmncrTY0L2zjhiN7Cnw2+HAxoBFC1BTH7Qn4xCDE+NoRzXVp/eSPMfqff4H2a7+E/dAipH8R6X0f0drPUjz8OVqX/3KwtGfndwZgXde8/iv/HN1+g4X1iE4itBOwC210vkfxxi3auW84d8IsxDtppoRs14vHi+DVYyTi/v0pR5vw8o9eIP2hy9z+za/w9j9/hzfecOxVBpe2qHxCXZbkrsZFgjVgu13iuYw4tURaEmlJkkREkaUqS0ajindcgvvqEXX5dS7/0LNUmSeu90AtYpvM1wTLPIv3jlt0x0NPzaX21MdQBJ/5btEYJELU4LVJbNRilnqkP/xDTD77C/QWfha5dhnMxzDzP4affopi76ukKx89Q9rvBoD7D2+z/cWfZy6t6WaWxIBJBbM6z7So0L0Brg4tNtOUGlQV7/1J30F0lngCht3Dgu07NTdeuUT6/Ys8+LWv8I1/8ojXHiUMTYs6i1BJKGuYMsXjEB/R7rTo9zu0WjYkG95jtCZSQwr0Oxm+ZxlOJ9x56GhlG7Sjt1j7oQ/hUsG6wybjsA2+TENUaArfkSCRDZkJweJp87nHIsQgSbCCBNetao4ZOCagG+c98eXz6NEPUnz+l7Fz/4JofQXcdZLVKfnDX6CeXCRqr56h7XcqRD9640vI4V167ZjUGtLEEi91YaFDcXuLqKjx+BPQqT9OOmaXV/A+dDnykef+rZqV5R7L33uOg3ce8urPPuKN3YRh0qI0Fm8TnLVMipK8KlELSRazuDBHmsbga9RX4GtEHfgKozXiPWkEG4t9FrKId959wINHPQZfvAmtNVyrB6YE6xEbNYwYA5EEAM5KL03uHshi0rwnE4QEIUVIQROEOICSBCFrvh8TaYZxMekLr+DXP4L//Odg9OthfCC6Qbzcod75Z6irztD27wJgWeQ8+tqn6OkhvXZCbJUkEcxyj8I74u0jjBfUy/Fs+KybMSv3oYTvO8U5YXunZjyCjZfPUbamvPWpu9zcSjmIMqYSk2tEgZArFK4Ga0nbHRaW5shaEcY4rK+xvsb4CvEVRh1GHeJLXFng1dGfy1iab/H623vs7LWYfv02tC/jpIcaH1zujKBgbRhwtwZFQzgRTGJzxRgJLUHRBD0GXYohw5AFUJKG2zUOALUdWj/4o1STVdyr/wbVz4FPsO0fwGebVPtfPkPbvwuAR49uk9/8Cu1Wio2UOPJEGbiFDm53gC0qXCjJBvejJgz1eAUviJcwg+sNOBiMhFvbjsWlHp3nF9l8b4+bb8GetKgc4JT+3BJL5y6xsnGB5Y1zLK4u0++1SKzHUWJ8QeRzrKuhrjHeE6lgVYiMIbJRQyiI6K8sszLf4hs3dxnvOKrdLereNZyHpkQdmDPGNEmTCWGDSnCvJkIlBUmhAZliT+JBSVDJUDKUAEwlBdvCmAzjQTptoo//UaZvPUIf/Cwiu+CuwNJHqcrP48vJGeJ+uxjw0TuvYoo9Wt2YyOZkscH2OhAnVFv3Q0/2lK5FKK80NT8/63k5xAiVi9kcKIeTiA+9tIjtVjz4yiY7R5Z4rs/3/0c/zIs/8sfYePpl4u5i6GIUJYPDPR7efJu7b36Nd776GxzdepVYa4hiIqNYC8Z4rIkwkSXKUsgyJGnR6i+xfn2BndsPuXV/ysvZhOTHrkK8hjBoCstNXdw0HRk1zb/ABia2zADXNIw1BqKm5NTEkxxXs5v/hG8qAaAesktPUV39GMWXvkq68msQ/3kyPkQ1f4AbfgNZ+t4z+tb7AeicY3zvG7SSmiiCJBLS2CBzLbRSomGO9z5kvrNOh5wUnbWxjIJBfU3pEvYHjo4I888uMtqfcPe1KRd++E/xiZ/6u5x/6eOoSfFN12zW4u2dv8b5F76Xj/3kX2e8c4evfepf88V/9vcY3X0d02oHkkBskBgkjYjaGXFnnnZ/he7iIp3FJdavfogvfPrfsHdUs/zOqyQ3XkGmX4Wo1RTNT7F0Zi1EMY0bnlWsI1TDtNwsE9YGfKISaoI0syviZ60fjFZ4G9H+8Mc5/Fevkd7+BeTGyzj/HHH2AtPpG5jiOjZdPEPeaRc8HR6Rb79LOzVE4rER2MTi+y3cIMcUdcNCmTFRGraLmsYVh2ywqkoK5xjVMJ7WdLqO7Pwcm4+GXP2hP8+f/T/9DOdf+REw6azqdswZff/prFzm43/57/BT//d/xfN/7K/h1WFxGCvYLCLptMj6c/QXllhcWWV+5RyLGxdZffoGNz7xR7i53UJvbaGaU5k1lKKZIZYTggQNBhH0uM43s4aNy27ICU3w0UzbzZ63NPXBCNRiiIm8Es/Nk774CfI33kPHX8RYj5jzpImhPvrqGereD8Dhzj3MdIt2GlxdYjySGaTdYry3T1kq6s03uWDvfciGncOpw0WClxZlFRjP3Z5F5roM/QrX//J/Cp1l6m+TvDl38Wl+8n//9/jBv/XTaNwmEYfEGXHWJuv0aPXnac0tMLeySm95Dc1Srn3se6DVZ7izh94/wLa6wImuzG//r2gK0d/yyLe+rbGioR0Z3LN4Q/rCRynrRdzdX0N4F5UOpvMMhndw5dEZ8k4DcPDgHbqZJ80MkThs5JFuBCK4/UEQjsTgETyEUgvhNrzi64rIZETpCsSLeNsiStqYOEOzhLizTDR/IRBlvi0AKvgak3b43p/6z/mB/81/RZ6uYL1DopQoyWh1+2TzC6S9LlErwxpDFKUsX36Gze0W8uA2jjk8XVSLJlo7BamGsBpIFXHTAQHRkFiJCnjTlGjeD76Z9WwSmdkcqYc46yDPfYLi6+/C6FOIn4BbJu92qQZfO0PeDIBOodi/T6ffBqmw6kjiIOxT5FNkXIbhbkJ9z3lD7SX8o7VxUVEXjbvUklBLjLMRpG1qzUASojTGxGnT/fp2WMOCMRbTIOWlP/U3+Mhf+ruUTqjqmto51BhMkoC1OO8oJxOmRwPac5fZHyrl3hFlfR5Xpxj8N+kLiphQgG7CiWAFZ3eTbx4h+FZvE5FjXiMY1IU3Zu/pF8j9MvV7vwFsocyTRBfw1ZtoNT1DH2CK8RA73aE3N4fWNVY8qbXYLKUYTzDupNjsfcg+VAVRg/MlJCl0lnA2oygKqmKMWENncYE6z6HyREmEuPyYxfztHTlp8/maF37yb7P+8b9APplQVxWuqnFFSTGekB8OGG8fcPRgi+nRkFFhKYcjYreF5oqP+s3g+2n0zLJdE8Y9pTz1PSVMRLlTwP13PNOG9CrGghNM1iG+9mHcN26h+efQqMRGc0irQz159wx9gKnzIZYJSZpAVRGLhgQxi9BRTn1MMjhVfPYeR4WJM7zJwMTUdY1WU8q8wEYpixvrVF6pJiWunVGP7qLO47Vxrd/m0SYJiJIWH/mLf5d08SqTac5kMmV0eMjoYJ+j7W0Otx6x9+ABk4Ntau8pBzmx28PkE9TVqNaoOsAjmoX4zQtQNeCrw/fEgalBw9dIHcCIPwkPhAagvrGEjTVUg1EDCp3nXuJgkqG3P4PoPYy2SdKUevwmeHcGQOqKdrcT5m3risgQeqaxxUwqyqZRfxwDiWBshLMGtS3qypNPD6jKId4VDeNZWD23hmkvMHzwgN7cAsn4DZwxIab6PVTCBMJgOtBbe4qnPvnXcMWEfDjgaH+Lg51H7G3dZ2/rAQc7Dxnvb+GmBZEqUk+RvMLW0zAEdfKIzZ9UIpQIVQCg1GFCj3BBAKxSh6/FNUCcfQzsHxXPjJErTbfG9Hqk55+juvkOpnon3C9dIK7v4CebZwAc7T4kNjVOBFfXodwQRxBZfB5IAByX/8LLgc1I01VqF7pbphwjdd6UORRfl5h2SnrxaY7euMfqcpsy30HcBCP/Hj3RU7g9/z0/hsydZzrYZnK4y3B3i6OdTYYHW+SDfabDA+KqpJVGqOb4atT8EaF1BtGxxEco0dQngGoAJsdgC5foyeePW0N5n1Fv/lPqsHjS515ktDOBozcR2Qdp4Ts51ejWGQDrySGRccEbqMdjMSa0rFzlMT4CNTg8Xj1RlGLjNmVVIXFMWeaNX7aoWtQ7tC7Ih2NWn32O/Zs5rtrjSA8xo7vUYn9PLvhxf+zpL5+n98wPMjk8YHJ4yGh/l8nhPtPhgHI8xE2HWFMTzXcZWEvhPLVEoZWmMaii3oV5ZCrEl0GFn7IBWY1SAnlwz9oAVIMVVG2so/pg7ZpLqVEJAFV1qMux51ewMo/begOjjzDeYdrzUL39u4otP9AAjAzEWYxXEPW4hhXsFZzTkNWJgEnwJkFMi2leYqKIuirwWuOVpi0XCKnWOfK9hyyvzzH1Hca/dZPlOeXwwRcw+u/fiPJNdrxy9SVKB9NpTj6ZUhY5rixwZcE4H7EUK8lan2J4hFHBeIKL1TrEfkqTeIRLqAPwtGxY3M2ls/vUwSqecsOCR6gRqcJHalTqZga6pqRCkpT6/GWqu/egegBSEcV91G3iysMnG4BWPFHWasosHvU+kAzU4+tAafeAjVNs1kfjFkmWUnlFnAvWzNjjZpyIYrxjur1JubvD0kuvcPfXvoLpFNRbn6Ye3JqNLjWG8PeQkIjg8KTLGxQmwbs6FMXrGl8V+LogHk25uBAh623aOwNavTlqbaFeEa+oa2I2/Kl4zgEVSomSg1QnWbCcds+nQHgcD87uN0tKwudW6xCHXn0Kf3iA5rcRU6C2j7ZitNh/sgEoVrFRFmZhdaZoYPFe8LXDOxPiPompiymuGlAVA1x+hKjDSNxkf8E2GV/jqfDFhL33XmflykUO9joMP/9F+ldbDN/4hxR1gXM+lHV+L09ag+XpZIuojRHs8dyHOkXzgv50wsrlHmWquFGO6bSwrkbqCvEF6AT1NaqnwKcVoiVGC4w2LlnL4KZ9HS51iAZLJzqzplXjmkMmHZIaD95jPXhKWivrDCSFw7uIHqCk2LhAnvByjBEFY2JMlJ1SLPDNiKNF0i426+OTFjbJKPMR3lWE9R0ztYMZGXA2Q+uxWjLZ3eZg6xGd85d4919+ncg7THyX8p1fwFl9bO/Ht5WLNIzr2FqyLA2yb6po5fFqkPGEayuO1odXKPaEZK6Hz8C4GnE16mpwdRjbU9+oM8ws4alkREOColKgUoaL8DlSNPFikzkfX+7EajaDqUZr0m6LOpvD7x2i9S6Kx8RCNX77idaWMc1mF4jbeEJg7r1vBrVj1ESURY5WFWUxRZsVWeol0JJmcxQzlSkMBiXWClNNObp7E+21eDjp8u5//3P01zPq3f8effBljDG/53REMEwn00YIyeC9x/kcOdpjQ8dc+tgCRSdm+mBI2m8jXvHeoc7T7PkKIYTzJ1ZQTl9VuAhSwFCEbLn5egZMKEP9UApEHCKzhmV9HDMaX2OspzW3DDtDqLaBEpf0qCUHVz7JFtDg3BRJWqjEqHOoGgwGcRWlL5Gsh6tLfF3hm55wqUolirMCxI3k2kxlILjiqCywo0OK4QHR+jm+9qs73P+3v0H32iLlO/83iodfpwa0noHgdx0E4jEcPrqDcVO8dxjn0HzCWjnglVfm8M8vMHhti/7qCnQiqKpQSvHB+qlzaF1BXUHtGis0s2j+BDwK0mTLIdk4VZI5dr+Nq/ZFuLTAm7LJoqegBULN3PwiOpziJjs42SUSi2EffYITEaNKIBOkXbAR3oOrPFaD/IUrRvhqSu1KVATvQ0suJCuhRTejJok002wWiDyRDZT6eHxI1+b4+RW+8P99ne1f/A2y620mt/5LJu9+ihp/og14qpb277J/vqzZfeMzpNYjxqPjEeuTEa+8skr28RUO3h6RlRHpssfUASCiPpSJXI3UDqmDSxYX4rWwjalxvTorOtfHllCZgarEz76WsklcqpA9N9csFtTjDkqNn+9QlGCKEVZd6I9HJb4aPrEAjLwIrsyxnWWkPY8vJFDmAUlSfD3GTcdIkqDHCs40ZNLZEHezOgvFi2BUiRBUayLnSV2E04qVJWFn3OVX/t5bfOzRiKt/+mmK/f8rg8PX6D7zF4j7G8cRpSM8jjndO9bmN4vh/jtfYXTny+gUGOxzIS15/qOX6Hykzf7d+5iHjtYPXMBHEwwx4hVxUTM0P4s99SRrFTkmPIu4Bv7VcVFZZx2PWXdEo/CXG89MRcH7Jhub0WyMBupQ00dycy3GDtrTCeKGONtDjaL5DvD0kwlAgyWfjmitX8G35zGJgcRBaTCtDoaj4PJqbSRuZy+eMAsVdfYPF0FUsSbMmXmjxLFHjEPqkASY8wmPRPns/3CH7bc3efGvXKO78Y84+MqniNNPkl78cWTjeay1xKJNQiQNKB2RxAy3dnj15/4+PLrFQjnm6pU+Fz6yhjvXZvfuQ/xNWPmedaSvaBQHnoFKyC3EBcV8OeXytQp92ZlQeqyInTFnPCLRseYN1CdtNwyob96WM7XVkxg1/KcUaZTBSGPUxDCtURljSBHr0XLnCbaA1lI5ZSFOSI0yPNhlvnsen0doL8E4cFHQ8aNxucbMPprjrHT2n58xjq1AYjjuITfVRIwVNi4IB5nh61+bcuv1N/nIj89x8Ud36LbeYfjqP4cvP4Nb/l780keYn1sOqxkUhuIZbm/x6H/+Ga7c/gzrlxzLVzcwV+YZDB+y9cvbtFyPcz/yEswNQ2LgNSQdVoJ7dRL6uhq2LzVMwFMuX5vOWlDWClm+OxHaVIPSuFW1AYhqQuJxylorgtdZxVNCzNjsPVHnUS1DwhK3oX5yp0QiSTKqaYWxKfHaVdzeQyqN0BxMOyFyUPpgzYwGgGnzcfaaqed4XiQAMLyI1mrTH/ah9W8skbVExpKdi+n0Yh4+GPGpf7nPyq8MuPqRjEsfOWJ1aRvd+hXcgwR8B186NLe0igXiZMjquSM6zwikCaNpwfYX7lA8PGDj6gZzLyyiywmqNoBnVlryjXCmm9U6Z8JJvqGXzSg/zfNXhciD9e/LfyyCC1WA2ZwIBm3YL7N3pGACsJs2ZfiHBKIHtYe6RKIabIIGaVmexGmlyMRdXBXenfH8eVx/jdpa8sMD2gt9xtFMdEgbCbYTvTzl8a85eb833sljbRCkFITKK0ho3YmJsHMR3U6f3ZUOm4+mfOrf5vA/TVhdUy4/FXP+UsLcekYrjYkjg0+28KVwuOt4a2vMZNPTM3NcfOUi/U9eJ1qt8e1OaB1W1fH6L1UJbxIlyAd7wvio942rlSDlcWq+OZAXFY3qRrLNw7G1DH9jkA3W4xjwseEWNcd9XjFB89dIGGk1Dvy0gjgPVlkintRRuai1uMGej3CjQ7K1CwzfzhiNj0jzA5av9pksJkQ7OcZ71JvjaUQvIP7EDXvvm0z4hPBprcWrNkOPIYY0PpCHy1qJbEIcC+tJzcK8cOVih83Nmkd7jltfyPG/kZPIiDRW0ljoGEgiy0K3y8Vza1x/LmLp6YzoQg/tJDjbCopW1SHWFcECOt/Ep82Sa1zjRpvis9JYOdcMW82K6hxPTam4oMTPCem0ESIMPMVjUcRTClvHtCxFG2aNahNLhGIqVCVSj8E/uaoJkUl7FJUwfHSbdOkCxfiQerBHt1dDXhEtzVHtToiaF8Wc7t+K4NFTo5VyLFQ0K8uYWUAoHhrwGa9YUaqmVZXElk6SoR3HudUILQzTaYtRCUUFsTGkVui0HMsrCcvrlt4S0DX41ON1Fz+ZIjZGbBVqeLNQoAGVGEGbjeph16scz4I05i58zzbxrPpjxS9RE1xuo0IXBI20ccmeUwPHxxR+Ed8Mvc90if3x9CBqwVVQ5VBNnmjZjoCrqM9o8xGrF54jjpJQ46sEneQszy+w6R+FGpk5mZWQRpK0eY04mXY8Nfp4KikJw+CKeI/MJFq8oGpPFLYkCm6qS8g8BUwEaWzIYkPWNtiWQKb4OCQC4j1agbWjYNm8QaJGB9o3ZRsfLKDGBBC6hqxynDxpyGbtCT/CaHDTYVs7Ye2EASINtDPRZsNmIEeImDDoPouLmxliZvGnDfVHX3u8JNSuIK6n+KpqSjVPKgDxSGuB4aOvsREbktXLFJu3qCrLdG9E6/oCJkswVY1Eekxf8/hAO2dGxQrtMPMtho6EsCRmVrQ2jZ5MbE6o7GGuRxqZ6TD/G0URNqqJYodNDJIImrbQpIWaEuPrsDc4aiTXvDacxgBcaVqDQiOG7vzjTByZ2b9guWdR7UzswTSJidDEv8Y3IG8smghEtokrFdQ1ZUDhlGBx809wUHuMbSOtfhh0r4PkyAmx9UnMglFIFpmMRvjxgNaFG4xe+zST2jE+GJElAitdzOa4kSfj2G3N4r7g1RSxJ8JFIt/aGooYzHHbLfROESHsFBSMVYxoo5DqUKmCulUk+DiBqINHEBc1LGZt2E+NSTMhNpW6ESgPKXuQZfNNEbopqcx0rVFptAQbkY3Z8zuehWniO99Yat/IEpuZizWPe4XZPhQ9GahSQEaOVGNcLJhZTbJssuEnFYCKwccpVWWY3H2HxQtPsd1aoBwdMB7mzB8O6a0vMrg3ILJhu5BBGqbIqZrXrEkhYUtSoHYFi2PENLHhyboEORYPb6wihiDX1yQtppG9sEEFX02MmCS4uyoPv9H4ID55qoYxs2AcS8Y1odmx5fPHW5EQE9yzhuetril8ewkZsZ2Jb5qQ7YZ3VVgvIT7kHNoInUsj/3ss+2GOEaxiEZNg9g9pe8DX2NKC8ci0INz4pPaCUSoTodkCOzdfpdPtkq1do5aYMofpnR3mFucgs/i6PqUN+D51hPfpBIbvNbH8KbqRiMEYE9ytMVhjsMYG4SHrGwGiZvGgMYiJ0ShcSBIoVFWO+gJ12jCgPDgXrtqHQq/zULvm8sH9OodxgZCK983nhD6w883jzO7rofahT3zqa5xHZ4/rNHAmqzpcdY3WNdQOca5h2yjqQ4/dHw4wiWDUQXNfnRRP9HCc8VUJ3uC6K+ztHSCjfeafuk4dW5zGTA5zkrwiPdfDlIExHVqeFiFc2mwsOi6fNaCcZYdBVYH3VVpP1hcF19yokmqEF4tqjdgIH7VBklCMrsZQjMJMxQx0swKyb0obPiQms8+Pb3cecSG4U9/UkRqZOHGK1ILUBnGNVWwoW9QeqRxSuRNAzx6vdpjaI7XHOIe4CpwLiYsDdYrUERSGOh/zYLCLaSeIFYQSzavQy446Ty4AxYa4xUUd6tqwefNNFtYvY7t9itpxWFRMH+2xcG6FKgmxnh4XXRuAHatk+eMyzOmPxxaR06qq77eaoLMAH4LlMykqMb50AVRVjlRFow3SlE28HlupY9A0wNG6GTE4DcjmPt551Ac2DF7D33UMVA+Ohvlz8ngzS+idxzsXLGFzf6n9iSWuZwAMDG1jFSkLqu0jTDcNFhcw6nAk2PlLTy4Ak6xFp9vDmgWkfY7t22/SMm16q9cojeKnPmTDYrErncCj88pjW16bUkMonYXpOa/Ni3zsjhtp35mMr85qsnpKadUf6w1qMocnQV1o48kxwPQU2IL1woWkQ2ZAqWcu2Z+yWIEx/fj3m9mQU8A9/rr2SNUAqz5xzabyx1ZPmvs97vLDz5vaYOpQivFSUh4csTGJkIVWADGKK6aQrGF7555cAEZxQntunsrG+N46o9GQ/Z0t+hdvUMcZtbcMhjn1wZilcyt4KgqtcM4dx3ah+2GCgfEBZDrL/k5ZuOAR5RQAQ7LiZ2pvqjgPErWpqxKtRiGIr4tAJK0FP5MJ9oJ3emzU/CwTbiyScQGQcgqkTXzQULM0KCKcih2kUV3yjasO7ptTV3DvgUvooXKPAV28C0qpalHNUaf4uoCqZLR9SNptBw1MQqZf546aVSTtPcEuGKGzuEKUdanNAj7p8/Dum7TnV2kvX6J0jryEwd6I9sI80VyHaFqF4Pt4K9Jpd8wpwfLg2rwP++ROi5ufFjlHFeccZe2wUYqLEtRkYOOmZVU3L76eGkJr2lz+xNo9lkj4mWs8SUKOrWjdgLKJEdW7kxmR2XXKQuL9Y659ltDMLK7Us88j1EWos1DbIKzuHZXW2FsD4rU+qmF2RKIUHxksIdF6YgEI0O7PkXT6OJtB9xyjnS3y4SGd889T0iavheF+jt8ZM//UhZC5Nm535lqPvfFjivkzgD4e8/nGhc9+3vtmID5pUykUk0OoHdU0R+uysURN/c0Hq2ZmyYPXx1yuvC9me+yqfCBWuMez2eBmHdo8hjntdmcZsvenYs1T8d5xvAlSm/D4ddWMNoxBaqqjAhmA7aQoNSIebwrMlaskl14JYkZPMgBb3TkW1zZwGEhWcCLs33mT/vJTRIurlLVnWkZM7+/RW2iRLLShCi+Y957aOypXU3kX6nvMRMy1UVTQxvUKXk1jZJo+rA8xIWmCy1KcSTFO8cVRmGCrKlCDd9LEajSZrCBOkHrmQmfgnrFdZu5VGgsWRInEhxUP6hsXWs/c9Gyc14N3zX0dpnYnMyQz4DZ+X5sEKDCBYvAWqQyUE7w7Ql0OUUZ+85BWrwNZqHYbY0Ar0k4Ps7Ec2nFPMgCNsaxcuk7S6lFLG5Mtc/DwFlV+xMLVF6miNkVVsT/J8dsjes9coKKZofCK8x6nJ1ZtlqSctoTB6j2+1sFpqPVFSQtKj06rEKodgzTUEH0D0pm7nmW/eDnJiJuB80YWv7FMs6RlZt1mIJrV6U7V+GaJR3NfdQ5fn4rxnHvcDTeWUWqLVnHz5lDUF1BXoRMjhryoKO4f0FrqUVo97hUbJ/jRA2x6E1+9gyvGTy4AAeYWV1hYO4czGdo+R+4iHr37NVrzG2SLF6k8DEpl9+4+/XafzsZiEIhsZDlEGwBwklD4WWbsTxetT5IS5zxF7Sld2D3nveLzaQjejy3mbAunP/WYp9pvTVw4s47Gh2RCfcM8rn1jNU9l0LVrMtdQNNb6BKDHCUsTI+qp+G8WQ57OttXlUAtSzXq7E0Tr8H9JFpjeKZhPu7CQEPnZIsemBjmZwvTL2OQbuPrr1Pnhk0hGCCfO2ixduMb27bfJbYt4bo3hw3t0Fq/RP/88j462MdWE8cgxurvHyrOXmByO8bk27bcgYO6OtyHIMdGkWXR1EifKCW9OFap8istaoaxdltRGwYTe8KzfKhJYLTPu3YzkevzbmuEUrxKsS7Ok0OiMxxekdEWbvXGzlhyzVlvEbOWCaXaJqDRAbPp7vpl1Qd8n2GvH4Fs4nYT4Lm5+npTswgbZ/CJUI8RXDVGVEMdWNTrcReWL2FaJn8a46VVs68lR0bc//dM//dPHXyQp2w9uMRkeBArfdIvh4R6L569RVyXjoy2sRGhe0ppvk863GWzuYMUekw38afEh0eOeh/w2lN8ZGeHYlTb94ePnJGE/m0jD2TtNdJjRvWYb0ZVG5SB0Zk5UDZtVCtAMCOkprkp4duabGFENRUv11PdOL+SecQWb516WqCsb1a3wKyw15tzHMCsv4aMCKY9m83NgwNvQc/ZMUTtBshiqHFcYTNJ/jMjxRAAwSTPqMmf37m1qD2Jq8r27iFrayxcYDY6oymng203HLF1cRKUmP5gQGROUFeSbW24yo2x9SyA2Vsw1icNjm9dPCWOesjpyfKscg+Bkak2Osf/4s3icuGjUHJNWZw3DEyFEPRnvaN4P4jX8HsdJ0uPB14KWHoo6JDMKxkuQtfMe6gl0NzDdpxAqpDwCX+DDqB7iPd6BkSnGDjGpwfsBLk8wyQIfdAw+BkARIW132Xtwj+nhEeBIqgOOtu6RLKxhkxbT4WFYFugskk9Zu7zAZDzFTarACDGnJsxUTr38vnGBnHpnyzHB1TQ7SGhmTWartQKjJrhqM5s7UXnMes2+1hnxaQYamYngn+5Ez+ZXZvQrHvteiGdn45Qg3gS6lQYr732Nuiq4z7qkrktc4XFTwU9sM7jlj9dBiB8hegjpItK7ho8NrjzAVC4wxme7cRCM5qgcYLIsiDxNHCZd4oOMwscAOIsFyyJn9+5NvKux1LjRPpPDQ9orF6i9w02OwizE1JG2hP7ldQ63d4MFaGpagjxWH5QmjpJZvPat3PHpeQo5DYxTRNaTQPIUX88fU7DkVFl8ZhBFTj3mjKE961U3yvkzK33sYr3BVQlV3cZriiQCsUNNhXcFWpf4KsdVJVQlWlS4QtESjLgQCmhIlrQYAQeQzSHda0jagfLg1GA/4c3rg7SvlwmkBqGmnlSYZOUD646/CYACtPrzDHYfMdrbwZkIIxXV7r0wn7GwRjGdINUYiQQ3ren2MjqrCwz3Dxv+3enZiBNS5mNTc8e3PW6BTrtcZvHb6WGzhssnxxWNU48lp6zeab7NjDQ7S1tUH1+0rSdTbhCYMb6I8MSotXiRsMzQJmBbiOni1JJXjmLi0HFNVChSW6LaYAnMcJnFe4C4Cq0fBaZ29xo+SdFqiFTFyYioD5s7xU8RHSAtBeOpxh4TzyEm+uADcBYLGmvZvv02dVVgJULqEcXufXzcwrbn8HkOGjRk3HDE3PlVbDthunuAaZY7G/P+WHAWbUmTTjwee52s0TqxcmGgvWEaNxDxcuJGQ+H7JKkQFcxs1dZpS0izWOfUrhCn+nh86Q1Ugq9C8mvUYYwD6xBrkSjBJClRMofJ5iklYjop8ZMCO1FMaVEXB61CY47nTnRmVusK9QM0FkznGpLN4etDXDkOlC4xM10SpK7A59D2GFNSDAokXsTY+IMPQICsO8fB3g6HW9sgFmsVUx8x3dnCpvOITaiLmSSZ4IZTVi5tYGIh3zsM1f7jcsvJMPhpqpaZuTw5raBwyqYdI2e2GPBUdqycmrzQYzq9mSU88r6M9lgo42RkkuMYUYLLLQ3egfM1zpV4V+G1Rqxg4mbQCYNJe9juMnRWqOMOZVHDUYUbVVRljW8k6oxYRGyQkFNBNELrKaoHiOlgOpeRVht0DHkRQDcbMVCgLvDmAEkjfGypj4bYaA4TZR98ANoopr+0yv7mXYbDQ4xYEuuhGDDY38UnfWoNC2hEBF956umYpSvrqFXyw6PZGAXmlFmbjWuKnFjDmUBGGJM8lQzMLOexLMYJPM0snjueQ5bHOYrvJ7w2GoYnQ0PNZiQfg4+pa4PzHk+B0wZ8rgr1P2nWcBkTpOeSBNNbxMyfJ5m/iEY9iqqgzAfU04ppKRhirJgwXuDrpuTaqEuUFZQHSGLQ7mVMtg5uhJ8chfYiEmaFvQsdFT8kyhxRllIcHWKSJYxNP9gABMg6PaI4Yev229RlGQSDTAmjHQZTB625QMysilAwrit8PmHlqQt48eEd28yLBGOoj0V8M5N4nAI0btPIaUzNSiwn23IM5vFhpxng5H2xpvw2GW9jPb2L8d4245UlqgVKsHrqaozxGNuwdeowYBXHBhtFSNpGusvY9ipRdwmyFK9T3OGEybCgcuG5RsYG3NoozBVrsI/UBb46CNu9Whcw2QWgQvK9MC9MI3okJiQrTWISJctUU0OUrXzwAQjQW1ihqhxHD+/jfBjwjq3HDw6YjCeQdqirquEGCtQOnxcsX1zHJpbpwWFA1GlLpacL0Y+lu99Uw5sVscMcuT8ZeP8mF9vYveNBcf2mUuMx5r3gncVrMxhEDcZhEhoZOqhdUMdXV+FdjfpACYsQrFUkNWFNWdzDZF3ido/UKuloBz8aczQtmEzLsFvY2uOdd+pn9U2DVBMo9oO4ZXYJ070cZICn+0gVlPxNkyGTCKa9QDnqcPRwn+7Kc08GAI21LKxtcLS9xf7eNl4M1sZkVJSHe+R5ibcp3hvwDoPiyho/yVk8v0rUz5jsDcIejQaEtgHQjJB6knCcfFQ5XXJp6nunb+P0mhhzXE6Wb4E4ORUGqjeUtaFyIcERE1SyiAySZkjWxSRdVGLKssC5OnREvDtmVIsoWEUsQY0hbiNpm6jVwkRHJOWEejxlPKqY1pZKDbE1JKZx/tqIF6mEEYPqEPX70FpD2i+iSQ6TPUzZvLEzhblFVJ7j67/2HgsbH6O9sPFkABAgSlJ6K+vs3L9JPhyG9lhUE2uOGxwyKj2VxiRZlzRLqF2gMVXDCa3FFgsrPSbDEb6qG+t1eqBdT0By2qLJY928U5GhHme/POZem5FJCb3d0IP2jXvm2HX72lAroI3crq2bGl+CtxlELWzWx6bL1JIyKqa4qsKUCnXodmgtQWzBBu1nkRZi55DWAjK/SmzHZNWUapQzmiplHeqYcRSF8owx4Q3mXXh+VQnFEd4P0GyFqH8DSQ1a76GuwHT7mMWXef2LB0T+Clc+8hMf/CTk/afV65O0Ouzcv0eZTxErxIkllZp6PEZsimZdnI2pqiIsdFFLPixJ25bFjVXqqqKcTDESHRMB3GwLsZyqAcoxoX+mO3WqZHOizX9s6+SUtt+sRyv6WJw5y2GcCoZQXjGRw8RgYhtGP20CcQpxgkkXSLrn8HHKeDTCT6uQ26pQNxxINdJIUxo0ziCeR/rXYG4Ok5Zk5QA/zhmPasbTEsesh93UCNU3Ga+BSpFyiNM7SNRCujegvYDoIdJbZ2t3heGtmBd/5K8iUfTkARBgfvUcaW+e3fu3qKYFEkUkWcRcp41XT1lVTPKaMp9icEENVKEcTsHD8sVV4k7MaDBGa0dkYoycYqs0HY9vqp4cI9CfivY4Bulxp3lGXGkyjuNtbmKOSy0hyfFhE2Yz+K5iwUZIlCBRU8OzMSabJ+2eQ2zKeHSELwMvsabCq8c1cyKRISirSom2I0z7CjLfx7QLusWIejBhd1qRF1CrEIslMoqNwgioamhTGgcmz5F6E7IY6b6MZGHR9v3X97j0/J8mW1x/MuqA/DbNsvnVc2S9BXY2H1HlFSZrkXQyWqmh2Nthuj8KcaGJj0csrQpaOMpJTruXMrc+R5VPqfOiAZ4/Tn3f33GS47lhTtzvcZLxvmL2rK4n5hT9IaivGddwadQjUgdtZwuIDV0OY5HjS7ERaBxhWz1aCxcRmzEYDajrCvEOX3q0DrIcYgUrNVJtovYhmi4g2XXM4iq2VdLVCeZozNEwJ8+rMEBlDMYKVgxhYDWoaYUNETleh/i0xrRehKiLGb4OeZ909dkPVFvu2wRgsFQLa+dJu/McbT8kn06I0lbYEedzjE4pypxp4SmdASKssaiEIm8+zDEqLG0skrZjimmOd3VTlzudLX8rAPpv6qucuFtpqFinvK5C5E2zzlcwEvSqsR612mhFR8HqWRsUjUywgGo0CJZHMZLO0e6fQ+M2w9EB1ajETwNJIQzUG6QGm08wbh+NJhDFSPIUMr+BdAo6UYU7HDM4yhlXPgjBqyGK3lf/NDSk2BytNsHWmPazxAtP43c+R7G7Tbp04wMzR/JtA3BmpubXzpH1Fzl4eJfp3j6+rDAxtFLFUOLGBdPKkavHY6hmmnxeqKYVfuJIUkt/OSNLE/ykDvO0YvDS8PCMxT6mOupPdU5O95T9+3NfDIL1MeqjY/eN8RjrwmjkrKdsbahhSiMhZyzeBCCEWrXBE2GSLq2lc9hWxu7hIcP9ilozxEdETkhcTUyYglN3iNgdoELT59HFc5AOmKfEjQ84GpYUlcd5gzVRsIQkoA6HB2OD8lgdo9OHCENM7xrR6nXY/xz5/ZtECzcwcfqEArCxhHOrG8EdP7hFMRli44TIRMRGaVlB6oKiKBmXJVV5slvSi6GuPOXYU+dC2sloLyXELcGXJa4qESAy0eNkA7QpTDf27zh+1OPa4AyERi1epakdNv1cCSvIzEx40DSLdY4B2JR/RE+1Bw2qDmfAtjPaS0u0OymjR9scHE2pjzUIK7JGCTZM3OWIPUSjARI/TTR3BTNX0o8ror0Rh0djpqWn9kIcR8RRHASSGs6iGAm7RKoSXw5B9zDtDeL1F9Dhq4zvvk28+MJ3PQh/zwCcucH51fOk/UX2Hj5kOi7wJkWNJUmFJBakcvhcKUohr2ryWqm84rE4LFVtKKYVvnBkWUZvsRs2uOMpGxkO0fcJYRrTCD6HfHLGEzSY5nOLa6bhlBo1NTKr2wlIA7pg8QgW0SheajB1GDEQaa7gy70voR5ge57WjRfoLbSYPrjL6DCn1Ii6Fmwj5G5wYTlOXUO9i8gAsmvI3BWkH9HtVphBwcHBhKPc4WvF2og4jsPzkVA8ct4RSYJVRfMByD6arhCtPY/lEaP7rxF3r2KSzpMJwNlZWLvAysWnGAwGDPa3UUmRyGKTBBNDYipMVVFOc/LCMZ56ihpKhMK7AJhaKSc1deEhUrrzHebm22RpTNR0QaxzRCqBY6c1VhXTUO/NTIrXSzMm3OzuJYBKqRuSgqC2ifFMw2ownlocfiYwaSKkiVtRi1aCKUui/BAtDnFpSnr9oyysL+C2HzHZneJUqJtetQWs18C6dgp6iEZHSPIMMvcU0hcWWg47HHCwO2CQe2ofAxabGGwUn+jMmePOdZjYq7chaxEtvUJq9hje/iImvUDUmntyAQjQnl9i/dpz1B4ONh8wrRwaJZgoI0kikthjjFBVNVVRU+WOqlIqFy7vBTdb+VyCmypaCZH1tLox3YUO3W6LNEmITURihBgNetONpK5BqRvFhEhqrKkwUmMomelAh/JMKPl4cXjjZ/LkIBaRGJUkkFC9xVSK9R6rQaFBK4dOjhBTE1++Tv/8Cm5vh+HhEbULU3veQYIJQFQfVoQxwZsJpBex7RfRfk0/87SLKQf7I46GFbVaPBZrLTYCsKg4hBgjEerAF1OkfAipIgsvkaSO0Xu/jLdrJN2VJxeAAEnWZuP687QW1jjaP2B0OMQRY+IWJmlh0og4hliEuioo8pq8hLxSSieUFcFFO0PtLUXdxIplYNuoGmxqSXoxrX6Ldi8j66ZknZRWr0Xa6pK1+rTShLRjSdqWpBVj08DjExsh1gZSaCRNDdA0L3SKmAxnMry2MC4lcs0OYpoZZmZrFjxusovWU+L1y/SuXMYPh0y293Fq8D5BsUHpVT2mNs2mqDHYw9Ax6b6CLvRpZ45eUXK0v89oXFPUoBIRxUEnMU464fm5EtUKW5fodIiWu3gzwiw+RzbXZ3z7N6mrmHTuwpMLQAhD7kvnr7D+1A3qGoaHR5R5iZcUH8WYNCVO0lB+0Iq6qCinFdNcyevQtirqYB2dKlUpQRqmVqpCKUulKjx1WeKrmUBSU8SIM+K4QxQnmF6G7XaJW13irEfc6pBmbeIkIU4sNjaosXiNqX1K5TKqOsKXFlcqvlJqIipt4kmlUUGl0SUUKMZoNSFeXWfuylVkOmb8YDsIcjWBQROZBreuDnSAyhFiL2K6z6JzLXrJhGRyyORgyGhaUhZhxCBpZxibYcSGKUUXhM4Rg60dUm4D+9j+8yRL5xnf/VWmu0Oylae/a2qFv+8APGndzXP+xsvMb1xhPB4zHo2pHKjJ0CjFph2iLCJOQj5RlRVVVVEUJa6qwt7i2uGdp3KO2tWUlVLUnsJ5yrKmKOsAyspT5I5p7sgrZeoKJlVJWdTUzlF7fyJsoB5fQ1loICUUCcU0oRgK+aDk8LDkYAwTH1GJ4NAT+V3PjM4SdAedh/EQqabIYp/etatEtWe4vU1VB1aO9362TaSZ3nMoQ8RsQdTGdJ9D5lt0koIkP2QyGDMeluSlwcZ9xNREUYSvS/BVyJQlqFKYUmF6gJcDpH+JaPUV6s0vMtzZpbPydBiNeFIBGJg0EfNr5zj/3IdoL62TFyWjowFTb1CbQdwmaXexWUwUh4JuWVWU05Iyr6mKkhhPO/G004osgiyrSZISKyZMlDXDIZWDkUIpHu9rvAPvwnokXwu+DkoMrnQUQ6UYCeXYMD5QBvslO5sD3r65x1s3hzzYnlCaFradYq1t9KRPtKc9HC+dEQQpC9xkjJ3r0b5+Galrxg92KCof1lAQJvpiAeM9Uim4IbCJRIppvwArG7Q6UzrDQ0ZHIw4mJaPhhCTuY00oTBvbKKlrEGGaxb0mP8C5h9isT3bhRfzR6xzdeo1s9ZnveOLqf1AAHseGaYvVS9e48NyH6S9vUDkoi+B+IUajjDTrEGctojQhsjGqMMlrxuNwlbkji4X5uYj5JWXpvGXhotC/YuldTelcahF3V0l7XdJOQtxKiaMIawyRNbTagRAqLmY88Oxt5+xvTtjaHHBzc8jDo4Kxj7FZG1HP1s4QsRGtTvuEudPQxbzS6FeH4qGqBOpUfghzPeavXiYVYbC5T1k4ShcUwKwVjFEsFioQX6B+HycO072KXbxAZ97R9znl3pDDw4pJUeFcSWQEY6LjkdOwzkIajUNFiiGq20inS7r+IkzvMXj3TbLlG5g4ebIBeJKktFi5fJ3LL3wPq1eewZmYaV6TF57CCZVNMWmXtN0j6naxnS4uSRg7w8EIHm457jzI2dqq2dksGAxqxtOCST1FIksrXqQ1v0Jrfo7O3DytuQWy7gJpt4ttRViJmE5i7u9UvPNgzK3dCXenFcNkjrqzQh5lSDtjYXUBdZ697TF5Cd1OC9Ms6QmC4qdpYCdMRFOWaD5CFrp0rl8nFsPg0RZFXh8TusULkQEroYQkrkDtYWDWdJ6GlYu0ujX9ekB1NGb3aEQ+rRFJsFFEFJ2Qy2YrbPGKVCD5GPE7qPUk514BGXF46+ukc1exSesMgLMTJylzq+e49MKHOffsy7QXVnBiySsCEFWCaGPcJeou0uqv0O4vYOd6VGmbcRWzdyQ8fAR3b0fsbna5/9qE3a0RuztTDndGDA8LiomSjz1VZXDaYucw5nOvbvNLv/WAB36exRd+EHv+KXbGE4YVuGyRxdU1+iuL9Ptdqrxgd+cI54W0nYEIUWTx6kA9Rk5mWYwJ++CslGzde8SkTFh55jq9LGOwtcc0z/Fq0DpslY8jB+oQaWPIULeNsTkmex7mL5H1CubcFvnBiN2jmrx2YXuUgdgmYfUFHt+UM2dKEmYywU8fYeyQePUaPvUMbv4mcfcaUdo5A+D7Y8TO3CLnnn6RKy99DxvXnmd+7QJRd56SCC8GdYbaCxol2CQjzroknTni/jym3SNeWEf655iOPeWgZnDoGO5V7O+MODg4YG9nyqNd5avvHfBvPn+f1wfz3Pjjf5O/9J/9l/zoT/0dXvmRP8Ol57+f3b1dNhbn6LdjJIpJ45hOFlPXE/b3xlS1p9VuhWm/Rv0hhIZhgaM1ShrF3Dvw/F9++gu8/pk3ufrUCuvf9yxZK2V4b4tiWlIrDfkC8IpJOohzWOcCAyZymNYNTP8SUb+g7w/IDwbsD0vqAlQtcZxgIxt+v+d4KlAB4zzG1fjxNkKOXXqepJswvPkFotZFoqx3BsBvaRXTjLmVDc4//SJXX/oYF298iAs3PsTiuafobVzEpG3S7jJRe57KQWEzNO0Sd5eI+2tMhmPcWDFRBycxkqRo0iVafAa39ALTlRd55Sf/Fn/17/40n/iJP8HC8goiEMUxy+cuceNjP0TS6bO/eR+XT1GRQDPrpJSTCTs7RzgnZFkba5sWnsz2nIQNT7ab8TP/+G2+9NUhe2Nl//4jzi93OfeRp+n2e4x298nzPFRxKkGcwSZtjLWYOmqWuedhA1S2AUvPks5HdMojisGEwSAnrzy192HdrTXY8ESaeeKg3GXqGlPWaLFDYTeJ5i/Tmlsgv/cViFa/o7omoo/J3X9nHudqivEIdTX5dMhg+0FotalibESattl87zU233mHKIrprSxx4bmXsCZi/sJ1bLtHmv3uYqB3v/SrfOlf/X1cMaTdiomlxA332bxzj8HhmLWNRa48tUS3a2m3hDRxpGmL/pzwlVtT/p//1atIBEmnz8p8m6fPGf74n/sQT/3w84xv73DzM19guH9EGsdkqWVhdZ6FjRUkiTCtlLjfQzs5OreOWfwkRMvUt36RwWd/lje+dIu7uwVkHZZWFllebrO4mJGmShpDHCnGhkm+2EbY1ECm1KsbRFd+GK+rjO7sky1/kmzp+hkAv1PPu7/163ztZ/8+5AekqSERz/Rom8379xkNCpZX57j61DrdjtCKHO0sprW8wM/803s8ePMhc4sGE0XUYmn3esy1C/7Yn3ye6598jvGjATc/9QUOd/fDmtpOxsLyIt2lPnEqmJZgswKZy9DlZ7GLn4Soj7/zWca/8Qu8/sW3ubmZY5MuC6t9Vtba9PoxncyQREqUhG1TNrLEkSCJgQz8yhpy7qPQvkZxbwdpfZT22kf+0HWPvmNc8HfSWdy4xOrV59nffsj04AGYmChNabUTfFWxvzckLxztVhdjJNTfXvprPPXDP8XR7n2SaovL5+dotzM0yrDZBu+8cY9+qpx75TK91UWmewOGBwOc95RVjeY5ph4hboLJc0xdIjpA9QDSDnb5BsnyEh0zQg732dk9YJxXqArW2rD+TME2RNXjRUHNkk+mQ3S6E4gMa5dwh29RTmqS7rk/VPWtMwD+tuSKZZYvPsv+vVsU+w8hSkjSNu2WxdU1BwdH5IVSmJT00g9y+Yf+BquXnuLSKx9jPBpTDLdY3VghpkJsSuvC07z1pTeZo2D9pcvMra1R7h0wPpiiPiywlroMSgoqRCpUhcfUQ4RNSC0y/2GyxXnmkl1MPuJoP2cyralcmLSLbYIK2EZC5FjI04cFk1pPsaNttOWxay9Aucl05x5R50pT5D4D4HfUybpzLF15gb1Hd5jsb2INJHFC2mpTeeHR9j4uucRH/+x/yuL5ywB0+/Nceul7GY4mTHbusbDcp6qGWG9ZeuZDfOO1e9jRIRdeWGfuwhrTozGD3QOaavex/MhMxSuqPK4YY6ojNItg4Qbx+nn67QKOhuzvj5nkgV1trEEiIbJN2/DUVNdxmaaaIuM91OwTL11C6x3GD++Q9J/6QxE+OgPg7wTCTp/VZz5MVXtG23epqpJaIhBLunCeT/7N/5xrH/n48f2VoC62dv0lBoMpg627zC20QAtqVdaeeZmvf+0W1cPbXH3+AnMXN6iOphztH+J8s+a12T9s8MTqg752PUXrXSSJkbnnSFYus9hXGO9zdDDkaJRTObBRRBrFzPS3j6dnZtugEEwFMt1H/QHx2nXEHjF6dCeQW6OExyWizgD4h36SrM3qtReJO0sQdWitXKa9dpVXfvwv8ez3/9j7dGpOiu1r116EpMt4f5tut0Picg7391i89gKvffktiod3ufL8ORbOn6McjhkdDam8x/mg4IAGUc5IaGhgFVptIxGY7rNEG5eZnxfi4TaDnSOGU0ftgh4NkUWa1beh5BhEMwMow7ZRGR6hOiBZvoBt10y37yB2mSjtnmXB36mnrsLmJjEGG//OLktR7r76ee59/mfx5Q6DvW2GRU3v0oe481u/ybNrIz75l34Q9Ya7v/k6j965iYmUxArddkanG9HpGbJuQtRNsJ0U5nrIuZfxiz+EuIr6rV/i5s//Cm9/4wFHJbR7bc5vLNGfT2hlhiQ1QcbG0GTIShSFgS/fbaGr85hLL+KjdUb3JrTm/gjt1afPLOB34jHWYqLodx20C8L82gUk7bN95w1icqx6BnsPWb/xYd66M2H/nTd56qlzLF05h9ae4e4AVzuca3YxN50Oo2DVQFWhxQ5iR5jWBtHKDeaWUux0n+HugMPDgqIMb5Ikso3+tmlkkwOZolINjCJXI9MR5DuYTGitr1Ls3WIy8GT9c//BeYVnAPwDOnOr58m6C+zff5fEetJ6zNH+Fude+BAP7024/fXXuXx1kZWnNohNxGDnkDKM3DUrIQRDI/UmQqQGU+2jMoRsiWjlGr2VLq3yiNHuPsNxmEQ0VjBRdDLlJwLiG3fc6NM4MJVHJ7toqmTrF9D8LuOdI9L+pf+gvMIzAP4Bnt7KBdLeKgf330CNpWWUweZdejdeZHe/4t0vfo3zV+ZYv75BHKUc7B4wnU5P1fUUUR94MBK0R3y5j+o+PtsgXrlBf3mRjh6Sb28xOBozKRURQxonjZiThrjw9BqLZgoP75HpEeJzouVVTJQzvn8H2z6H/Q80/nkGwD9wEJ7H9lY5evAmRnOiJGZ8/ybLV59lr27xzue+wYWVDmvPbJB1OxxtH1Lk1fHixWZQ7jjCNJXD1lPwB2jWwS49TW9lkcRMyfd3GRxOmOYKYomi0LsWI5hm01QYdfWB6O0sRmO0nFCV+yTzc8RZxdHuNlFrHfsfQBr4DIB/CKe/fJ72/DkGhztouUc7sww2H7G0foU8XeYrn/0yKwsRF549T7vXZ3/rgGJSH5dVEIMxGuaPsRgPphigeoh2+piFp+isLdGXgvpgl+HhhEmhePEnXRPbDPabwKZxarFxinqP8RaZFujwPqarJMsrVIMJcevi73tMeAbAP6TTWdpgfv0ZRvtbFKNNWu2UwfZDeuuryOJTfPnXv8xqolx49iILS0sc7u4zHI0xUYT6WXklSL0hDS0rH+DlCG11sXPn6Kxs0JMJ/nCfwcGQceFw3hNHcWDwiMGYKHAvbYbHhv3MdYmWQ6J6is/3YF6IOtcRt4D8PlvBMwD+IZ6006e/8QyT/T2mR9u0uhmTrUe0ux06F27w+c/+Fh2vXHrhAnMbq4x2B4xHBVYliIDaIPVgICh6KUg5RatdJIuR+Ssky+t0ohHR8ID9wzHTPEz0RVGMjRLExmCTIN6JCVJxrsagaK1EZYmhxC9dpqxXiZP+GQA/UEXuVpf++nWG+9tUhw/JeinjnX1M2mLpxst8/rNfQ8oxV26ssXJujcHePpPBuNnPbE42BzTSxuI9UkyRagBphCw+RbqyynxcYoeHHO4OGBWe2hMG4OMYYyNcVWCMoHUZBJZ8yMAtBJ7i+hq5XiFNFn9f3fAZAL9DQDh37hqD/W2mhzv02m2Kw20qE3PupY/w1d98g3J7i8vPnWft/CrDwyNGR2OoDc4p6sOknEGwNiHCoMUYqXYC0WXpGvHKBebTEh0fcrAzYDxVaucx4kNyknWp66KZeXbMxB3FhHQ5WuxgzTomXkFMcgbAD6QlPP8cxeEO+XCPNGtRHe4wmUy58tHv5auv3mF88xFXn15h7eo5hpOC0d4QdYJrFnTPer00Iuimdmi5izFjzOIN7MazdLMp0WiH4X7BJK+ofKO3A6irmk0D4QpTgEExLG45pPcMatcwUfcMgB9IEGZtFi49Dxox2rtNmsT40YCj8T5Xv+cTvPbWfR689SbXn1rh/FNXqZ1nf/eAvK6bMk0QJZ4VrhGw3qHFIRJZ6F0jWblMv+1ojfc53DpgOKrRxtUaawJ9a1YXPN6xbImswLmLTA7bpP3zv29UhTMAfoedKMmY27hG7ZXh9j26rQidjDnY3+bK93ych/cH3P76W1x+apWNp84FMajdQ6jDsNMJlStILlkVTO2Q6ggvY7T/FMn6FXp9R1ZPOdrc43BUUTvXVKbDjr/InGwNivCom5AuL1CVUwZ37pDMXw0qXmcA/OAdYyPmN67hVdjbfI9OliB1zuHDB1z76Pdx57DinS98g4uX+lx49gqgHG0eoS78vKprxDolyNOJx1QlWu6B34P+Ocz6K/QXMnr1AYOdfXbHVQj9jAllGhsG3k1D67LeYKoh+tSzWL1HceeLFCNPURZoVZxsMzD22yJYnwHwOxaElv7GVUSFg813ieOIzFVsbd7nysvfy95YePuLX+D8csLFpy8QZQn7eweUZRFWWBwv9Q6oNKpQOkw1QPwEzZYw60/T25hnzgzIH+2F8VNXB+DFNlhCa3CGoJc4nRJNbpEsLpGd6xO13sO4t2F8i3J0Bx3epCy2mR7dxkzH+Lj7O1rJMwB+J4PQWOY3ruGwHD58ByuWzCpb929z/rkXmLg2r3/+VTYWWly4vk7canO4c4CbBikQEQ1xoYa+sRVC664agjtA2x3M8jXaa6vM2SH59i6H+2NKr0gUh05JM3oqBNVYnSpm/zZ+eD9Q/TOhXFDM3Ji0MyCO90jMACnuMj16ncnhPjZdwsbZGQC/G48Yy8LGNcSmlPv3EONJpGT79nssXb9Bma7w2m98jaW249zT66TdHqPtIUVRcbKseLag2wUgOgU/wdS7kHSR5Q+Rri6zaAbUO7vsHo6ZVhEREUbC0H3IhhvfWoNMS3SwDfv3kN3bRHv3YLyLuDGalJjFNsniMiaqKQ5eQ32PqDV/BsDvThAa5s9dJ50/x3D7LuIcc0nMvdvvsXj9aaS/zjd+44v0Y7j63BXa/Q77e3vk00nYFjoDIWELgSBBoSsf4at9NIZo8RnSlRXm4n1kZ4/t3QGTUsGmiAFrwvTdrDyjIsG7OyGuFKY55AWMB+hwH+oDnIyxvTnizgLFo5tE6QVMkp0B8LsShCJ0FtdJ5lY53LyJ9QWdNOLhe++xeG6DbO0qr/7mq0STPa4+e5H51VWGB2Omgzz8/LGgkp0tCmtiwim22sOnDll5gXT5Mr1kgBnuc7h1yGjqMcYG/qAJou3aaNWpCuo1KB/XgtQOqgpbKVIMYHKA2l0ka2NcQTFUkvnLZwD8bj6dhTWS/hpHD99DtaSbJTx6721aG08xf+FZXvvibxHnh1x5+SpzK2vkg5LxaIzzLuxFaVZb+IZTKKpIOUWKLcgEWXqZZP06y8mIdLDLwe4RRxNHJRaPBDX/yOKcO97L551Se4/32gDSY7zDVjVSTjGdEum1GG7ldJZffmwZ0RkAvwtPd2GNeP48+5u3sD5nqZOydesbZIsrREtX2bz7AIiJ0h5Zu8V0mlNMc7QBn2lWTIUNU4FRY4oxWu6iLbDzLxFvPEW/5+lMDtjZPGI09GGfhQQ5FDGm0UY8Ee6crdIw3jdhp0eo8L7CLvWp9h1x7yXMqYTkDIDftSBcobu4wWDrHr6csLLQZ+/Oe+w9uM/DewO+8Pn3+OLn3+a997YpSkOWpXgXEhPbLIUUCRsFcB5RweQ1ZrKFJgfo3NPYCx+hs5DSLbcYbO9yMKjJnUdMHMTejWl2OdNssZLQhXGBIBG4hYKpFRZalJUDrhOfUvM/A+B38WnPrdCa3+Dw0W1UlCiKGDy6zdFgwv6wZDzOSYxhc2/M9v6Y+X6LyCqR8VixGBP2F5tj+eEaW+T40T6SDKF7Ebv+YfoLQnu8xXh7j6Oxw2Ew1mKtwYjF+zoUonUm1xmiTrwSaTOX0olx7YjqYIFs5dkzAH5wQLhMe+k8h49us337HQ4Phjx4dMDB4ZR8WrDa91y9sERRVuwfjOn3exjjSWyo7xnrmSm8zXbw2dxBvoPKFtI9h1n9GL2FlG71iNHuAUcHU8pSsVGMieKwcVSDWKZXRfzJpK8RDbclEXapz+BRRWfj+48Hnc4A+AE4rbll2ksbDPe22NvZZ/ewIJ86VIVOq8VqX9hYSCgryzivmV9oE8VB4dVag20kVk+m7xSphcgdgbsPrXnMuY+Sra3RdztMd/YZDCumZYkaS2QTxIYRUk9YV3bSjovC1xbsYpvpJCWd+xi2KcecDaZ/gE45PuLg0V1uvf0Og6MBrqqo9u4R7b+GTDepiynTWtjYyFhZEKQuyVJDHIONBGsVa4MMcWQdNhWifky9uoG5+seR7Blk86tsf/rneP3Tv8XOXkHdSplfWmFxsU2rExFZRyvyxDFEEcRxRCsVoraQPL3KrtugvfC/pnv++TMAPgnH1xXTw222X/8sdz/zD+knQ3rzKUuLGYc7e+Ahtg0AI5rLEBsltoptG3wrQhdXia7+EbT/Mhy9wcGv/0+8+fNf5t6DA+pWn/5ih6WlHu12RBZDlCix9aRGSFuGJLG0LneZrK5Q5X+JpRf+1JkLfhKOGEvS7jN/6XmcKn3/DZbXenRevsJ4PEL3c4733DbLwWe76bX5TCqPHY/R6V3IamThWdqXnmVhrqbcfUh+MGI8KqicYCUmiuxxHhIeVvA2DMNHy/NU1TrtlVdA5AyATwwQRTBRhhl/gbnFFPvcj+Ndxvju2ydraw1NOhxWhanMyioOq2BdjhYPIVZk7irJhWss9CPYech4f8hgUlA7mv0s0siXzLZEeRK1JGuLFCNDMv8SJmkTnb00T1Kyskoxv0E1uUlSpdi5RSrjEbWIb9aAS6jneSVMyClhDwQOO/bY+gjKz6AU6Mon6X7sT/BsnKD/6ud47+1HjPdqdtTh6zn6kiIJiKvBG0obk+4dEekD8sN7dLtLZwB8ko6JLFLHPHrvHkn1D+l0W6AplfcYa/A+yC6oD/xBC7jaI9Y0pAaPOE+kOdz8EqoTdPnHaX/4z/B05In/5S/yztfvMtjbwztQOwe9CNPOqKKMiU9IB4pdSanLUZMjn50nxw0jTIc1w6Mpj37l65zbWKSYepIsIfahQyxI2IUnITc1CE41KDE0dT5fgjmYoP5VfAms/zG6L/8FrqcLaPIvePe37nC4u0NtHGrXSdop+WgMbc9wO6e3OKI8eAf1P3AGwCcKgDZi6nqIdBlN4O33avo9WE7AeWm6IUEaOOyi4ySZ8GE3HVgowDjFFBN8+UXUg13/E6TP/xg3kj5J51/wjd/8KtNxweFBRbdrSGzE+GiIccJCsY9zr1GOD84A+CQdm2Qk81epfcLy+RUe7Vccju7Q76VEFmJmch/NSlhCm84CRoSaMAyvPijvxx6iocff+RpajzEX/gTm2g9y8c8nxJ0W7/7WOzx8eAuAuaU2/XbEcFxQDA+IewUun5wB8ElzwtHSNXzUoW1GXHzu+9m7GePLB0hicM08MKph6RKN1nkjK+gl0Li0sZLqHKIGU0+Ji7dxrsZc/AlaF3+AS3+mT9r7ReTXv8jm9iajAwMXlpifTxntOdrZkPHWm2dlmCftJP1lBg9uMnnwOioRrZUXKKuKlCnWNvMjak4E+5tIEJFA52ok4lQFNc3+4tojdYWOdpF6D7I2ZuEGnbULpKZm+PAOo4MR45FDrSFJe3R7sHdQnwHwiXPDUYIkHXbf+yLlYIvKJOTRMn58RGKrIH5pDd6HgSSRpposCmpn3CsEwUmEDTvlEYnwteJHB9jqIaYdoQvP0V2/QC+Zku/tMTioGE09IjDXazM2K2cAfBJPNr9OXSmju19D8x1iazgoWhwcTYmjUIAWCa62EQkOcr4N1UpVG3ccyAgm6lB7waQdRGN0tAtugO10MXMv0rn0YRZbMD24zehoSO5TqiInW336DIBPZCRoDN31axzs7TB+9BamLIhjx6SwbO9NKQpHZMEYRUzDotYQCAbg0ewpNkStRaqipsoLvPOYqEtZGnS4g1S7SKeFzt2ge/FDzK+vMjnaY3iYk3rH/LXvO0tCntQTt3pc/4m/TTGZcvjWr2HqffqxYDPY2a+58+CIVlQz102Za0d0WjFZZkmSmCgK62l9EhP7Dlo7yDpoNcC5iFo76GSA3N9C5JfgRoL2/ihzH/0rfLh/Bf8P/gs6xrF8/aNnAHyST39xlZf+9P+WN3+hx97X/y2aH5EBK3PCIOqyt1ewuTmhLEsUh7WGTmpot4Qkg04Ws7QhZIklTTztOCEtPHU5xFYFaUdolfeZ55fR6wscDZZ57dO/SDXcInnuh1m89tEzOtbZgTKfcPfLv8ytz/xjxls3EcmJTIQhovBK7gyuNlRFTVmWVHVNXde4oiTpten3FxHxeBx1NaEa7BJrRbsXM9+N6c+1qI1w6/aIvc0JV65d5Af+9n/BuQ/90TMAnp2Tc3Dvbe5/43/h8N0vM3r0LsXogKqagBHEhAzYeoPYUKiu1WDEYG2EiWPqKseVOVqVOB9Wg6UiqEBV5UxypTN/nhd/8q9z44/+bUyUnAHw7HzzKYYHDLbvc/jgHY42byJaM9zbZri3HYgxvqI42qQuS3zomyAoVmu0ynFKU8IJo5nGRpi0TW9pnasf+6Nc/uG/TNyaCwnRGQDPzr/rqHrUK2U+pBgNEDH4uuTw0W2K8dFJZi1CMTpg7/brjd50kPFwqsytXWLx/NMsnL/G/KUbiJysOfv/A188Bbfb5Kc+AAAAAElFTkSuQmCC" alt="Chave de ativação" style="width:110px;height:auto;display:block;margin:0 auto">
<h1>Seu app de corridas,<br><b>com a sua marca</b></h1>
<p>Saia das plataformas que ficam com o seu lucro. Ative o sistema,
cadastre-se como motorista e comece a receber corridas direto no seu celular.</p>
</div>
<div class="wrap">
<h2>O que o sistema tem</h2>
<div class="grid">
<div class="card"><div class="ico">🗺️</div><h3>Mapa em tempo real</h3>
<p>Passageiro pede, você vê no mapa onde ele está, a rota, a distância e o valor estimado antes de aceitar.</p></div>
<div class="card"><div class="ico">💳</div><h3>Pagamento online seguro</h3>
<p>Pix e cartão pelo Mercado Pago, com confirmação automática no app. Também aceita Pix próprio, dinheiro e maquininha.</p></div>
<div class="card"><div class="ico">🪪</div><h3>Cadastro verificado</h3>
<p>Registro com leitura oficial do QR Code da CNH e do CRLV. Nome, foto e dados do carro vêm do documento.</p></div>
<div class="card"><div class="ico">🔔</div><h3>Aviso de corrida nova</h3>
<p>Notificação no celular quando chega corrida e quando o pagamento confirma. Você não perde corrida.</p></div>
<div class="card"><div class="ico">👥</div><h3>Equipe de motoristas</h3>
<p>Convide outros motoristas, cada um com seu cadastro, e acompanhe o faturamento da equipe.</p></div>
<div class="card"><div class="ico">📊</div><h3>Financeiro e relatórios</h3>
<p>Quanto você fez no dia, na semana e no mês, taxas separadas e relatório pronto pra declarar.</p></div>
<div class="card"><div class="ico">💬</div><h3>WhatsApp com o passageiro</h3>
<p>Depois que você aceita, botão direto pro WhatsApp do passageiro — e ele fala com você também.</p></div>
<div class="card"><div class="ico">📱</div><h3>Instala como aplicativo</h3>
<p>Funciona no celular como app, com ícone na tela inicial. Passageiro e motorista separados, cada um no seu painel.</p></div>
</div>

<h2>Como funciona a ativação</h2>
<div class="passo"><div class="n">1</div><div><h3>Compre aqui nesta página</h3>
<p>Preencha nome e WhatsApp e pague pelo Mercado Pago, no Pix ou cartão.</p></div></div>
<div class="passo"><div class="n">2</div><div><h3>Receba sua chave na hora</h3>
<p>Assim que o pagamento aprova, a chave de ativação aparece aqui nesta tela. Não saia dela.</p></div></div>
<div class="passo"><div class="n">3</div><div><h3>Cole a chave no registro</h3>
<p>No registro do motorista, cole a chave, envie CNH e CRLV e pronto: você já está trabalhando.</p></div></div>

<div class="compra">
<img src="data:image/png;base64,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" alt="Chave de ativação" style="width:64px;height:auto;display:block;margin:0 auto">
<div class="preco" id="preco">R$ 0,50</div>
<p class="unico">pagamento único · sem mensalidade da ativação</p>
<ul>
<li>Chave gerada na hora que o pagamento aprova</li>
<li>Sem validade — pagou uma vez, é sua</li>
<li>Pode usar quantas vezes quiser no registro</li>
<li>Pagamento seguro via Mercado Pago</li>
</ul>
<input id="nome" placeholder="Seu nome">
<input id="whatsapp" placeholder="WhatsApp com DDD" inputmode="tel">
<button id="btn" onclick="comprar()">Comprar ativação</button>
<div id="chaveBox" style="display:none">
<div class="chave" id="chave"></div>
<button onclick="copiar()">Copiar chave</button>
<p class="unico" style="margin-top:12px">Guarde essa chave. Depois é só colar ela no
<a href="/motorista/registro">registro do motorista</a>.</p></div>
<p id="msg"></p>
</div>
<p class="rodape">Ativação do app de corridas do motorista.<br>
Pagamento processado pelo Mercado Pago.</p>
</div>
<script>
const $=id=>document.getElementById(id);
let compra=new URLSearchParams(location.search).get("compra")||"";
async function comprar(){
  $("btn").disabled=true;$("msg").textContent="Abrindo pagamento…";
  try{
    const r=await(await fetch("/api/ativacao/comprar",{method:"POST",
      headers:{"Content-Type":"application/json"},
      body:JSON.stringify({nome:$("nome").value,whatsapp:$("whatsapp").value})})).json();
    if(!r.ok){$("msg").textContent="❌ "+(r.erro||"Erro.");$("btn").disabled=false;return;}
    compra=r.compra_id;
    window.open(r.link,"_blank");
    $("msg").textContent="Pague na aba que abriu e volte pra cá — não saia desta tela. Assim que aprovar, sua chave aparece aqui sozinha.";
    vigiar();
  }catch(e){$("msg").textContent="❌ Sem conexão. Tente de novo.";$("btn").disabled=false;}
}
async function vigiar(){
  if(!compra)return;
  try{
    const r=await(await fetch("/api/ativacao/status/"+compra)).json();
    if(r.status==="approved"&&r.chave){
      $("chave").textContent=r.chave;$("chaveBox").style.display="block";
      $("msg").textContent="✅ Pagamento aprovado! Sua chave de ativação está acima.";
      $("btn").style.display="none";return;
    }
  }catch(e){}
  setTimeout(vigiar,4000);
}
function copiar(){navigator.clipboard&&navigator.clipboard.writeText($("chave").textContent);
  $("msg").textContent="✅ Chave copiada.";}
if(compra){$("msg").textContent="Conferindo seu pagamento… não saia desta tela.";vigiar();}
</script></body></html>"""


@app.route("/api/motorista/registro", methods=["POST"])
def api_motorista_registro():
    form = request.form
    convite_token = str(form.get("convite") or request.args.get("convite") or "").strip()
    principal_id, comissao = "", 0.0
    convite_doc = None
    if convite_token:
        for doc in _docs_motoristas():
            for conv in doc.get("convites") or []:
                if conv.get("token") == convite_token and not conv.get("usado_por"):
                    convite_doc, principal_id = conv, doc["id"]
                    comissao = float(conv.get("comissao_percentual") or 0)
        if not convite_doc:
            return jsonify({"ok": False, "erro": "Link de convite inválido ou já usado. Peça outro link ao motorista principal."}), 400
        if len(_contratados_de(principal_id)) >= LIMITE_CONTRATADOS:
            return jsonify({"ok": False, "erro": f"O motorista principal já tem {LIMITE_CONTRATADOS} motoristas contratados (limite)."}), 400
        cfg = load_config(principal_id)  # herda Google/Cloudinary do principal
        cfg = _copia({k: v for k, v in cfg.items() if not k.startswith("_")})
        cfg["pix"] = {"chave": "", "nome": "", "cidade": "", "ativo": False}
        cfg["mercadopago"] = _copia(DEFAULT_CONFIG["mercadopago"])
        cfg["alertas_motorista"] = []
        novo_id = "m" + secrets.token_hex(6)
    else:
        cfg = load_config(MOTORISTA_PRINCIPAL_ID)
        if motorista_registrado(cfg):
            return jsonify({"ok": False, "erro": "Motorista já registrado. Faça login ou use o link de convite do motorista principal."}), 409
        novo_id = MOTORISTA_PRINCIPAL_ID
    if not convite_token and not _chave_ativacao_valida(form.get("chave_ativacao")):
        return jsonify({"ok": False, "erro": "Chave de ativação inválida. Compre sua ativação e cole a chave aqui."}), 400
    nome = str(form.get("nome") or "").strip()
    whatsapp = re.sub(r"\D", "", str(form.get("whatsapp") or ""))
    cpf = re.sub(r"\D", "", str(form.get("cpf") or ""))
    senha = str(form.get("senha") or "")
    confirmar = str(form.get("confirmar_senha") or "")
    modelo = str(form.get("modelo") or "").strip()
    placa = str(form.get("placa") or "").strip().upper()
    cor = str(form.get("cor") or "").strip()
    ano = str(form.get("ano") or "").strip()
    if not nome or len(whatsapp) < 10:
        return jsonify({"ok": False, "erro": "Preencha seu nome e WhatsApp com DDD."}), 400
    if len(cpf) != 11 or not _cpf_valido(cpf):
        return jsonify({"ok": False, "erro": "CPF inválido. Confira os dígitos: o login é com CPF e senha."}), 400
    if len(senha) < 6:
        return jsonify({"ok": False, "erro": "Senha com pelo menos 6 caracteres."}), 400
    if senha != confirmar:
        return jsonify({"ok": False, "erro": "As senhas não conferem."}), 400
    if not modelo or not placa or not cor:
        return jsonify({"ok": False, "erro": "Preencha modelo, placa e cor do carro."}), 400
    for doc in _docs_motoristas():
        outro = doc.get("config") or {}
        if re.sub(r"\D", "", str((outro.get("motorista") or {}).get("cpf") or "")) == cpf \
                and (outro.get("motorista") or {}).get("senha_hash"):
            return jsonify({"ok": False, "erro": "Este CPF já tem cadastro. Faça login."}), 409
        if _placa_norm((outro.get("veiculo") or {}).get("placa")) == _placa_norm(placa) \
                and (outro.get("motorista") or {}).get("senha_hash") and doc["id"] != novo_id:
            return jsonify({"ok": False, "erro": "Esta placa já está cadastrada para outro motorista."}), 409
    foto_nome = foto_url = perfil_nome = perfil_url = ""
    for campo, nome_local in (("foto_veiculo", f"foto-veiculo-{novo_id}.jpg"),
                              ("foto_perfil", f"foto-perfil-{novo_id}.jpg")):
        arquivo = request.files.get(campo)
        if arquivo and arquivo.filename:
            try:
                url, local, _onde, _erro_cl = salvar_imagem(cfg, arquivo, nome_local)
            except ValueError as exc:
                return jsonify({"ok": False, "erro": str(exc)}), 422
            if campo == "foto_veiculo":
                foto_url, foto_nome = url, local
            else:
                perfil_url, perfil_nome = url, local
    foto_vio = str(form.get("foto_vio") or "")
    if not perfil_nome and foto_vio.startswith("data:") and ";base64," in foto_vio:
        try:
            import base64 as _b64v
            import io as _iov
            bruto = _b64v.b64decode(foto_vio.split(";base64,", 1)[1])
            if 0 < len(bruto) <= 5_000_000:
                class _ArqVio:
                    filename = "foto-perfil-vio.jpg"
                    def __init__(self, dados):
                        self._buf = _iov.BytesIO(dados)
                    def read(self, *a):
                        return self._buf.read(*a)
                    def seek(self, *a):
                        return self._buf.seek(*a)
                perfil_url, perfil_nome, _o, _e = salvar_imagem(
                    cfg, _ArqVio(bruto), f"foto-perfil-{novo_id}.jpg")
        except Exception:
            pass
    def _vio_form(campo):
        try:
            v = json.loads(str(form.get(campo) or "{}"))
            return v if isinstance(v, dict) else {}
        except Exception:
            return {}
    cfg["motorista"] = {"nome": nome, "whatsapp": whatsapp, "cpf": cpf,
                        "senha_hash": hash_senha(senha), "foto_veiculo": foto_nome,
                        "foto_veiculo_url": foto_url, "foto_perfil": perfil_nome,
                        "foto_perfil_url": perfil_url,
                        "documento_vio_cnh": _vio_form("vio_cnh")}
    cfg["whatsapp"] = whatsapp
    cfg["veiculo"] = {"modelo": modelo, "placa": placa, "cor": cor, "ano": ano,
                      "documento_vio_crlv": _vio_form("vio_crlv")}
    cfg["_motorista_id"] = novo_id
    _salvar_doc_motorista({"id": novo_id, "principal_id": principal_id,
                           "comissao_percentual": comissao, "convites": [],
                           "config": {k: v for k, v in cfg.items()
                                      if not k.startswith("_")}})
    if novo_id == MOTORISTA_PRINCIPAL_ID:
        save_config(cfg)
    if convite_doc is not None:
        dono = _doc_motorista(principal_id)
        for conv in dono.get("convites") or []:
            if conv.get("token") == convite_token:
                conv["usado_por"] = novo_id
                conv["usado_em"] = iso(agora())
        _salvar_doc_motorista(dono)
    session.permanent = True
    session["motorista"] = cpf
    session["motorista_id"] = novo_id
    return jsonify({"ok": True, "redirect": "/motorista_admin",
                    "placa_rota": _placa_norm(placa)})


@app.route("/api/motorista/login", methods=["POST"])
def api_motorista_login():
    dados = request.get_json(force=True, silent=True) or {}
    cpf = re.sub(r"\D", "", str(dados.get("cpf") or ""))
    whatsapp = re.sub(r"\D", "", str(dados.get("whatsapp") or ""))
    senha = str(dados.get("senha") or "")
    for doc in _docs_motoristas():
        motorista = (doc.get("config") or {}).get("motorista") or {}
        if not motorista.get("senha_hash"):
            continue
        cpf_salvo = re.sub(r"\D", "", str(motorista.get("cpf") or ""))
        identidade_ok = (cpf == cpf_salvo) if cpf_salvo else \
            whatsapp == re.sub(r"\D", "", str(motorista.get("whatsapp") or ""))
        if identidade_ok and conferir_senha(senha, motorista.get("senha_hash", "")):
            session.permanent = True
            session["motorista"] = cpf_salvo or whatsapp
            session["motorista_id"] = doc["id"]
            gerar_cobrancas_diarias()
            return jsonify({"ok": True, "redirect": "/motorista_admin"})
    return jsonify({"ok": False, "erro": "CPF ou senha não conferem."}), 401


@app.route("/api/motorista/logout", methods=["POST"])
def api_motorista_logout():
    session.pop("motorista", None)
    session.pop("motorista_id", None)
    return jsonify({"ok": True, "redirect": "/motorista/login"})


def _servir_foto_local(nome: str, pasta: str = ""):
    if not nome or Path(nome).name != nome:
        return Response("sem foto", status=404)
    caminho = (UPLOADS_DIR / pasta / nome) if pasta else (UPLOADS_DIR / nome)
    if not caminho.exists():
        return Response("sem foto", status=404)
    return Response(caminho.read_bytes(), mimetype="image/jpeg",
                    headers={"Cache-Control": "no-cache"})


@app.route("/foto-veiculo")
def foto_veiculo():
    placa = request.args.get("placa") or ""
    doc = _motorista_por_placa(placa) if placa else None
    cfg = load_config(doc["id"]) if doc else load_config()
    url = (cfg.get("motorista") or {}).get("foto_veiculo_url") or ""
    if url:
        return redirect(url)
    return _servir_foto_local((cfg.get("motorista") or {}).get("foto_veiculo") or "")


@app.route("/foto-perfil-motorista")
def foto_perfil_motorista():
    placa = request.args.get("placa") or ""
    doc = _motorista_por_placa(placa) if placa else None
    cfg = load_config(doc["id"]) if doc else load_config()
    url = (cfg.get("motorista") or {}).get("foto_perfil_url") or ""
    if url:
        return redirect(url)
    return _servir_foto_local((cfg.get("motorista") or {}).get("foto_perfil") or "")


@app.route("/foto-perfil-passageiro/<telefone>")
def foto_perfil_passageiro(telefone):
    digitos = re.sub(r"\D", "", telefone or "")
    # URL do Cloudinary salva no Mongo manda: arquivo local some ao
    # trocar zip/redeploy, a URL não.
    url = str(buscar_passageiro(digitos).get("foto_perfil_url") or "")
    if url.startswith("https://res.cloudinary.com/"):
        return redirect(url)
    return _servir_foto_local(f"passageiro-{digitos}.jpg", "perfis")


@app.route("/api/alertas/cloudinary", methods=["POST"])
def api_alerta_cloudinary():
    """Cadastro prossegue sem Cloudinary, mas o motorista é alertado."""
    cfg = load_config()
    if cloudinary_config(cfg).get("ativo"):
        return jsonify({"ok": True, "alerta": False})
    dados = request.get_json(force=True, silent=True) or {}
    contexto = str(dados.get("contexto") or "documento").strip().lower()
    if contexto not in ("documento", "video"):
        contexto = "documento"
    mensagem = (
        "Passageiro concluiu o cadastro com documento pendente: configure "
        "o Cloudinary para receber frente e verso com segurança. Documento "
        "não foi enviado por WhatsApp."
        if contexto == "documento" else
        "Entrega/cadastro sem Cloudinary configurado: configure o "
        "Cloudinary para receber vídeo/documento no painel.")
    registrar_alerta_motorista("cloudinary_nao_configurado", mensagem,
                               contexto=contexto)
    return jsonify({"ok": True, "alerta": True})


@app.route("/api/cloudinary/uso", methods=["POST"])
def api_cloudinary_uso():
    """Conta um upload direto ao Cloudinary (contador interno estimado)."""
    cfg = load_config()
    dados = request.get_json(force=True, silent=True) or {}
    tipo = str(dados.get("tipo") or "").strip().lower()
    url = str(dados.get("url") or "").strip()
    if tipo not in TIPOS_CONSUMO_CLOUDINARY:
        return jsonify({"ok": False, "erro": "Tipo de upload inválido."}), 400
    erro = validar_url_cloudinary(url, cfg)
    if erro:
        return jsonify({"ok": False, "erro": erro}), 400
    registrar_consumo_cloudinary(tipo, dados.get("bytes") or 0)
    return jsonify({"ok": True})


@app.errorhandler(BancoIndisponivel)
def _erro_banco(exc):
    if request.path.startswith("/api/"):
        return jsonify({"ok": False, "erro": str(exc)}), 503
    return (f"<h1>Banco de dados indisponível</h1><p>{html_lib.escape(str(exc))}</p>",
            503)



# ---------- LOGS DO APP (card no painel do motorista) ----------
# Erro 500 do app fica SALVO (Mongo coleção app_logs, ou arquivo local sem
# Mongo) e aparece no card "Logs do app", depois de Dados do veículo.
# Com RENDER_API_KEY (ou RENDER_API) no ambiente, o card também puxa os
# logs do serviço no Render. A chave nunca sai do servidor.
LOGS_LOCAL_PATH = Path(os.getenv("LOGS_LOCAL_PATH", BASE_DIR / "logs_app_local.json"))


def _salvar_log_app(nivel: str, mensagem: str, detalhe: str = "") -> None:
    """Salva um erro do app. Nunca quebra a requisição por causa do log."""
    try:
        doc = {
            "id": uuid.uuid4().hex,
            "criado_em": datetime.now(timezone.utc).isoformat(),
            "nivel": str(nivel or "erro")[:20],
            "mensagem": str(mensagem or "")[:500],
            "detalhe": str(detalhe or "")[:4000],
        }
        col = _colecao_nome("app_logs")
        if col is not None:
            col.insert_one(doc)
            return
        lista = _json_local_lista(LOGS_LOCAL_PATH)
        lista.append(doc)
        LOGS_LOCAL_PATH.write_text(
            json.dumps(lista[-200:], ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass


def _listar_logs_app(limite: int = 50) -> list:
    try:
        col = _colecao_nome("app_logs")
        if col is not None:
            docs = list(col.find({}, {"_id": 0}).sort("criado_em", -1)
                        .limit(limite))
            return docs
        return list(reversed(_json_local_lista(LOGS_LOCAL_PATH)[-limite:]))
    except Exception:
        return []


def _logs_render(limite: int = 50) -> tuple:
    """Logs do serviço no Render via RENDER_API_KEY/RENDER_API do ambiente.

    Retorna (linhas, erro). Sem chave no ambiente: ([], aviso). A chave
    nunca é devolvida nem registrada.
    """
    chave = (os.getenv("RENDER_API_KEY") or os.getenv("RENDER_API") or "").strip()
    if not chave:
        return [], "RENDER_API_KEY não está no ambiente do Render."
    cabecalhos = {"Authorization": f"Bearer {chave}",
                  "Accept": "application/json"}

    def _get(url):
        req = urllib.request.Request(url, headers=cabecalhos)
        with urllib.request.urlopen(req, timeout=8) as resp:
            return json.loads(resp.read().decode("utf-8"))

    try:
        servico_id = (os.getenv("RENDER_SERVICE_ID") or "").strip()
        dono_id = (os.getenv("RENDER_OWNER_ID") or "").strip()
        if not servico_id or not dono_id:
            servicos = _get("https://api.render.com/v1/services?limit=100")
            escolhido = None
            for item in servicos if isinstance(servicos, list) else []:
                svc = item.get("service") or item
                if "corridas" in str(svc.get("name") or "").lower():
                    escolhido = svc
                    break
            if escolhido is None and servicos:
                escolhido = servicos[0].get("service") or servicos[0]
            if not escolhido:
                return [], "Nenhum serviço encontrado na conta do Render."
            servico_id = servico_id or str(escolhido.get("id") or "")
            dono_id = dono_id or str(escolhido.get("ownerId") or "")
        params = urllib.parse.urlencode({
            "ownerId": dono_id, "resource": servico_id,
            "limit": limite, "direction": "backward"})
        dados = _get(f"https://api.render.com/v1/logs?{params}")
        linhas = []
        for log in dados.get("logs") or []:
            linhas.append({
                "criado_em": log.get("timestamp") or "",
                "mensagem": str(log.get("message") or "")[:500],
            })
        return linhas, ""
    except Exception as exc:
        return [], f"Não consegui puxar os logs do Render: {type(exc).__name__}"


@app.errorhandler(500)
def _erro_500_salvar_log(exc):
    """Erro interno: salva no log do app e responde 500 como antes."""
    import traceback
    original = getattr(exc, "original_exception", None) or exc
    try:
        detalhe = "".join(traceback.format_exception(
            type(original), original, original.__traceback__))
    except Exception:
        detalhe = str(original)
    _salvar_log_app("erro", f"{request.method} {request.path} — {original}",
                    detalhe)
    if request.path.startswith("/api/"):
        return jsonify({"ok": False, "erro": "Erro interno do servidor."}), 500
    return ("<h1>Erro interno do servidor</h1>", 500)


# Só interessa no card: rota de pagamento e erro grave.
_TERMOS_PAGAMENTO = ("mercadopago", "mercado-pago", "checkout", "pagamento",
                     "/pix", "preference", "webhook")
_TERMOS_ERRO_GRAVE = ("error", "erro", "exception", "traceback", "critical",
                      "fatal", " 500", "status=500", "internal server")


def _log_pagamento_ou_grave(texto: str) -> bool:
    t = str(texto or "").lower()
    return (any(x in t for x in _TERMOS_PAGAMENTO)
            or any(x in t for x in _TERMOS_ERRO_GRAVE))


@app.route("/api/admin/logs")
@proteger_admin
def api_admin_logs():
    """Card Logs do app: só rota de pagamento e erro grave.

    Erro salvo é 500 (grave), então entra todo. Log do Render só entra
    se for de pagamento (mercadopago/checkout/pagamento/pix/webhook)
    ou erro grave (error/exception/traceback/500).
    """
    render, render_erro = _logs_render()
    render = [l for l in render
              if _log_pagamento_ou_grave(l.get("mensagem"))]
    return jsonify({"ok": True, "logs": _listar_logs_app(),
                    "render": render, "render_erro": render_erro})


@app.route("/api/admin/logs/arquivo")
@proteger_admin
def api_admin_logs_arquivo():
    """Arquivo .txt do log (pagamento + erro grave) para mandar para a IA
    resolver. Baixa direto no aparelho."""
    render, render_erro = _logs_render()
    render = [l for l in render
              if _log_pagamento_ou_grave(l.get("mensagem"))]
    linhas = [
        "LOG DO APP CORRIDAS — rotas de pagamento e erros graves",
        f"Gerado em: {datetime.now(timezone.utc).isoformat()}",
        "",
        "== ERROS SALVOS DO APP (500) ==",
    ]
    logs = _listar_logs_app()
    if logs:
        for log in logs:
            linhas.append(f"[{log.get('criado_em')}] {log.get('mensagem')}")
            if log.get("detalhe"):
                linhas.append(str(log["detalhe"]))
            linhas.append("-" * 60)
    else:
        linhas.append("Nenhum erro salvo.")
    linhas += ["", "== LOGS DO RENDER (pagamento / erro grave) =="]
    if render:
        for log in render:
            linhas.append(f"[{log.get('criado_em')}] {log.get('mensagem')}")
    else:
        linhas.append(render_erro or "Sem logs do Render.")
    conteudo = "\n".join(linhas)
    nome = "log-corridas-" + datetime.now(timezone.utc).strftime(
        "%Y-%m-%d-%H%M") + ".txt"
    return Response(
        conteudo, mimetype="text/plain; charset=utf-8",
        headers={"Content-Disposition": f'attachment; filename="{nome}"'})


@app.route("/api/status-banco")
def api_status_banco():
    """Conferência rápida (sem segredo): onde os dados estão salvando."""
    info = banco_info()
    return jsonify({"ok": info["tipo"] != "erro", **info})


@app.route("/api/passageiro/registro", methods=["POST"])
def api_passageiro_registro():
    """Registra OU reconhece: mesmo telefone puxa o cadastro salvo
    (nome, foto, documento, pagamento) sem criar outro documento."""
    dados = request.get_json(force=True, silent=True) or {}
    nome = str(dados.get("nome") or "").strip()
    telefone = normalizar_telefone(dados.get("telefone"))
    if not nome or len(telefone) < 10:
        return jsonify({"ok": False,
                        "erro": "Preencha nome e WhatsApp com DDD."}), 400
    existente = buscar_passageiro(telefone)
    documento = dados.get("documento") if isinstance(
        dados.get("documento"), dict) else None
    frente = str(dados.get("documento_frente_url") or "").strip()
    verso = str(dados.get("documento_verso_url") or "").strip()
    if frente and verso:
        cfg = load_config()
        for url_doc in (frente, verso):
            erro_doc = validar_url_cloudinary(url_doc, cfg)
            if erro_doc:
                return jsonify({"ok": False,
                                "erro": "Documento inválido: " + erro_doc}), 400
        documento = {"frente_url": frente, "verso_url": verso,
                     "enviado_em": iso(agora())}
    foto = str(dados.get("foto_perfil_url") or "").strip()
    if foto and not _foto_url_aceita(foto):
        foto = ""
    salvo = salvar_passageiro(
        nome, telefone, documento, foto,
        str(dados.get("pagamento") or dados.get("pagamento_preferido")
            or "").strip())
    return jsonify({"ok": True, "banco": banco_info()["tipo"],
                    "reconhecido": bool(existente),
                    "nome_anterior": existente.get("nome") or "",
                    **_perfil_passageiro_publico(salvo)})


@app.route("/api/passageiro/excluir-conta", methods=["POST"])
def api_passageiro_excluir_conta():
    """Excluir conta: apaga o cadastro do passageiro (nome, foto,
    documento, pagamento preferido) do servidor. As corridas já feitas
    ficam no relatório do motorista."""
    dados = request.get_json(force=True, silent=True) or {}
    telefone = normalizar_telefone(dados.get("telefone"))
    if len(telefone) < 10:
        return jsonify({"ok": False, "erro": "Informe o WhatsApp."}), 400
    col = _colecao_nome("passageiros")
    if col is not None:
        col.delete_many({"telefone": {"$in": [telefone, "55" + telefone]}})
    else:
        with _lock:
            itens = [a for a in _json_local_lista(PASSAGEIROS_LOCAL_PATH)
                     if normalizar_telefone(a.get("telefone")) != telefone]
            _salvar_json_local_lista(PASSAGEIROS_LOCAL_PATH, itens)
    return jsonify({"ok": True, "excluido": True})


@app.route("/api/passageiro/perfil")
def api_passageiro_perfil():
    """Reconhece pelo WhatsApp e devolve o cadastro salvo no servidor
    (Mongo): nome, foto, pagamento preferido e se o documento já está
    salvo — trocar de aparelho/desconectar não perde nada."""
    telefone = normalizar_telefone(request.args.get("telefone"))
    if len(telefone) < 10:
        return jsonify({"ok": False, "erro": "Informe o WhatsApp."}), 400
    salvo = buscar_passageiro(telefone)
    return jsonify({"ok": True, **_perfil_passageiro_publico(salvo)})


@app.route("/api/passageiro/foto-perfil", methods=["POST"])
def api_passageiro_foto_perfil():
    """Foto de perfil do passageiro: Cloudinary se configurado, senão
    arquivo local no servidor (com aviso). Nunca por WhatsApp."""
    cfg = load_config()
    telefone = normalizar_telefone(request.form.get("telefone"))
    arquivo = request.files.get("foto_perfil")
    if len(telefone) < 10 or not arquivo or not arquivo.filename:
        return jsonify({"ok": False, "erro": "Envie a foto com seu WhatsApp."}), 400
    try:
        url, local, onde, erro_cl = salvar_imagem(
            cfg, arquivo, f"passageiro-{telefone}.jpg", "perfis")
    except ValueError as exc:
        return jsonify({"ok": False, "erro": str(exc)}), 422
    foto_url = url or f"/foto-perfil-passageiro/{telefone}?v={int(time.time())}"
    salvar_passageiro(str(request.form.get("nome") or ""), telefone, None, foto_url)
    return jsonify({"ok": True, "foto_perfil_url": foto_url, "onde": onde,
                    "aviso": "" if onde == "cloudinary" else
                    (erro_cl + " Foto salva no servidor por enquanto.")})


@app.route("/api/config")
def api_config():
    placa = request.args.get("placa") or ""
    doc = _motorista_por_placa(placa) if placa else None
    if placa and not doc:
        return jsonify({"ok": False, "erro": "Motorista não encontrado nesta placa."}), 404
    cfg = load_config(doc["id"]) if doc else load_config(MOTORISTA_PRINCIPAL_ID)
    return jsonify(config_publica(cfg))


@app.route("/api/motoristas")
def api_motoristas():
    """Motoristas para o passageiro selecionar (lista estilo 99)."""
    lista = []
    for doc in _docs_motoristas():
        cfg = load_config(doc["id"])
        veiculo = cfg.get("veiculo") or {}
        lista.append({
            "nome": (cfg.get("motorista") or {}).get("nome", ""),
            "modelo": veiculo.get("modelo", ""), "cor": veiculo.get("cor", ""),
            "placa": veiculo.get("placa", ""),
            "taxa_base": cfg["taxa_base"], "preco_km": cfg["preco_km"],
            "avaliacao": resumo_avaliacoes(doc["id"]),
            "foto_perfil": _url_foto_motorista(cfg, "foto_perfil_url", "foto_perfil", "/foto-perfil-motorista"),
            "online": bool(doc.get("online_em_ts")
                           and time.time() - float(doc["online_em_ts"]) < 120),
        })
    lista.sort(key=lambda m: (not m["online"], m["taxa_base"] + m["preco_km"]))
    return jsonify({"motoristas": lista})


@app.route("/api/rota", methods=["POST"])
def api_rota():
    dados = request.get_json(force=True, silent=True) or {}
    pontos = dados.get("pontos") or []
    if len(pontos) < 2 or len(pontos) > 6:
        return jsonify({"ok": False, "erro": "Informe embarque e destino (máx. 4 paradas)."}), 400
    doc = _motorista_por_placa(str(dados.get("placa") or ""))
    resultado = calcular_rota(pontos, load_config(doc["id"]) if doc
                              else load_config(MOTORISTA_PRINCIPAL_ID))
    return jsonify(resultado), (200 if resultado["ok"] else 422)


@app.route("/api/corridas", methods=["POST"])
def api_criar_corrida():
    _placa_req = str((request.form.get("placa") if request.form else "") or "")
    cfg = load_config(MOTORISTA_PRINCIPAL_ID)
    if request.files or request.form:
        dados = dict(request.form)
        for chave in ("paradas", "paradas_detalhes", "pontos", "cloudinary_uploads"):
            try:
                dados[chave] = json.loads(dados.get(chave) or "[]")
            except (json.JSONDecodeError, TypeError):
                dados[chave] = []
    else:
        dados = request.get_json(force=True, silent=True) or {}
    _doc_corrida = _motorista_por_placa(str(dados.get("placa") or _placa_req or ""))
    if str(dados.get("placa") or _placa_req or "").strip() and not _doc_corrida:
        return jsonify({"ok": False, "erro": "Motorista não encontrado nesta placa."}), 404
    if _doc_corrida:
        cfg = load_config(_doc_corrida["id"])
    tipo = "entrega" if str(dados.get("tipo") or "").strip().lower() == "entrega" else "corrida"
    arquivo_video = request.files.get("video_entrega")
    ext_video = ""
    # Vídeo obrigatório nos três caminhos: Cloudinary (URL do upload
    # unsigned), WhatsApp (passageiro anexa na conversa) ou arquivo local.
    video_cloudinary_url = str(dados.get("video_cloudinary_url") or "").strip()
    video_via_whatsapp = str(dados.get("video_via_whatsapp") or "").strip().lower() in ("1", "true", "sim")
    if tipo == "entrega":
        if video_cloudinary_url:
            erro_url = validar_url_cloudinary(video_cloudinary_url, cfg)
            if erro_url:
                return jsonify({"ok": False, "erro": erro_url}), 400
        elif video_via_whatsapp:
            pass  # não trava: vídeo vai anexado na conversa do WhatsApp
        else:
            try:
                ext_video = validar_video_entrega(arquivo_video)
            except ValueError as exc:
                return jsonify({"ok": False, "erro": str(exc)}), 400
    nome = str(dados.get("nome") or "").strip()
    telefone = normalizar_telefone(dados.get("telefone"))
    embarque = str(dados.get("embarque") or "").strip()
    destino = str(dados.get("destino") or "").strip()
    paradas_brutas = dados.get("paradas") or []
    detalhes_brutos = dados.get("paradas_detalhes") or []
    paradas, paradas_detalhes = [], []
    for i, p_bruta in enumerate(paradas_brutas[:4]):
        texto_parada = str(p_bruta or "").strip()
        if not texto_parada:
            continue
        det = detalhes_brutos[i] if i < len(detalhes_brutos) and isinstance(
            detalhes_brutos[i], dict) else {}
        paradas.append(texto_parada)
        paradas_detalhes.append({
            "numero": _texto_curto(det.get("numero"), 30),
            "referencia": _texto_curto(det.get("referencia"))})
    embarque_numero = _texto_curto(dados.get("embarque_numero"), 30)
    embarque_referencia = _texto_curto(dados.get("embarque_referencia"))
    destino_numero = _texto_curto(dados.get("destino_numero"), 30)
    destino_referencia = _texto_curto(dados.get("destino_referencia"))
    # Entrega: quem vai receber + código opcional do passageiro.
    entrega_recebedor_nome = _texto_curto(dados.get("entrega_recebedor_nome"), 80)
    entrega_recebedor_telefone = re.sub(
        r"\D", "", str(dados.get("entrega_recebedor_telefone") or ""))[:15]
    entrega_codigo = _normalizar_codigo_entrega(dados.get("entrega_codigo"))
    if tipo == "entrega":
        if not entrega_recebedor_nome or len(entrega_recebedor_telefone) < 10:
            return jsonify({"ok": False, "erro":
                            "Na entrega, informe o nome e o WhatsApp/contato "
                            "de quem vai receber."}), 400
        if entrega_codigo and not (4 <= len(entrega_codigo) <= 12):
            return jsonify({"ok": False, "erro":
                            "Código da entrega: use de 4 a 12 letras/números, "
                            "ou deixe sem código."}), 400
    else:
        entrega_recebedor_nome = entrega_recebedor_telefone = entrega_codigo = ""
    pagamento = str(dados.get("pagamento") or "Dinheiro").strip()
    if pagamento not in ("Dinheiro", "Pix", "Mercado Pago"):
        pagamento = "Dinheiro"
    if not nome or len(telefone) < 10 or not embarque or not destino:
        return jsonify({"ok": False, "erro": "Preencha nome, WhatsApp, embarque e destino."}), 400
    for outra in listar_corridas():
        if normalizar_telefone((outra.get("passageiro") or {}).get("telefone")) != telefone:
            continue
        if outra.get("status") in STATUS_ATIVOS:
            return jsonify({"ok": False, "corrida_ativa": True, "corrida_id": outra.get("id"),
                            "erro": "Você já tem uma corrida ativa. Termine ou cancele ela antes de chamar outro motorista."}), 409
        if outra.get("status") == "cancelada" and outra.get("taxa_cancelamento_pendente"):
            return jsonify({"ok": False, "taxa_cancelamento_pendente": True, "corrida_id": outra.get("id"),
                            "taxa_cancelamento": dinheiro(outra.get("taxa_cancelamento") or 3.90),
                            "erro": "Você tem taxa de cancelamento de R$ 3,90 pendente. Pague a taxa para chamar outro motorista."}), 402
    # Documento de identificação do passageiro (se o motorista exigir):
    # frente e verso obrigatórios, upload SÓ pelo Cloudinary — nunca por
    # WhatsApp, por segurança. Sem Cloudinary, avisa para configurar.
    documento = {}
    documento_pendente = False
    if exigir_documento_passageiro(cfg):
        frente = str(dados.get("documento_frente_url") or "").strip()
        verso = str(dados.get("documento_verso_url") or "").strip()
        if not cloudinary_config(cfg).get("ativo"):
            # Sem Cloudinary o cadastro/corrida PROSEGUE: documento fica
            # PENDENTE (nunca por WhatsApp) e o motorista recebe alerta
            # registrado no painel para configurar o Cloudinary.
            documento_pendente = True
            documento = {"pendente": True, "motivo": "cloudinary_nao_configurado",
                         "frente_url": "", "verso_url": "",
                         "registrado_em": iso(agora())}
        else:
            if not frente or not verso:
                # Já enviou antes? Puxa do cadastro salvo pelo telefone.
                salvo_doc = (buscar_passageiro(telefone)
                             .get("documento") or {})
                frente = frente or str(salvo_doc.get("frente_url") or "")
                verso = verso or str(salvo_doc.get("verso_url") or "")
            if not frente or not verso:
                return jsonify({"ok": False, "erro": "O motorista exige documento de identificação: envie a FRENTE e o VERSO no seu registro para pedir corrida."}), 400
            for url_doc in (frente, verso):
                erro_doc = validar_url_cloudinary(url_doc, cfg)
                if erro_doc:
                    return jsonify({"ok": False, "erro": "Documento inválido: " + erro_doc}), 400
            documento = {"frente_url": frente, "verso_url": verso,
                         "enviado_em": iso(agora())}
    passageiro_loc = _loc_passageiro_valida(dados.get("passageiro_loc"))
    passageiro_loc_status = str(
        dados.get("passageiro_loc_status") or "").strip().lower()
    if passageiro_loc:
        passageiro_loc_status = "compartilhando"
    elif passageiro_loc_status not in ("negada", "indisponivel"):
        passageiro_loc_status = ""
    pontos_texto = dados.get("pontos") or (
        [{"texto": embarque}] + [{"texto": p} for p in paradas] + [{"texto": destino}])
    if passageiro_loc and pontos_texto and isinstance(pontos_texto[0], dict) \
            and pontos_texto[0].get("lat") is None:
        # GPS do passageiro = ponto de embarque no mapa dos dois lados,
        # mesmo se a busca do endereço digitado falhar.
        pontos_texto = [dict(pontos_texto[0], lat=passageiro_loc["lat"],
                             lng=passageiro_loc["lng"])] + list(pontos_texto[1:])
    try:
        rota = calcular_rota(pontos_texto, cfg)
    except Exception:
        rota = {"ok": True, "a_confirmar": True, "pontos": pontos_texto,
                "distancia_km": None, "duracao_min": None, "valor": 0,
                "valor_base": 0, "dinamico": info_dinamico(cfg)}
    if not rota.get("ok"):
        # Mesmo se algo falhar, envia com o endereço digitado.
        rota = {"ok": True, "a_confirmar": True, "pontos": pontos_texto,
                "distancia_km": None, "duracao_min": None, "valor": 0,
                "valor_base": 0, "dinamico": info_dinamico(cfg)}
    foto_passageiro = str(dados.get("foto_perfil_url") or "").strip()
    if foto_passageiro and not _foto_url_aceita(foto_passageiro):
        foto_passageiro = ""
    if not foto_passageiro:
        # Recupera do cadastro salvo no Mongo pelo telefone.
        foto_passageiro = str(buscar_passageiro(telefone).get(
            "foto_perfil_url") or "")
    ride_id = proximo_id()
    video_nome = ""
    if tipo == "entrega" and ext_video:
        # Todas as imagens/vídeos no Cloudinary quando configurado:
        # tenta subir o arquivo recebido; sem Cloudinary/falha, local.
        arquivo_video.stream.seek(0)
        conteudo_video = arquivo_video.stream.read()
        url_video, erro_video_cl = enviar_cloudinary_detalhe(
            cfg, conteudo_video, f"entrega-{ride_id}{ext_video}", "video",
            VIDEO_EXTENSOES.get(ext_video, "video/mp4"))
        if url_video:
            video_cloudinary_url = url_video
        else:
            print(f"[cloudinary] vídeo da entrega {ride_id} NÃO subiu: "
                  f"{erro_video_cl} — salvo local.", flush=True)
            arquivo_video.stream.seek(0)
            video_nome = salvar_video_entrega(arquivo_video, ride_id, ext_video)
    if tipo != "entrega":
        video_origem = ""
    elif video_cloudinary_url:
        video_origem = "cloudinary"
    elif video_via_whatsapp:
        video_origem = "whatsapp"
    else:
        video_origem = "local"
    ride = {
        "id": ride_id,
        "motorista_id": cfg.get("_motorista_id") or MOTORISTA_PRINCIPAL_ID,
        "motorista_solicitado_id": cfg.get("_motorista_id") or MOTORISTA_PRINCIPAL_ID,
        "equipe_principal_id": _principal_equipe(cfg.get("_motorista_id") or MOTORISTA_PRINCIPAL_ID),
        "aceito_por_id": "", "aceito_por_nome": "", "aceito_em": "", "aceito_em_ts": 0,
        "recusada_por": [],
        "taxa_cancelamento_pendente": False, "taxa_cancelamento_paga_em": "",
        "placa_rota": _placa_norm((cfg.get("veiculo") or {}).get("placa")),
        "comissao_principal_percentual": cfg.get("_comissao_percentual") or 0,
        "tipo": tipo,
        "video_entrega": video_nome,
        "video_url_externa": video_cloudinary_url if video_origem == "cloudinary" else "",
        "video_origem": video_origem,
        "video_pendente_configuracao": bool(
            tipo == "entrega" and video_origem == "whatsapp"
            and not cloudinary_config(cfg).get("ativo")),
        "codigo": secrets.token_urlsafe(18),
        "criado_em": iso(agora()),
        "criado_em_ts": time.time(),
        "atualizado_em": iso(agora()),
        "passageiro": {"nome": nome, "telefone": telefone,
                       "foto_perfil_url": foto_passageiro,
                       **({"documento": documento} if documento else {})},
        "embarque": embarque,
        "embarque_numero": embarque_numero,
        "embarque_referencia": embarque_referencia,
        "paradas": paradas,
        "paradas_detalhes": paradas_detalhes,
        "destino": destino,
        "destino_numero": destino_numero,
        "destino_referencia": destino_referencia,
        "entrega_recebedor_nome": entrega_recebedor_nome,
        "entrega_recebedor_telefone": entrega_recebedor_telefone,
        # Código salvo SÓ como hash (preenchido logo abaixo, quando o
        # código secreto da corrida já existe). Nunca em texto puro.
        "entrega_codigo_hash": "",
        "entrega_codigo_confirmado_em": "",
        "pontos": rota["pontos"],
        # Traço da rota (embarque→destino) salvo para desenhar no mapa
        # do passageiro E do motorista, mesmo recarregando a página.
        # Amostra uniforme até 600 pontos mantendo começo/fim (cortar
        # os 600 primeiros fazia o traço parar no meio do caminho).
        "geometria": _amostrar_geometria(rota.get("geometria") or []),
        "rota_aproximada": bool(rota.get("rota_aproximada")),
        "distancia_km": rota.get("distancia_km"),
        "duracao_min": rota.get("duracao_min"),
        "valor_corrida": rota.get("valor") or 0,
        # Dinâmico congelado na hora do pedido (snapshot): base sem
        # dinâmico, acréscimo aplicado e a faixa que valeu. Distância a
        # confirmar: acréscimo fica 0 e a faixa vai registrada para o
        # motorista somar no valor combinado.
        "valor_base": rota.get("valor_base") or 0,
        "valor_dinamico": ((rota.get("dinamico") or {}).get("acrescimo") or 0)
        if not rota.get("a_confirmar") else 0,
        "dinamico": rota.get("dinamico") or None,
        "distancia_a_confirmar": bool(rota.get("a_confirmar")),
        "endereco_confirmado": str(dados.get("endereco_confirmado") or "").strip().lower() in ("1", "true", "sim"),
        "avaliacao": None,
        "valor_espera": 0,
        "espera_segundos": 0,
        "espera_inicio_ts": None,
        "taxa_cancelamento": 0,
        "pagamento": pagamento,
        "status": "solicitada",
        "cancelado_por": "",
        "veiculo": cfg["veiculo"],
        "pix": {},
        "motorista_loc": None,
        "passageiro_loc": passageiro_loc,
        "passageiro_loc_status": passageiro_loc_status,
        # Valor a confirmar: motorista envia, passageiro confirma.
        "valor_proposto_motorista": 0,
        "valor_proposto_em": "",
        "valor_confirmado_em": "",
        "valor_recusado_em": "",
    }
    if entrega_codigo:
        ride["entrega_codigo_hash"] = _hash_codigo_entrega(
            ride["codigo"], entrega_codigo)
    salvar_corrida(ride)
    salvar_passageiro(nome, telefone, documento or None, foto_passageiro,
                      pagamento)
    notificar_push_motorista(ride, cfg)
    if documento_pendente:
        registrar_alerta_motorista(
            "cloudinary_nao_configurado",
            "Passageiro se cadastrou/pediu corrida com documento pendente: "
            "configure o Cloudinary para receber frente e verso com segurança. "
            "Documento não foi enviado por WhatsApp.",
            contexto="documento")
    if ride.get("video_pendente_configuracao"):
        registrar_alerta_motorista(
            "cloudinary_nao_configurado",
            "Entrega pedida sem Cloudinary configurado: o vídeo foi pelo "
            "WhatsApp. Configure o Cloudinary para receber o vídeo no painel.",
            contexto="video")
    # Consumo Cloudinary: só uploads informados pelo aparelho que ainda
    # não foram contados (o endpoint /api/cloudinary/uso conta na hora).
    uploads = dados.get("cloudinary_uploads") or []
    if isinstance(uploads, list):
        for item in uploads[:10]:
            if not isinstance(item, dict):
                continue
            tipo_upload = str(item.get("tipo") or "").strip().lower()
            url_upload = str(item.get("url") or "").strip()
            if tipo_upload not in TIPOS_CONSUMO_CLOUDINARY:
                continue
            if url_upload and validar_url_cloudinary(url_upload, cfg):
                continue
            registrar_consumo_cloudinary(tipo_upload, item.get("bytes") or 0)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg),
                    "codigo": ride["codigo"],
                    # Devolve o código só para quem criou (passageiro),
                    # para ele passar a quem vai receber. Não fica salvo
                    # em texto puro nem vai para o motorista/WhatsApp.
                    "entrega_codigo": entrega_codigo,
                    "documento_pendente": documento_pendente})


def _corrida_do_passageiro(ride_id):
    ride = obter_corrida(ride_id)
    codigo = request.args.get("codigo") or (request.get_json(silent=True) or {}).get("codigo", "")
    if not ride or not codigo or not secrets.compare_digest(str(codigo), str(ride.get("codigo", ""))):
        return None
    return ride


@app.route("/api/corridas/<int:ride_id>")
def api_corrida_passageiro(ride_id):
    ride = _corrida_do_passageiro(ride_id)
    if ride:
        ride = _expirar_solicitada(ride)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    return jsonify({"ok": True, "corrida": corrida_publica(ride, load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID))})


@app.route("/api/corridas/<int:ride_id>/localizacao-passageiro",
           methods=["POST"])
def api_localizacao_passageiro(ride_id):
    """GPS do passageiro para o motorista ver onde ele está.
    Sem permissão, grava 'negada' para o painel avisar claro que
    vale o endereço digitado."""
    ride = _corrida_do_passageiro(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    if ride.get("status") not in STATUS_ATIVOS:
        return jsonify({"ok": True, "ignorado": True})
    dados = request.get_json(force=True, silent=True) or {}
    loc = _loc_passageiro_valida(dados)
    status_loc = str(dados.get("status") or "").strip().lower()
    if loc:
        ride["passageiro_loc"] = loc
        ride["passageiro_loc_status"] = "compartilhando"
    elif status_loc in ("negada", "indisponivel"):
        ride["passageiro_loc_status"] = status_loc
    else:
        return jsonify({"ok": False, "erro": "Localização inválida."}), 400
    ride["atualizado_em"] = iso(agora())
    salvar_corrida(ride)
    return jsonify({"ok": True,
                    "passageiro_loc_status": ride["passageiro_loc_status"]})


@app.route("/api/corridas/<int:ride_id>/confirmar-valor", methods=["POST"])
def api_confirmar_valor(ride_id):
    """Passageiro confirma (ou recusa) o valor que o motorista enviou
    quando a distância/valor ficou a confirmar. Só depois de
    confirmado o Pix/Mercado Pago pode ser gerado."""
    cfg = load_config()
    ride = _corrida_do_passageiro(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    dados = request.get_json(force=True, silent=True) or {}
    proposto = dinheiro(ride.get("valor_proposto_motorista") or 0)
    if estado_valor(ride) != "aguardando_passageiro" or proposto <= 0:
        return jsonify({"ok": False, "erro":
                        "Não há valor do motorista aguardando sua confirmação."}), 422
    if dados.get("aceita"):
        ride["valor_corrida"] = proposto
        ride["valor_base"] = proposto
        ride["valor_dinamico"] = 0
        ride["valor_confirmado_em"] = iso(agora())
        ride["valor_recusado_em"] = ""
        # Cobrança antiga (se existia) não vale para o valor novo.
        ride["pix"] = {}
        ride["mercadopago"] = {}
        titulo_push = "✅ Passageiro concordou com o valor"
        corpo_push = (f"Valor confirmado: R$ {proposto:.2f}".replace(".", ",")
                      + f" · corrida #{ride['id']}. Já pode aceitar a corrida.")
    else:
        ride["valor_recusado_em"] = iso(agora())
        ride["valor_proposto_motorista"] = 0
        ride["valor_proposto_em"] = ""
        titulo_push = "⚠️ Passageiro não concordou com o valor"
        corpo_push = (f"Ele recusou R$ {proposto:.2f}".replace(".", ",")
                      + f" na corrida #{ride['id']}. Envie outro valor.")
    ride["atualizado_em"] = iso(agora())
    salvar_corrida(ride)
    enviar_push("motorista", "", titulo_push, corpo_push,
                "/motorista_admin?secao=corridas", ride_id=ride["id"],
                motorista_id=ride.get("motorista_id")
                or MOTORISTA_PRINCIPAL_ID)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg)})


@app.route("/api/corridas/<int:ride_id>/cancelar", methods=["POST"])
def api_cancelar_passageiro(ride_id):
    ride = _corrida_do_passageiro(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    cfg = load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    dados = request.get_json(force=True, silent=True) or {}
    if ride["status"] in ("finalizada", "cancelada"):
        return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg)})
    taxa = 0.0
    if ride["status"] in ("aceita", "aguardando", "em_andamento"):
        aceito_ts = float(ride.get("aceito_em_ts") or 0)
        # Corrida antiga sem carimbo: usa atualização como referência.
        if aceito_ts and time.time() - aceito_ts > 120:
            taxa = 3.90
            if not dados.get("confirma_taxa"):
                return jsonify({"ok": False, "requer_confirmacao_taxa": True,
                                "taxa_cancelamento": taxa,
                                "erro": "Passaram 2 minutos do aceite. Cancelar agora gera taxa de R$ 3,90. Confirma o cancelamento? Só poderá chamar outro motorista depois de pagar a taxa."}), 409
    if ride["status"] == "aguardando":
        espera = espera_atual(ride, cfg)
        ride["espera_segundos"] = espera["segundos"]
        ride["valor_espera"] = espera["valor"]
    ride["status"] = "cancelada"
    ride["cancelado_por"] = "passageiro"
    ride["taxa_cancelamento"] = taxa
    ride["taxa_cancelamento_pendente"] = taxa > 0
    ride["atualizado_em"] = iso(agora())
    if taxa > 0:
        resultado_pix = gerar_cobranca_pix(ride, cfg, taxa, "Taxa de cancelamento")
        if not resultado_pix.get("ok"):
            print(f"[cancelamento] taxa pendente sem QR Pix corrida={ride['id']}: {resultado_pix}", flush=True)
    salvar_corrida(ride)
    enviar_push("motorista", "", "Corrida cancelada pelo passageiro",
                f"{(ride.get('passageiro') or {}).get('nome','')} cancelou a corrida #{ride['id']}.",
                "/motorista_admin?secao=corridas", ride_id=ride["id"],
                motorista_id=ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg)})


@app.route("/api/corridas/<int:ride_id>/pagamento", methods=["POST"])
def api_trocar_pagamento(ride_id):
    """Passageiro escolhe/troca a forma de pagamento na hora ou no
    final da corrida, antes de pagar (não só a preferida do registro)."""
    cfg = load_config()
    ride = _corrida_do_passageiro(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    dados = request.get_json(force=True, silent=True) or {}
    pagamento = str(dados.get("pagamento") or "").strip()
    if pagamento not in ("Dinheiro", "Pix", "Mercado Pago"):
        return jsonify({"ok": False, "erro": "Forma de pagamento inválida."}), 400
    if ride["status"] in ("finalizada", "cancelada"):
        return jsonify({"ok": False, "erro": "Corrida já encerrada: pagamento não muda mais."}), 422
    if (ride.get("pix") or {}).get("confirmado_em") or \
            (ride.get("mercadopago") or {}).get("status") == "approved":
        return jsonify({"ok": False, "erro": "Pagamento já confirmado pelo motorista."}), 422
    if pagamento != ride.get("pagamento"):
        ride["pagamento"] = pagamento
        ride["pix"] = {}
        ride["mercadopago"] = {}
        ride["metodo_mp"] = ""
        ride["atualizado_em"] = iso(agora())
        salvar_corrida(ride)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg)})


@app.route("/api/corridas/<int:ride_id>/avaliar", methods=["POST"])
def api_avaliar_corrida(ride_id):
    cfg = load_config()
    ride = _corrida_do_passageiro(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    if ride.get("status") != "finalizada":
        return jsonify({"ok": False, "erro": "A avaliação abre depois que a corrida é finalizada."}), 422
    if ride.get("avaliacao"):
        return jsonify({"ok": True, "ja_avaliada": True,
                        "corrida": corrida_publica(ride, cfg)})
    dados = request.get_json(silent=True) or {}
    try:
        estrelas = int(dados.get("estrelas") or 0)
    except (TypeError, ValueError):
        estrelas = 0
    if estrelas < 1 or estrelas > 5:
        return jsonify({"ok": False, "erro": "Escolha de 1 a 5 estrelas."}), 400
    ride["avaliacao"] = {
        "estrelas": estrelas,
        "comentario": str(dados.get("comentario") or "").strip()[:500],
        "criado_em": iso(agora()),
    }
    ride["atualizado_em"] = iso(agora())
    salvar_corrida(ride)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg),
                    "avaliacao_motorista": resumo_avaliacoes()})


@app.route("/api/historico")
def api_historico():
    telefone = normalizar_telefone(request.args.get("telefone"))
    if len(telefone) < 10:
        return jsonify({"ok": False, "erro": "Informe o WhatsApp salvo no perfil."}), 400
    cfg = load_config()
    rides = [corrida_publica(r, cfg) for r in listar_corridas()
             if normalizar_telefone((r.get("passageiro") or {})
                                    .get("telefone")) == telefone]
    return jsonify({"ok": True, "corridas": rides[:50]})


@app.route("/api/qr.png")
def api_qr():
    texto = request.args.get("texto", "")
    if not texto:
        return Response("sem texto", status=400)
    try:
        import qrcode

        img = qrcode.make(texto)
        buf = io.BytesIO()
        img.save(buf, format="PNG")
        return Response(buf.getvalue(), mimetype="image/png")
    except ImportError:
        return Response("Instale qrcode[pil] (requirements.txt).", status=501)


# ---------------------------------------------------------------- admin
# Admin protegido por login do motorista (registro na primeira vez).
@app.route("/api/admin/config")
@proteger_admin
def api_admin_config():
    return jsonify({"ok": True, "config": config_admin(load_config())})


def _float(dados, chave, atual):
    try:
        return max(0.0, float(str(dados.get(chave, atual)).replace(",", ".")))
    except (TypeError, ValueError):
        return atual


@app.route("/api/admin/config/<secao>", methods=["POST"])
@proteger_admin
def api_admin_salvar_secao(secao):
    """Cada painel salva SOZINHO (salvar Google não exige txt do Mercado Pago)."""
    cfg = load_config()
    dados = request.get_json(force=True, silent=True) or {}
    if secao == "veiculo":
        # WhatsApp do motorista editável nos dados dele: é o mesmo número
        # que recebe as corridas (cfg["whatsapp"] e motorista.whatsapp
        # sempre sincronizados, valendo na mensagem da corrida).
        whats_novo = re.sub(r"\D", "", str(
            dados.get("whatsapp_motorista") or dados.get("whatsapp") or ""))
        if whats_novo:
            if len(whats_novo) < 10:
                return jsonify({"ok": False, "erro": "WhatsApp do motorista incompleto: confira DDD + número."}), 422
            cfg["whatsapp"] = whats_novo
            cfg.setdefault("motorista", {})["whatsapp"] = whats_novo
        # Tarifas moram no card Tarifas (seção "tarifas"): salvar Dados
        # do veículo NÃO mexe em tarifa/espera/cancelamento já salvos.
        if "preco_km" in dados:
            cfg["preco_km"] = _float(dados, "preco_km", cfg["preco_km"])
        if "taxa_base" in dados:
            cfg["taxa_base"] = _float(dados, "taxa_base", cfg["taxa_base"])
        cfg["veiculo"] = {
            "modelo": str(dados.get("modelo", cfg["veiculo"]["modelo"]) or "").strip(),
            "placa": str(dados.get("placa", cfg["veiculo"]["placa"]) or "").strip().upper(),
            "cor": str(dados.get("cor", cfg["veiculo"]["cor"]) or "").strip(),
            "ano": str(dados.get("ano", cfg["veiculo"].get("ano", "")) or "").strip(),
        }
        if "endereco_publico" in dados:
            cfg["endereco_publico"] = str(dados.get("endereco_publico") or "").strip().rstrip("/")
        if str(dados.get("nome_motorista") or "").strip():
            cfg.setdefault("motorista", {})["nome"] = str(dados["nome_motorista"]).strip()
        if "minutos_gratis" in dados or "taxa_minuto" in dados:
            cfg["espera"] = {
                "minutos_gratis": int(_float(dados, "minutos_gratis", cfg["espera"]["minutos_gratis"])),
                "taxa_minuto": _float(dados, "taxa_minuto", cfg["espera"]["taxa_minuto"]),
            }
        if "taxa_cancelamento" in dados:
            cfg["taxa_cancelamento"] = _float(dados, "taxa_cancelamento", cfg["taxa_cancelamento"])
    elif secao == "tarifas":
        # Card Tarifas, separado de Dados do veículo e do Consumo:
        # preço km, bandeirada, espera e cancelamento, uma vez só.
        cfg["preco_km"] = _float(dados, "preco_km", cfg["preco_km"])
        cfg["taxa_base"] = _float(dados, "taxa_base", cfg["taxa_base"])
        cfg["espera"] = {
            "minutos_gratis": int(_float(dados, "minutos_gratis", cfg["espera"]["minutos_gratis"])),
            "taxa_minuto": _float(dados, "taxa_minuto", cfg["espera"]["taxa_minuto"]),
        }
        cfg["taxa_cancelamento"] = _float(dados, "taxa_cancelamento", cfg["taxa_cancelamento"])
    elif secao == "google":
        cfg["google_maps_api_key"] = str(dados.get("google_maps_api_key") or "").strip()
        cfg["google_status"] = {"testado": False, "ok": False, "mensagem": "", "em": ""}
    elif secao == "google-consumo":
        atual = cfg.get("google_consumo") or {}
        cfg["google_consumo"] = {
            "limite_chamadas_mes": int(_float(dados, "limite_chamadas_mes",
                                               atual.get("limite_chamadas_mes", 0))),
            "credito_usd": _float(dados, "credito_usd", atual.get("credito_usd", 0)),
            "custo_estimado_chamada_usd": _float(
                dados, "custo_estimado_chamada_usd",
                atual.get("custo_estimado_chamada_usd", 0)),
        }
    elif secao == "seguranca-passageiro":
        exigir = bool(dados.get("exigir_documento"))
        atual_seg = cfg.get("seguranca_passageiro") or {}
        if exigir:
            cfg["seguranca_passageiro"] = {**atual_seg, "exigir_documento": True}
        else:
            # Não exigir: só com o termo de responsabilidade aceito pelo
            # motorista, registrado com data e nome.
            if not dados.get("termo_aceite"):
                return jsonify({"ok": False, "erro": "Para não exigir documento, marque o termo de responsabilidade: a responsabilidade é sua."}), 422
            cfg["seguranca_passageiro"] = {
                "exigir_documento": False,
                "termo_aceito_em": iso(agora()),
                "termo_aceito_por": (cfg.get("motorista") or {}).get("nome", ""),
            }
    elif secao == "cloudinary":
        # Só cloud name + preset unsigned (+ api_key mascarada se veio no
        # .txt). api_secret nunca é pedido, guardado nem enviado ao navegador.
        cloud_name = re.sub(r"[^A-Za-z0-9_-]", "", str(dados.get("cloud_name") or "").strip())
        preset = re.sub(r"[^A-Za-z0-9_-]", "", str(dados.get("upload_preset") or "").strip())
        atual_cl = cfg.get("cloudinary") or {}
        cfg["cloudinary"] = {
            "cloud_name": cloud_name, "upload_preset": preset,
            "api_key": atual_cl.get("api_key", "") if cloud_name else "",
            "api_secret": atual_cl.get("api_secret", "") if cloud_name else ""}
    elif secao == "servico-configuracao":
        atual = cfg.get("servico_configuracao") or {}
        cfg["servico_configuracao"] = {
            "whatsapp_compra": re.sub(r"\D", "", str(
                dados.get("whatsapp_compra") or atual.get("whatsapp_compra") or "")),
            "preco": PRECO_COMPRA_CLOUDINARY,  # fixo, ignora campo enviado
            "mensagem": str(dados.get("mensagem") or atual.get("mensagem") or "").strip(),
        }
    elif secao == "pix":
        chave_limpa, erro = normalizar_chave_pix(dados.get("chave", ""))
        if dados.get("ativo") and erro:
            return jsonify({"ok": False, "erro": erro}), 422
        cfg["pix"] = {
            "chave": chave_limpa or str(dados.get("chave") or "").strip(),
            "nome": str(dados.get("nome") or "").strip(),
            "cidade": str(dados.get("cidade") or "").strip(),
            "ativo": bool(dados.get("ativo")) and not erro,
        }
        save_config(cfg)
        payload = ""
        if cfg["pix"]["ativo"]:
            payload = payload_pix(cfg["pix"]["chave"], cfg["pix"]["nome"] or "Motorista",
                                  cfg["pix"]["cidade"] or "Brasil", None, txid="CONFERENCIA")
        return jsonify({"ok": True, "config": config_admin(cfg), "qr_conferencia": payload,
                        "aviso": erro if erro and not dados.get("ativo") else ""})
    elif secao == "financeiro":
        fin_atual = cfg["financeiro"]
        taxa_credito = _float(dados, "taxa_mp_credito_percent",
                              fin_atual.get("taxa_mp_credito_percent", 0))
        cfg["financeiro"] = {
            # legado = crédito, para relatórios antigos não quebrarem
            "taxa_mercadopago_percent": taxa_credito,
            "taxa_mp_pix_percent": _float(dados, "taxa_mp_pix_percent",
                                          fin_atual.get("taxa_mp_pix_percent", 0)),
            "taxa_mp_credito_percent": taxa_credito,
            "taxa_mp_debito_percent": _float(dados, "taxa_mp_debito_percent",
                                             fin_atual.get("taxa_mp_debito_percent", 0)),
            "comissao_marketplace_percent": _float(
                dados, "comissao_marketplace_percent",
                fin_atual.get("comissao_marketplace_percent", 5.0)),
            "combustivel_preco": _float(dados, "combustivel_preco", fin_atual["combustivel_preco"]),
            "consumo_km_litro": _float(dados, "consumo_km_litro", fin_atual["consumo_km_litro"]),
            "outros_gastos": (normalizar_outros_gastos(dados["outros_gastos"])
                              if "outros_gastos" in dados
                              else fin_atual.get("outros_gastos") or []),
        }
    elif secao == "dinamico":
        faixas, erro_faixas = normalizar_faixas_dinamico(dados.get("faixas") or [])
        if erro_faixas:
            return jsonify({"ok": False, "erro": erro_faixas}), 422
        cfg["dinamico"] = {"ativo": bool(dados.get("ativo")), "faixas": faixas}
    else:
        return jsonify({"ok": False, "erro": "Seção desconhecida."}), 404
    save_config(cfg)
    if secao == "cloudinary" and cloudinary_config(cfg).get("ativo"):
        resolver_alertas_motorista(tipo="cloudinary_nao_configurado")
        cfg = load_config()
        migrar_fotos_locais_cloudinary(cfg)
        cfg = load_config()
    return jsonify({"ok": True, "config": config_admin(cfg)})


@app.route("/api/admin/google/testar", methods=["POST"])
@proteger_admin
def api_admin_google_testar():
    cfg = load_config()
    dados = request.get_json(silent=True) or {}
    chave = str(dados.get("google_maps_api_key") or cfg.get("google_maps_api_key") or "").strip()
    resultado = testar_chave_google(chave)
    # Selo Ativa/Inativa vem do teste real da chave salva.
    if chave and chave == (cfg.get("google_maps_api_key") or "").strip():
        cfg["google_status"] = {"testado": True, "ok": bool(resultado.get("ok")),
                                "mensagem": resultado.get("mensagem", ""),
                                "em": iso(agora())}
        save_config(cfg)
    resultado["consumo"] = resumo_consumo_google(load_config())
    return jsonify(resultado)


@app.route("/api/admin/google/consumo")
@proteger_admin
def api_admin_google_consumo():
    return jsonify({"ok": True, "consumo": resumo_consumo_google(load_config())})


@app.route("/api/admin/cloudinary/testar", methods=["POST"])
@proteger_admin
def api_admin_cloudinary_testar():
    """Teste REAL: sobe uma imagenzinha e devolve a URL ou o erro exato
    do Cloudinary (preset errado/signed/conta). URL fica salva na
    config (cloudinary_ultimo_teste) e aparece no status do painel."""
    cfg = load_config()
    if not cloudinary_config(cfg).get("ativo"):
        st = status_cloudinary(cfg)
        return jsonify({"ok": False, "status": st, "erro":
                        "Cloudinary inativo: falta "
                        + " e ".join(st["faltando"])
                        + ". Sem isso nada sobe — foto/vídeo ficam no "
                          "servidor/WhatsApp."}), 422
    # JPEG 1x1 mínimo
    import base64 as _b64
    conteudo = _b64.b64decode(
        "/9j/4AAQSkZJRgABAQEASABIAAD/2wBDAP//////////////////////////////////////////////////////////////////////////////////////"
        "2wBDAf//////////////////////////////////////////////////////////////////////////////////////"
        "wAARCAAQABADAREAAhEBAxEB/8QAFAABAAAAAAAAAAAAAAAAAAAACf/EABQQAQAAAAAAAAAAAAAAAAAAAAD/"
        "xAAUAQEAAAAAAAAAAAAAAAAAAAAA/8QAFBEBAAAAAAAAAAAAAAAAAAAAAP/aAAwDAQACEQMRAD8AvwH/2Q==")
    url, erro = enviar_cloudinary_detalhe(cfg, conteudo, "teste-cloudinary.jpg")
    cfg["cloudinary_ultimo_teste"] = {
        "ok": bool(url), "url": url, "erro": erro, "em": iso(agora())}
    save_config(cfg)
    migracao = migrar_fotos_locais_cloudinary(load_config()) if url else {}
    cfg = load_config()
    return jsonify({"ok": bool(url), "url": url, "erro": erro,
                    "migracao": migracao,
                    "status": status_cloudinary(cfg),
                    "config": config_admin(cfg)}), (200 if url else 422)


@app.route("/api/admin/cloudinary/consumo")
@proteger_admin
def api_admin_cloudinary_consumo():
    return jsonify({"ok": True,
                    "consumo": resumo_consumo_cloudinary(load_config())})


def _parse_txt_generico(texto: str) -> dict:
    campos = {}
    texto = str(texto or "").strip()
    # CLOUDINARY_URL=cloudinary://api_key:api_secret@cloud_name
    m_url = re.search(r"cloudinary://([^:\s/@]+):([^@\s/]+)@([A-Za-z0-9_-]+)", texto)
    if m_url:
        campos["api_key"] = m_url.group(1)
        campos["api_secret"] = m_url.group(2)
        campos["cloud_name"] = m_url.group(3)
        # group(2) é o api_secret: propositalmente NÃO guardamos.
    try:
        data = json.loads(texto)
        if isinstance(data, dict):
            fila = [data]
            while fila:
                atual = fila.pop()
                for k, v in atual.items():
                    if isinstance(v, dict):
                        fila.append(v)
                    else:
                        campos[str(k).strip().lower()] = str(v).strip()
    except (json.JSONDecodeError, ValueError):
        pass
    for linha in texto.splitlines():
        m = re.match(r"\s*(?:export\s+)?\"?([A-Za-z_]+)\"?\s*[:=]\s*\"?([^\"',\s]+)\"?,?\s*$", linha)
        if m:
            campos[m.group(1).strip().lower()] = m.group(2).strip()
    return campos


@app.route("/api/admin/cloudinary/upload-txt", methods=["POST"])
@proteger_admin
def api_admin_cloudinary_upload_txt():
    arquivo = request.files.get("arquivo")
    if not arquivo or not arquivo.filename:
        return jsonify({"ok": False, "erro": "Envie o arquivo .txt do Cloudinary."}), 400
    bruto = arquivo.read(128 * 1024)
    texto = bruto.decode("utf-8", errors="ignore")
    campos = _parse_txt_generico(texto)
    cloud_name = re.sub(r"[^A-Za-z0-9_-]", "", str(
        campos.get("cloud_name") or campos.get("cloudname") or
        campos.get("cloudinary_cloud_name") or "").strip())
    preset = re.sub(r"[^A-Za-z0-9_-]", "", str(
        campos.get("upload_preset") or campos.get("preset") or
        campos.get("cloudinary_upload_preset") or "").strip())
    api_key = str(campos.get("api_key") or campos.get("cloudinary_api_key") or "").strip()
    api_secret = str(campos.get("api_secret") or campos.get("cloudinary_api_secret") or "").strip()
    # api_secret fica SÓ no servidor (usage API), nunca vai para a tela.
    if not cloud_name or not preset:
        faltando = []
        if not cloud_name:
            faltando.append("cloud_name")
        if not preset:
            faltando.append("upload_preset (unsigned)")
        return jsonify({
            "ok": False,
            "erro": ("Arquivo sem: " + ", ".join(faltando) +
                     ". O .txt precisa ter cloud_name e upload_preset unsigned."),
        }), 422
    cfg = load_config()
    cfg["cloudinary"] = {"cloud_name": cloud_name, "upload_preset": preset,
                         "api_key": api_key, "api_secret": api_secret}
    save_config(cfg)
    resolver_alertas_motorista(tipo="cloudinary_nao_configurado")
    cfg = load_config()
    migracao = migrar_fotos_locais_cloudinary(cfg)
    cfg = load_config()
    return jsonify({
        "ok": True, "config": config_admin(cfg),
        "mensagem": ("Cloudinary configurado pelo .txt ✓ "
                     + (f"{migracao['migradas']} foto(s) local(is) "
                        "subiram pro Cloudinary e a URL foi salva no banco. "
                        if migracao["migradas"] else "")
                     + ("api_key guardada mascarada. " if api_key else "")
                     + ("api_secret guardado só no servidor para puxar "
                        "consumo/limite da API; nunca aparece na tela."
                        if api_secret else
                        "Sem api_secret no arquivo: consumo oficial da API "
                        "fica indisponível até configurar no .env ou no .txt.")),
    })


@app.route("/api/admin/alertas/<alerta_id>/resolver", methods=["POST"])
@proteger_admin
def api_admin_alerta_resolver(alerta_id):
    resolver_alertas_motorista(alerta_id=alerta_id)
    return jsonify({"ok": True, "config": config_admin(load_config())})


@app.route("/api/admin/alertas/resolver-todos", methods=["POST"])
@proteger_admin
def api_admin_alertas_resolver_todos():
    resolver_alertas_motorista()
    return jsonify({"ok": True, "config": config_admin(load_config())})


@app.route("/api/admin/servico-configuracao/comprar", methods=["POST"])
@proteger_admin
def api_admin_servico_comprar():
    """Compra da credencial Cloudinary: preço FIXO R$ 25,00. Checkout da
    loja se ACCESS_TOKEN_LOJA estiver no .env; senão, WhatsApp de compra."""
    cfg = load_config()
    servico = servico_configuracao_admin(cfg)
    token_loja = os.getenv("ACCESS_TOKEN_LOJA", "").strip()
    preco = PRECO_COMPRA_CLOUDINARY
    if not token_loja:
        return jsonify({"ok": True, "tipo": "whatsapp", "preco": preco,
                        "link": servico.get("link_compra", ""),
                        "mensagem": ("Compra da credencial Cloudinary por "
                                     "R$ 25,00 pelo WhatsApp.")})
    mp = cfg.get("mercadopago") or {}
    preferencia = {
        "items": [{
            "id": "servico-configuracao-corridas",
            "title": "Credencial/configuração Cloudinary do sistema de corridas",
            "quantity": 1, "currency_id": "BRL", "unit_price": dinheiro(preco),
        }],
        "external_reference": "servico-configuracao-corridas",
        "notification_url": mp.get("webhook_url") or DEFAULT_CONFIG["mercadopago"]["webhook_url"],
        "back_urls": {
            "success": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/success?corrida={ride['id']}",
            "failure": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/recusado?corrida={ride['id']}",
            "pending": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/pagamento/retorno?corrida={ride['id']}&status=pending",
        },
        "auto_return": "approved",
        "payment_methods": {"installments": 1,
                            "excluded_payment_types": [{"id": "ticket"}, {"id": "atm"}]},
        "metadata": {"servico": "configuracao_credencial"},
    }
    base_api = (os.getenv("MERCADOPAGO_API_BASE") or "https://api.mercadopago.com").rstrip("/")
    req = urllib.request.Request(
        base_api + "/checkout/preferences",
        data=json.dumps(preferencia).encode("utf-8"), method="POST",
        headers={"Authorization": "Bearer " + token_loja,
                 "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            dados = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return jsonify({"ok": True, "tipo": "whatsapp",
                        "link": servico.get("link_compra", ""),
                        "mensagem": ("Não consegui abrir o checkout da loja agora: "
                                     "a compra segue pelo WhatsApp.")})
    link = dados.get("init_point") or dados.get("sandbox_init_point") or ""
    if not link:
        return jsonify({"ok": True, "tipo": "whatsapp",
                        "link": servico.get("link_compra", "")})
    return jsonify({"ok": True, "tipo": "checkout", "link": link,
                    "preference_id": str(dados.get("id") or "")})


def _parse_txt_mercadopago(texto: str) -> dict:
    campos = {}
    texto = texto.strip()
    try:
        data = json.loads(texto)
        if isinstance(data, dict):
            fila = [data]
            while fila:
                atual = fila.pop()
                for k, v in atual.items():
                    if isinstance(v, dict):
                        fila.append(v)
                    else:
                        campos[str(k).strip().lower()] = str(v).strip()
    except (json.JSONDecodeError, ValueError):
        pass
    if not campos:
        for linha in texto.splitlines():
            m = re.match(r"\s*\"?([A-Za-z_]+)\"?\s*[:=]\s*\"?([^\"',]+)\"?,?\s*$", linha)
            if m:
                campos[m.group(1).strip().lower()] = m.group(2).strip()
    return {
        "access_token": campos.get("access_token", ""),
        "public_key": campos.get("public_key", ""),
        "refresh_token": campos.get("refresh_token", ""),
        "user_id": campos.get("user_id", ""),
        "expiracao": campos.get("expiracao") or campos.get("expires_at") or campos.get("expiration") or ((agora() + timedelta(seconds=int(float(campos["expires_in"])))).strftime("%Y-%m-%d %H:%M:%S") if campos.get("expires_in") else ""),
    }


@app.route("/api/admin/mercadopago/upload", methods=["POST"])
@proteger_admin
def api_admin_mp_upload():
    arquivo = request.files.get("arquivo")
    if not arquivo:
        return jsonify({"ok": False, "erro": "Envie o arquivo .txt gerado na autorização."}), 400
    texto = arquivo.read().decode("utf-8", errors="ignore")
    campos = _parse_txt_mercadopago(texto)
    faltando = [k for k in ("access_token", "public_key") if not campos.get(k)]
    if faltando:
        return jsonify({"ok": False, "erro": "Arquivo sem: " + ", ".join(faltando) + ". Confira o txt da autorização."}), 422
    cfg = load_config()
    atual = cfg.get("mercadopago") or {}
    cfg["mercadopago"] = {**atual, **campos, "ativo": True}
    save_config(cfg)
    return jsonify({"ok": True, "config": config_admin(cfg)})


@app.route("/api/admin/mercadopago/limpar", methods=["POST"])
@proteger_admin
def api_admin_mp_limpar():
    cfg = load_config()
    cfg["mercadopago"] = {**DEFAULT_CONFIG["mercadopago"]}
    save_config(cfg)
    return jsonify({"ok": True, "config": config_admin(cfg)})


@app.route("/api/admin/pix/limpar", methods=["POST"])
@proteger_admin
def api_admin_pix_limpar():
    cfg = load_config()
    cfg["pix"] = {**DEFAULT_CONFIG["pix"]}
    save_config(cfg)
    return jsonify({"ok": True, "config": config_admin(cfg)})


@app.route("/api/admin/mercadopago/salvar", methods=["POST"])
@proteger_admin
def api_admin_mp_salvar():
    """Salvar manual dos campos do Mercado Pago.

    Campo que voltar mascarado (••••1234) mantém o valor já guardado —
    a tela nunca recebe o token inteiro de volta.
    """
    cfg = load_config()
    dados = request.get_json(force=True, silent=True) or {}
    atual = cfg.get("mercadopago") or {}
    novo = {}
    for campo in ("access_token", "public_key", "refresh_token", "user_id", "expiracao"):
        valor = str(dados.get(campo) or "").strip()
        if "•" in valor:
            valor = atual.get(campo, "")
        novo[campo] = valor
    for campo_url in ("webhook_url", "success_url", "failure_url"):
        valor = str(dados.get(campo_url) or atual.get(campo_url)
                    or DEFAULT_CONFIG["mercadopago"][campo_url]).strip()
        if valor and not valor.startswith("https://"):
            return jsonify({"ok": False, "erro": "As URLs do Mercado Pago precisam começar com https://"}), 422
        novo[campo_url] = valor
    novo["parcelas"] = 1  # parcela única, sempre
    novo["ativo"] = bool(novo["access_token"])
    cfg["mercadopago"] = novo
    save_config(cfg)
    return jsonify({"ok": True, "config": config_admin(cfg)})


# --------------------------------- sincronização Mercado Pago (approved)
ROTULOS_METODO_MP = {
    "pix": "Pix (Mercado Pago)",
    "credit_card": "Cartão de crédito (Mercado Pago)",
    "debit_card": "Cartão de débito (Mercado Pago)",
    "": "Mercado Pago (método não identificado)",
}


def normalizar_metodo_mp(pagamento: dict) -> str:
    tipo = str(pagamento.get("payment_type_id") or "").strip().lower()
    metodo = str(pagamento.get("payment_method_id") or "").strip().lower()
    if metodo == "pix" or tipo == "bank_transfer":
        return "pix"
    if tipo in ("credit_card", "debit_card"):
        return tipo
    if metodo in ("pix", "credit_card", "debit_card"):
        return metodo
    return tipo or metodo or ""


def _mp_get_json(url: str, token: str) -> dict:
    req = urllib.request.Request(
        url, headers={"Authorization": "Bearer " + token,
                      "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def transacao_de_pagamento_mp(pagamento: dict) -> dict:
    bruto = dinheiro(pagamento.get("transaction_amount") or 0)
    detalhes = pagamento.get("transaction_details") or {}
    liquido_bruto = detalhes.get("net_received_amount")
    taxa = 0.0
    comissao = 0.0
    for fee in pagamento.get("fee_details") or []:
        try:
            valor_fee = float(fee.get("amount") or 0)
        except (TypeError, ValueError):
            continue
        tipo_fee = str(fee.get("type") or "")
        if "marketplace" in tipo_fee or "application" in tipo_fee:
            comissao += valor_fee
        else:
            taxa += valor_fee
    taxa = dinheiro(taxa)
    comissao = dinheiro(comissao)
    if liquido_bruto is not None:
        liquido = dinheiro(liquido_bruto)
        if taxa == 0 and comissao == 0 and bruto > liquido:
            taxa = dinheiro(bruto - liquido)
    else:
        liquido = dinheiro(bruto - taxa)
    referencia = str(pagamento.get("external_reference") or "")
    m = re.fullmatch(r"corrida-(\d+)", referencia)
    data = str(pagamento.get("date_approved") or pagamento.get("date_created") or "")
    return {
        "id": str(pagamento.get("id") or ""),
        "data": data,
        "valor_bruto": bruto,
        "taxa_mp": taxa,
        "comissao_mp": comissao,
        "valor_liquido": liquido,
        "metodo": normalizar_metodo_mp(pagamento),
        "metodo_rotulo": ROTULOS_METODO_MP.get(normalizar_metodo_mp(pagamento),
                                               normalizar_metodo_mp(pagamento)),
        "status": str(pagamento.get("status") or ""),
        "external_reference": referencia,
        "corrida_id": int(m.group(1)) if m else None,
        "sincronizado_em": iso(agora()),
    }


def sincronizar_transacoes_mp(cfg: dict, dias: int = 62) -> dict:
    """Busca pagamentos approved na API do MP (paginação) e salva sem
    duplicar (upsert pelo id). Sem credencial: aviso claro, não quebra."""
    mp = cfg.get("mercadopago") or {}
    token = str(mp.get("access_token") or "").strip()
    if not (mp.get("ativo") and token):
        return {"ok": False,
                "erro": "Mercado Pago sem credencial: autorize e envie o .txt em Pagamentos antes de sincronizar."}
    dias = max(1, min(int(dias or 62), 366))
    fim = agora()
    inicio = fim - timedelta(days=dias)
    base_api = (os.getenv("MERCADOPAGO_API_BASE") or "https://api.mercadopago.com").rstrip("/")
    buscadas = novas = atualizadas = 0
    limite_pagina, offset, paginas = 50, 0, 0
    while paginas < 40:  # teto de segurança: 2.000 transações por rodada
        params = {
            "status": "approved", "sort": "date_created", "criteria": "desc",
            "range": "date_created",
            "begin_date": inicio.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            "end_date": fim.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            "limit": limite_pagina, "offset": offset,
        }
        url = base_api + "/v1/payments/search?" + urllib.parse.urlencode(params)
        try:
            dados = _mp_get_json(url, token)
        except Exception as exc:
            return {"ok": False,
                    "erro": f"Não consegui falar com a API do Mercado Pago agora: {exc}"}
        resultados = dados.get("results") or []
        for pagamento in resultados:
            if str(pagamento.get("status") or "") != "approved":
                continue
            transacao = transacao_de_pagamento_mp(pagamento)
            if not transacao["corrida_id"]:
                continue
            if not transacao["id"]:
                continue
            buscadas += 1
            if salvar_transacao_mp(transacao):
                novas += 1
            else:
                atualizadas += 1
            # Vincula o método real na corrida, quando houver referência.
            if transacao["corrida_id"]:
                ride = obter_corrida(transacao["corrida_id"])
                if ride and ride.get("metodo_mp") != transacao["metodo"]:
                    ride["metodo_mp"] = transacao["metodo"]
                    ride.setdefault("mercadopago", {})["payment_id"] = transacao["id"]
                    salvar_corrida(ride)
        paginas += 1
        total = int((dados.get("paging") or {}).get("total") or 0)
        offset += len(resultados)
        if not resultados or (total and offset >= total):
            break
        if not total and len(resultados) < limite_pagina:
            break
    cfg["mp_ultima_sincronizacao"] = {"em": iso(agora()), "buscadas": buscadas,
                                      "novas": novas, "atualizadas": atualizadas}
    save_config(cfg)
    return {"ok": True, "buscadas": buscadas, "novas": novas,
            "atualizadas": atualizadas,
            "total_salvas": len(listar_transacoes_mp()),
            "mensagem": (f"Sincronizado: {buscadas} transação(ões) aprovada(s) "
                         f"({novas} nova(s), {atualizadas} já existia(m) e foi(ram) "
                         "atualizada(s), sem duplicar).")}


def criar_preferencia_mercadopago(ride: dict, cfg: dict, device_id: str, metodo_online: str = "preferencia") -> dict:
    """Checkout Pro: Pix ou cartão, parcela única, webhook e retornos
    configurados no painel. Device id vem do SDK no navegador do
    passageiro (MP_DEVICE_SESSION_ID) e vai no header X-meli-session-id
    e nos metadados, como manda a documentação antifraude."""
    mp = cfg.get("mercadopago") or {}
    if not (mp.get("ativo") and mp.get("access_token")):
        return {"ok": False, "erro": "Mercado Pago não configurado pelo motorista."}
    erro_valor = erro_cobranca_sem_valor(ride, cfg)
    if erro_valor:
        return {"ok": False, "erro": erro_valor}
    valor = dinheiro(total_corrida(ride, cfg))
    preferencia = {
        "items": [{
            "id": f"corrida-{ride['id']}",
            "title": f"Corrida {ride['id']} — {ride.get('embarque','')} → {ride.get('destino','')}"[:120],
            "quantity": 1, "currency_id": "BRL", "unit_price": valor, "picture_url": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/api/corridas/{ride['id']}/mapa-rota.png",
        }],
        "payer": {"name": (ride.get("passageiro") or {}).get("nome", ""),
                  "phone": {"number": (ride.get("passageiro") or {}).get("telefone", "")}},
        "external_reference": f"corrida-{ride['id']}", "marketplace_fee": dinheiro(valor * 5.0 / 100),
        "notification_url": mp.get("webhook_url") or DEFAULT_CONFIG["mercadopago"]["webhook_url"],
        "back_urls": {
            "success": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/success?corrida={ride['id']}",
            "failure": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/recusado?corrida={ride['id']}",
            "pending": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + f"/pagamento/retorno?corrida={ride['id']}&status=pending",
        },
        "auto_return": "approved",
        # Botões separados: débito só débito; preferência Pix ou cartão.
        # Parcela única. Comissão marketplace 5% acima, intocada.
        "payment_methods": {
            "installments": 1,
            "excluded_payment_types": [
                {"id": t} for t in {
                    "debito": ("credit_card", "bank_transfer", "ticket", "atm"),
                }.get(metodo_online, ("ticket", "atm"))],
        },
        "metadata": {"corrida_id": ride["id"], "device_id": device_id or ""},
    }
    base_api = (os.getenv("MERCADOPAGO_API_BASE") or "https://api.mercadopago.com").rstrip("/")
    req = urllib.request.Request(
        base_api + "/checkout/preferences",
        data=json.dumps(preferencia).encode("utf-8"), method="POST",
        headers={"Authorization": "Bearer " + mp["access_token"],
                 "Content-Type": "application/json",
                 **({"X-meli-session-id": device_id} if device_id else {})})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            dados = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return {"ok": False, "erro": "Não consegui abrir o pagamento no Mercado Pago. Tente de novo."}
    link = dados.get("init_point") or dados.get("sandbox_init_point") or ""
    if not link:
        return {"ok": False, "erro": "Mercado Pago não devolveu o link de pagamento."}
    ride["mercadopago"] = {
        "preference_id": str(dados.get("id") or ""), "init_point": link,
        "valor": valor, "parcelas": 1, "device_id": bool(device_id),
        "metodo_online": metodo_online,
        "gerado_em": iso(agora()),
    }
    salvar_corrida(ride)
    return {"ok": True, "init_point": link, "preference_id": ride["mercadopago"]["preference_id"]}



@app.route("/api/corridas/<int:ride_id>/mapa-rota.png")
def mapa_rota_png(ride_id):
    ride = obter_corrida(ride_id)
    pontos = (ride or {}).get("pontos") or []
    coords = [(p.get("lat"), p.get("lng")) for p in pontos if p.get("lat") is not None]
    if coords:
        marcadores = "|".join(f"{lat},{lng}" for lat, lng in coords)
        url = f"https://staticmap.openstreetmap.de/staticmap.php?size=800x500&markers={marcadores}"
        try:
            with urllib.request.urlopen(url, timeout=10) as resp:
                return Response(resp.read(), mimetype="image/png")
        except Exception:
            pass
    return redirect("/static/icons/icon-512.png")

def _mp_api(cfg: dict, metodo: str, caminho: str, corpo=None, device_id: str = ""):
    mp = cfg.get("mercadopago") or {}
    if not (mp.get("ativo") and mp.get("access_token")):
        return None, "Mercado Pago não configurado pelo motorista."
    base_api = (os.getenv("MERCADOPAGO_API_BASE") or "https://api.mercadopago.com").rstrip("/")
    req = urllib.request.Request(
        base_api + caminho,
        data=json.dumps(corpo).encode("utf-8") if corpo is not None else None,
        method=metodo,
        headers={"Authorization": "Bearer " + mp["access_token"],
                 "Content-Type": "application/json",
                 "X-Idempotency-Key": uuid.uuid4().hex,
                 **({"X-meli-session-id": device_id} if device_id else {})})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return json.loads(resp.read().decode("utf-8")), ""
    except urllib.error.HTTPError as exc:
        try:
            detalhe = json.loads(exc.read().decode("utf-8")).get("message", "")
        except Exception:
            detalhe = ""
        return None, detalhe or f"Mercado Pago recusou ({exc.code})."
    except Exception:
        return None, "Não consegui falar com o Mercado Pago. Tente de novo."


def criar_pagamento_pix_mp(ride: dict, cfg: dict, device_id: str) -> dict:
    """Pix online direto: gera o QR Code aqui no app (copia e cola).

    Comissão marketplace de 5% vai como application_fee, igual à
    preferência. Webhook continua o já configurado, outro servidor.
    """
    erro_valor = erro_cobranca_sem_valor(ride, cfg)
    if erro_valor:
        return {"ok": False, "erro": erro_valor}
    mp = cfg.get("mercadopago") or {}
    valor = dinheiro(total_corrida(ride, cfg))
    pas = ride.get("passageiro") or {}
    corpo = {
        "transaction_amount": valor,
        "description": f"Corrida {ride['id']} — {ride.get('embarque','')} → {ride.get('destino','')}"[:120],
        "payment_method_id": "pix",
        "payer": {"email": pas.get("email") or f"corrida{ride['id']}@corridas.app",
                  "first_name": (pas.get("nome") or "Passageiro").split()[0]},
        "external_reference": f"corrida-{ride['id']}",
        "notification_url": mp.get("webhook_url") or DEFAULT_CONFIG["mercadopago"]["webhook_url"],
        "application_fee": dinheiro(valor * 5.0 / 100),
        "metadata": {"corrida_id": ride["id"], "device_id": device_id or ""},
    }
    dados, erro = _mp_api(cfg, "POST", "/v1/payments", corpo, device_id)
    if erro:
        return {"ok": False, "erro": erro}
    transacao = ((dados.get("point_of_interaction") or {}).get("transaction_data") or {})
    qr_code = transacao.get("qr_code") or ""
    if not qr_code:
        return {"ok": False, "erro": "Mercado Pago não devolveu o QR Code Pix."}
    ride["mercadopago"] = {
        "payment_id": str(dados.get("id") or ""), "status": dados.get("status", "pending"),
        "metodo_online": "pix", "qr_code": qr_code, "valor": valor,
        "device_id": bool(device_id), "gerado_em": iso(agora()),
    }
    ride["metodo_mp"] = "pix"
    salvar_corrida(ride)
    return {"ok": True, "qr_code": qr_code, "valor": valor,
            "payment_id": ride["mercadopago"]["payment_id"],
            "status": ride["mercadopago"]["status"]}


def buscar_confirmacao_mp(ride: dict, cfg: dict, payment_id: str = "") -> dict:
    """Busca a confirmação no Mercado Pago (não confia no retorno).

    Approved de verdade: marca a corrida, salva o método real e avisa
    passageiro e motorista por push, uma vez só.
    """
    mp_ride = ride.get("mercadopago") or {}
    payment_id = str(payment_id or mp_ride.get("payment_id") or "").strip()
    dados, erro = (None, "")
    if payment_id:
        dados, erro = _mp_api(cfg, "GET", f"/v1/payments/{payment_id}")
    if not dados:
        busca, erro = _mp_api(
            cfg, "GET",
            f"/v1/payments/search?external_reference=corrida-{ride['id']}&sort=date_created&criteria=desc")
        resultados = (busca or {}).get("results") or []
        dados = resultados[0] if resultados else None
    if not dados:
        return {"ok": False, "status": mp_ride.get("status", ""),
                "erro": erro or "Pagamento ainda não encontrado no Mercado Pago."}
    if str(dados.get("external_reference") or "") != f"corrida-{ride['id']}":
        return {"ok": False, "status": "", "erro": "Pagamento não é desta corrida."}
    status = str(dados.get("status") or "")
    ride.setdefault("mercadopago", {}).update({
        "payment_id": str(dados.get("id") or payment_id), "status": status})
    tipo = str(dados.get("payment_type_id") or "")
    metodo = str(dados.get("payment_method_id") or "")
    ride["metodo_mp"] = ("pix" if metodo == "pix" else
                         "debit_card" if tipo == "debit_card" else
                         "credit_card" if tipo == "credit_card" else
                         ride.get("metodo_mp", ""))
    if status == "approved" and not ride["mercadopago"].get("confirmacao_push_enviada"):
        ride["mercadopago"]["confirmacao_push_enviada"] = True
        salvar_corrida(ride)
        enviar_push("motorista", "", "✅ Pagamento confirmado",
                    f"Corrida {ride['id']} paga online.",
                    "/motorista_admin", ride_id=ride["id"],
                    motorista_id=ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
        enviar_push("passageiro", (ride.get("passageiro") or {}).get("telefone", ""),
                    "✅ Pagamento confirmado", f"Sua corrida {ride['id']} está paga.",
                    "/", ride_id=ride["id"])
    else:
        salvar_corrida(ride)
    return {"ok": True, "status": status,
            "payment_id": ride["mercadopago"]["payment_id"]}


def _pagina_retorno_mp(titulo: str, texto: str, cor: str = "#16a34a") -> Response:
    return Response(
        f"""<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{titulo}</title></head>
<body style="font-family:system-ui;background:#111;color:#fff;display:grid;place-items:center;min-height:100vh;margin:0;padding:20px;text-align:center">
<div><h1 style="color:{cor}">{titulo}</h1><p>{texto}</p>
<a href="/" style="display:inline-block;background:#ffd400;color:#111;font-weight:900;padding:14px 22px;border-radius:999px;text-decoration:none">Voltar para o app</a></div>
<script>try{{if(navigator.vibrate)navigator.vibrate([200,100,200])}}catch(e){{}}</script>
</body></html>""", mimetype="text/html")


@app.route("/success")
def pagamento_success():
    """Retorno aprovado: busca a confirmação no Mercado Pago."""
    ride_id = request.args.get("corrida", "")
    ride = obter_corrida(int(ride_id)) if ride_id.isdigit() else None
    if not ride:
        return redirect("/")
    cfg = load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    payment_id = (request.args.get("payment_id")
                  or request.args.get("collection_id") or "")
    resultado = buscar_confirmacao_mp(ride, cfg, payment_id)
    if resultado.get("status") == "approved":
        return _pagina_retorno_mp(
            "✅ Pagamento confirmado",
            f"Sua corrida {ride['id']} está paga. O motorista já foi avisado.")
    return _pagina_retorno_mp(
        "⏳ Confirmando pagamento",
        "O Mercado Pago ainda está confirmando. Volte para o app que a "
        "confirmação aparece na tela da corrida.", "#f59e0b")


@app.route("/recusado")
def pagamento_recusado():
    return _pagina_retorno_mp(
        "Pagamento recusado",
        "O pagamento não foi aprovado. Volte para o app e escolha outra "
        "forma de pagamento.", "#dc2626")


@app.route("/api/corridas/<int:ride_id>/mercadopago/status", methods=["POST"])
def api_corrida_mp_status(ride_id):
    ride = obter_corrida(ride_id)
    dados = request.get_json(force=True, silent=True) or {}
    if not ride or dados.get("codigo") != ride.get("codigo"):
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    cfg = load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    return jsonify(buscar_confirmacao_mp(ride, cfg))


@app.route("/pagamento/retorno")
def pagamento_retorno():
    ride_id = request.args.get("corrida", "")
    status = request.args.get("status", "")
    ride = obter_corrida(int(ride_id)) if ride_id.isdigit() else None
    if ride and status == "approved":
        cfg = load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
        resultado = buscar_confirmacao_mp(
            ride, cfg, request.args.get("payment_id") or request.args.get("collection_id") or "")
        if resultado.get("status") == "approved":
            return _pagina_retorno_mp(
                "✅ Pagamento confirmado",
                f"Sua corrida {ride['id']} está paga. O motorista já foi avisado.")
        return _pagina_retorno_mp(
            "⏳ Confirmando pagamento",
            "O Mercado Pago ainda está confirmando. Volte para o app que a "
            "confirmação aparece na tela da corrida.", "#f59e0b")
    return redirect("/")

@app.route("/api/admin/mercadopago/sincronizar", methods=["POST"])
@proteger_admin
def api_admin_mp_sincronizar():
    dados = request.get_json(silent=True) or {}
    resultado = sincronizar_transacoes_mp(load_config(), dados.get("dias") or 62)
    return jsonify(resultado), (200 if resultado["ok"] else 422)


@app.route("/api/cron/sincronizar-mp", methods=["POST"])
def api_cron_sincronizar_mp():
    """Rotina diária: agende um POST aqui com o header X-Cron-Secret
    igual ao CRON_SECRET do .env (Render Cron, crontab etc.)."""
    segredo = os.getenv("CRON_SECRET", "").strip()
    if not segredo or not secrets.compare_digest(
            request.headers.get("X-Cron-Secret", ""), segredo):
        return jsonify({"ok": False, "erro": "Não autorizado."}), 403
    resultado = sincronizar_transacoes_mp(load_config(), 7)
    return jsonify(resultado), (200 if resultado["ok"] else 422)


@app.route("/api/corridas/<int:ride_id>/mercadopago/checkout", methods=["POST"])
def api_corrida_mp_checkout(ride_id):
    cfg = load_config()
    ride = obter_corrida(ride_id)
    dados = request.get_json(force=True, silent=True) or {}
    if not ride or dados.get("codigo") != ride.get("codigo"):
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    if ride.get("pagamento") != "Mercado Pago":
        return jsonify({"ok": False, "erro": "Esta corrida não é Mercado Pago."}), 422
    if ride.get("status") not in ("aceita", "aguardando", "em_andamento"):
        return jsonify({"ok": False, "erro": "Aguarde o motorista aceitar para pagar."}), 422
    metodo_online = str(dados.get("metodo_online") or "preferencia").strip()
    if metodo_online not in ("pix", "debito", "preferencia"):
        metodo_online = "preferencia"
    device_id = str(dados.get("device_id") or "").strip()
    if metodo_online == "pix":
        resultado = criar_pagamento_pix_mp(ride, cfg, device_id)
    else:
        resultado = criar_preferencia_mercadopago(ride, cfg, device_id, metodo_online)
    return jsonify(resultado), (200 if resultado["ok"] else 422)


@app.route("/api/corridas/<int:ride_id>/comprovante")
def api_corrida_comprovante(ride_id):
    """Comprovante de pagamento online aprovado, pra baixar."""
    ride = obter_corrida(ride_id)
    if not ride or request.args.get("codigo") != ride.get("codigo"):
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    cfg = load_config(ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID)
    resultado = buscar_confirmacao_mp(ride, cfg)
    if resultado.get("status") != "approved":
        return jsonify({"ok": False,
                        "erro": "Pagamento ainda não aprovado."}), 422
    mp_ride = ride.get("mercadopago") or {}
    valor = dinheiro(mp_ride.get("valor") or total_corrida(ride, cfg))
    metodo = {"pix": "Pix online", "debit_card": "Cartão de débito online",
              "credit_card": "Cartão de crédito online"}.get(
                  ride.get("metodo_mp", ""), "Pagamento online")
    motorista = (cfg.get("motorista") or {}).get("nome", "")
    pas = ride.get("passageiro") or {}
    html = f"""<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8">
<title>Comprovante corrida {ride['id']}</title></head>
<body style="font-family:system-ui;max-width:480px;margin:30px auto;padding:24px;color:#111">
<h1 style="color:#16a34a">✅ Pagamento confirmado</h1>
<p><b>Comprovante de pagamento — corrida nº {ride['id']}</b></p>
<p>Valor pago: <b>R$ {valor:.2f}</b><br>Forma: {metodo} (Mercado Pago)<br>
Código do pagamento: {mp_ride.get('payment_id','')}<br>
Passageiro: {pas.get('nome','')}<br>Motorista: {motorista}<br>
Embarque: {ride.get('embarque','')}<br>Destino: {ride.get('destino','')}<br>
Data: {ride.get('criado_em','')}</p>
<p style="color:#555">Pagamento aprovado no Mercado Pago. Guarde este comprovante.</p>
</body></html>"""
    return Response(html, mimetype="text/html", headers={
        "Content-Disposition":
            f"attachment; filename=comprovante-corrida-{ride['id']}.html"})


@app.route("/api/admin/corridas/<int:ride_id>/video")
@proteger_admin
def api_admin_video_entrega(ride_id):
    ride = obter_corrida(ride_id)
    if ride and (ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID) != _motorista_id_sessao():
        return jsonify({"ok": False, "erro": "Vídeo não encontrado."}), 404
    nome = (ride or {}).get("video_entrega") or ""
    if not ride or not nome or Path(nome).name != nome:
        return jsonify({"ok": False, "erro": "Vídeo não encontrado."}), 404
    pasta = UPLOADS_DIR / "entregas"
    if not (pasta / nome).exists():
        return jsonify({"ok": False, "erro": "Vídeo não está mais neste servidor."}), 404
    return send_from_directory(pasta, nome, mimetype=VIDEO_EXTENSOES.get(Path(nome).suffix.lower(), "video/mp4"))


@app.route("/api/admin/corridas")
@proteger_admin
def api_admin_corridas():
    eu = _motorista_id_sessao()
    principal = _principal_equipe(eu)
    rides = []
    for r in listar_corridas():
        r = _expirar_solicitada(r)
        dono = r.get("motorista_id") or MOTORISTA_PRINCIPAL_ID
        equipe = r.get("equipe_principal_id") or _principal_equipe(dono)
        visivel_equipe = equipe == principal and r.get("status") in STATUS_ATIVOS
        if dono != eu and not visivel_equipe:
            continue
        if r.get("status") == "solicitada" and eu in (r.get("recusada_por") or []):
            continue
        item = corrida_publica(r, load_config(dono), admin=True)
        item["aceita_por_outro"] = bool(r.get("aceito_por_id") and r.get("aceito_por_id") != eu)
        item["pode_agir"] = dono == eu or r.get("status") == "solicitada"
        rides.append(item)
    return jsonify({"ok": True, "corridas": rides, "banco": banco_info(),
                    "avaliacao_motorista": resumo_avaliacoes(eu)})


@app.route("/api/admin/corridas/<int:ride_id>/reembolsar", methods=["POST"])
@proteger_admin
def api_admin_reembolsar(ride_id):
    """Reembolso total do pagamento online, pelo motorista."""
    ride = obter_corrida(ride_id)
    if not ride or (ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID) != _motorista_id_sessao():
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    cfg = load_config(_motorista_id_sessao())
    mp_ride = ride.get("mercadopago") or {}
    if mp_ride.get("status") == "refunded":
        return jsonify({"ok": False, "erro": "Esta corrida já foi reembolsada."}), 422
    if not mp_ride.get("payment_id") or mp_ride.get("status") != "approved":
        buscar_confirmacao_mp(ride, cfg)
        mp_ride = ride.get("mercadopago") or {}
    if mp_ride.get("status") != "approved" or not mp_ride.get("payment_id"):
        return jsonify({"ok": False,
                        "erro": "Só dá pra reembolsar pagamento online aprovado."}), 422
    dados, erro = _mp_api(cfg, "POST",
                          f"/v1/payments/{mp_ride['payment_id']}/refunds", {})
    if erro:
        return jsonify({"ok": False, "erro": f"Reembolso recusado: {erro}"}), 422
    ride["mercadopago"]["status"] = "refunded"
    ride["mercadopago"]["reembolso"] = {
        "id": str(dados.get("id") or ""), "valor": dados.get("amount"),
        "em": iso(agora())}
    salvar_corrida(ride)
    enviar_push("passageiro", (ride.get("passageiro") or {}).get("telefone", ""),
                "↩️ Reembolso feito",
                f"O valor da corrida {ride['id']} foi reembolsado pelo motorista.",
                "/", ride_id=ride["id"])
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg, admin=True)})


@app.route("/api/admin/corridas/<int:ride_id>/<acao>", methods=["POST"])
@proteger_admin
def api_admin_acao(ride_id, acao):
    eu = _motorista_id_sessao()
    ride = obter_corrida(ride_id)
    if not ride:
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    dono = ride.get("motorista_id") or MOTORISTA_PRINCIPAL_ID
    equipe = ride.get("equipe_principal_id") or _principal_equipe(dono)
    da_equipe = equipe == _principal_equipe(eu)
    # Equipe vê solicitação/aceite; depois do aceite só quem aceitou age.
    if dono != eu and not (da_equipe and ride.get("status") == "solicitada" and acao in ("aceitar", "enviar-valor", "cancelar-motorista")):
        if da_equipe and ride.get("aceito_por_id"):
            return jsonify({"ok": False, "ja_aceita": True,
                            "erro": f"Corrida já aceita por {ride.get('aceito_por_nome') or 'outro motorista'}."}), 409
        return jsonify({"ok": False, "erro": "Corrida não encontrada."}), 404
    cfg = load_config(dono)
    dados = request.get_json(silent=True) or {}
    if acao in ("aceitar", "cheguei", "iniciar"):
        # Sem valor concordado não aceita nem anda com a corrida
        # (vale também para corrida antiga já aceita a confirmar).
        erro_valor = erro_aceitar_sem_valor(ride)
        if erro_valor:
            return jsonify({"ok": False, "erro": erro_valor}), 422
    if acao == "aceitar" and ride["status"] == "solicitada":
        with _lock:
            atual = obter_corrida(ride_id) or {}
            if atual.get("status") != "solicitada":
                return jsonify({"ok": False, "ja_aceita": True, "erro": f"Corrida já aceita por {atual.get('aceito_por_nome') or 'outro motorista'}."}), 409
            telefone = normalizar_telefone((atual.get("passageiro") or {}).get("telefone"))
            for outra in listar_corridas():
                if outra.get("id") != ride_id and outra.get("status") in ("aceita", "aguardando", "em_andamento") and normalizar_telefone((outra.get("passageiro") or {}).get("telefone")) == telefone:
                    return jsonify({"ok": False, "ja_aceita": True, "erro": "Este passageiro já tem outra corrida aceita."}), 409
            ride = atual
            ride["status"] = "aceita"
            ride["motorista_id"] = eu
            ride["aceito_por_id"] = eu
            ride["aceito_por_nome"] = _nome_motorista(eu)
            ride["aceito_em"] = iso(agora())
            ride["aceito_em_ts"] = time.time()
            cfg = load_config(eu)
            ride["veiculo"] = cfg.get("veiculo") or ride.get("veiculo")
            salvar_corrida(ride)
        # Avisa os outros da equipe que já foi aceita.
        for mid in _equipe_ids(eu):
            if mid != eu:
                enviar_push("motorista", "", "Corrida já aceita", f"{ride['aceito_por_nome']} aceitou a corrida #{ride['id']}.", "/motorista_admin?secao=corridas", ride_id=ride["id"], motorista_id=mid)
    elif acao == "cheguei" and ride["status"] == "aceita":
        ride["status"] = "aguardando"
        ride["espera_inicio_ts"] = time.time()
    elif acao == "iniciar" and ride["status"] in ("aceita", "aguardando"):
        if ride["status"] == "aguardando":
            espera = espera_atual(ride, cfg)
            ride["espera_segundos"] = espera["segundos"]
            ride["valor_espera"] = espera["valor"]
        ride["status"] = "em_andamento"
    elif acao == "enviar-valor":
        # Distância/valor a confirmar: o MOTORISTA envia o valor que
        # vai cobrar; o passageiro confirma na tela dele antes de
        # qualquer cobrança. Reenviar troca o valor aguardando.
        if ride["status"] not in STATUS_ATIVOS:
            return jsonify({"ok": False, "erro": "Corrida encerrada: valor não muda mais."}), 422
        if dinheiro(ride.get("valor_corrida") or 0) > 0:
            return jsonify({"ok": False, "erro": "Esta corrida já tem valor definido."}), 422
        bruto = str(dados.get("valor") or "").replace("R$", "").strip()
        bruto = bruto.replace(".", "").replace(",", ".") if "," in bruto else bruto
        try:
            valor_enviar = dinheiro(float(bruto))
        except (TypeError, ValueError):
            valor_enviar = 0
        if valor_enviar <= 0 or valor_enviar > 100000:
            return jsonify({"ok": False, "erro": "Informe o valor que você vai cobrar (maior que zero)."}), 400
        ride["valor_proposto_motorista"] = valor_enviar
        ride["valor_proposto_em"] = iso(agora())
        ride["valor_recusado_em"] = ""
        ride["pix"] = {}
        ride["mercadopago"] = {}
    elif acao == "gerar-pix":
        erro_valor = erro_cobranca_sem_valor(ride, cfg)
        if erro_valor:
            return jsonify({"ok": False, "erro": erro_valor}), 422
        valor = total_corrida(ride, cfg)
        resultado = gerar_cobranca_pix(ride, cfg, valor, "Corrida")
        if not resultado["ok"]:
            return jsonify(resultado), 422
    elif acao == "confirmar-pagamento-finalizar":
        if ride["status"] != "cancelada":
            erro_valor = erro_cobranca_sem_valor(ride, cfg)
            if erro_valor:
                return jsonify({"ok": False, "erro": erro_valor}), 422
        # Entrega com código: só finaliza digitando o código que o
        # motorista pegar com quem recebeu. Errado/sem código: recusa
        # sem mexer em nada. Sem código na entrega: finaliza normal.
        # Taxa de cancelamento (corrida cancelada) não pede código.
        if ride.get("entrega_codigo_hash") and ride["status"] != "cancelada" \
                and not ride.get("entrega_codigo_confirmado_em"):
            informado = _normalizar_codigo_entrega(dados.get("codigo_entrega"))
            esperado = _hash_codigo_entrega(ride.get("codigo", ""), informado)
            if not informado or not secrets.compare_digest(
                    esperado, str(ride.get("entrega_codigo_hash") or "")):
                return jsonify({"ok": False, "erro":
                                "Código da entrega incorreto: peça o código "
                                "a quem recebeu e digite para finalizar.",
                                "codigo_entrega_necessario": True}), 422
            ride["entrega_codigo_confirmado_em"] = iso(agora())
        # Só o motorista confirma pagamento e finaliza.
        metodo = str(dados.get("metodo_mp") or "").strip().lower()
        if metodo in ("pix", "credit_card", "debit_card"):
            ride["metodo_mp"] = metodo
        if ride["status"] == "aguardando":
            espera = espera_atual(ride, cfg)
            ride["espera_segundos"] = espera["segundos"]
            ride["valor_espera"] = espera["valor"]
        if ride.get("pix"):
            ride["pix"]["confirmado_em"] = iso(agora())
        if ride["status"] == "cancelada" and ride.get("taxa_cancelamento_pendente"):
            ride["taxa_cancelamento_pendente"] = False
            ride["taxa_cancelamento_paga_em"] = iso(agora())
        if ride["status"] != "cancelada":
            ride["status"] = "finalizada"
    elif acao == "cancelar-motorista" and ride["status"] in STATUS_ATIVOS:
        if ride["status"] == "solicitada" and len(_equipe_ids(eu)) > 1:
            recusadas = list(ride.get("recusada_por") or [])
            if eu not in recusadas: recusadas.append(eu)
            ride["recusada_por"] = recusadas
        else:
            ride["status"] = "cancelada"
            ride["cancelado_por"] = "motorista"
            ride["taxa_cancelamento"] = 0
            ride["taxa_cancelamento_pendente"] = False
    elif acao == "localizacao":
        try:
            ride["motorista_loc"] = {
                "lat": float(dados["lat"]), "lng": float(dados["lng"]),
                "atualizado_em": iso(agora()),
            }
        except (KeyError, TypeError, ValueError):
            return jsonify({"ok": False, "erro": "Localização inválida."}), 400
    else:
        return jsonify({"ok": False, "erro": f"Ação '{acao}' não vale para corrida '{ride['status']}'."}), 422
    ride["atualizado_em"] = iso(agora())
    salvar_corrida(ride)
    if acao in ("aceitar", "cheguei", "confirmar-pagamento-finalizar",
                "cancelar-motorista", "gerar-pix", "enviar-valor"):
        notificar_push_passageiro(ride, acao, cfg)
    return jsonify({"ok": True, "corrida": corrida_publica(ride, cfg, admin=True)})


PERIODOS_RELATORIO = ("hoje", "7dias", "30dias", "tudo")


def _inicio_periodo(periodo: str):
    """Timestamp inicial do período (dia no fuso de Brasília, UTC-3)."""
    if periodo == "tudo":
        return None
    brasilia = timezone(timedelta(hours=-3))
    agora_br = datetime.now(brasilia)
    if periodo == "hoje":
        inicio = agora_br.replace(hour=0, minute=0, second=0, microsecond=0)
    elif periodo == "7dias":
        inicio = agora_br - timedelta(days=7)
    elif periodo == "30dias":
        inicio = agora_br - timedelta(days=30)
    else:
        return None
    return inicio.timestamp()


def taxas_financeiro(cfg: dict) -> dict:
    # Taxas reais do Mercado Pago, fixas: Pix 0,99%, débito 3,99%,
    # crédito 4,99%. Nunca derivadas de transação nem editáveis —
    # derivar já mostrou 1,67% no Pix, errado.
    return {"pix": 0.99, "credit_card": 4.99, "debit_card": 3.99,
            "comissao_percent": 5.0}


def _transacoes_por_corrida() -> dict:
    mapa = {}
    for t in listar_transacoes_mp():
        if t.get("corrida_id") and t.get("status") == "approved":
            mapa.setdefault(int(t["corrida_id"]), t)
    return mapa


def financeiro_corrida(ride: dict, cfg: dict, valor: float,
                       transacao: dict | None = None) -> dict:
    """Taxa MP pelo método real + comissão marketplace + combustível.

    Comissão marketplace SOMENTE sobre recebimento pelo Mercado Pago.
    Dinheiro e Pix pela chave própria do motorista: comissão zero.
    """
    fin = cfg.get("financeiro") or {}
    taxas = taxas_financeiro(cfg)
    metodo = ""
    taxa = 0.0
    taxa_percent = 0.0
    taxa_real = False
    if ride.get("pagamento") == "Mercado Pago":
        metodo = str((transacao or {}).get("metodo") or ride.get("metodo_mp")
                     or (ride.get("mercadopago") or {}).get("metodo") or "")
        if transacao and transacao.get("taxa_mp") is not None and float(transacao.get("taxa_mp") or 0) > 0:
            taxa = dinheiro(transacao["taxa_mp"])  # fee_details real da API
            taxa_real = True
            taxa_percent = round(taxa * 100 / valor, 2) if valor else 0.0
        elif metodo in taxas:
            taxa_percent = taxas[metodo]
            taxa = dinheiro(valor * taxa_percent / 100)
        else:
            # Método ainda não identificado: estimativa pela taxa de
            # crédito configurada, marcada como não identificada.
            taxa_percent = taxas["credit_card"]
            taxa = dinheiro(valor * taxa_percent / 100)
    comissao_aplica = ride.get("pagamento") == "Mercado Pago"
    comissao_percent_aplicado = taxas["comissao_percent"] if comissao_aplica else 0.0
    comissao = dinheiro(valor * comissao_percent_aplicado / 100)
    if transacao and float(transacao.get("comissao_mp") or 0) > 0:
        comissao = dinheiro(transacao["comissao_mp"])  # real, da API
    km = float(ride.get("distancia_km") or 0)
    consumo = float(fin.get("consumo_km_litro") or 0)
    litros = km / consumo if consumo else 0.0
    gasto = dinheiro(litros * float(fin.get("combustivel_preco") or 0))
    return {
        "metodo_mp": metodo,
        "metodo_rotulo": (ROTULOS_METODO_MP.get(metodo, metodo)
                          if ride.get("pagamento") == "Mercado Pago"
                          else ride.get("pagamento", "")),
        "taxa_mp": taxa, "taxa_mp_percent": taxa_percent,
        "taxa_mp_real": taxa_real,
        "comissao": comissao,
        "comissao_percent": comissao_percent_aplicado,
        "comissao_percent_configurado": taxas["comissao_percent"],
        "comissao_aplica": comissao_aplica,
        "litros": round(litros, 2), "combustivel": gasto,
        # Dinâmico já está DENTRO do valor bruto; aqui vai separado só
        # para o relatório/Carnê-Leão mostrarem quanto veio do pico.
        "valor_dinamico": dinheiro(ride.get("valor_dinamico") or 0),
        "lucro": dinheiro(valor - taxa - comissao - gasto),
    }


def normalizar_outros_gastos(itens) -> list:
    """Outros gastos do veículo (óleo, manutenção...): descrição/valor/data."""
    saida = []
    for item in (itens or [])[:60]:
        if not isinstance(item, dict):
            continue
        descricao = str(item.get("descricao") or "").strip()[:80]
        try:
            valor = dinheiro(float(str(item.get("valor") or 0).replace(",", ".")))
        except (TypeError, ValueError):
            valor = 0.0
        data = str(item.get("data") or "").strip()[:10]
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", data):
            data = _hoje_brasilia()
        if descricao and valor > 0:
            saida.append({"descricao": descricao, "valor": valor, "data": data})
    return saida


def _outros_gastos_periodo(cfg: dict, inicio_ts=None, fim_ts=None) -> tuple:
    brasilia = timezone(timedelta(hours=-3))
    itens, total = [], 0.0
    for item in normalizar_outros_gastos((cfg.get("financeiro") or {}).get("outros_gastos")):
        try:
            ts = datetime.fromisoformat(item["data"]).replace(tzinfo=brasilia).timestamp()
        except ValueError:
            continue
        if inicio_ts is not None and ts < inicio_ts:
            continue
        if fim_ts is not None and ts >= fim_ts:
            continue
        itens.append(item); total += item["valor"]
    return itens, dinheiro(total)


def relatorio(cfg: dict, periodo: str = "tudo") -> dict:
    if periodo not in PERIODOS_RELATORIO:
        periodo = "tudo"
    inicio_ts = _inicio_periodo(periodo)
    fin = cfg["financeiro"]
    transacoes = _transacoes_por_corrida()
    linhas = []
    bruto = taxas = comissoes = combustivel_total = km_total = a_receber = 0.0
    dinamico_total = 0.0
    por_pagamento = {}
    taxas_por_metodo = {"pix": 0.0, "credit_card": 0.0, "debit_card": 0.0,
                        "nao_identificado": 0.0}
    receitas_por_metodo = {"pix": 0.0, "dinheiro": 0.0, "credit_card": 0.0,
                           "debit_card": 0.0, "nao_identificado": 0.0}
    for ride in listar_corridas(cfg.get("_motorista_id")):
        pub = corrida_publica(ride, cfg, admin=True)
        if ride["status"] in STATUS_ATIVOS:
            a_receber += pub["valor_total"]
        if ride["status"] != "finalizada":
            continue
        if inicio_ts is not None and (ride.get("criado_em_ts") or 0) < inicio_ts:
            continue
        valor = pub["valor_total"]
        fc = financeiro_corrida(ride, cfg, valor, transacoes.get(ride["id"]))
        km = float(ride.get("distancia_km") or 0)
        bruto += valor; taxas += fc["taxa_mp"]; comissoes += fc["comissao"]
        combustivel_total += fc["combustivel"]; km_total += km
        dinamico_total += fc["valor_dinamico"]
        por_pagamento[ride.get("pagamento", "")] = dinheiro(
            por_pagamento.get(ride.get("pagamento", ""), 0) + valor)
        if ride.get("pagamento") == "Mercado Pago":
            chave = fc["metodo_mp"] if fc["metodo_mp"] in taxas_por_metodo else "nao_identificado"
            taxas_por_metodo[chave] = dinheiro(taxas_por_metodo[chave] + fc["taxa_mp"])
            receitas_por_metodo[chave] = dinheiro(receitas_por_metodo[chave] + valor)
        elif ride.get("pagamento") == "Pix":
            receitas_por_metodo["pix"] = dinheiro(receitas_por_metodo["pix"] + valor)
        else:
            receitas_por_metodo["dinheiro"] = dinheiro(receitas_por_metodo["dinheiro"] + valor)
        linhas.append({**pub, "bruto": valor, **fc})
    outros_itens, outros_total = _outros_gastos_periodo(cfg, inicio_ts)
    return {
        "periodo": periodo,
        "corridas": linhas,
        "resumo": {
            "faturamento_bruto": dinheiro(bruto),
            "preco_dinamico": dinheiro(dinamico_total),
            "taxa_mercadopago": dinheiro(taxas),
            "taxas_por_metodo": taxas_por_metodo,
            "receitas_por_metodo": receitas_por_metodo,
            "comissao_marketplace": dinheiro(comissoes),
            "comissao_percent": taxas_financeiro(cfg)["comissao_percent"],
            "gasto_combustivel": dinheiro(combustivel_total),
            "outros_gastos": outros_total,
            "outros_gastos_itens": outros_itens,
            "gasto_veiculo": dinheiro(combustivel_total + outros_total),
            "lucro": dinheiro(bruto - taxas - comissoes - combustivel_total - outros_total),
            "km_rodados": round(km_total, 1),
            "corridas_finalizadas": len(linhas),
            "ticket_medio": dinheiro(bruto / len(linhas)) if linhas else 0.0,
            "a_receber": dinheiro(a_receber),
            "por_pagamento": por_pagamento,
            "sem_distancia": sum(1 for l in linhas if not l.get("distancia_km")),
        },
        "financeiro": fin,
    }


_ULTIMA_SINC_RELATORIO = {}


def _sincronizar_mp_relatorio(cfg: dict) -> None:
    """Relatório sempre com dado direto da API do Mercado Pago.

    Sincroniza antes de montar (desde o cadastro, teto de 366 dias),
    no máximo uma vez a cada 5 minutos por motorista pra não travar
    a tela. Falha de API não quebra o relatório.
    """
    mid = cfg.get("_motorista_id") or MOTORISTA_PRINCIPAL_ID
    agora_ts = agora().timestamp()
    if agora_ts - _ULTIMA_SINC_RELATORIO.get(mid, 0) < 300:
        return
    _ULTIMA_SINC_RELATORIO[mid] = agora_ts
    try:
        sincronizar_transacoes_mp(cfg, 366)
    except Exception:
        pass


@app.route("/api/admin/relatorio")
@proteger_admin
def api_admin_relatorio():
    periodo = request.args.get("periodo", "tudo")
    cfg = load_config()
    _sincronizar_mp_relatorio(cfg)
    return jsonify({"ok": True, **relatorio(cfg, periodo)})


@app.route("/api/admin/relatorio.csv")
@proteger_admin
def api_admin_relatorio_csv():
    cfg = load_config()
    _sincronizar_mp_relatorio(cfg)
    rel = relatorio(cfg, request.args.get("periodo", "tudo"))
    saida = io.StringIO()
    escritor = csv.writer(saida, delimiter=";")
    escritor.writerow(["Relatório de corridas"])
    escritor.writerow(["Corrida", "Data", "Passageiro", "WhatsApp", "Embarque", "Paradas", "Destino",
                       "Distância (km)", "Pagamento", "Método Mercado Pago", "Bruto (R$)",
                       "Preço dinâmico incluído no bruto (R$)",
                       "Taxa Mercado Pago (R$)", "Comissão marketplace — só Mercado Pago (R$)",
                       "Combustível (litros)", "Combustível (R$)", "Lucro (R$)", "Status"])
    for l in rel["corridas"]:
        escritor.writerow([
            l["id"], (l.get("criado_em") or "")[:16].replace("T", " "),
            (l.get("passageiro") or {}).get("nome", ""), (l.get("passageiro") or {}).get("telefone", ""),
            l.get("embarque", ""), " | ".join(l.get("paradas") or []), l.get("destino", ""),
            str(l.get("distancia_km") or "").replace(".", ","), l.get("pagamento", ""),
            l.get("metodo_rotulo", ""),
            f"{l['bruto']:.2f}".replace(".", ","),
            f"{l.get('valor_dinamico', 0):.2f}".replace(".", ","),
            f"{l['taxa_mp']:.2f}".replace(".", ","),
            f"{l.get('comissao', 0):.2f}".replace(".", ","),
            str(l["litros"]).replace(".", ","), f"{l['combustivel']:.2f}".replace(".", ","),
            f"{l['lucro']:.2f}".replace(".", ","), "Finalizada",
        ])
    r = rel["resumo"]
    escritor.writerow([])
    escritor.writerow(["Resumo do período"])
    for rotulo, chave in (("Faturamento bruto (R$)", "faturamento_bruto"),
                          ("Preço dinâmico incluído no bruto (R$)", "preco_dinamico"),
                          ("Taxa Mercado Pago (R$)", "taxa_mercadopago"),
                          ("Comissão marketplace — só Mercado Pago (R$)", "comissao_marketplace"),
                          ("Gasto com combustível (R$)", "gasto_combustivel"),
                          ("Outros gastos do veículo (R$)", "outros_gastos"),
                          ("Lucro (R$)", "lucro"), ("Km rodados", "km_rodados"),
                          ("Ticket médio (R$)", "ticket_medio"), ("A receber (R$)", "a_receber")):
        escritor.writerow([rotulo, str(r[chave]).replace(".", ",")])
    return Response("\ufeff" + saida.getvalue(), mimetype="text/csv; charset=utf-8",
                    headers={"Content-Disposition": "attachment; filename=relatorio-corridas.csv"})


# ------------------------------------------------------- Carnê-Leão 🦁
# Controle/relatório para conferência (contador). NÃO calcula alíquota
# nem imposto automaticamente e NÃO promete documento "perfeito para o
# governo": regras fiscais dependem da situação completa do motorista.
AVISO_CARNE_LEAO = (
    "Controle para conferência: confira os valores com seu contador antes "
    "de declarar ou pagar imposto. Este relatório não calcula alíquota "
    "nem imposto automaticamente, porque isso depende dos seus dados "
    "fiscais completos e da sua atividade.")


def _ano_mes(args) -> tuple[int, int]:
    hoje = datetime.now(timezone(timedelta(hours=-3)))
    try:
        ano = int(args.get("ano") or hoje.year)
        mes = int(args.get("mes") or hoje.month)
    except (TypeError, ValueError):
        ano, mes = hoje.year, hoje.month
    return ano, max(1, min(12, mes))


def carne_leao(cfg: dict, ano: int, mes: int) -> dict:
    brasilia = timezone(timedelta(hours=-3))
    inicio = datetime(ano, mes, 1, tzinfo=brasilia).timestamp()
    fim = datetime(ano + (mes == 12), (mes % 12) + 1, 1,
                   tzinfo=brasilia).timestamp()
    transacoes_map = _transacoes_por_corrida()
    receitas = {"pix": 0.0, "dinheiro": 0.0, "credit_card": 0.0,
                "debit_card": 0.0, "nao_identificado": 0.0}
    bruto = taxas = comissoes = combustivel = km_total = 0.0
    dinamico_total = 0.0
    corridas = []
    for ride in listar_corridas(cfg.get("_motorista_id")):
        ts = ride.get("criado_em_ts") or 0
        if ride.get("status") != "finalizada" or not (inicio <= ts < fim):
            continue
        pub = corrida_publica(ride, cfg, admin=True)
        valor = pub["valor_total"]
        fc = financeiro_corrida(ride, cfg, valor, transacoes_map.get(ride["id"]))
        bruto += valor; taxas += fc["taxa_mp"]; comissoes += fc["comissao"]
        combustivel += fc["combustivel"]; km_total += float(ride.get("distancia_km") or 0)
        dinamico_total += fc["valor_dinamico"]
        if ride.get("pagamento") == "Mercado Pago":
            chave = fc["metodo_mp"] if fc["metodo_mp"] in receitas else "nao_identificado"
        elif ride.get("pagamento") == "Pix":
            chave = "pix"
        else:
            chave = "dinheiro"
        receitas[chave] = dinheiro(receitas[chave] + valor)
        corridas.append({**pub, "bruto": valor, **fc})
    outros_itens, outros_total = _outros_gastos_periodo(cfg, inicio, fim)
    prefixo = f"{ano:04d}-{mes:02d}"
    transacoes = [t for t in listar_transacoes_mp(cfg.get("_motorista_id"))
                  if t.get("status") == "approved"
                  and str(t.get("data", "")).startswith(prefixo)]
    return {
        "ano": ano, "mes": mes,
        "periodo_rotulo": f"{('janeiro','fevereiro','março','abril','maio','junho','julho','agosto','setembro','outubro','novembro','dezembro')[mes-1]} de {ano}",
        "receitas_por_metodo": receitas,
        "resumo": {
            "receita_bruta": dinheiro(bruto),
            "preco_dinamico": dinheiro(dinamico_total),
            "taxas_mercadopago": dinheiro(taxas),
            "comissao_marketplace": dinheiro(comissoes),
            "comissao_percent": taxas_financeiro(cfg)["comissao_percent"],
            "combustivel": dinheiro(combustivel),
            "outros_gastos": outros_total,
            "outros_gastos_itens": outros_itens,
            "liquido": dinheiro(bruto - taxas - comissoes - combustivel - outros_total),
            "km_rodados": round(km_total, 1),
            "corridas_finalizadas": len(corridas),
        },
        "corridas": corridas,
        "transacoes_mp": transacoes,
        "transacoes_resumo": {
            "quantidade": len(transacoes),
            "bruto": dinheiro(sum(t.get("valor_bruto") or 0 for t in transacoes)),
            "taxas": dinheiro(sum(t.get("taxa_mp") or 0 for t in transacoes)),
            "liquido": dinheiro(sum(t.get("valor_liquido") or 0 for t in transacoes)),
        },
        "aviso": AVISO_CARNE_LEAO,
    }


def _brl(v) -> str:
    return f"{float(v or 0):.2f}".replace(".", ",")


@app.route("/api/admin/carne-leao")
@proteger_admin
def api_admin_carne_leao():
    ano, mes = _ano_mes(request.args)
    return jsonify({"ok": True, **carne_leao(load_config(), ano, mes)})


@app.route("/api/admin/carne-leao.csv")
@proteger_admin
def api_admin_carne_leao_csv():
    ano, mes = _ano_mes(request.args)
    dados = carne_leao(load_config(), ano, mes)
    saida = io.StringIO()
    w = csv.writer(saida, delimiter=";")
    w.writerow([f"Carnê-Leão — controle para conferência — {mes:02d}/{ano}"])
    w.writerow([AVISO_CARNE_LEAO])
    w.writerow([])
    w.writerow(["Receitas por método (corridas finalizadas)"])
    for rotulo, chave in (("Pix", "pix"), ("Dinheiro", "dinheiro"),
                          ("Cartão de crédito (Mercado Pago)", "credit_card"),
                          ("Cartão de débito (Mercado Pago)", "debit_card"),
                          ("Mercado Pago (método não identificado)", "nao_identificado")):
        w.writerow([rotulo, _brl(dados["receitas_por_metodo"][chave])])
    r = dados["resumo"]
    w.writerow([])
    w.writerow(["Resumo"])
    for rotulo, chave in (("Receita bruta (R$)", "receita_bruta"),
                          ("Preço dinâmico incluído na receita (R$)", "preco_dinamico"),
                          ("Taxas Mercado Pago (R$)", "taxas_mercadopago"),
                          (f"Comissão marketplace {r['comissao_percent']}% — só Mercado Pago (R$)", "comissao_marketplace"),
                          ("Combustível (R$)", "combustivel"),
                          ("Outros gastos do veículo (R$)", "outros_gastos"),
                          ("Líquido (R$)", "liquido"), ("Km rodados", "km_rodados"),
                          ("Corridas finalizadas", "corridas_finalizadas")):
        w.writerow([rotulo, str(r[chave]).replace(".", ",")])
    w.writerow([])
    w.writerow(["Transações Mercado Pago aprovadas sincronizadas"])
    w.writerow(["ID", "Data", "Método", "Bruto (R$)", "Taxa MP (R$)",
                "Líquido (R$)", "Referência"])
    for t in dados["transacoes_mp"]:
        w.writerow([t["id"], str(t.get("data", ""))[:16].replace("T", " "),
                    t.get("metodo_rotulo", ""), _brl(t.get("valor_bruto")),
                    _brl(t.get("taxa_mp")), _brl(t.get("valor_liquido")),
                    t.get("external_reference", "")])
    return Response("\ufeff" + saida.getvalue(), mimetype="text/csv; charset=utf-8",
                    headers={"Content-Disposition":
                             f"attachment; filename=carne-leao-{ano}-{mes:02d}.csv"})


@app.route("/api/admin/carne-leao.html")
@proteger_admin
def api_admin_carne_leao_html():
    ano, mes = _ano_mes(request.args)
    d = carne_leao(load_config(), ano, mes)
    r, rec = d["resumo"], d["receitas_por_metodo"]
    linhas_tx = "".join(
        f"<tr><td>{html_lib.escape(str(t['id']))}</td>"
        f"<td>{html_lib.escape(str(t.get('data',''))[:16].replace('T',' '))}</td>"
        f"<td>{html_lib.escape(t.get('metodo_rotulo',''))}</td>"
        f"<td>R$ {_brl(t.get('valor_bruto'))}</td><td>R$ {_brl(t.get('taxa_mp'))}</td>"
        f"<td>R$ {_brl(t.get('valor_liquido'))}</td>"
        f"<td>{html_lib.escape(t.get('external_reference',''))}</td></tr>"
        for t in d["transacoes_mp"]) or '<tr><td colspan="7">Nenhuma transação sincronizada neste mês. Sincronize em Pagamentos.</td></tr>'
    pagina = f"""<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8"><meta name="robots" content="noindex,nofollow">
<meta name="google-site-verification" content="ovWX4kf3e55z6NzYnPNL1wzxv-gALdvP_68O4ACgwnI" />
<script async src="https://www.googletagmanager.com/gtm.js?id=GTM-N27T992C"></script>
<script>
  window.dataLayer = window.dataLayer || [];
  function gtag(){{dataLayer.push(arguments);}}
  gtag('js', new Date());
</script>
<title>Carnê-Leão {mes:02d}/{ano}</title><style>
body{{font-family:system-ui,Arial,sans-serif;background:#0c0c0d;color:#f5f5f4;margin:0;padding:22px}}
h1{{background:#ffd400;color:#111;border-radius:18px;padding:18px;margin:0 0 14px}}
.card{{background:#1a1a1c;border:1px solid #2c2c2f;border-radius:18px;padding:18px;margin-bottom:14px}}
.aviso{{background:rgba(255,212,0,.12);border:1px solid #ffd400;color:#fde68a;border-radius:14px;padding:13px;font-weight:700}}
table{{width:100%;border-collapse:collapse;font-size:13px}}td,th{{padding:8px;border-bottom:1px solid #2c2c2f;text-align:left}}
.linha{{display:flex;justify-content:space-between;padding:7px 0;border-bottom:1px solid #2c2c2f}}
button{{background:#ffd400;color:#111;border:0;border-radius:999px;padding:14px 22px;font-weight:900}}
@media print{{body{{background:#fff;color:#111}}.card{{background:#fff}}button{{display:none}}}}
</style></head><body>
<h1>🦁 Carnê-Leão — {mes:02d}/{ano}</h1>
<p class="aviso">{html_lib.escape(AVISO_CARNE_LEAO)}</p>
<div class="card"><h2>Receitas por método</h2>
<div class="linha"><span>Pix</span><b>R$ {_brl(rec['pix'])}</b></div>
<div class="linha"><span>Dinheiro</span><b>R$ {_brl(rec['dinheiro'])}</b></div>
<div class="linha"><span>Cartão de crédito</span><b>R$ {_brl(rec['credit_card'])}</b></div>
<div class="linha"><span>Cartão de débito</span><b>R$ {_brl(rec['debit_card'])}</b></div>
<div class="linha"><span>Mercado Pago (não identificado)</span><b>R$ {_brl(rec['nao_identificado'])}</b></div></div>
<div class="card"><h2>Resumo</h2>
<div class="linha"><span>Receita bruta</span><b>R$ {_brl(r['receita_bruta'])}</b></div>
<div class="linha"><span>· do qual preço dinâmico (horário de pico)</span><b>R$ {_brl(r.get('preco_dinamico'))}</b></div>
<div class="linha"><span>− Taxas Mercado Pago</span><b>R$ {_brl(r['taxas_mercadopago'])}</b></div>
<div class="linha"><span>− Comissão marketplace ({r['comissao_percent']}% — só Mercado Pago)</span><b>R$ {_brl(r['comissao_marketplace'])}</b></div>
<div class="linha"><span>− Combustível</span><b>R$ {_brl(r['combustivel'])}</b></div>
<div class="linha"><span>− Outros gastos do veículo</span><b>R$ {_brl(r.get('outros_gastos', 0))}</b></div>
<div class="linha"><span>= Líquido</span><b>R$ {_brl(r['liquido'])}</b></div></div>
<div class="card"><h2>Transações aprovadas sincronizadas ({d['transacoes_resumo']['quantidade']})</h2>
<table><tr><th>ID</th><th>Data</th><th>Método</th><th>Bruto</th><th>Taxa MP</th><th>Líquido</th><th>Referência</th></tr>{linhas_tx}</table></div>
<button onclick="window.print()">Imprimir / salvar PDF</button>
</body></html>"""
    return Response(pagina, mimetype="text/html; charset=utf-8")


@app.route("/api/admin/carne-leao.pdf")
@proteger_admin
def api_admin_carne_leao_pdf():
    from PIL import Image, ImageDraw

    ano, mes = _ano_mes(request.args)
    d = carne_leao(load_config(), ano, mes)
    r, rec = d["resumo"], d["receitas_por_metodo"]
    linhas = [
        f"Carne-Leao - controle para conferencia - {mes:02d}/{ano}",
        "Confira com seu contador. Sem calculo automatico de aliquota/imposto.",
        "",
        "Receitas por metodo (corridas finalizadas)",
        f"Pix: R$ {_brl(rec['pix'])}",
        f"Dinheiro: R$ {_brl(rec['dinheiro'])}",
        f"Cartao de credito (MP): R$ {_brl(rec['credit_card'])}",
        f"Cartao de debito (MP): R$ {_brl(rec['debit_card'])}",
        f"Mercado Pago nao identificado: R$ {_brl(rec['nao_identificado'])}",
        "",
        f"Receita bruta: R$ {_brl(r['receita_bruta'])}",
        f"  do qual preco dinamico (horario de pico): R$ {_brl(r.get('preco_dinamico'))}",
        f"- Taxas Mercado Pago: R$ {_brl(r['taxas_mercadopago'])}",
        f"- Comissao marketplace ({r['comissao_percent']}% - so Mercado Pago): R$ {_brl(r['comissao_marketplace'])}",
        f"- Combustivel: R$ {_brl(r['combustivel'])}",
        f"- Outros gastos do veiculo: R$ {_brl(r.get('outros_gastos', 0))}",
        f"= Liquido: R$ {_brl(r['liquido'])}",
        f"Km rodados: {r['km_rodados']}  Corridas: {r['corridas_finalizadas']}",
        "",
        f"Transacoes MP aprovadas sincronizadas: {d['transacoes_resumo']['quantidade']}",
    ]
    for t in d["transacoes_mp"]:
        linhas.append(
            f"{t['id']} {str(t.get('data',''))[:10]} {t.get('metodo','')} "
            f"bruto R$ {_brl(t.get('valor_bruto'))} taxa R$ {_brl(t.get('taxa_mp'))} "
            f"liquido R$ {_brl(t.get('valor_liquido'))} {t.get('external_reference','')}")
    paginas, por_pagina = [], 42
    for i in range(0, max(len(linhas), 1), por_pagina):
        img = Image.new("RGB", (1240, 1754), (12, 12, 13))
        desenho = ImageDraw.Draw(img)
        desenho.rectangle([0, 0, 1240, 150], fill=(255, 212, 0))
        desenho.text((70, 75), "CARNE-LEAO", font=_fonte(58), anchor="lm", fill=(17, 17, 17))
        y = 215
        for linha in linhas[i:i + por_pagina]:
            desenho.text((70, y), linha[:88], font=_fonte(30, False),
                         fill=(245, 245, 244))
            y += 36
        paginas.append(img)
    buf = io.BytesIO()
    paginas[0].save(buf, format="PDF", resolution=150.0, save_all=True,
                    append_images=paginas[1:])
    return Response(buf.getvalue(), mimetype="application/pdf",
                    headers={"Content-Disposition":
                             f"attachment; filename=carne-leao-{ano}-{mes:02d}.pdf"})


@app.route("/api/admin/foto-veiculo", methods=["POST"])
@proteger_admin
def api_admin_foto_veiculo():
    arquivo = request.files.get("foto_veiculo")
    if not arquivo or not arquivo.filename:
        return jsonify({"ok": False, "erro": "Envie a foto do veículo."}), 400
    cfg = load_config()
    try:
        url, nome, onde, erro_cl = salvar_imagem(cfg, arquivo, "foto-veiculo.jpg")
    except ValueError as exc:
        return jsonify({"ok": False, "erro": str(exc)}), 422
    cfg.setdefault("motorista", {})["foto_veiculo"] = nome
    cfg["motorista"]["foto_veiculo_url"] = url
    save_config(cfg)
    return jsonify({"ok": True, "onde": onde, "config": config_admin(cfg),
                    "aviso": "" if onde == "cloudinary" else
                    (erro_cl + " Foto salva no servidor por enquanto.")})


@app.route("/api/admin/foto-perfil", methods=["POST"])
@proteger_admin
def api_admin_foto_perfil():
    arquivo = request.files.get("foto_perfil")
    if not arquivo or not arquivo.filename:
        return jsonify({"ok": False, "erro": "Envie sua foto de perfil."}), 400
    cfg = load_config()
    try:
        url, nome, onde, erro_cl = salvar_imagem(cfg, arquivo, "foto-perfil-motorista.jpg")
    except ValueError as exc:
        return jsonify({"ok": False, "erro": str(exc)}), 422
    cfg.setdefault("motorista", {})["foto_perfil"] = nome
    cfg["motorista"]["foto_perfil_url"] = url
    save_config(cfg)
    return jsonify({"ok": True, "onde": onde, "config": config_admin(cfg),
                    "aviso": "" if onde == "cloudinary" else
                    (erro_cl + " Foto salva no servidor por enquanto.")})


def _fonte(tamanho: int, negrito: bool = True):
    from PIL import ImageFont

    candidatos = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if negrito
        else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf" if negrito
        else "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
    ]
    for caminho in candidatos:
        if Path(caminho).exists():
            return ImageFont.truetype(caminho, tamanho)
    return ImageFont.load_default()


def arte_qr_carro(cfg: dict):
    """Arte preto/amarelo pronta para imprimir e colar no banco de trás."""
    import qrcode
    from PIL import Image, ImageDraw

    endereco, _ = endereco_do_qr(cfg)
    motorista = cfg.get("motorista") or {}
    veiculo = cfg.get("veiculo") or {}
    largura, altura = 1240, 1754  # A4 em ~150 dpi
    img = Image.new("RGB", (largura, altura), (12, 12, 13))
    d = ImageDraw.Draw(img)
    amarelo, preto, branco, cinza = (255, 212, 0), (17, 17, 17), (245, 245, 244), (161, 161, 170)
    d.rectangle([0, 0, largura, 430], fill=amarelo)
    d.rounded_rectangle([90, 70, 230, 210], radius=36, fill=preto)
    d.text((160, 140), "QR", font=_fonte(64), anchor="mm", fill=amarelo)
    d.text((90, 250), "Peça sua corrida", font=_fonte(92), fill=preto)
    d.text((90, 355), "Aponte a câmera para o QR Code", font=_fonte(44, False), fill=(60, 52, 0))
    # QR grande em caixa branca
    qr = qrcode.make(endereco).convert("RGB").resize((820, 820), Image.NEAREST)
    d.rounded_rectangle([170, 500, 1070, 1400], radius=48, fill=branco)
    img.paste(qr, (210, 540))
    y = 1460
    nome = (motorista.get("nome") or "").strip()
    if nome:
        d.text((largura // 2, y), nome, font=_fonte(58), anchor="mm", fill=branco)
        y += 78
    carro = " · ".join(x for x in [veiculo.get("modelo"), veiculo.get("cor"),
                                   veiculo.get("ano")] if x)
    if carro:
        d.text((largura // 2, y), carro, font=_fonte(44, False), anchor="mm", fill=cinza)
        y += 66
    if veiculo.get("placa"):
        d.rounded_rectangle([largura // 2 - 190, y - 34, largura // 2 + 190, y + 40],
                            radius=20, fill=amarelo)
        d.text((largura // 2, y + 3), str(veiculo["placa"]).upper(),
               font=_fonte(52), anchor="mm", fill=preto)
        y += 92
    d.text((largura // 2, min(y, altura - 60)), endereco,
           font=_fonte(34, False), anchor="mm", fill=cinza)
    return img


@app.route("/api/admin/qr-carro")
@proteger_admin
def api_admin_qr_carro_info():
    cfg = load_config()
    endereco, temporario = endereco_do_qr(cfg)
    return jsonify({"ok": True, "endereco": endereco, "temporario": temporario,
                    "aviso": ("Este endereço parece temporário (teste/local). "
                              "Antes de imprimir e colar no carro, configure o "
                              "endereço público definitivo do sistema.")
                    if temporario else ""})


@app.route("/api/admin/qr-carro.png")
@proteger_admin
def api_admin_qr_carro_png():
    buf = io.BytesIO()
    arte_qr_carro(load_config()).save(buf, format="PNG")
    return Response(buf.getvalue(), mimetype="image/png",
                    headers={"Content-Disposition": "attachment; filename=qr-code-do-carro.png"})


@app.route("/api/admin/qr-carro.pdf")
@proteger_admin
def api_admin_qr_carro_pdf():
    buf = io.BytesIO()
    arte_qr_carro(load_config()).save(buf, format="PDF", resolution=150.0)
    return Response(buf.getvalue(), mimetype="application/pdf",
                    headers={"Content-Disposition": "attachment; filename=qr-code-do-carro.pdf"})



@app.route("/.well-known/assetlinks.json")
def assetlinks():
    return jsonify([
        {
            "relation": ["delegate_permission/common.handle_all_urls"],
            "target": {
                "namespace": "android_app",
                "package_name": "com.onrender.corridas_dg3u.twa",
                "sha256_cert_fingerprints": [
                    "00:75:A5:F3:ED:E4:4B:97:4C:1D:7E:92:13:4D:06:0D:77:82:E3:7E:F0:D5:B2:E1:10:CF:CE:A7:E3:F5:18:B7"
                ],
            },
        }
    ])


if __name__ == "__main__":
    import sys

    if len(sys.argv) > 1 and sys.argv[1] == "gerar-vapid":
        _pub, _priv = _vapid_chaves()
        print(f"VAPID_PUBLIC_KEY={_pub}")
        print(f"VAPID_PRIVATE_KEY={_priv}")
        print("VAPID_SUBJECT=mailto:seu-email@exemplo.com")
        raise SystemExit(0)
    if len(sys.argv) > 1 and sys.argv[1] == "sincronizar-mp":
        # Rotina diária por comando: python app.py sincronizar-mp
        print(json.dumps(sincronizar_transacoes_mp(load_config(), 7),
                         ensure_ascii=False))
        raise SystemExit(0)
    port = int(os.getenv("PORT", "5000"))
    # Debug DESLIGADO por padrão; ligue só local com FLASK_DEBUG=1.
    app.run(host="0.0.0.0", port=port, debug=os.getenv("FLASK_DEBUG") == "1")
