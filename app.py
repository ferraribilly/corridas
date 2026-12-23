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
    mestra = os.getenv("CHAVE_MESTRE_ATIVACAO", "").strip().upper()
    if mestra and chave == mestra:
        return True
    try:
        col = _colecao_nome("ativacoes")
        if col is not None:
            return bool(col.find_one({"chave": chave, "status": "approved"}))
    except Exception:
        pass
    return False


@app.route("/api/ativacao/verificar", methods=["POST"])
def api_ativacao_verificar():
    dados = request.get_json(force=True, silent=True) or {}
    valida = _chave_ativacao_valida(dados.get("chave"))
    return jsonify({"ok": True, "valida": valida})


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



def _api_json(url, token, metodo="GET", corpo=None, cabecalhos=None):
    dados = json.dumps(corpo).encode() if corpo is not None else None
    headers = {"Authorization": "Bearer " + token,
               "Content-Type": "application/json",
               "Accept": "application/vnd.github+json",
               "User-Agent": "corridas-ativacao"}
    if cabecalhos:
        headers.update(cabecalhos)
    req = urllib.request.Request(url, data=dados, method=metodo, headers=headers)
    with urllib.request.urlopen(req, timeout=60) as resp:
        texto = resp.read().decode() or "{}"
        return resp.status, json.loads(texto)


def _slug_empresa(nome):
    texto = unicodedata.normalize("NFKD", str(nome or ""))
    texto = "".join(c for c in texto if not unicodedata.combining(c)).lower()
    texto = re.sub(r"[^a-z0-9]+", "-", texto).strip("-")
    return texto[:40] or "corridas"


@app.route("/api/ativacao/criar-app", methods=["POST"])
def api_ativacao_criar_app():
    """Comprador aprovado: nome da empresa + logo -> repo novo (copia do
    corridas, original intocado) com nome/logo trocados + servico Render."""
    compra_id = str(request.form.get("compra_id") or "").strip()
    empresa = str(request.form.get("empresa") or "").strip()
    if not compra_id or not empresa:
        return jsonify({"ok": False, "erro": "Informe o nome da empresa."}), 400
    col = _colecao_nome("ativacoes")
    doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    if not doc or doc.get("status") != "approved":
        return jsonify({"ok": False, "erro": "Pagamento ainda não aprovado."}), 400
    if doc.get("app_url"):
        return jsonify({"ok": True, "app_url": doc["app_url"],
                        "repo": doc.get("repo", "")})
    logo192 = request.files.get("logo192")
    logo512 = request.files.get("logo512")
    if not logo192 or not logo512:
        return jsonify({"ok": False,
                        "erro": "Envie a logo 192x192 e a 512x512."}), 400
    logo192_b64 = base64.b64encode(logo192.read()).decode()
    logo512_b64 = base64.b64encode(logo512.read()).decode()
    gh_token = (os.getenv("GITHUB_API") or os.getenv("GITHUB_TOKEN") or "").strip()
    if not gh_token:
        return jsonify({"ok": False,
                        "erro": "GITHUB_API não está no ambiente do servidor."}), 503
    dono = os.getenv("GITHUB_DONO") or "ferraribilly"
    repo_origem = os.getenv("GITHUB_REPO_ORIGEM") or "corridas"
    repo_novo = "corridas-" + _slug_empresa(empresa)
    try:
        # 1) cria repositorio NOVO (o original nao e tocado)
        try:
            _api_json("https://api.github.com/user/repos", gh_token, "POST",
                      {"name": repo_novo, "private": False,
                       "description": "App de corridas - " + empresa})
        except urllib.error.HTTPError as e:
            if e.code != 422:  # 422 = ja existe
                raise
        # 2) copia os arquivos do repo origem
        _, ref = _api_json(
            f"https://api.github.com/repos/{dono}/{repo_origem}/git/ref/heads/main",
            gh_token)
        _, arvore = _api_json(
            f"https://api.github.com/repos/{dono}/{repo_origem}/git/trees/"
            f"{ref['object']['sha']}?recursive=1", gh_token)
        itens = []
        for item in arvore.get("tree") or []:
            if item.get("type") != "blob":
                continue
            caminho = item["path"]
            _, blob = _api_json(
                f"https://api.github.com/repos/{dono}/{repo_origem}/git/blobs/{item['sha']}",
                gh_token)
            conteudo = base64.b64decode(blob.get("content") or "")
            if caminho.endswith("static/icons/icon-192.png"):
                conteudo = base64.b64decode(logo192_b64)
            elif caminho.endswith("static/icons/icon-512.png"):
                conteudo = base64.b64decode(logo512_b64)
            elif caminho.rsplit(".", 1)[-1].lower() in (
                    "py", "html", "json", "txt", "md", "js", "css"):
                try:
                    texto = conteudo.decode("utf-8")
                    texto = texto.replace("OLIVEIRA MOB (019)", empresa)
                    texto = texto.replace("OLIVEIRA MOB", empresa)
                    conteudo = texto.encode("utf-8")
                except UnicodeDecodeError:
                    pass
            _, novo_blob = _api_json(
                f"https://api.github.com/repos/{dono}/{repo_novo}/git/blobs",
                gh_token, "POST",
                {"content": base64.b64encode(conteudo).decode(),
                 "encoding": "base64"})
            itens.append({"path": caminho, "mode": "100644",
                          "type": "blob", "sha": novo_blob["sha"]})
        _, nova_arvore = _api_json(
            f"https://api.github.com/repos/{dono}/{repo_novo}/git/trees",
            gh_token, "POST", {"tree": itens})
        _, commit = _api_json(
            f"https://api.github.com/repos/{dono}/{repo_novo}/git/commits",
            gh_token, "POST",
            {"message": "App de corridas - " + empresa,
             "tree": nova_arvore["sha"]})
        try:
            _api_json(f"https://api.github.com/repos/{dono}/{repo_novo}/git/refs",
                      gh_token, "POST",
                      {"ref": "refs/heads/main", "sha": commit["sha"]})
        except urllib.error.HTTPError:
            _api_json(f"https://api.github.com/repos/{dono}/{repo_novo}/git/refs/heads/main",
                      gh_token, "PATCH", {"sha": commit["sha"], "force": True})
    except Exception as exc:
        return jsonify({"ok": False,
                        "erro": f"Não consegui criar o repositório: {exc}"}), 502
    repo_url = f"https://github.com/{dono}/{repo_novo}"
    app_url = ""
    chaves_render = [c.strip() for c in
                     (os.getenv("RENDER_API_KEYS") or "").split(",") if c.strip()]
    unica = (os.getenv("RENDER_API_KEY") or os.getenv("RENDER_API") or "").strip()
    if unica and unica not in chaves_render:
        chaves_render.append(unica)
    banco_empresa = "corridas_" + _slug_empresa(empresa).replace("-", "_")
    # chave comprada vale dentro da copia (banco separado da empresa)
    try:
        from pymongo import MongoClient as _MC
        _uri = os.getenv("MONGO_URI", "").strip()
        if _uri:
            _MC(_uri, serverSelectionTimeoutMS=8000)[banco_empresa]["ativacoes"].update_one(
                {"compra_id": compra_id},
                {"$set": {"compra_id": compra_id, "status": "approved",
                          "chave": doc.get("chave", ""), "empresa": empresa}},
                upsert=True)
    except Exception:
        pass
    for render_token in chaves_render:
        if app_url:
            break
        try:
            _, existentes = _api_json("https://api.render.com/v1/services?limit=20",
                                      render_token)
            ocupada = any(((s.get("service") or {}).get("type") == "web_service")
                          for s in (existentes or []))
            if ocupada and len(chaves_render) > 1:
                continue
            _, donos = _api_json("https://api.render.com/v1/owners", render_token)
            owner_id = (donos[0].get("owner") or {}).get("id") if donos else ""
            _, servico = _api_json("https://api.render.com/v1/services",
                                   render_token, "POST", {
                "type": "web_service", "name": repo_novo, "ownerId": owner_id,
                "repo": repo_url, "branch": "main", "autoDeploy": "yes",
                "envVars": [
                    {"key": "MONGO_URI", "value": os.getenv("MONGO_URI", "")},
                    {"key": "MONGO_DB", "value": banco_empresa},
                    {"key": "VIO_API_KEY", "value": os.getenv("VIO_API_KEY", "")},
                    {"key": "SECRET_KEY", "value": secrets.token_hex(32)}],
                "serviceDetails": {
                    "runtime": "python", "plan": "free", "region": "oregon",
                    "envSpecificDetails": {
                        "buildCommand": "pip install -r requirements.txt",
                        "startCommand": "gunicorn app:app"}}})
            app_url = ((servico.get("service") or {}).get("serviceDetails") or {}).get("url") or ""
        except Exception:
            continue
    if col is not None:
        col.update_one({"compra_id": compra_id},
                       {"$set": {"empresa": empresa, "repo": repo_url,
                                 "app_url": app_url}})
    return jsonify({"ok": True, "repo": repo_url, "app_url": app_url,
                    "mensagem": ("App criado!" if app_url else
                                 "Repositório criado. Render ainda não subiu — "
                                 "confira a chave da API do Render no ambiente.")})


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
<div class="carro">🚕</div>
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
<a href="/motorista/registro">registro do motorista</a>.</p>
<h2 style="text-align:left">Monte seu app</h2>
<p class="unico" style="text-align:left">Nome da sua empresa e sua logo.
A logo precisa ser PNG nos tamanhos <b>192x192</b> e <b>512x512</b> —
é o tamanho que o manifest exige pra instalar como aplicativo.</p>
<input id="empresa" placeholder="Nome da sua empresa">
<label class="unico" style="display:block;text-align:left;margin-top:12px">Logo 192x192 (PNG)</label>
<input id="logo192" type="file" accept="image/png">
<label class="unico" style="display:block;text-align:left;margin-top:12px">Logo 512x512 (PNG)</label>
<input id="logo512" type="file" accept="image/png">
<button id="btnApp" onclick="criarApp()">Criar meu app</button>
<p id="msgApp"></p></div>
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
async function criarApp(){
  const f=new FormData();
  f.append("compra_id",compra);
  f.append("empresa",$("empresa").value);
  if($("logo192").files[0])f.append("logo192",$("logo192").files[0]);
  if($("logo512").files[0])f.append("logo512",$("logo512").files[0]);
  $("btnApp").disabled=true;
  $("msgApp").textContent="Criando seu app… isso leva um pouquinho, não saia desta tela.";
  try{
    const r=await(await fetch("/api/ativacao/criar-app",{method:"POST",body:f})).json();
    if(!r.ok){$("msgApp").textContent="❌ "+(r.erro||"Erro.");$("btnApp").disabled=false;return;}
    $("msgApp").innerHTML="✅ "+r.mensagem+(r.app_url?'<br>Seu app: <a href="'+r.app_url+'" target="_blank">'+r.app_url+"</a>":"");
  }catch(e){$("msgApp").textContent="❌ Sem conexão. Tente de novo.";$("btnApp").disabled=false;}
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
