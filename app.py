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
    # Estavel entre reinicios do Render: derivada do MONGO_URI (arquivo
    # local some no reinicio e derrubava todo mundo logado).
    mongo = os.getenv("MONGO_URI") or os.getenv("MONGODB_URI") or ""
    if mongo:
        return hashlib.sha256(("corridas-sessao:" + mongo).encode()).hexdigest()
    caminho = BASE_DIR / ".secret_key"
    if caminho.exists():
        return caminho.read_text(encoding="utf-8").strip()
    chave = secrets.token_hex(32)
    caminho.write_text(chave, encoding="utf-8")
    return chave


app.config["SECRET_KEY"] = _secret_key()
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=365)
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
