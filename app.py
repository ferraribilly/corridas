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
import base64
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
    "enderecos_salvos": "chave", "ativacoes": "compra_id",
    "vio_webhooks": "id", "app_logs": "id",
    "carteiras": "chave", "depositos_carteira": "id",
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
                      pagamento_preferido: str = "",
                      senha: str = "", cpf: str = "") -> dict:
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
    if senha:
        registro["senha_hash"] = hash_senha(senha)
    if re.sub(r"\D", "", str(cpf or "")):
        registro["cpf"] = re.sub(r"\D", "", str(cpf))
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
        # Mesmo aparelho = mesmo endpoint p/ passageiro e motorista:
        # guarda um registro por papel, um nao apaga o outro.
        filtro = {"endpoint": item["endpoint"], "papel": item.get("papel", "")}
        existente = col.find_one(filtro, {"_id": 0, "id": 1}) or {}
        item = {**item, "id": existente.get("id") or item.get("id")
                or uuid.uuid4().hex}
        col.replace_one(filtro, item, upsert=True)
        return
    with _lock:
        atuais = _json_local_lista(PUSH_LOCAL_PATH)
        existente = next((i for i in atuais
                          if i.get("endpoint") == item["endpoint"]
                          and i.get("papel") == item.get("papel")), {})
        item = {**item, "id": existente.get("id") or item.get("id")
                or uuid.uuid4().hex}
        itens = [i for i in atuais if not (i.get("endpoint") == item["endpoint"]
                                           and i.get("papel") == item.get("papel"))]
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
    # Blindagem: documento so vai pra Vio com chave de ativacao valida
    # (ou convite valido do motorista principal). Sem isso, qualquer um
    # gastaria as leituras pagas da Vio.
    if not _chave_ativacao_valida(dados.get("chave_ativacao")):
        convite_token = str(dados.get("convite") or "").strip()
        convite_ok = False
        if convite_token:
            for doc in _docs_motoristas():
                for conv in doc.get("convites") or []:
                    if conv.get("token") == convite_token and not conv.get("usado_por"):
                        convite_ok = True
        if not convite_ok:
            return jsonify({"ok": False, "erro": "Coloque sua chave de ativação válida antes de enviar o documento."}), 403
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
                                         {"image": imagem, "include_photo_base64": True,
                                          "include_photo": True})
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
        # A foto do titular e a unica string gigante (base64) da resposta.
        # Procura por nome conhecido e, se nao achar, pega a maior string
        # base64/data-url da resposta inteira, com o nome que a Vio usar.
        achadas = []
        def andar(o, chave=""):
            if isinstance(o, dict):
                for k, v in o.items():
                    andar(v, str(k).lower())
            elif isinstance(o, list):
                for item in o:
                    andar(item, chave)
            elif isinstance(o, str) and (
                    len(o) > 1000 or (o.startswith("http") and any(
                        t in chave for t in ("foto", "photo", "imagem",
                                             "image", "titular")))):
                if o.startswith(("data:image", "http")) or re.fullmatch(r"[A-Za-z0-9+/=\s]+", o):
                    achadas.append((any(t in chave for t in
                        ("foto", "photo", "imagem", "image", "face",
                         "retrato", "biometria", "titular")), len(o), o))
        andar(obj)
        if not achadas:
            return ""
        achadas.sort(key=lambda a: (a[0], a[1]), reverse=True)
        return achadas[0][2]
    foto_titular = _achar_foto(resultado)
    if foto_titular and not foto_titular.startswith(("data:", "http")):
        foto_titular = "data:image/jpeg;base64," + foto_titular
    # Token assinado: o registro confere o documento daqui, nao o JSON
    # que a tela manda (que da pra adulterar no caminho).
    import base64 as _b64t
    _carga = _b64t.urlsafe_b64encode(json.dumps(
        {"doc": doc, "qr_type": resultado.get("qr_type") or "",
         "exp": int(time.time()) + 7200},
        ensure_ascii=False).encode()).decode()
    _assin = hmac.new(app.secret_key.encode(), _carga.encode(),
                      hashlib.sha256).hexdigest()
    return jsonify({"ok": True, "documento": doc,
                    "qr_type": resultado.get("qr_type") or "",
                    "foto_titular": foto_titular,
                    "token_vio": _carga + "." + _assin})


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
def _preco_env(nome, padrao):
    bruto = str(os.getenv(nome) or "").replace("R$", "").strip().replace(",", ".")
    try:
        valor = float(bruto)
        return valor if valor > 0 else padrao
    except Exception:
        return padrao
PRECO_ATIVACAO = _preco_env("PRECO_ATIVACAO", 250.0)
PRECO_ATIVACAO_CARTAO = _preco_env("PRECO_ATIVACAO_CARTAO", 350.0)


def _token_loja_ativacao():
    token = os.getenv("ACCESS_TOKEN_LOJA", "").strip()
    if token:
        return token
    try:
        cfg = load_config(MOTORISTA_PRINCIPAL_ID)
        return str((cfg.get("mercadopago") or {}).get("access_token") or "").strip()
    except Exception:
        return ""


def _chave_ativacao_valida(chave, _perguntar_loja=True):
    chave = str(chave or "").strip().upper()
    if not chave:
        return False
    mestra = os.getenv("CHAVE_MESTRE_ATIVACAO", "").strip().upper()
    if mestra and chave == mestra:
        return True
    try:
        col = _colecao_nome("ativacoes")
        doc = col.find_one({"chave": chave, "status": "approved"}) if col is not None else None
        if doc:
            if doc.get("valida_ate") and time.time() > float(doc["valida_ate"]):
                return False
            return True
    except Exception:
        pass
    # Copia do comprador: a chave comprada mora na loja. Se nao achou no
    # banco da copia, pergunta pra loja se essa chave foi aprovada la.
    loja = os.getenv("LOJA_ATIVACAO_URL",
                     "https://corridas-dg3u.onrender.com").strip().rstrip("/")
    if _perguntar_loja and loja and chave.startswith("ATIV-"):
        try:
            req = urllib.request.Request(
                loja + "/api/ativacao/verificar",
                data=json.dumps({"chave": chave, "_da_copia": True}).encode(),
                headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(req, timeout=8) as resp:
                return bool(json.loads(resp.read()).get("valida"))
        except Exception:
            pass
    return False



# ---------- teste gratis 48h + anti-abuso ----------
def _ip_cliente():
    return (request.headers.get("X-Forwarded-For","").split(",")[0].strip()
            or request.remote_addr or "")
def _hash_registro(v):
    return hashlib.sha256(str(v or "").strip().lower().encode()).hexdigest()

@app.route("/api/ativacao/gratis", methods=["POST"])
def api_ativacao_gratis():
    """Chave gratis de 48h, uma vez so por IP+aparelho+registro."""
    dados = request.get_json(force=True, silent=True) or {}
    registro = str(dados.get("registro") or dados.get("whatsapp") or dados.get("cpf") or "").strip()
    aparelho = str(dados.get("device_id") or dados.get("aparelho") or "").strip()
    if not registro:
        return jsonify({"ok": False, "erro": "Informe seu WhatsApp ou CPF."}), 400
    ip = _ip_cliente()
    try:
        col = _colecao_nome("testes_gratis")
        ja = col.find_one({"$or": [{"ip": ip}, {"registro_hash": _hash_registro(registro)}]
                           + ([{"aparelho": aparelho}] if aparelho else [])})
        if ja:
            return jsonify({"ok": False, "free_acabou": True,
                "erro": "Seu uso grátis acabou. Para continuar, compre a ativação.",
                "comprar": "/ativacao"}), 403
        chave = "FREE-" + secrets.token_hex(8).upper()
        valida_ate = time.time() + 48*3600
        _colecao_nome("ativacoes").insert_one({"chave": chave, "status": "approved",
            "tipo": "gratis48h", "valida_ate": valida_ate, "criado_em": time.time()})
        col.insert_one({"ip": ip, "aparelho": aparelho,
            "registro_hash": _hash_registro(registro), "chave": chave,
            "criado_em": time.time(), "valida_ate": valida_ate})
        # pacote temporario do uso gratis: pega pacote livre igual compra,
        # marca temporario com vencimento; vencido volta a livre (status)
        try:
            pac = _colecao_nome("pacotes")
            # libera pacotes temporarios vencidos
            pac.update_many({"ativacao_temporaria": True, "valida_ate": {"$lt": time.time()}},
                {"$set": {"comprador": "", "telefone": "", "chave_ativacao": "",
                          "ativacao_temporaria": False, "status_pacote": "livre_apos_gratis_vencido"}})
            livre = pac.find_one({"$or": [{"comprador": ""}, {"comprador": None},
                                          {"comprador": {"$exists": False}}]})
            if livre:
                pac.update_one({"_id": livre["_id"]}, {"$set": {
                    "comprador": registro, "telefone": registro,
                    "chave_ativacao": chave, "ativacao_temporaria": True,
                    "tipo_ativacao": "gratis48h", "status_pacote": "temporario_gratis",
                    "valida_ate": valida_ate, "ip": ip, "aparelho": aparelho,
                    "registro_hash": _hash_registro(registro),
                    "criado_em_gratis": time.time()}})
        except Exception:
            pass
    except Exception:
        return jsonify({"ok": False, "erro": "Não deu pra gerar agora. Tente de novo."}), 503
    return jsonify({"ok": True, "chave": chave, "valida_ate": valida_ate,
                    "horas": 48})

@app.route("/ativacao/gratis")
def ativacao_gratis_tela():
    return Response("""<!DOCTYPE html><html lang=pt-BR><head><meta charset=UTF-8>
<meta name=viewport content="width=device-width,initial-scale=1">
<title>Teste grátis 48 horas</title></head>
<body style="font-family:system-ui;background:#0b0d11;color:#fff;padding:24px">
<h1>Teste grátis — 48 horas</h1>
<p>Uma vez só por pessoa/aparelho. Depois das 48 horas, é só comprar a ativação.</p>
<input id=reg placeholder="Seu WhatsApp ou CPF" style="width:100%;padding:14px;border-radius:12px">
<button id=b style="width:100%;padding:16px;margin-top:12px;border-radius:12px;background:#22c55e;color:#fff;font-weight:800;border:0">Pegar minha chave grátis</button>
<p id=msg></p><p><a href="/ativacao" style="color:#22c55e">Comprar ativação</a></p>
<script>
let dev=localStorage.getItem("aparelho_id");if(!dev){dev=Math.random().toString(36).slice(2)+Date.now();localStorage.setItem("aparelho_id",dev)}
document.getElementById("b").onclick=async()=>{const r=await(await fetch("/api/ativacao/gratis",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({registro:document.getElementById("reg").value,device_id:dev})})).json();
document.getElementById("msg").textContent=r.ok?("Sua chave (48h): "+r.chave):(r.erro||"Erro.");if(r.free_acabou)setTimeout(()=>location.href="/ativacao",2500)};
</script></body></html>""", mimetype="text/html")

@app.route("/api/ativacao/verificar", methods=["POST"])
def api_ativacao_verificar():
    dados = request.get_json(force=True, silent=True) or {}
    valida = _chave_ativacao_valida(dados.get("chave"),
                                    _perguntar_loja=not dados.get("_da_copia"))
    return jsonify({"ok": True, "valida": valida})



@app.route("/som/<nome>")
def som_arquivo(nome):
    sons = {"corrida.mp3": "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QI/wAABpAAAACAAADSAAAAEAAAGkAAAAIAAANIAAAASqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqTEFNRTMuMTAwqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq//uSZECP8AAAaQAAAAgAAA0gAAABAAABpAAAACAAADSAAAAEqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqkxBTUUzLjEwMKqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqv/7kmRAj/AAAGkAAAAIAAANIAAAAQAAAaQAAAAgAAA0gAAABKqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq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qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqTEFNRTMuMTAwqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq//uSZECP8AAAaQAAAAgAAA0gAAABAAABpAAAACAAADSAAAAEqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqkxBTUUzLjEwMKqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqv/7kmRAj/AAAGkAAAAIAAANIAAAAQAAAaQAAAAgAAA0gAAABKqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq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VVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV//uSZOKM8zpjPChhGBZlTZeAACMGCPV8uGCMXEi+htZAEAwIVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVUxBTUUzLjEwMFVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVf/7kmRAj/AAAGkAAAAIAAANIAAAAQAAAaQAAAAgAAA0gAAABFVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVMQU1FMy4xMDBVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVX/+5JkQI/wAABpAAAACAAADSAAAAEAAAGkAAAAIAAANIAAAARVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVTEFNRTMuMTAwVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV//uSZECP8AAAaQAAAAgAAA0gAAABAAABpAAAACAAADSAAAAEVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVUxBTUUzLjEwMFVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVf/7kmRAj/AAAGkAAAAIAAANIAAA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qqukSAIVFWRRqFiuLCwuKsrFvxYWFWYo1HiwsLirBUVFm/t4qKC36uKiosLa2fiooLahVICFhcVEIqKiwsLCwuK1TEFNRTMuMTAwVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV//uSZJGP8x1YrEkgNio9wASxBCNuAAABpAAAACAAADSAAAAEVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVQ==",
             "pagamento.mp3": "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qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqr/+7JkAA/wAABpAAAACAAADSAAAAEAAAGkAAAAIAAANIAAAARMQU1FMy4xMDCqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqkxBTUUzLjEwMKqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqo="}
    if nome not in sons:
        return jsonify({"ok": False}), 404
    return Response(base64.b64decode(sons[nome]), mimetype="audio/mpeg")


SUCESSO_HTML = '<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>Pagamento aprovado — Monte seu app</title>\n<style>\n*{box-sizing:border-box}body{margin:0;background:#0b0d11;color:#eef1f6;\nfont-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;padding:24px 16px 40px}\n.wrap{max-width:560px;margin:0 auto}\n.compra{background:linear-gradient(180deg,#1c1a08,#14161b);border:1.5px solid #22c55e;\nborder-radius:20px;padding:24px 20px;text-align:center}\n.unico{color:#9aa3b2;font-size:14px;margin:8px 0 4px}\ninput{width:100%;background:#0c0e12;border:1px solid #2c3242;color:#fff;border-radius:12px;\npadding:15px;font-size:16px;margin-top:10px}\nbutton{width:100%;margin-top:16px;background:#22c55e;color:#fff;border:0;border-radius:14px;\npadding:17px;font-size:18px;font-weight:800;cursor:pointer}\nbutton:disabled{opacity:.5}\n.chave{background:#0c0e12;border:1.8px dashed #57c46a;border-radius:14px;padding:18px;text-align:center;\nfont-family:monospace;font-size:19px;font-weight:700;word-break:break-all;margin-top:16px}\n#msg{color:#aab2c0;font-size:14.5px;margin-top:14px;line-height:1.55}\na{color:#22c55e}\n</style></head><body><div class="wrap">\n<h1 style="text-align:center">✅ Pagamento aprovado</h1>\n<div class="compra">\n<div id="chaveBox" style="display:none">\n<div class="chave" id="chave"></div>\n<div id="pacoteBox" style="display:none;text-align:left;background:#0c0e12;border:1.5px solid #f59e0b;border-radius:14px;padding:16px;margin-top:16px">\n<b>📦 Seu pacote</b>\n<p class="unico" style="text-align:left">Guarde: é com esse e-mail e senha que você acessa suas contas (MongoDB, Render e o resto) se um dia quiser pagar um plano.</p>\n<p style="margin:8px 0"><b>E-mail:</b> <span id="pacoteEmail" style="font-family:monospace;word-break:break-all"></span></p>\n<p style="margin:8px 0"><b>Senha:</b> <span id="pacoteSenha" style="font-family:monospace;word-break:break-all"></span></p>\n<button onclick="copiarPacote()">Copiar e-mail e senha</button>\n</div>\n<button onclick="copiar()">Copiar chave</button>\n<button onclick="baixarChave()" style="margin-top:10px">Baixar chave (.txt)</button>\n<p class="unico" style="margin-top:12px">Guarde essa chave. Depois é só colar ela no\n<a href="/motorista/registro">registro do motorista</a>.</p>\n<button onclick="mostrarMonte()" style="margin-top:14px">Continuar: montar meu app →</button>\n</div>\n<div id="telaMonte" style="display:none">\n<h2 style="text-align:left">Monte seu app</h2>\n<p class="unico" style="text-align:left">Nome da sua empresa e sua logo.\nA logo precisa ser PNG nos tamanhos <b>192x192</b> e <b>512x512</b> —\né o tamanho que o manifest exige pra instalar como aplicativo.</p>\n<input id="empresa" placeholder="Nome da sua empresa">\n<label class="unico" style="display:block;text-align:left;margin-top:12px">Logo 192x192 (PNG)</label>\n<input id="logo192" type="file" accept="image/png">\n<label class="unico" style="display:block;text-align:left;margin-top:12px">Logo 512x512 (PNG)</label>\n<input id="logo512" type="file" accept="image/png">\n<label class="unico" style="display:block;text-align:left;margin-top:14px">Google Search Console — código de verificação (opcional)</label>\n<input id="googleVerif" placeholder="Cole o código do Google Search Console">\n<label class="unico" style="display:block;text-align:left;margin-top:12px">Google Analytics — ID de medição (opcional)</label>\n<input id="googleAnalytics" placeholder="Ex.: G-XXXXXXXXXX">\n<p class="unico">Quer aparecer no Google? Cole os códigos acima. Se não conseguir, pode pagar depois pelo suporte: <b>R$ 100,00</b> e a gente configura pra você.</p>\n<button id="btnApp" onclick="criarApp()">Criar meu app</button>\n<div id="barraBox" style="display:none;margin-top:14px">\n<div style="background:#222;border-radius:999px;height:22px;overflow:hidden">\n<div id="barra" style="background:#22c55e;height:100%;width:0%;transition:width .5s"></div></div>\n<p id="barraPct" style="font-weight:800;margin:8px 0 0">0%</p></div>\n<p id="msgApp"></p>\n<button id="btnRetry" onclick="criarApp()" style="display:none;background:#f59e0b">Tentar de novo</button></div>\n</div>\n\n<p id="msg"></p>\n</div></div>\n<script>\nconst $=id=>document.getElementById(id);\nlet compra=new URLSearchParams(location.search).get("compra")||localStorage.getItem("compraAtivacao")||"";\nif(compra)localStorage.setItem("compraAtivacao",compra);\nasync function vigiar(){\n  if(!compra)return;\n  try{\n    const r=await(await fetch("/api/ativacao/status/"+compra)).json();\n    if(r.status==="approved"&&r.chave){\n      $("chave").textContent=r.chave;$("chaveBox").style.display="block";\n      if(r.empresa)$("empresa").value=r.empresa;\n      window.__logo192=r.logo192||"";window.__logo512=r.logo512||"";\n      if(r.logo512){const im=document.createElement("img");im.src=r.logo512;\n        im.style.cssText="width:96px;height:96px;border-radius:22px;margin:14px auto 0;display:block";\n        $("chaveBox").prepend(im);}\n      if(r.email){$("pacoteEmail").textContent=r.email;\n        $("pacoteSenha").textContent=r.senha_email||"";\n        $("pacoteBox").style.display="block";}\n      $("msg").textContent="✅ Pagamento aprovado! Sua chave de ativação está acima.";\n      vigiarProgresso();\n      return;\n    }\n    $("msg").textContent="Conferindo seu pagamento… não saia desta tela.";\n  }catch(e){}\n  setTimeout(vigiar,3000);\n}\nfunction mostrarMonte(){\n  $("chaveBox").style.display="none";\n  $("telaMonte").style.display="block";\n  window.scrollTo(0,0);\n}\nfunction copiarPacote(){\n  const t="E-mail: "+$("pacoteEmail").textContent+"\\nSenha: "+$("pacoteSenha").textContent;\n  navigator.clipboard.writeText(t).then(()=>{$("msg").textContent="✅ E-mail e senha copiados.";});\n}\nfunction copiar(){\n  const chave=$("chave").textContent.trim();if(!chave)return;\n  navigator.clipboard.writeText(chave).then(()=>{\n    $("msg").textContent="✅ Chave copiada.";\n  });\n}\nfunction baixarChave(){\n  const chave=$("chave").textContent.trim();if(!chave)return;\n  const blob=new Blob(["Chave de ativação do app de corridas\\n\\n"+chave+"\\n\\nGuarde essa chave. Cole ela no registro do motorista."],{type:"text/plain"});\n  const a=document.createElement("a");a.href=URL.createObjectURL(blob);\n  a.download="chave-ativacao.txt";a.click();URL.revokeObjectURL(a.href);\n}\nasync function criarApp(){\n  const f=new FormData();\n  f.append("compra_id",compra);\n  f.append("empresa",$("empresa").value);\n  f.append("google_verif",$("googleVerif").value);\n  f.append("google_analytics",$("googleAnalytics").value);\n  if($("logo192").files[0])f.append("logo192",$("logo192").files[0]);\n  else if(window.__logo192)f.append("logo192_data",window.__logo192);\n  if($("logo512").files[0])f.append("logo512",$("logo512").files[0]);\n  else if(window.__logo512)f.append("logo512_data",window.__logo512);\n  $("btnApp").disabled=true;$("barraBox").style.display="block";\n  try{\n    const r=await(await fetch("/api/ativacao/criar-app",{method:"POST",body:f})).json();\n    if(!r.ok){$("msgApp").textContent="❌ "+(r.erro||"Erro.");$("btnApp").disabled=false;return;}\n    vigiarProgresso();\n  }catch(e){$("msgApp").textContent="❌ Sem conexão. Tente de novo.";$("btnApp").disabled=false;}\n}\nasync function vigiarProgresso(){\n  try{\n    const r=await(await fetch("/api/ativacao/progresso/"+compra)).json();\n    $("barra").style.width=(r.pct||0)+"%";\n    $("barraPct").textContent=(r.pct||0)+"% — "+(r.etapa||"");\n    if((r.pct||0)>0&&$("telaMonte").style.display==="none")mostrarMonte();\n    if((r.pct||0)>=100){\n      if(r.app_url){$("barraBox").style.display="block";\n        $("msgApp").innerHTML=\'✅ App criado! Acesse e baixe seu app: <a href="\'+r.app_url+\'" style="font-weight:800">\'+r.app_url+\'</a>\';}\n      else if(r.etapa){$("msgApp").textContent=r.etapa;\n        if(r.etapa.includes("❌")||r.etapa.includes("ainda")){$("btnRetry").style.display="block";$("btnApp").disabled=false;}}\n      return;\n    }\n  }catch(e){}\n  setTimeout(vigiarProgresso,2000);\n}\nif(compra){$("msg").textContent="Conferindo seu pagamento… não saia desta tela.";vigiar();}\n</script></body></html>'

@app.route("/ativacao/sucesso")
def ativacao_sucesso():
    return SUCESSO_HTML


@app.route("/ativacao")
def ativacao_tela():
    def _fmt(v):
        return ("R$ %.2f" % v).replace(".", ",")
    return (ATIVACAO_HTML
            .replace("R$ 250,00", _fmt(PRECO_ATIVACAO))
            .replace("R$ 350,00", _fmt(PRECO_ATIVACAO_CARTAO)))


@app.route("/api/ativacao/comprar", methods=["POST"])
def api_ativacao_comprar():
    dados = request.get_json(force=True, silent=True) or {}
    nome = str(dados.get("nome") or "").strip()
    whatsapp = re.sub(r"\D", "", str(dados.get("whatsapp") or ""))
    empresa = str(dados.get("empresa") or "").strip()
    cpf = re.sub(r"\D", "", str(dados.get("cpf") or ""))
    logo192 = str(dados.get("logo192") or "")
    logo512 = str(dados.get("logo512") or "")
    token = _token_loja_ativacao()
    if not token:
        return jsonify({"ok": False, "erro": "Pagamento ainda não configurado no servidor."}), 503
    forma = str(dados.get("forma") or "pix").lower()
    preco = PRECO_ATIVACAO_CARTAO if forma == "cartao" else PRECO_ATIVACAO
    if not os.getenv("PUBLIC_KEY_LOJA", "").strip():
        return jsonify({"ok": False, "erro":
            "Pagamento ainda não configurado no servidor (PUBLIC_KEY_LOJA)."}), 503
    compra_id = "ativacao-" + secrets.token_hex(8)
    base = (os.getenv("CORRIDAS_BASE_URL") or request.host_url).rstrip("/")
    if base.startswith("http://"):
        base = "https://" + base[len("http://"):]
    preferencia = {
        "items": [{"id": "ativacao-motorista", "title": "Ativação do motorista",
                   "quantity": 1, "currency_id": "BRL",
                   "unit_price": round(preco, 2)}],
        "payer": {"name": nome, "phone": {"number": whatsapp},
                  **({"identification": {"type": "CPF", "number": cpf}}
                     if cpf else {})},
        "external_reference": compra_id,
        "back_urls": {"success": base + "/ativacao/sucesso?compra=" + compra_id,
                      "failure": base + "/ativacao?compra=" + compra_id,
                      "pending": base + "/ativacao/sucesso?compra=" + compra_id},
        "auto_return": "approved",
        "payment_methods": {"installments": 12 if forma == "cartao" else 1,
                            "excluded_payment_types": ([{"id": "credit_card"},
                                                        {"id": "debit_card"},
                                                        {"id": "ticket"},
                                                        {"id": "atm"}]
                                                       if forma != "cartao" else
                                                       [{"id": "bank_transfer"},
                                                        {"id": "ticket"},
                                                        {"id": "atm"}])},
        "metadata": {"tipo": "ativacao_motorista", "nome": nome,
                     "whatsapp": whatsapp,
                     **({"device_id": str(dados.get("device_id"))}
                        if dados.get("device_id") else {})},
    }
    req = urllib.request.Request(
        "https://api.mercadopago.com/checkout/preferences",
        data=json.dumps(preferencia).encode(), method="POST",
        headers={"Authorization": "Bearer " + token,
                 "Content-Type": "application/json",
                 **({"X-meli-session-id": str(dados.get("device_id"))}
                    if dados.get("device_id") else {})})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            corpo = json.loads(resp.read().decode() or "{}")
    except urllib.error.HTTPError as exc:
        detalhe = ""
        try:
            corpo_erro = json.loads(exc.read().decode() or "{}")
            detalhe = str(corpo_erro.get("message") or corpo_erro.get("error") or "")
        except Exception:
            pass
        return jsonify({"ok": False, "erro":
            "Mercado Pago recusou (" + str(exc.code) + ")"
            + (": " + detalhe if detalhe else "")}), 502
    except Exception:
        return jsonify({"ok": False, "erro": "Não consegui abrir o pagamento agora."}), 502
    link = corpo.get("init_point") or ""
    if not link:
        return jsonify({"ok": False, "erro": "Pagamento não abriu. Tente de novo."}), 502
    try:
        col = _colecao_nome("ativacoes")
        if col is not None:
            col.insert_one({"compra_id": compra_id, "nome": nome,
                            "whatsapp": whatsapp, "empresa": empresa,
                            "logo192": logo192, "logo512": logo512,
                            "status": "pending",
                            "preco": preco, "forma": forma, "chave": "",
                            "criado_em": datetime.now(timezone.utc).isoformat()})
    except Exception:
        pass
    return jsonify({"ok": True, "link": link, "compra_id": compra_id,
                    "preco": preco})


def _pegar_pacote_livre(compra_id, chave, doc_compra, aprovado):
    """Aprovou: pega um pacote livre da colecao pacotes, marca comprado."""
    try:
        col = _colecao_nome("pacotes")
        if col is None:
            return None
        ja = col.find_one({"compra_id": compra_id})
        if ja:
            return ja
        livre = col.find_one({"$or": [{"comprador": ""}, {"comprador": None},
                                      {"comprador": {"$exists": False}}]})
        if not livre:
            return None
        col.update_one({"_id": livre["_id"]}, {"$set": {
            "comprador": (doc_compra or {}).get("nome", ""),
            "telefone": (doc_compra or {}).get("whatsapp", ""),
            "valor_pacote": str((doc_compra or {}).get("preco", "")),
            "chave_ativacao": chave, "compra_id": compra_id,
            "resposta_mercadopago": json.dumps(aprovado or {}, ensure_ascii=False)[:4000],
        }})
        return col.find_one({"_id": livre["_id"]})
    except Exception:
        return None


@app.route("/api/ativacao/status/<compra_id>")
def api_ativacao_status(compra_id):
    col = None
    try:
        col = _colecao_nome("ativacoes")
    except Exception:
        col = None
    doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    if doc and doc.get("status") == "approved" and doc.get("chave"):
        pacote = _pegar_pacote_livre(compra_id, doc["chave"], doc, {})
        return jsonify({"ok": True, "status": "approved", "chave": doc["chave"],
                        "email": (pacote or {}).get("email", ""),
                        "senha_email": (pacote or {}).get("senha_email", ""),
                        "empresa": doc.get("empresa", ""),
                        "logo192": doc.get("logo192", ""),
                        "logo512": doc.get("logo512", "")})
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
    doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    pacote = _pegar_pacote_livre(compra_id, chave, doc, aprovado)
    return jsonify({"ok": True, "status": "approved", "chave": chave,
                    "email": (pacote or {}).get("email", ""),
                    "senha_email": (pacote or {}).get("senha_email", ""),
                    "empresa": (doc or {}).get("empresa", ""),
                    "logo192": (doc or {}).get("logo192", ""),
                    "logo512": (doc or {}).get("logo512", "")})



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


_PROGRESSO_APP = {}

def _progresso(compra_id, pct, etapa, app_url=None, repo=None):
    dados = {"pct": pct, "etapa": etapa}
    if app_url is not None:
        dados["app_url"] = app_url
    if repo is not None:
        dados["repo"] = repo
    _PROGRESSO_APP[compra_id] = dados


@app.route("/api/ativacao/progresso/<compra_id>")
def api_ativacao_progresso(compra_id):
    prog = _PROGRESSO_APP.get(compra_id)
    if prog and prog.get("pct"):
        return jsonify(prog)
    try:
        col = _colecao_nome("ativacoes")
        doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    except Exception:
        doc = None
    if doc and doc.get("app_url"):
        return jsonify({"pct": 100,
                        "etapa": "✅ App criado! Acesse e baixe seu app: " + doc["app_url"],
                        "app_url": doc["app_url"], "repo": doc.get("repo", "")})
    return jsonify(prog or {"pct": 0, "etapa": ""})


@app.route("/api/ativacao/criar-app", methods=["POST"])
def api_ativacao_criar_app():
    compra_id = str(request.form.get("compra_id") or "").strip()
    if compra_id and _PROGRESSO_APP.get(compra_id, {}).get("pct", 0) not in (0, 100):
        return jsonify({"ok": True, "criando": True})
    # copia dados do form/arquivos pra thread (request nao vive nela)
    dados_form = {k: v for k, v in request.form.items()}
    arquivos = {}
    for nome_arq in ("logo192", "logo512"):
        arq = request.files.get(nome_arq)
        if arq:
            arquivos[nome_arq] = arq.read()
    _progresso(compra_id, 1, "Começando a construir seu app…")
    def _trabalho():
        with app.app_context():
            try:
                _criar_app_interno(dados_form, arquivos)
                if _PROGRESSO_APP.get(compra_id, {}).get("pct", 0) != 100:
                    _progresso(compra_id, 100,
                               "❌ Não consegui concluir a criação do app. "
                               "Confira os dados e tente de novo.")
            except Exception as exc:
                import traceback
                _salvar_log_app("erro", "Criar app ativacao", traceback.format_exc())
                _progresso(compra_id, 100, "❌ Erro ao criar o app: " + str(exc))
    threading.Thread(target=_trabalho, daemon=True).start()
    return jsonify({"ok": True, "criando": True})
    try:
        return _criar_app_interno()
    except Exception as exc:
        import traceback
        _salvar_log_app("erro", "Criar app ativacao", traceback.format_exc())
        return jsonify({"ok": False,
                        "erro": "Erro ao criar o app: " + str(exc)}), 500


def _criar_app_interno(dados_form=None, arquivos=None):
    """Comprador aprovado: nome da empresa + logo -> repo novo (copia do
    corridas, original intocado) com nome/logo trocados + servico Render."""
    dados_form = dados_form or {}
    compra_id = str(dados_form.get("compra_id") or "").strip()
    empresa = str(dados_form.get("empresa") or "").strip()
    if not compra_id or not empresa:
        _progresso(compra_id, 100, "❌ Informe o nome da empresa.")
        return jsonify({"ok": False, "erro": "Informe o nome da empresa."}), 400
    col = _colecao_nome("ativacoes")
    doc = col.find_one({"compra_id": compra_id}) if col is not None else None
    if not doc or doc.get("status") != "approved":
        _progresso(compra_id, 100, "❌ Pagamento ainda não aprovado.")
        return jsonify({"ok": False, "erro": "Pagamento ainda não aprovado."}), 400
    if doc.get("app_url"):
        _progresso(compra_id, 100,
                   "✅ App criado! Acesse e baixe seu app: " + doc["app_url"],
                   app_url=doc["app_url"], repo=doc.get("repo", ""))
        return jsonify({"ok": True, "app_url": doc["app_url"],
                        "repo": doc.get("repo", "")})
    arquivos = arquivos or {}
    def _logo_b64(chave):
        if arquivos.get(chave):
            return base64.b64encode(arquivos[chave]).decode()
        dados = str(dados_form.get(chave + "_data") or doc.get(chave) or "")
        return dados.split(",", 1)[1] if "," in dados else dados
    logo192_b64 = _logo_b64("logo192")
    logo512_b64 = _logo_b64("logo512")
    def _icone_png(logo_b64, tamanho):
        """Logo enviada em qualquer tamanho/formato vira PNG quadrado
        exato (192 ou 512). Sem isso o Chrome recusa instalar o app:
        o manifest promete 192x192/512x512 e o arquivo nao bate."""
        if not logo_b64:
            return None
        try:
            from PIL import Image
            img = Image.open(io.BytesIO(base64.b64decode(logo_b64)))
            img = img.convert("RGBA")
            lado = min(img.size)
            x = (img.size[0] - lado) // 2
            y = (img.size[1] - lado) // 2
            img = img.crop((x, y, x + lado, y + lado))
            img = img.resize((tamanho, tamanho), Image.LANCZOS)
            buf = io.BytesIO()
            img.save(buf, "PNG")
            return buf.getvalue()
        except Exception:
            return None
    icone192 = _icone_png(logo192_b64 or logo512_b64, 192)
    icone512 = _icone_png(logo512_b64 or logo192_b64, 512)
    # sem upload usa a logo padrao do sistema (a do preview)
    gh_token = (os.getenv("GITHUB_API") or os.getenv("GITHUB_TOKEN") or "").strip()
    if not gh_token:
        _progresso(compra_id, 100,
                   "❌ GITHUB_API não está no ambiente do servidor.")
        return jsonify({"ok": False,
                        "erro": "GITHUB_API não está no ambiente do servidor."}), 503
    dono = os.getenv("GITHUB_DONO") or "ferraribilly"
    repo_origem = os.getenv("GITHUB_REPO_ORIGEM") or "corridas"
    repo_novo = _slug_empresa(empresa)
    try:
        _progresso(compra_id, 5, f"📦 Pacote pego. Criando o app {empresa}…")
        # 1) cria repositorio NOVO (o original nao e tocado)
        try:
            _api_json("https://api.github.com/user/repos", gh_token, "POST",
                      {"name": repo_novo, "private": False,
                       "auto_init": True,
                       "description": "App de corridas - " + empresa})
        except urllib.error.HTTPError as e:
            if e.code != 422:  # 422 = ja existe
                raise
        # repo vazio (criado antes) nao aceita blob: inicializa com README
        try:
            _api_json(f"https://api.github.com/repos/{dono}/{repo_novo}/git/ref/heads/main",
                      gh_token)
        except urllib.error.HTTPError:
            _api_json(f"https://api.github.com/repos/{dono}/{repo_novo}/contents/README.md",
                      gh_token, "PUT",
                      {"message": "inicio",
                       "content": base64.b64encode(b"# App de corridas\n").decode()})
        _progresso(compra_id, 15, f"✅ GitHub ok. Baixando o sistema pra montar o {empresa}…")
        # 2) baixa o ZIP do repo origem, edita nome/logo e sobe arquivo a arquivo
        import zipfile as _zip
        req_zip = urllib.request.Request(
            f"https://api.github.com/repos/{dono}/{repo_origem}/zipball/main",
            headers={"Authorization": "Bearer " + gh_token,
                     "Accept": "application/vnd.github+json",
                     "User-Agent": "corridas-ativacao"})
        with urllib.request.urlopen(req_zip, timeout=60) as resp:
            dados_zip = resp.read()
        _progresso(compra_id, 25, f"✅ Cloudinary/MongoDB do pacote. Colocando o nome {empresa} e a sua logo…")
        with _zip.ZipFile(io.BytesIO(dados_zip)) as zf:
            nomes = [n for n in zf.namelist() if not n.endswith("/")]
            total = max(len(nomes), 1)
            for indice, nome_zip in enumerate(zf.namelist()):
                if nome_zip.endswith("/"):
                    continue
                caminho = nome_zip.split("/", 1)[1] if "/" in nome_zip else nome_zip
                conteudo = zf.read(nome_zip)
                if caminho.endswith("static/icons/icon-192.png") and icone192:
                    conteudo = icone192
                elif caminho.endswith("static/icons/icon-512.png") and icone512:
                    conteudo = icone512
                elif caminho.endswith("static/icons/icon-maskable-512.png") and icone512:
                    conteudo = icone512
                elif caminho.rsplit(".", 1)[-1].lower() in (
                        "py", "html", "json", "txt", "md", "js", "css"):
                    try:
                        texto = conteudo.decode("utf-8")
                        texto = texto.replace("OLIVEIRA <span>MOB</span> <small>(019)</small>", empresa)
                        texto = texto.replace("OLIVEIRA MOB (019)", empresa)
                        texto = texto.replace("OLIVEIRA MOB", empresa)
                        texto = texto.replace("OLIVEIRA", empresa)
                        import re as _re
                        gv = str(dados_form.get("google_verif") or "").strip()
                        ga = str(dados_form.get("google_analytics") or "").strip()
                        texto = _re.sub(r'<meta name="google-site-verification"[^>]*>',
                                        ('<meta name="google-site-verification" content="'
                                         + gv + '">') if gv else "", texto)
                        texto = _re.sub(r'<script async src="https://www\.googletagmanager\.com/gtm\.js\?id=[^"]*"></script>',
                                        ('<script async src="https://www.googletagmanager.com/gtag/js?id='
                                         + ga + '"></script>') if ga else "", texto)
                        conteudo = texto.encode("utf-8")
                    except UnicodeDecodeError:
                        pass
                corpo_put = {"message": "App de corridas - " + empresa,
                             "content": base64.b64encode(conteudo).decode()}
                try:
                    _, atual = _api_json(
                        f"https://api.github.com/repos/{dono}/{repo_novo}/contents/"
                        + urllib.parse.quote(caminho), gh_token)
                    if atual.get("sha"):
                        corpo_put["sha"] = atual["sha"]
                except urllib.error.HTTPError:
                    pass
                _api_json(f"https://api.github.com/repos/{dono}/{repo_novo}/contents/"
                          + urllib.parse.quote(caminho),
                          gh_token, "PUT", corpo_put)
                _progresso(compra_id, 25 + int(55 * (indice + 1) / total),
                           f"Enviando os arquivos do app {empresa}…")
    except Exception as exc:
        _progresso(compra_id, 100,
                   f"❌ Não consegui criar o repositório: {exc}")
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
    pacote = {}
    try:
        _col_pac = _colecao_nome("pacotes")
        pacote = (_col_pac.find_one({"compra_id": compra_id}) or {}) if _col_pac is not None else {}
    except Exception:
        pacote = {}
    if pacote.get("mongodb_db"):
        banco_empresa = pacote["mongodb_db"]
    # chave comprada vale dentro da copia: grava no Mongo DO PACOTE
    # (e la que a copia roda), nao no Mongo da loja
    try:
        from pymongo import MongoClient as _MC
        _uri = (pacote.get("mongodb_uri") or os.getenv("MONGO_URI", "")).strip()
        if _uri:
            _MC(_uri, serverSelectionTimeoutMS=8000)[banco_empresa]["ativacoes"].update_one(
                {"compra_id": compra_id},
                {"$set": {"compra_id": compra_id, "status": "approved",
                          "chave": doc.get("chave", ""), "empresa": empresa}},
                upsert=True)
    except Exception:
        pass
    try:
        _col_pac = _colecao_nome("pacotes")
        _pac = (_col_pac.find_one({"compra_id": compra_id}) or {}) if _col_pac is not None else {}
        if _pac.get("api_render"):
            chaves_render.insert(0, _pac["api_render"].strip())
    except Exception:
        pass
    _progresso(compra_id, 85, f"✅ Arquivos no GitHub. Subindo o app {empresa} no Render do pacote…")
    for render_token in chaves_render:
        if app_url:
            break
        try:
            _, existentes = _api_json("https://api.render.com/v1/services?limit=20",
                                      render_token)
            ocupada = any(((s.get("service") or {}).get("type") == "web_service")
                          for s in (existentes or []))
            _eh_pacote = bool(pacote.get("api_render")) and render_token == pacote["api_render"].strip()
            if ocupada and len(chaves_render) > 1 and not _eh_pacote:
                continue
            _, donos = _api_json("https://api.render.com/v1/owners", render_token)
            owner_id = (donos[0].get("owner") or {}).get("id") if donos else ""
            _, servico = _api_json("https://api.render.com/v1/services",
                                   render_token, "POST", {
                "type": "web_service", "name": repo_novo, "ownerId": owner_id,
                "repo": repo_url, "branch": "main", "autoDeploy": "yes",
                "envVars": [
                    {"key": "MONGO_URI", "value": pacote.get("mongodb_uri") or os.getenv("MONGO_URI", "")},
                    {"key": "MONGO_DB", "value": banco_empresa},
                    {"key": "VIO_API_KEY", "value": os.getenv("VIO_API_KEY", "")},
                    {"key": "SECRET_KEY", "value": secrets.token_hex(32)},
                    {"key": "CLOUDINARY_CLOUD_NAME",
                     "value": pacote.get("cloudinary_cloud_name") or os.getenv("CLOUDINARY_CLOUD_NAME", "")},
                    {"key": "CLOUDINARY_UPLOAD_PRESET",
                     "value": pacote.get("cloudinary_upload_preset") or os.getenv("CLOUDINARY_UPLOAD_PRESET", "")},
                    {"key": "CLOUDINARY_API_KEY",
                     "value": pacote.get("cloudinary_api_key") or os.getenv("CLOUDINARY_API_KEY", "")},
                    {"key": "CLOUDINARY_API_SECRET",
                     "value": pacote.get("cloudinary_api_secret") or os.getenv("CLOUDINARY_API_SECRET", "")},
                    {"key": "VAPID_PUBLIC_KEY",
                     "value": os.getenv("VAPID_PUBLIC_KEY", "")},
                    {"key": "VAPID_PRIVATE_KEY",
                     "value": os.getenv("VAPID_PRIVATE_KEY", "")},
                    {"key": "VAPID_SUBJECT",
                     "value": os.getenv("VAPID_SUBJECT", "")},
                    {"key": "CORRIDAS_BASE_URL",
                     "value": "https://" + repo_novo + ".onrender.com"}],
                "serviceDetails": {
                    "runtime": "python", "plan": "free", "region": "oregon",
                    "envSpecificDetails": {
                        "buildCommand": "pip install -r requirements.txt",
                        "startCommand": "gunicorn app:app"}}})
            app_url = ((servico.get("service") or {}).get("serviceDetails") or {}).get("url") or ""
        except Exception:
            continue
    # monitor Uptime do pacote mantem o app acordado
    if app_url:
        try:
            _col_pac = _colecao_nome("pacotes")
            _pac = (_col_pac.find_one({"compra_id": compra_id}) or {}) if _col_pac is not None else {}
            _up = (_pac.get("api_uptime") or os.getenv("UPTIME_API_KEY") or "").strip()
            if _up:
                _dados_up = urllib.parse.urlencode({
                    "api_key": _up, "format": "json",
                    "friendly_name": empresa, "url": app_url,
                    "type": 1, "interval": 300}).encode()
                urllib.request.urlopen(urllib.request.Request(
                    "https://api.uptimerobot.com/v2/newMonitor",
                    data=_dados_up, method="POST"), timeout=20)
        except Exception:
            pass
    try:
        _col_pac = _colecao_nome("pacotes")
        if _col_pac is not None:
            _col_pac.update_one({"compra_id": compra_id}, {"$set": {
                "app_url": app_url, "repositorio": repo_url,
                "variaveis_render": "MONGO_URI, MONGO_DB, VIO_API_KEY, SECRET_KEY, "
                "CLOUDINARY_CLOUD_NAME, CLOUDINARY_UPLOAD_PRESET, CLOUDINARY_API_KEY, "
                "CLOUDINARY_API_SECRET, VAPID_PUBLIC_KEY, VAPID_PRIVATE_KEY, "
                "VAPID_SUBJECT, CORRIDAS_BASE_URL"}})
    except Exception:
        pass
    if col is not None:
        col.update_one({"compra_id": compra_id},
                       {"$set": {"empresa": empresa, "repo": repo_url,
                                 "app_url": app_url}})
    _progresso(compra_id, 100,
               ("✅ App criado! Acesse e baixe seu app: " + app_url) if app_url
               else "✅ Repositório criado. O servidor ainda está subindo.",
               app_url=app_url, repo=repo_url)
    return jsonify({"ok": True, "repo": repo_url, "app_url": app_url,
                    "mensagem": ("App criado!" if app_url else
                                 "Repositório criado. Render ainda não subiu — "
                                 "confira a chave da API do Render no ambiente.")})


ATIVACAO_HTML = '<!DOCTYPE html><html lang="pt-BR"><head><meta charset="UTF-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>Comprar ativação — App de Corridas do Motorista</title>\n<meta name="description" content="Compre a ativação do app de corridas e receba sua chave na hora, sem sair da tela. Chave sem validade, pagamento único.">\n<style>\n*{box-sizing:border-box}body{margin:0;background:#050208;color:#fff;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;\nbackground-image:radial-gradient(600px 300px at 85% -5%,#7c1d9e55,transparent),radial-gradient(500px 260px at 0% 30%,#1d3a9e44,transparent)}\n.wrap{max-width:760px;margin:0 auto;padding:34px 18px 44px}\n.topo h1{font-size:40px;line-height:1.05;margin:0;text-transform:uppercase;letter-spacing:.5px}\n.topo h1 .rosa{color:#ff2ea6}.topo h1 .laranja{color:#ff7a1a}\n.topo p{color:#cfc7e8;font-size:16px;line-height:1.55;margin:14px 0 6px}\n.topo p b{color:#ff7a1a}\nh2{font-size:15px;letter-spacing:2px;text-transform:uppercase;color:#b9a8e8;margin:34px 0 14px}\n.lista{display:flex;flex-direction:column;gap:14px}\n.card{display:flex;gap:16px;align-items:center;background:linear-gradient(90deg,#150a24,#0a0616);\nborder:1.5px solid;border-radius:22px;padding:18px}\n.card .ico{flex:0 0 64px;width:64px;height:64px;border:2px solid;border-radius:50%;\ndisplay:flex;align-items:center;justify-content:center;font-size:30px;background:#0a0616}\n.card h3{margin:0 0 5px;font-size:16px;letter-spacing:1px}\n.card p{margin:0;color:#d8d2ea;font-size:14.5px;line-height:1.5}\n.passo{display:flex;gap:16px;align-items:center;background:linear-gradient(90deg,#150a24,#0a0616);\nborder:1.5px solid #7c1d9e88;border-radius:22px;padding:18px;box-shadow:0 0 18px #7c1d9e33}\n.passo .num{flex:0 0 44px;width:44px;height:44px;border-radius:50%;background:#22c55e;color:#04150a;\nfont-weight:900;font-size:20px;display:flex;align-items:center;justify-content:center;box-shadow:0 0 16px #22c55e88}\n.passo h3{margin:0 0 4px;font-size:16px}.passo p{margin:0;color:#d8d2ea;font-size:14.5px;line-height:1.5}\n.compra{margin-top:36px;background:linear-gradient(180deg,#160a26,#0a0616);border:1.5px solid #22c55e;\nborder-radius:24px;padding:26px 20px;text-align:center;box-shadow:0 0 26px #22c55e44}\n.compra img{width:92px;height:auto}\n.compra .preco{font-size:46px;font-weight:900;color:#22c55e;line-height:1.1;margin-top:6px}\n.compra .unico{color:#b9a8e8;font-size:14px;margin:8px 0 4px}\n.compra ul{text-align:left;color:#e6e1f5;font-size:15px;line-height:1.9;margin:14px 6px;padding-left:22px}\ninput{width:100%;background:#0a0616;border:1px solid #3a2a5e;color:#fff;border-radius:12px;\npadding:15px;font-size:16px;margin-top:10px}\nbutton{width:100%;margin-top:16px;background:#22c55e;color:#04150a;border:0;border-radius:14px;\npadding:17px;font-size:18px;font-weight:900;cursor:pointer;box-shadow:0 0 18px #22c55e66}\nbutton:disabled{opacity:.5}\n#msgCompra{color:#ffb3b3;font-size:15px;margin-top:12px;line-height:1.5}\n#msg{color:#b9a8e8;font-size:14.5px;margin-top:14px;line-height:1.55}\n.rodape{text-align:center;color:#8d81b3;font-size:12.5px;margin-top:28px;line-height:1.6}\n\n.planos{display:flex;gap:18px;margin-top:22px;overflow-x:auto;scroll-snap-type:x mandatory;padding:20px 4px 22px}.plano{flex:0 0 86%;scroll-snap-align:center}\n\n.plano{background:#101014;border-radius:0 0 18px 18px;overflow:visible;position:relative;margin-top:18px}\n.plano .cab{position:relative;margin:-18px -8px 0;border-radius:999px;padding:16px 20px;\ntext-align:center;font-weight:900;letter-spacing:2px;font-size:18px;color:#fff}\n.plano .num{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:46px;height:46px;\nborder-radius:50%;background:#fff;display:flex;align-items:center;justify-content:center;font-size:22px}\n.plano ul{list-style:none;margin:0;padding:14px 18px 4px}\n.plano li{padding:9px 2px;border-bottom:1px solid #26262e;color:#e8e8f0;font-size:14.5px}\n.plano li b{color:#22c55e;margin-right:10px}\n.plano li .x{color:#ef4444;font-weight:900;margin-right:10px}\n.plano .valor{text-align:center;font-size:34px;font-weight:900;padding:16px 8px 20px}\n.plano .valor small{display:block;font-size:13px;color:#b9a8e8;font-weight:600;margin-top:4px}\n.plano button{margin:0 -8px -14px;width:calc(100% + 16px);border-radius:999px;padding:16px;\nfont-size:17px;color:#fff;letter-spacing:1px}\n</style><script src="https://www.mercadopago.com/v2/security.js" view="checkout"></script>\n</head><body><div class="wrap">\n<div id="portfolio" style="display:flex;gap:14px;align-items:center;background:linear-gradient(90deg,#150a24,#0a0616);border:1.5px solid #7c1d9e;border-radius:22px;padding:16px;margin-bottom:22px;box-shadow:0 0 22px #7c1d9e55">\n<img id="ghFoto" src="https://github.com/ferraribilly.png" style="width:72px;height:72px;border-radius:50%;border:3px solid #ff2ea6">\n<div style="flex:1;text-align:left">\n<div id="ghNome" style="font-weight:900;font-size:18px">William Henrique</div>\n<div style="color:#b9a8e8;font-size:14px">@ferraribilly · desenvolvedor do sistema</div>\n<div id="ghInfo" style="color:#d8d2ea;font-size:14px;margin-top:4px"></div>\n<a href="https://github.com/ferraribilly" target="_blank" style="color:#22c55e;font-weight:800;font-size:14px">Ver portfólio no GitHub →</a>\n</div></div>\n<div class="topo">\n<h1>Seu app de corridas,<br><span class="rosa">com a sua</span> <span class="laranja">marca.</span></h1>\n<p>Saia das plataformas que ficam com o seu lucro. <b>Ative o sistema</b>, cadastre-se como motorista e comece a receber corridas direto no seu celular.</p>\n<a href="/ativacao/gratis" style="display:block;margin:18px 0;padding:18px;border-radius:16px;background:#22c55e;color:#04150a;font-size:20px;font-weight:900;text-align:center;text-decoration:none">🎁 Uso grátis 48 horas</a><div class="planos"><div class="plano">\n<div class="cab" style="background:#14b8a6">PIX<span class="num" style="color:#14b8a6">1</span></div>\n<ul><li><b>✔</b>Chave de ativação na hora</li><li><b>✔</b>Sem validade — pagou uma vez, é sua</li><li><b>✔</b>App com sua marca e sua logo</li><li><b>✔</b>Plano gratuito 512 MB · 750 h/mês</li><li><b>✔</b>Sempre acordado</li><li><b>✔</b>Cadastro verificado CNH/CRLV</li><li><span class=x>✘</span>Parcelamento</li></ul>\n<div class="valor">R$ 250,00<small>à vista no Pix · pagamento único</small></div>\n<button style="background:#14b8a6;box-shadow:0 0 18px #14b8a666" onclick="irComprar(\'pix\')">🛒 COMPRAR AGORA</button>\n</div><div class="plano">\n<div class="cab" style="background:#f59e0b">CARTÃO<span class="num" style="color:#f59e0b">2</span></div>\n<ul><li><b>✔</b>Chave de ativação na hora</li><li><b>✔</b>Sem validade — pagou uma vez, é sua</li><li><b>✔</b>App com sua marca e sua logo</li><li><b>✔</b>Plano gratuito 512 MB · 750 h/mês</li><li><b>✔</b>Sempre acordado</li><li><b>✔</b>Cadastro verificado CNH/CRLV</li><li><b>✔</b>Parcelamento em até 12x</li></ul>\n<div class="valor">R$ 350,00<small>em até 12x no cartão · pagamento único</small></div>\n<button style="background:#f59e0b;box-shadow:0 0 18px #f59e0b66" onclick="irComprar(\'cartao\')">🛒 COMPRAR AGORA</button>\n</div></div></div>\n<h2>🔧 Ferramentas que vêm no app</h2>\n<div class="lista"><div class="card" style="border-color:#ff2ea666;box-shadow:0 0 18px #ff2ea633,inset 0 0 18px #ff2ea614">\n<div class="ico" style="border-color:#ff2ea6;box-shadow:0 0 14px #ff2ea688">🗺️</div>\n<div><h3 style="color:#ff2ea6">MAPA EM TEMPO REAL</h3><p>Passageiro pede, você vê no mapa onde ele está, a rota, a distância e o valor antes de aceitar.</p></div></div><div class="card" style="border-color:#3b82f666;box-shadow:0 0 18px #3b82f633,inset 0 0 18px #3b82f614">\n<div class="ico" style="border-color:#3b82f6;box-shadow:0 0 14px #3b82f688">💳</div>\n<div><h3 style="color:#3b82f6">PAGAMENTO ONLINE SEGURO</h3><p>Pix e cartão pelo Mercado Pago, com confirmação automática no app. Também aceita Pix próprio, dinheiro e maquininha.</p></div></div><div class="card" style="border-color:#a855f766;box-shadow:0 0 18px #a855f733,inset 0 0 18px #a855f714">\n<div class="ico" style="border-color:#a855f7;box-shadow:0 0 14px #a855f788">🪪</div>\n<div><h3 style="color:#a855f7">CADASTRO VERIFICADO</h3><p>Registro com leitura oficial do QR Code da CNH e do CRLV. Nome, foto e dados do carro vêm do documento.</p></div></div><div class="card" style="border-color:#f59e0b66;box-shadow:0 0 18px #f59e0b33,inset 0 0 18px #f59e0b14">\n<div class="ico" style="border-color:#f59e0b;box-shadow:0 0 14px #f59e0b88">🔔</div>\n<div><h3 style="color:#f59e0b">AVISO DE CORRIDA NOVA</h3><p>Notificação no celular quando chega corrida e quando o pagamento confirma. Você não perde corrida.</p></div></div><div class="card" style="border-color:#22c55e66;box-shadow:0 0 18px #22c55e33,inset 0 0 18px #22c55e14">\n<div class="ico" style="border-color:#22c55e;box-shadow:0 0 14px #22c55e88">👥</div>\n<div><h3 style="color:#22c55e">EQUIPE DE MOTORISTAS</h3><p>Convide outros motoristas, cada um com seu cadastro, e acompanhe o faturamento da equipe.</p></div></div><div class="card" style="border-color:#06b6d466;box-shadow:0 0 18px #06b6d433,inset 0 0 18px #06b6d414">\n<div class="ico" style="border-color:#06b6d4;box-shadow:0 0 14px #06b6d488">📊</div>\n<div><h3 style="color:#06b6d4">FINANCEIRO E RELATÓRIOS</h3><p>Quanto você fez no dia, na semana e no mês, taxas separadas e relatório pronto pra declarar.</p></div></div><div class="card" style="border-color:#25d36666;box-shadow:0 0 18px #25d36633,inset 0 0 18px #25d36614">\n<div class="ico" style="border-color:#25d366;box-shadow:0 0 14px #25d36688">💬</div>\n<div><h3 style="color:#25d366">WHATSAPP COM O PASSAGEIRO</h3><p>Depois que você aceita, botão direto pro WhatsApp do passageiro — e ele fala com você também.</p></div></div><div class="card" style="border-color:#ff2ea666;box-shadow:0 0 18px #ff2ea633,inset 0 0 18px #ff2ea614">\n<div class="ico" style="border-color:#ff2ea6;box-shadow:0 0 14px #ff2ea688">📱</div>\n<div><h3 style="color:#ff2ea6">INSTALA COMO APLICATIVO</h3><p>Funciona no celular como app, com ícone na tela inicial. Passageiro e motorista separados, cada um no seu painel.</p></div></div></div>\n<h2>Plano do seu app</h2>\n<div class="lista"><div class="card" style="border-color:#a855f766;box-shadow:0 0 18px #a855f733,inset 0 0 18px #a855f714">\n<div class="ico" style="border-color:#a855f7;box-shadow:0 0 14px #a855f788">💎</div>\n<div><h3 style="color:#a855f7">GRATUITO</h3><p>Seu app roda no plano gratuito: sem mensalidade de servidor pra você.</p></div></div><div class="card" style="border-color:#3b82f666;box-shadow:0 0 18px #3b82f633,inset 0 0 18px #3b82f614">\n<div class="ico" style="border-color:#3b82f6;box-shadow:0 0 14px #3b82f688">🗄️</div>\n<div><h3 style="color:#3b82f6">512 MB DE MEMÓRIA</h3><p>Memória do servidor onde seu aplicativo fica hospedado.</p></div></div><div class="card" style="border-color:#f59e0b66;box-shadow:0 0 18px #f59e0b33,inset 0 0 18px #f59e0b14">\n<div class="ico" style="border-color:#f59e0b;box-shadow:0 0 14px #f59e0b88">⏱️</div>\n<div><h3 style="color:#f59e0b">750 HORAS POR MÊS</h3><p>Horas de funcionamento incluídas todo mês no plano gratuito.</p></div></div><div class="card" style="border-color:#22c55e66;box-shadow:0 0 18px #22c55e33,inset 0 0 18px #22c55e14">\n<div class="ico" style="border-color:#22c55e;box-shadow:0 0 14px #22c55e88">🟢</div>\n<div><h3 style="color:#22c55e">SEMPRE ACORDADO</h3><p>Monitoramento mantém seu app acordado e pronto pra receber corrida a qualquer hora.</p></div></div></div>\n<h2>Como funciona a ativação</h2>\n<div class="lista">\n<div class="passo"><div class="num">1</div><div><h3>Compre aqui nesta página</h3><p>Preencha nome e WhatsApp e pague pelo Mercado Pago, no Pix ou cartão.</p></div></div>\n<div class="passo"><div class="num">2</div><div><h3>Receba sua chave na hora</h3><p>Assim que o pagamento aprova, a chave de ativação aparece na tela de sucesso. Não saia dela.</p></div></div>\n<div class="passo"><div class="num">3</div><div><h3>Cole a chave no registro</h3><p>No registro do motorista, cole a chave, envie CNH e CRLV e pronto: você já está trabalhando.</p></div></div>\n</div>\n<div id="modalCompra" style="display:none;position:fixed;inset:0;background:rgba(0,0,0,.82);z-index:99;padding:16px;overflow:auto">\n<div class="compra" style="max-width:520px;margin:30px auto">\n<img src="data:image/png;base64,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" alt="Chave de ativação">\n<div class="preco" id="preco">R$ 250,00 no Pix à vista</div>\n<p class="unico" id="precoSub">pagamento único · sem mensalidade de ativação</p>\n<input id="nome" placeholder="Seu nome">\n<input id="whatsapp" placeholder="Seu WhatsApp (com DDD)" inputmode="tel">\n<input id="cpf" placeholder="Seu CPF" inputmode="numeric">\n<input id="empresa" placeholder="Nome da sua empresa (vai no app)">\n<div style="display:flex;gap:14px;align-items:center;text-align:left;margin-top:14px">\n<img id="prev192" src="/static/icons/icon-192.png" style="width:64px;height:64px;border-radius:16px;border:1px solid #3a2a5e">\n<label style="flex:1;font-size:14px;color:#e6e1f5">Logo do app 192×192<br><span style="color:#b9a8e8;font-size:12.5px">Sem enviar, usa essa padrão.</span>\n<input type="file" id="logo192" accept="image/png" style="padding:10px" onchange="prevLogo(this,\'prev192\')"></label></div>\n<div style="display:flex;gap:14px;align-items:center;text-align:left;margin-top:14px">\n<img id="prev512" src="/static/icons/icon-512.png" style="width:64px;height:64px;border-radius:16px;border:1px solid #3a2a5e">\n<label style="flex:1;font-size:14px;color:#e6e1f5">Logo do app 512×512<br><span style="color:#b9a8e8;font-size:12.5px">Sem enviar, usa essa padrão.</span>\n<input type="file" id="logo512" accept="image/png" style="padding:10px" onchange="prevLogo(this,\'prev512\')"></label></div>\n<div style="text-align:left;background:#0a0616;border:1px solid #3a2a5e;border-radius:12px;padding:14px;margin-top:14px;max-height:180px;overflow:auto;font-size:13.5px;line-height:1.6;color:#d8d2ea">\n<b style="color:#fff">Termos de compra e garantia</b><br>\n1. Você compra a chave de ativação do app de corridas, sem validade e de uso ilimitado.<br>\n2. Garantia de 30 dias: se o sistema apresentar defeito (bug) que impeça o uso, a correção é feita sem custo dentro desse prazo.<br>\n3. A garantia não cobre mau uso, alteração do código por terceiros, nem serviços externos (Render, MongoDB, Mercado Pago, Vio, Cloudinary), que seguem as regras de cada empresa.<br>\n4. O plano gratuito do servidor (512 MB, 750 horas/mês) é da conta criada pra você; se passar do limite, o custo é seu.<br>\n5. Depois de gerada e usada, a chave não é reembolsável, salvo defeito não corrigido dentro da garantia.<br>\n6. Suporte de instalação: se não conseguir montar seu app, o suporte monta por R$ 100,00.\n</div>\n<label style="display:flex;gap:10px;align-items:flex-start;text-align:left;margin-top:14px;font-size:14.5px;color:#e6e1f5">\n<input type="checkbox" id="aceitoTermo" style="width:22px;height:22px;margin:0;flex:0 0 22px">\n<span>Li e aceito os termos de compra e garantia de 30 dias.</span></label>\n<button id="btn" onclick="confirmarCompra()">Confirmar compra</button>\n<button onclick="fecharCompra()" style="background:#241a3d;color:#fff;box-shadow:none">Voltar</button>\n<p id="msgCompra"></p>\n</div></div>\n<p id="msg"></p>\n<p class="rodape">Pagamento pelo Mercado Pago. A chave aparece na tela de sucesso assim que o pagamento aprova.</p>\n</div>\n<script>\nconst $=id=>document.getElementById(id);\nlet compra=new URLSearchParams(location.search).get("compra")||"";\nfunction prevLogo(input,imgId){const f=input.files[0];if(!f)return;\nconst r=new FileReader();r.onload=()=>document.getElementById(imgId).src=r.result;r.readAsDataURL(f);}\nfunction lerLogo(id){return new Promise(res=>{const f=document.getElementById(id).files[0];\nif(!f)return res("");const r=new FileReader();r.onload=()=>res(r.result);r.onerror=()=>res("");r.readAsDataURL(f);});}\nasync function comprar(forma){\n  $("msgCompra").textContent="Abrindo pagamento…";\n  $("btn").disabled=true;\n  try{\n    const logo192=await lerLogo("logo192"), logo512=await lerLogo("logo512");\n    for(let i=0;i<30&&!window.MP_DEVICE_SESSION_ID;i++)await new Promise(r=>setTimeout(r,100));\n    const r=await(await fetch("/api/ativacao/comprar",{method:"POST",\n      headers:{"Content-Type":"application/json"},\n      body:JSON.stringify({nome:$("nome").value,whatsapp:$("whatsapp").value,forma:forma||"pix",empresa:$("empresa").value,cpf:$("cpf").value,logo192:logo192,logo512:logo512,device_id:window.MP_DEVICE_SESSION_ID||""})})).json();\n    if(!r.ok){$("msgCompra").textContent="❌ "+(r.erro||"Erro.");$("btn").disabled=false;return;}\n    compra=r.compra_id;\n    sessionStorage.setItem("compra_ativacao",compra);\n    window.location.href=r.link;\n  }catch(e){$("msgCompra").textContent="❌ Sem conexão. Tente de novo.";$("btn").disabled=false;}\n}\nfetch("https://api.github.com/users/ferraribilly").then(r=>r.json()).then(u=>{\nif(u.avatar_url)document.getElementById("ghFoto").src=u.avatar_url;\nif(u.name)document.getElementById("ghNome").textContent=u.name;\ndocument.getElementById("ghInfo").textContent=(u.public_repos||0)+" projetos públicos"+(u.location?" · "+u.location:"")+(u.bio?" · "+u.bio:"");\n}).catch(()=>{});\nlet formaCompra="pix";\nfunction irComprar(forma){\n  formaCompra=forma;\n  document.getElementById("preco").textContent = forma==="cartao" ? "R$ 350,00 no cartão" : "R$ 250,00 no Pix à vista";\n  document.getElementById("precoSub").textContent = forma==="cartao" ? "em até 12x · pagamento único · sem mensalidade de ativação" : "à vista · pagamento único · sem mensalidade de ativação";\n  document.getElementById("btn").textContent = forma==="cartao" ? "Confirmar compra no cartão — R$ 350,00" : "Confirmar compra no Pix — R$ 250,00";\n  document.getElementById("msgCompra").textContent="";\n  document.getElementById("modalCompra").style.display="block";\n}\nfunction fecharCompra(){document.getElementById("modalCompra").style.display="none";}\nfunction confirmarCompra(){\n  if(!document.getElementById("aceitoTermo").checked){\n    document.getElementById("msgCompra").textContent="Aceite os termos pra continuar.";\n    return;\n  }\n  comprar(formaCompra);\n}\n</script>\n</body></html>'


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
    # Irregularidade no documento barra o registro: CNH vencida/suspensa/
    # cassada e CRLV de exercicio vencido nao registram.
    def _vio_doc(campo):
        try:
            v = json.loads(str(form.get(campo) or "{}"))
            return v if isinstance(v, dict) else {}
        except Exception:
            return {}
    def _campo_doc(doc, trechos):
        for k, v in (doc or {}).items():
            kk = "".join(c for c in unicodedata.normalize("NFKD", str(k).lower())
                         if not unicodedata.combining(c))
            if any(t in kk for t in trechos) and str(v).strip():
                return str(v).strip()
        return ""
    def _doc_token(campo):
        bruto = str(form.get(campo) or "")
        if "." not in bruto:
            return None
        carga, assin = bruto.rsplit(".", 1)
        esperado = hmac.new(app.secret_key.encode(), carga.encode(),
                            hashlib.sha256).hexdigest()
        if not hmac.compare_digest(assin, esperado):
            return None
        try:
            import base64 as _b64t
            dados_t = json.loads(_b64t.urlsafe_b64decode(carga.encode()))
        except Exception:
            return None
        if int(dados_t.get("exp") or 0) < int(time.time()):
            return None
        return dados_t.get("doc") or {}
    _cnh = _doc_token("token_vio_cnh")
    if form.get("vio_cnh") and _cnh is None:
        return jsonify({"ok": False, "erro":
            "Leitura da CNH não conferida. Leia o documento de novo."}), 400
    _cnh = _cnh or {}
    _validade = _campo_doc(_cnh, ["validade", "vencimento"])
    _m = re.search(r"(\d{2})[/-](\d{2})[/-](\d{4})", _validade)
    if _m:
        try:
            _venc = datetime(int(_m.group(3)), int(_m.group(2)),
                             int(_m.group(1)), tzinfo=timezone.utc)
            if _venc < datetime.now(timezone.utc):
                return jsonify({"ok": False, "erro":
                    f"CNH vencida em {_validade}. Renove a habilitação para se registrar."}), 400
        except ValueError:
            pass
    _situacao = _campo_doc(_cnh, ["situacao", "status"]).lower()
    if any(t in _situacao for t in ("suspens", "cassad", "vencid", "irregular")):
        return jsonify({"ok": False, "erro":
            "CNH com irregularidade (" + _situacao + "). Regularize para se registrar."}), 400
    _crlv = _doc_token("token_vio_crlv")
    if form.get("vio_crlv") and _crlv is None:
        return jsonify({"ok": False, "erro":
            "Leitura do CRLV não conferida. Leia o documento de novo."}), 400
    _crlv = _crlv or {}
    _exercicio = _campo_doc(_crlv, ["exercicio", "ano exercicio", "licenciamento"])
    _ano_ex = re.search(r"(20\d{2})", _exercicio)
    if _ano_ex and int(_ano_ex.group(1)) < datetime.now(timezone.utc).year:
        return jsonify({"ok": False, "erro":
            f"CRLV do exercício {_ano_ex.group(1)} vencido. Licencie o veículo para se registrar."}), 400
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
    senha = str(dados.get("senha") or "")
    if senha and len(senha) < 6:
        return jsonify({"ok": False,
                        "erro": "Senha com no mínimo 6 caracteres."}), 400
    if existente.get("senha_hash") and session.get("passageiro_telefone") != telefone and (
            not senha or not conferir_senha(senha, existente.get("senha_hash"))):
        return jsonify({"ok": False,
                        "erro": "Senha não confere com a conta deste WhatsApp."}), 401
    salvo = salvar_passageiro(
        nome, telefone, documento, foto,
        str(dados.get("pagamento") or dados.get("pagamento_preferido")
            or "").strip(), senha=senha, cpf=str(dados.get("cpf") or ""))
    session.permanent = True
    session["passageiro_telefone"] = telefone
    return jsonify({"ok": True, "banco": banco_info()["tipo"],
                    "reconhecido": bool(existente),
                    "nome_anterior": existente.get("nome") or "",
                    **_perfil_passageiro_publico(salvo)})


@app.route("/api/passageiro/login", methods=["POST"])
def api_passageiro_login():
    dados = request.get_json(force=True, silent=True) or {}
    telefone = normalizar_telefone(dados.get("telefone"))
    senha = str(dados.get("senha") or "")
    passageiro = buscar_passageiro(telefone)
    if not passageiro:
        return jsonify({"ok": False,
                        "erro": "Conta não encontrada. Faça seu registro."}), 404
    if not passageiro.get("senha_hash"):
        return jsonify({"ok": False, "erro":
            "Sua conta ainda não tem senha. Registre de novo criando uma senha."}), 400
    if not conferir_senha(senha, passageiro.get("senha_hash")):
        return jsonify({"ok": False, "erro": "Senha incorreta."}), 401
    session.permanent = True
    session["passageiro_telefone"] = telefone
    return jsonify({"ok": True, **_perfil_passageiro_publico(passageiro)})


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



# ---------- Carteira do passageiro (por motorista com Mercado Pago) ----------
def _tel_canonico(tel: str) -> str:
    d = "".join(c for c in str(tel or "") if c.isdigit())
    if d.startswith("55") and len(d) > 11:
        d = d[2:]
    return d


def _motoristas_com_mp() -> list:
    """Só motorista com Mercado Pago configurado aparece na carteira."""
    lista = []
    for doc in _docs_motoristas():
        cfg = load_config(doc["id"])
        mp = cfg.get("mercadopago") or {}
        if not (mp.get("ativo") and mp.get("access_token")):
            continue
        veiculo = cfg.get("veiculo") or {}
        lista.append({
            "id": doc["id"], "cfg": cfg,
            "nome": (cfg.get("motorista") or {}).get("nome", ""),
            "modelo": veiculo.get("modelo", ""), "cor": veiculo.get("cor", ""),
            "placa": veiculo.get("placa", ""),
            "foto_perfil": _url_foto_motorista(cfg, "foto_perfil_url",
                                               "foto_perfil",
                                               "/foto-perfil-motorista"),
        })
    return lista


def _saldo_carteira(telefone: str, motorista_id: str) -> float:
    col = _colecao_nome("carteiras")
    if col is None:
        return 0.0
    doc = col.find_one({"chave": f"{telefone}|{motorista_id}"})
    return dinheiro((doc or {}).get("saldo") or 0)


def _creditar_carteira(deposito: dict) -> bool:
    """Credita uma vez só: depósito aprovado vira saldo do passageiro
    com aquele motorista. Repetir não credita de novo."""
    col_dep = _colecao_nome("depositos_carteira")
    col_car = _colecao_nome("carteiras")
    if col_dep is None or col_car is None:
        return False
    r = col_dep.update_one(
        {"id": deposito["id"], "status": {"$ne": "aprovado"}},
        {"$set": {"status": "aprovado", "aprovado_em": iso(agora())}})
    if not r.modified_count:
        return False
    chave = f"{deposito['telefone']}|{deposito['motorista_id']}"
    col_car.update_one(
        {"chave": chave},
        {"$inc": {"saldo": dinheiro(deposito["valor"])},
         "$set": {"telefone": deposito["telefone"],
                  "motorista_id": deposito["motorista_id"],
                  "nome": deposito.get("nome", ""),
                  "atualizado_em": iso(agora())}},
        upsert=True)
    return True


@app.route("/api/carteira")
def api_carteira():
    telefone = _tel_canonico(request.args.get("telefone", ""))
    motoristas = []
    for m in _motoristas_com_mp():
        motoristas.append({
            "id": m["id"], "nome": m["nome"], "modelo": m["modelo"],
            "cor": m["cor"], "placa": m["placa"],
            "foto_perfil": m["foto_perfil"],
            "saldo": _saldo_carteira(telefone, m["id"]) if telefone else 0.0,
        })
    return jsonify({"ok": True, "motoristas": motoristas})


@app.route("/api/carteira/depositar", methods=["POST"])
def api_carteira_depositar():
    dados = request.get_json(force=True, silent=True) or {}
    telefone = _tel_canonico(dados.get("telefone", ""))
    nome = str(dados.get("nome") or "").strip()
    motorista_id = str(dados.get("motorista_id") or "").strip()
    try:
        valor = dinheiro(float(str(dados.get("valor") or "0").replace(",", ".")))
    except ValueError:
        valor = 0.0
    if len(telefone) < 10 or not nome:
        return jsonify({"ok": False, "erro": "Complete seu nome e WhatsApp no perfil primeiro."}), 400
    if valor < 1:
        return jsonify({"ok": False, "erro": "Valor mínimo de depósito: R$ 1,00."}), 400
    escolhido = next((m for m in _motoristas_com_mp()
                      if m["id"] == motorista_id), None)
    if not escolhido:
        return jsonify({"ok": False, "erro": "Esse motorista não tem Mercado Pago configurado."}), 400
    cfg = escolhido["cfg"]
    mp = cfg.get("mercadopago") or {}
    deposito_id = "carteira-" + uuid.uuid4().hex[:20]
    base = (os.getenv("CORRIDAS_BASE_URL")
            or "https://corridas-dg3u.onrender.com").rstrip("/")
    if base.startswith("http://"):
        base = "https://" + base[7:]
    preferencia = {
        "items": [{
            "id": deposito_id,
            "title": f"Depósito na carteira — {escolhido['nome']}"[:120],
            "quantity": 1, "currency_id": "BRL", "unit_price": valor,
        }],
        "payer": {"name": nome, "phone": {"number": telefone}},
        "external_reference": deposito_id,
        "marketplace_fee": dinheiro(valor * 5.0 / 100),
        "notification_url": mp.get("webhook_url")
        or DEFAULT_CONFIG["mercadopago"]["webhook_url"],
        "back_urls": {
            "success": base + "/?carteira=aprovado",
            "failure": base + "/?carteira=recusado",
            "pending": base + "/?carteira=pendente",
        },
        "auto_return": "approved",
        "payment_methods": {"installments": 1,
                            "excluded_payment_types": [{"id": "ticket"},
                                                       {"id": "atm"}]},
        "metadata": {"tipo": "deposito_carteira",
                     "device_id": str(dados.get("device_id") or "")},
    }
    base_api = (os.getenv("MERCADOPAGO_API_BASE")
                or "https://api.mercadopago.com").rstrip("/")
    device_id = str(dados.get("device_id") or "")
    req = urllib.request.Request(
        base_api + "/checkout/preferences",
        data=json.dumps(preferencia).encode("utf-8"), method="POST",
        headers={"Authorization": "Bearer " + mp["access_token"],
                 "Content-Type": "application/json",
                 **({"X-meli-session-id": device_id} if device_id else {})})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resposta = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return jsonify({"ok": False, "erro": "Não consegui abrir o pagamento no Mercado Pago. Tente de novo."}), 502
    link = resposta.get("init_point") or resposta.get("sandbox_init_point") or ""
    if not link:
        return jsonify({"ok": False, "erro": "Mercado Pago não devolveu o link de pagamento."}), 502
    col = _colecao_nome("depositos_carteira")
    if col is not None:
        col.update_one({"id": deposito_id}, {"$set": {
            "id": deposito_id, "telefone": telefone, "nome": nome,
            "motorista_id": motorista_id, "valor": valor,
            "status": "pendente", "preference_id": str(resposta.get("id") or ""),
            "criado_em": iso(agora())}}, upsert=True)
    return jsonify({"ok": True, "init_point": link})


@app.route("/api/carteira/conferir", methods=["POST"])
def api_carteira_conferir():
    """Confere depósitos pendentes direto na API do Mercado Pago do
    motorista e credita os aprovados (uma vez só)."""
    dados = request.get_json(force=True, silent=True) or {}
    telefone = _tel_canonico(dados.get("telefone", ""))
    col = _colecao_nome("depositos_carteira")
    if col is None or len(telefone) < 10:
        return jsonify({"ok": True, "creditados": 0})
    creditados = 0
    pendentes = list(col.find({"telefone": telefone,
                               "status": "pendente"}).limit(10))
    for deposito in pendentes:
        cfg = load_config(deposito["motorista_id"])
        mp = cfg.get("mercadopago") or {}
        if not (mp.get("ativo") and mp.get("access_token")):
            continue
        base_api = (os.getenv("MERCADOPAGO_API_BASE")
                    or "https://api.mercadopago.com").rstrip("/")
        req = urllib.request.Request(
            base_api + "/v1/payments/search?external_reference="
            + deposito["id"],
            headers={"Authorization": "Bearer " + mp["access_token"]})
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                busca = json.loads(resp.read().decode("utf-8"))
        except Exception:
            continue
        for pagamento in busca.get("results") or []:
            if str(pagamento.get("status") or "") == "approved" and \
                    dinheiro(pagamento.get("transaction_amount") or 0) >= \
                    dinheiro(deposito["valor"]):
                if _creditar_carteira(deposito):
                    creditados += 1
                break
    return jsonify({"ok": True, "creditados": creditados})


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
    # Salva origem/paradas/destino com geolocalizacao pra busca futura:
    # endereco que ja existe so soma uso, nao duplica.
    try:
        _col_end = _colecao_nome("enderecos_salvos")
        if _col_end is not None:
            for _ponto in (rota.get("pontos") or []):
                _texto = str(_ponto.get("texto") or "").strip()
                if not _texto or _ponto.get("lat") is None:
                    continue
                _sem_acento = "".join(
                    c for c in unicodedata.normalize("NFKD", _texto.lower())
                    if not unicodedata.combining(c))
                _chave = re.sub(r"[^a-z0-9]+", " ", _sem_acento).strip()
                _col_end.update_one(
                    {"chave": _chave},
                    {"$set": {"chave": _chave, "endereco": _texto,
                              "nome": str(_ponto.get("nome") or _texto),
                              "lat": float(_ponto["lat"]),
                              "lng": float(_ponto["lng"]),
                              "atualizado_em": datetime.now(timezone.utc).isoformat()},
                     "$inc": {"usos": 1},
                     "$setOnInsert": {"criado_em": datetime.now(timezone.utc).isoformat()}},
                    upsert=True)
    except Exception:
        pass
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
            "success": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + "/motorista_admin",
            "failure": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + "/motorista_admin",
            "pending": (os.getenv("CORRIDAS_BASE_URL") or "https://corridas-dg3u.onrender.com").rstrip("/") + "/motorista_admin",
        },
        "auto_return": "approved",
        "payment_methods": {"installments": 12,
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
    if acao in ("aceitar", "iniciar"):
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
    elif acao == "cheguei" and ride["status"] in ("aceita", "aguardando"):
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
