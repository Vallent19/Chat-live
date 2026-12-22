"""
Painel leve para monitorar a própria live: saúde do OBS + chat ao vivo
+ prévia reduzida da live ao lado (sem precisar deixar o OBS aberto na tela).
Interface em PySide6 (Qt), com tema neon roxo e animações.

Instalação:
    pip install PySide6 obsws-python websocket-client
    pip install pytchat        # só se for usar YouTube

No OBS: Ferramentas > Configurações do Servidor WebSocket
        (ative o servidor e defina a porta e a senha).

Uso: rode  python painel_live.py  e clique em "Configurações" no painel.
As opções ficam salvas no arquivo config.json (mesma pasta do programa).
"""

import base64
import hashlib
import html
import json
import logging
import math
import os
import queue
import random
import re
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from array import array
from collections import deque

from PySide6.QtCore import (QBuffer, QByteArray, QEasingCurve, QIODevice, QPointF, QPropertyAnimation,
                            QRectF, QSize, Qt, QTimer, QVariantAnimation, Signal)
from PySide6.QtGui import (QBrush, QColor, QFont, QFontMetrics, QIcon, QImage, QLinearGradient, QPainter,
                           QPainterPath, QPen, QPixmap, QRadialGradient)
from PySide6.QtWidgets import (QAbstractButton, QApplication, QButtonGroup, QComboBox, QDialog, QFrame,
                               QGraphicsOpacityEffect, QGridLayout, QHBoxLayout, QLabel, QLineEdit,
                               QMainWindow, QMessageBox, QPushButton, QScrollArea, QStackedWidget, QTextEdit,
                               QVBoxLayout, QWidget)

try:
    import obsws_python as obs
except ImportError:
    obs = None

try:
    import sounddevice as sd  # áudio (PortAudio): ouvir o som do OBS pelo cabo virtual
except Exception:  # sem a biblioteca ou sem o PortAudio
    sd = None

try:
    import websocket  # pacote websocket-client (já vem com o obsws-python)
except ImportError:
    websocket = None

# a biblioteca do OBS imprime erros enormes a cada tentativa de conexão: silencia
logging.getLogger("obsws_python").setLevel(logging.CRITICAL)

# mude este número a cada atualização que quiser publicar (ex.: 1.0.1)
VERSAO = "2.2.0"
REPOSITORIO = "Vallent19/Chat-live"

# ------------------------------ CONFIG ------------------------------
PADRAO = {
    "plataforma": "twitch",      # "twitch" ou "youtube"
    "twitch_canal": "",
    "youtube_video_id": "",
    "obs_host": "localhost",
    "obs_porta": 4455,
    "obs_senha": "",
    "fps_alvo": 60,
    "max_linhas_chat": 500,
    "fonte_chat": 18,
    # prévia da live (imagem reduzida pedida ao OBS)
    "preview_ativo": True,
    "preview_fps": 2,            # imagens por segundo
    "preview_largura": 480,      # 320 (pequeno), 480 (médio) ou 640 (grande)
    "preview_qualidade": 50,     # qualidade JPEG de 1 a 100
    # áudio do OBS (ouvido pelo cabo virtual)
    "audio_ativo": False,
    "audio_entrada": "",         # vazio = procurar o "CABLE Output" sozinho
    "audio_saida": "",           # vazio = saída padrão do Windows
    "audio_volume": 80,
    "audio_mudo": False,
    # login com a Twitch (espectadores e seguidores)
    "twitch_client_id": "",
    "twitch_token": "",
    "twitch_refresh": "",
    "twitch_login": "",
}

LARGURA_PAINEL = 460
ALTURA_JANELA = 860


def pasta_programa():
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def pasta_config():
    """Pasta do programa; se for protegida (ex.: Program Files), usa a pasta do usuário."""
    pasta = pasta_programa()
    if os.access(pasta, os.W_OK):
        return pasta
    alt = os.path.join(os.path.expanduser("~"), ".painel_live")
    try:
        os.makedirs(alt, exist_ok=True)
        return alt
    except Exception:
        return pasta


CAMINHO_CFG = os.path.join(pasta_config(), "config.json")

# (tipo, mínimo, máximo) dos campos numéricos
NUMEROS = {
    "obs_porta": (int, 1, 65535),
    "fps_alvo": (float, 1, 1000),
    "max_linhas_chat": (int, 50, 5000),
    "fonte_chat": (int, 12, 40),
    "preview_fps": (int, 1, 30),
    "preview_largura": (int, 160, 1280),
    "preview_qualidade": (int, 1, 100),
    "audio_volume": (int, 0, 100),
}


def validar_config(cfg):
    """Troca valores inválidos do config.json pelos padrões, para nada quebrar."""
    for k, (tipo, mn, mx) in NUMEROS.items():
        try:
            v = tipo(float(cfg[k]))
            cfg[k] = v if mn <= v <= mx else PADRAO[k]
        except Exception:
            cfg[k] = PADRAO[k]
    for k in ("twitch_canal", "youtube_video_id", "obs_host", "obs_senha", "audio_entrada", "audio_saida",
              "twitch_client_id", "twitch_token", "twitch_refresh", "twitch_login"):
        cfg[k] = "" if cfg.get(k) is None else str(cfg[k])
    if not cfg["obs_host"].strip():
        cfg["obs_host"] = PADRAO["obs_host"]
    cfg["plataforma"] = "youtube" if str(cfg.get("plataforma")).lower() == "youtube" else "twitch"
    cfg["preview_ativo"] = bool(cfg.get("preview_ativo", True))
    cfg["audio_ativo"] = bool(cfg.get("audio_ativo", False))
    cfg["audio_mudo"] = bool(cfg.get("audio_mudo", False))
    return cfg


def carregar_config():
    cfg = dict(PADRAO)
    try:
        with open(CAMINHO_CFG, encoding="utf-8") as f:
            dados = json.load(f)
        if isinstance(dados, dict):
            cfg.update(dados)
    except Exception:
        pass
    return validar_config(cfg)


def salvar_config():
    try:
        with open(CAMINHO_CFG, "w", encoding="utf-8") as f:
            json.dump(CFG, f, indent=2, ensure_ascii=False)
        return True
    except Exception:
        return False


CFG = carregar_config()

COR_OK = "#2ecc71"
COR_AVISO = "#f1c40f"
COR_RUIM = "#e74c3c"
COR_NEUTRA = "#95a5a6"

chat_fila = queue.Queue()
eventos_fila = queue.Queue()  # subs, presentes, raids e bits vindos do chat
estado = {
    "obs_conectado": False,
    "obs_erro": "",
    "transmitindo": False,
    "reconectando": False,
    "tempo": "00:00:00",
    "bitrate_kbps": 0.0,
    "fps": 0.0,
    "perdidos_pct": 0.0,
    "render_perdidos_pct": 0.0,
    "cpu": 0.0,
    "congestionamento": 0.0,
    "chat_status": "desconectado",
}
previa = {"img": None, "n": 0, "cena": "", "erro": "", "t": 0.0, "aspect": 16 / 9}
parar = threading.Event()
chat_evt = None  # evento do chat atual (para reiniciar ao mudar config)


# ------------------------------ utilidades ------------------------------
def limpar_canal_twitch(txt):
    txt = str(txt).strip()
    m = re.search(r"twitch\.tv/(?:popout/|embed/|moderator/)?([A-Za-z0-9_]+)", txt, re.I)
    if m:
        return m.group(1).lower()
    return re.sub(r"[^a-z0-9_]", "", txt.lower())


def limpar_video_youtube(txt):
    txt = str(txt).strip()
    m = re.search(r"(?:v=|youtu\.be/|/live/)([\w-]{11})", txt)
    return m.group(1) if m else txt


def clarear_cor(cor):
    """Cores escuras da Twitch (ex.: azul puro) somem no fundo escuro: clareia."""
    m = re.fullmatch(r"#?([0-9a-fA-F]{6})", cor or "")
    if not m:
        return "#8ab4f8"
    n = int(m.group(1), 16)
    r, g, b = (n >> 16) & 255, (n >> 8) & 255, n & 255
    for _ in range(12):
        if (0.299 * r + 0.587 * g + 0.114 * b) / 255 >= 0.55:
            break
        r += (255 - r) * 0.2
        g += (255 - g) * 0.2
        b += (255 - b) * 0.2
    return "#%02x%02x%02x" % (round(r), round(g), round(b))


def pct(parte, total):
    return (parte / total * 100) if total else 0.0


def pct_janela(hist, agora, pulos, total, janela=30):
    """% de frames perdidos nos últimos ~30 s (e não desde o começo da live)."""
    if hist and (total < hist[-1][2] or pulos < hist[-1][1]):
        hist.clear()  # a transmissão reiniciou
    hist.append((agora, pulos, total))
    while len(hist) > 2 and agora - hist[1][0] >= janela:
        hist.popleft()
    _, p0, t0 = hist[0]
    return pct(pulos - p0, total - t0) if total - t0 > 0 else 0.0


def dados_obs():
    return (str(CFG["obs_host"]), int(CFG["obs_porta"]), str(CFG["obs_senha"]))


# ------------------------------ OBS: métricas ------------------------------
def thread_obs():
    cliente = None
    chave = None
    ultimo_bytes, ultimo_t = None, None
    hist_saida, hist_render = deque(), deque()

    while not parar.is_set():
        try:
            nova = dados_obs()
            if nova != chave:  # configuração mudou: reconecta
                if cliente is not None:
                    try:
                        cliente.disconnect()
                    except Exception:
                        pass
                cliente, chave, ultimo_bytes = None, nova, None
                hist_saida.clear()
                hist_render.clear()

            if cliente is None:
                if obs is None:
                    raise RuntimeError("Instale: pip install obsws-python")
                cliente = obs.ReqClient(
                    host=nova[0], port=nova[1], password=nova[2], timeout=3
                )
            ss = cliente.get_stream_status()
            st = cliente.get_stats()
            agora = time.time()

            bytes_atual = getattr(ss, "output_bytes", 0)
            if ultimo_bytes is not None and bytes_atual >= ultimo_bytes and agora > ultimo_t:
                estado["bitrate_kbps"] = (bytes_atual - ultimo_bytes) * 8 / 1000 / (agora - ultimo_t)
            else:
                estado["bitrate_kbps"] = 0.0
            ultimo_bytes, ultimo_t = bytes_atual, agora

            estado["obs_conectado"] = True
            estado["obs_erro"] = ""
            estado["transmitindo"] = bool(getattr(ss, "output_active", False))
            estado["reconectando"] = bool(getattr(ss, "output_reconnecting", False))
            estado["tempo"] = (getattr(ss, "output_timecode", "00:00:00") or "00:00:00")[:8]
            estado["congestionamento"] = float(getattr(ss, "output_congestion", 0.0) or 0.0)
            estado["perdidos_pct"] = pct_janela(
                hist_saida, agora,
                getattr(ss, "output_skipped_frames", 0), getattr(ss, "output_total_frames", 0),
            )
            estado["render_perdidos_pct"] = pct_janela(
                hist_render, agora,
                getattr(st, "render_skipped_frames", 0), getattr(st, "render_total_frames", 0),
            )
            estado["fps"] = float(getattr(st, "active_fps", 0.0) or 0.0)
            estado["cpu"] = float(getattr(st, "cpu_usage", 0.0) or 0.0)
        except Exception as e:
            cliente = None
            ultimo_bytes = None
            estado["obs_conectado"] = False
            estado["transmitindo"] = False
            estado["obs_erro"] = str(e)[:80]
        parar.wait(1)


# ------------------------------ OBS: prévia da live ------------------------------
ALTURA_MAX_PREVIA = 520


def dimensoes_previa(proporcao):
    """Largura e altura da imagem, sem passar da altura da janela (telas verticais)."""
    larg = int(CFG["preview_largura"])
    alt = max(1, round(larg / proporcao))
    if alt > ALTURA_MAX_PREVIA:
        alt = ALTURA_MAX_PREVIA
        larg = max(1, round(alt * proporcao))
    return larg, alt


def thread_previa():
    """Pede ao OBS uma imagem reduzida da cena atual, algumas vezes por segundo."""
    cliente = None
    chave = None
    proporcao = None

    def desconectar():
        nonlocal cliente
        if cliente is not None:
            try:
                cliente.disconnect()
            except Exception:
                pass
        cliente = None

    while not parar.is_set():
        if not CFG.get("preview_ativo", True):  # prévia desligada: não incomoda o OBS
            desconectar()
            parar.wait(0.5)
            continue
        deu_erro = False
        try:
            if obs is None:
                raise RuntimeError("Instale: pip install obsws-python")

            nova = dados_obs()
            if nova != chave:
                desconectar()
                chave, proporcao = nova, None
            if cliente is None:
                cliente = obs.ReqClient(host=nova[0], port=nova[1], password=nova[2], timeout=3)
            if proporcao is None:
                v = cliente.get_video_settings()
                proporcao = float(v.base_width) / float(v.base_height)
                previa["aspect"] = proporcao

            r = cliente.get_current_program_scene()
            cena = (getattr(r, "current_program_scene_name", None)
                    or getattr(r, "scene_name", None))
            larg, alt = dimensoes_previa(proporcao)
            qual = int(CFG["preview_qualidade"])
            shot = cliente.get_source_screenshot(cena, "jpg", larg, alt, qual)

            bruto = base64.b64decode(shot.image_data.split(",", 1)[1])
            img = QImage.fromData(bruto)
            if img.isNull():
                raise RuntimeError("imagem inválida recebida do OBS")
            previa.update(img=img, n=previa["n"] + 1, cena=cena, erro="", t=time.time())
        except Exception as e:
            deu_erro = True
            desconectar()
            previa["erro"] = str(e)[:80] or "sem conexão com o OBS"
        try:
            espera = 1.0 / max(0.5, float(CFG["preview_fps"]))
        except Exception:
            espera = 0.5
        parar.wait(max(1.0, espera) if deu_erro else espera)


# ------------------------------ CHAT ------------------------------
def parse_tags(bruto):
    tags = {}
    for par in bruto.split(";"):
        if "=" in par:
            k, v = par.split("=", 1)
            tags[k] = v
    return tags


PLANOS = {"Prime": "Prime", "1000": "Nível 1", "2000": "Nível 2", "3000": "Nível 3"}


def montar_evento(tags, comando, mensagem=""):
    """Transforma uma linha do chat da Twitch em um evento da live (ou None)."""
    usuario = tags.get("display-name") or tags.get("login") or "Alguém"
    if comando == "PRIVMSG":
        try:
            bits = int(tags.get("bits") or 0)
        except ValueError:
            bits = 0
        if bits > 0:
            return {"tipo": "bits", "usuario": usuario, "n": bits, "texto": mensagem, "t": time.time()}
        return None
    if comando != "USERNOTICE":
        return None
    tipo = tags.get("msg-id", "")
    plano = PLANOS.get(tags.get("msg-param-sub-plan", ""), "")
    base = {"usuario": usuario, "plano": plano, "texto": mensagem, "t": time.time()}
    if tipo == "sub":
        return dict(base, tipo="sub")
    if tipo == "resub":
        meses = tags.get("msg-param-cumulative-months") or tags.get("msg-param-months") or ""
        return dict(base, tipo="resub", n=int(meses) if str(meses).isdigit() else 0)
    if tipo in ("subgift", "anonsubgift"):
        if tags.get("msg-param-community-gift-id"):
            return None  # faz parte de um presente em massa: já vem resumido em outro aviso
        anonimo = tipo == "anonsubgift" or tags.get("login") == "ananonymousgifter"
        return dict(base, tipo="subgift", usuario="Anônimo" if anonimo else usuario,
                    destino=tags.get("msg-param-recipient-display-name") or "alguém")
    if tipo in ("submysterygift", "anonsubmysterygift"):
        n = tags.get("msg-param-mass-gift-count") or "1"
        anonimo = tipo == "anonsubmysterygift" or tags.get("login") == "ananonymousgifter"
        return dict(base, tipo="massa", usuario="Anônimo" if anonimo else usuario,
                    n=int(n) if str(n).isdigit() else 1)
    if tipo == "raid":
        n = tags.get("msg-param-viewerCount") or "0"
        return dict(base, tipo="raid", usuario=tags.get("msg-param-displayName") or usuario,
                    n=int(n) if str(n).isdigit() else 0)
    return None


def descrever_evento(ev):
    """Devolve (ícone, frase, cor) para mostrar no painel."""
    u, n, t = ev["usuario"], ev.get("n", 0), ev["tipo"]
    plano = f" ({ev['plano']})" if ev.get("plano") else ""
    if t == "sub":
        return "🎉", f"{u} se inscreveu{plano}", "#c58bff"
    if t == "resub":
        meses = f" - {n} meses" if n else ""
        return "🔁", f"{u} renovou a inscrição{meses}", "#c58bff"
    if t == "subgift":
        return "🎁", f"{u} presenteou {ev.get('destino', 'alguém')} com uma inscrição", "#ff8fd1"
    if t == "massa":
        return "🎁", f"{u} presenteou {n} inscrições", "#ff8fd1"
    if t == "raid":
        return "🚀", f"{u} chegou com uma raid de {n} pessoas", "#f1c40f"
    if t == "bits":
        return "💎", f"{u} enviou {n} bits", "#4dd2ff"
    return "✨", u, TEXTO_CLARO_EVENTO


TEXTO_CLARO_EVENTO = "#ececf4"


def fmt_num(n):
    return f"{int(n):,}".replace(",", ".")


def thread_chat_twitch(evt, canal):
    """Lê o chat pela porta 443 (WebSocket seguro), que raramente é bloqueada."""
    def status(txt):
        if not evt.is_set():
            estado["chat_status"] = txt

    if websocket is None:
        status("instale: pip install websocket-client")
        return

    erro = ""
    while not parar.is_set() and not evt.is_set():
        ws = None
        try:
            status(f"reconectando... ({erro})" if erro else "conectando...")
            ws = websocket.create_connection("wss://irc-ws.chat.twitch.tv:443", timeout=10)
            ws.settimeout(2)
            nick = f"justinfan{random.randint(10000, 99999)}"  # leitura anônima
            for linha in (
                "CAP REQ :twitch.tv/tags twitch.tv/commands",
                "PASS SCHMOOPIIE",
                f"NICK {nick}",
                f"JOIN #{canal}",
            ):
                ws.send(linha + "\r\n")

            inicio = ultimo = time.time()
            entrou = False
            while not parar.is_set() and not evt.is_set():
                if not entrou and time.time() - inicio > 15:
                    raise RuntimeError("canal não respondeu, confira o nome")
                if time.time() - ultimo > 360:  # a Twitch manda PING a cada ~5 min
                    raise RuntimeError("conexão parada")
                try:
                    dados = ws.recv()
                except websocket.WebSocketTimeoutException:
                    continue
                if not dados:
                    raise RuntimeError("a Twitch fechou a conexão")
                ultimo = time.time()
                for linha in dados.split("\r\n"):
                    tags = {}
                    resto = linha
                    if linha.startswith("@") and " " in linha:
                        bruto, resto = linha.split(" ", 1)
                        tags = parse_tags(bruto[1:])
                    partes = resto.split(" ", 3)
                    if partes[0] == "PING":
                        ws.send("PONG :tmi.twitch.tv\r\n")
                    elif len(partes) > 1 and partes[1] == "366":  # entrou no canal
                        entrou, erro = True, ""
                        status("conectado")
                    elif len(partes) == 4 and partes[1] == "PRIVMSG":
                        usuario = tags.get("display-name") or partes[0].split("!", 1)[0].lstrip(":")
                        if not evt.is_set():
                            chat_fila.put((usuario, partes[3][1:], tags.get("color") or ""))
                            ev = montar_evento(tags, "PRIVMSG", partes[3][1:])
                            if ev:
                                eventos_fila.put(ev)
                    elif len(partes) >= 3 and partes[1] == "USERNOTICE":
                        ev = montar_evento(tags, "USERNOTICE", partes[3][1:] if len(partes) == 4 else "")
                        if ev and not evt.is_set():
                            eventos_fila.put(ev)
        except Exception as e:
            erro = str(e)[:40] or type(e).__name__
            status(f"reconectando... ({erro})")
        finally:
            if ws is not None:
                try:
                    ws.close(timeout=1)
                except Exception:
                    pass
        evt.wait(5)


def thread_chat_youtube(evt, video_id):
    try:
        import pytchat
    except ImportError:
        estado["chat_status"] = "instale: pip install pytchat"
        return
    while not parar.is_set() and not evt.is_set():
        try:
            estado["chat_status"] = "conectando..."
            chat = pytchat.create(video_id=video_id)
            if not evt.is_set():
                estado["chat_status"] = "conectado"
            while chat.is_alive() and not parar.is_set() and not evt.is_set():
                for c in chat.get().sync_items():
                    if not evt.is_set():
                        chat_fila.put((c.author.name, c.message, ""))
                evt.wait(1)
        except Exception:
            pass
        if evt.is_set():
            return
        estado["chat_status"] = "reconectando..."
        evt.wait(5)


def iniciar_chat():
    """(Re)inicia o chat conforme a configuração atual."""
    global chat_evt
    if chat_evt is not None:
        chat_evt.set()  # encerra o chat anterior
    chat_evt = threading.Event()

    if str(CFG["plataforma"]).lower() == "youtube":
        vid = limpar_video_youtube(CFG["youtube_video_id"])
        if not vid:
            estado["chat_status"] = "informe o ID da live em Configurações"
            return
        threading.Thread(target=thread_chat_youtube, args=(chat_evt, vid), daemon=True).start()
    else:
        canal = limpar_canal_twitch(CFG["twitch_canal"])
        if not canal:
            estado["chat_status"] = "informe o canal em Configurações"
            return
        if len(canal) > 25:
            estado["chat_status"] = "nome de canal inválido"
            return
        threading.Thread(target=thread_chat_twitch, args=(chat_evt, canal), daemon=True).start()



TAMANHOS = {"Pequeno": 320, "Médio": 480, "Grande": 640}


def nome_tamanho(largura):
    return min(TAMANHOS, key=lambda k: abs(TAMANHOS[k] - int(largura)))


def nome_fps(fps):
    return min(("1", "2", "5"), key=lambda k: abs(int(k) - float(fps)))



# ------------------------------ TWITCH: ESPECTADORES E SEGUIDORES ------------------------------
# A Twitch só entrega esses números a quem se identifica. O painel usa o "código de
# dispositivo": você autoriza no navegador, sem digitar senha aqui. Dá só permissão de
# LEITURA dos seguidores, e a conta precisa ser a dona do canal (ou moderadora dele).
ESCOPO_TWITCH = "moderator:read:followers"
URL_TOKEN_TWITCH = "https://id.twitch.tv/oauth2/token"
api_acordar = threading.Event()
estado_twitch = {}


def zerar_estado_twitch(canal=""):
    estado_twitch.clear()
    estado_twitch.update(canal=canal, status="", ao_vivo=False, espectadores=None, pico=0,
                         seguidores=None, seguidores_inicio=None, seguidores_erro="",
                         titulo="", jogo="")


zerar_estado_twitch()


def http_json(url, dados=None, cabecalhos=None, timeout=15):
    """Faz o pedido e devolve (código HTTP, JSON). Erros de HTTP não viram exceção."""
    corpo = urllib.parse.urlencode(dados).encode() if dados is not None else None
    req = urllib.request.Request(url, data=corpo, headers=cabecalhos or {"User-Agent": "PainelLive"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"{}")
        except Exception:
            return e.code, {}


def twitch_iniciar_login(client_id):
    c, j = http_json("https://id.twitch.tv/oauth2/device",
                     {"client_id": client_id, "scopes": ESCOPO_TWITCH})
    if c != 200 or "device_code" not in j:
        raise RuntimeError(str(j.get("message") or f"erro {c}") +
                           ". Confira o Client ID e se o tipo do aplicativo é Public.")
    return j


def twitch_esperar_login(client_id, info, cancelar):
    """Espera você autorizar no navegador. Devolve os tokens ou levanta erro."""
    fim = time.time() + int(info.get("expires_in", 1800))
    intervalo = max(3, int(info.get("interval", 5)))
    while time.time() < fim and not cancelar.is_set():
        cancelar.wait(intervalo)
        if cancelar.is_set():
            break
        c, j = http_json(URL_TOKEN_TWITCH, {
            "client_id": client_id, "scopes": ESCOPO_TWITCH, "device_code": info["device_code"],
            "grant_type": "urn:ietf:params:oauth:grant-type:device_code"})
        if c == 200 and "access_token" in j:
            return j
        msg = str(j.get("message", ""))
        if "pending" in msg:
            continue
        if "slow" in msg:
            intervalo += 5
            continue
        raise RuntimeError(msg or f"erro {c}")
    raise RuntimeError("O código expirou ou o login foi cancelado.")


def twitch_renovar_token():
    """Troca o token vencido por um novo (o token de renovação só vale uma vez)."""
    if not CFG["twitch_refresh"] or not CFG["twitch_client_id"]:
        return False
    c, j = http_json(URL_TOKEN_TWITCH, {"client_id": CFG["twitch_client_id"],
                                        "grant_type": "refresh_token",
                                        "refresh_token": CFG["twitch_refresh"]})
    if c == 200 and "access_token" in j:
        CFG["twitch_token"] = j["access_token"]
        CFG["twitch_refresh"] = j.get("refresh_token", CFG["twitch_refresh"])
        salvar_config()
        return True
    return False


def twitch_get(caminho, params=None):
    url = "https://api.twitch.tv/helix/" + caminho
    if params:
        url += "?" + urllib.parse.urlencode(params)
    for tentativa in (1, 2):
        c, j = http_json(url, cabecalhos={"Authorization": "Bearer " + CFG["twitch_token"],
                                          "Client-Id": CFG["twitch_client_id"]})
        if c == 401 and tentativa == 1 and twitch_renovar_token():
            continue
        return c, j
    return c, j


def twitch_quem_sou():
    c, j = twitch_get("users")
    dados = j.get("data") or []
    return dados[0].get("login", "") if c == 200 and dados else ""


def ciclo_api_twitch(ctx):
    """Uma rodada de consultas: espectadores (sempre) e seguidores (a cada 60 s)."""
    canal = limpar_canal_twitch(CFG["twitch_canal"]) if str(CFG["plataforma"]).lower() == "twitch" else ""
    if canal != ctx.get("canal"):
        ctx.clear()
        ctx["canal"] = canal
        zerar_estado_twitch(canal)
    e = estado_twitch
    if not canal or not CFG["twitch_client_id"] or not CFG["twitch_token"]:
        e["status"] = ""
        return
    c, j = twitch_get("streams", {"user_login": canal})
    if c == 200:
        dados = j.get("data") or []
        if dados:
            d = dados[0]
            if not e["ao_vivo"]:
                e["pico"] = 0  # começou uma live nova
            n = int(d.get("viewer_count", 0))
            e.update(ao_vivo=True, espectadores=n, titulo=d.get("title", ""), jogo=d.get("game_name", ""))
            e["pico"] = max(e["pico"], n)
        else:
            e.update(ao_vivo=False, espectadores=None)
        e["status"] = "conectado"
    elif c == 401:
        e["status"] = "login_expirou"
        return
    else:
        e["status"] = f"erro {c}"
        return
    if time.time() - ctx.get("t_seg", 0) >= 60:
        ctx["t_seg"] = time.time()
        if "id" not in ctx:
            c, j = twitch_get("users", {"login": canal})
            dados = j.get("data") or []
            if c == 200 and dados:
                ctx["id"] = dados[0]["id"]
        if "id" in ctx:
            c, j = twitch_get("channels/followers", {"broadcaster_id": ctx["id"], "first": 1})
            if c == 200 and "total" in j:
                total = int(j["total"])
                e["seguidores"], e["seguidores_erro"] = total, ""
                if e["seguidores_inicio"] is None:
                    e["seguidores_inicio"] = total
            elif c in (401, 403):
                e["seguidores_erro"] = "permissao"


def thread_api_twitch():
    ctx = {}
    while not parar.is_set():
        try:
            ciclo_api_twitch(ctx)
        except Exception as ex:
            estado_twitch["status"] = "erro: " + str(ex)[:40]
        api_acordar.wait(20)
        api_acordar.clear()


# ------------------------------ ATUALIZAÇÃO ------------------------------
atualizacao = {"nova": None, "status": "", "pronta": False}


def numero_versao(txt):
    return tuple(int(n) for n in re.findall(r"\d+", str(txt))[:3])


def abrir_url(url):
    req = urllib.request.Request(url, headers={"User-Agent": "PainelLive"})
    return urllib.request.urlopen(req, timeout=20)


def procurar_atualizacao():
    """Consulta a última versão publicada no GitHub. Sem internet, apenas ignora."""
    try:
        with abrir_url(f"https://api.github.com/repos/{REPOSITORIO}/releases/latest") as r:
            dados = json.load(r)
        if numero_versao(dados["tag_name"]) <= numero_versao(VERSAO):
            return
        for arq in dados["assets"]:
            if arq["name"] == "PainelLive.exe":
                atualizacao["nova"] = {
                    "versao": dados["tag_name"],
                    "url": arq["browser_download_url"],
                    "digest": arq.get("digest") or "",
                }
    except Exception:
        pass


def vigiar_atualizacao():
    """Procura ao abrir e depois a cada 30 minutos."""
    while not parar.is_set():
        procurar_atualizacao()
        parar.wait(1800)


def baixar_atualizacao(info):
    """Baixa o novo .exe, confere o arquivo e troca pelo atual."""
    atual = sys.executable
    novo, velho = atual + ".novo", atual + ".old"
    try:
        soma = hashlib.sha256()
        with abrir_url(info["url"]) as r, open(novo, "wb") as f:
            while True:
                bloco = r.read(65536)
                if not bloco:
                    break
                soma.update(bloco)
                f.write(bloco)
        if info["digest"] != "sha256:" + soma.hexdigest():
            raise RuntimeError("arquivo baixado incompleto ou alterado")
        os.replace(atual, velho)  # o Windows deixa renomear um programa aberto
        try:
            os.replace(novo, atual)
        except Exception:
            os.replace(velho, atual)
            raise
        atualizacao["pronta"] = True
    except Exception as e:
        atualizacao["status"] = str(e)[:100]
        try:
            os.remove(novo)
        except OSError:
            pass


def limpar_versao_antiga():
    for _ in range(10):
        try:
            os.remove(sys.executable + ".old")
            return
        except FileNotFoundError:
            return
        except OSError:
            time.sleep(1)



# ------------------------------ ÁUDIO DO OBS ------------------------------
# O OBS não envia som para outros programas. O caminho é: o OBS "monitora" as fontes
# escolhidas para um cabo de áudio virtual (VB-Cable) e este painel escuta o outro
# lado do cabo, tocando nos seus fones/caixas com volume e mudo próprios.
def atualizar_lista_audio():
    """Pede ao PortAudio que releia os dispositivos (só quando não há áudio aberto)."""
    if sd is None:
        return
    try:
        sd._terminate()
        sd._initialize()
    except Exception:
        pass


def api_audio():
    """Número da API de áudio preferida (WASAPI no Windows)."""
    try:
        for i, a in enumerate(sd.query_hostapis()):
            if "WASAPI" in a["name"].upper():
                return i
    except Exception:
        pass
    return None


def listar_dispositivos():
    """Devolve (entradas, saídas): listas de (índice, nome), sem repetições."""
    entradas, saidas = [], []
    if sd is None:
        return entradas, saidas
    try:
        api = api_audio()
        for i, d in enumerate(sd.query_devices()):
            if api is not None and d["hostapi"] != api:
                continue
            nome = d["name"]
            if d["max_input_channels"] > 0 and nome not in [n for _, n in entradas]:
                entradas.append((i, nome))
            if d["max_output_channels"] > 0 and nome not in [n for _, n in saidas]:
                saidas.append((i, nome))
    except Exception:
        pass
    return entradas, saidas


def achar_dispositivo(lista, nome):
    for i, n in lista:
        if n == nome:
            return i
    return None


def e_cabo(nome):
    n = nome.lower()
    return "cable" in n or "vb-audio" in n


def achar_cabo_entrada(entradas):
    for i, n in entradas:
        if "cable" in n.lower() and "output" in n.lower():
            return i
    return None


def saida_padrao():
    try:
        api = api_audio()
        info = sd.query_hostapis(api if api is not None else sd.default.hostapi)
        i = info["default_output_device"]
        if i >= 0:
            return i
    except Exception:
        pass
    return None


def config_wasapi(indice):
    """No Windows, deixa o sistema converter a taxa de amostragem se for preciso."""
    try:
        if sd.query_devices(indice)["hostapi"] == api_audio() and api_audio() is not None:
            return sd.WasapiSettings(auto_convert=True)
    except Exception:
        pass
    return None


def nivel_db(pico):
    """Transforma o pico (0 a 1) em posição na barra (0 a 1), em escala de decibéis."""
    if pico <= 0.0005:
        return 0.0
    return max(0.0, min(1.0, (20 * math.log10(pico) + 50) / 50))


class MotorAudio:
    """Copia o áudio da entrada (cabo virtual) para a saída escolhida."""
    PREENCHER = 0.08   # segundos guardados antes de começar a tocar (evita falhas)
    LIMITE = 0.30      # acima disso descarta o excesso (evita o atraso crescer)

    def __init__(self):
        self.trava = threading.Lock()
        self.buf = bytearray()
        self.entrada = self.saida = None
        self.volume, self.mudo = 0.8, False
        self.pico = 0.0
        self.erro = ""
        self.ativo = False
        self.tocando = False
        self.canais = 2
        self.bytes_quadro = 4
        self.min_bytes = self.max_bytes = 0

    def definir_volume(self, pct, mudo):
        self.volume = max(0, min(100, int(pct))) / 100
        self.mudo = bool(mudo)

    def iniciar(self, nome_entrada, nome_saida):
        self.parar()
        self.erro = ""
        if sd is None:
            self.erro = "A biblioteca de áudio não está disponível neste computador."
            return False
        atualizar_lista_audio()
        entradas, saidas = listar_dispositivos()
        din = achar_dispositivo(entradas, nome_entrada) if nome_entrada else None
        if din is None:
            din = achar_cabo_entrada(entradas)
        if din is None:
            self.erro = ("Não achei a entrada de áudio. Instale o VB-Cable e escolha o "
                         "\"CABLE Output\" em Configurações.")
            return False
        dout = achar_dispositivo(saidas, nome_saida) if nome_saida else None
        if dout is None and nome_saida:
            self.erro = "A saída de áudio escolhida não foi encontrada. Confira em Configurações."
            return False
        if dout is None:
            dout = saida_padrao()
        if dout is None:
            self.erro = "Nenhuma saída de áudio encontrada."
            return False
        if e_cabo(sd.query_devices(dout)["name"]):
            self.erro = "A saída não pode ser o cabo virtual (daria eco). Escolha seus fones ou caixas."
            return False
        try:
            info_in, info_out = sd.query_devices(din), sd.query_devices(dout)
            taxa = int(info_in["default_samplerate"]) or 48000
            self.canais = max(1, min(2, info_in["max_input_channels"], info_out["max_output_channels"]))
            self.bytes_quadro = 2 * self.canais
            self.min_bytes = int(taxa * self.PREENCHER) * self.bytes_quadro
            self.max_bytes = int(taxa * self.LIMITE) * self.bytes_quadro
            base = dict(samplerate=taxa, channels=self.canais, dtype="int16", latency="low")
            self.entrada = sd.RawInputStream(device=din, callback=self._ao_entrar,
                                             extra_settings=config_wasapi(din), **base)
            self.saida = sd.RawOutputStream(device=dout, callback=self._ao_sair,
                                            extra_settings=config_wasapi(dout), **base)
            self.entrada.start()
            self.saida.start()
        except Exception as e:
            self.parar()
            self.erro = f"Não foi possível abrir o áudio: {str(e)[:80]}"
            return False
        self.ativo = True
        return True

    def parar(self):
        self.ativo = False
        for fluxo in (self.entrada, self.saida):
            if fluxo is not None:
                try:
                    fluxo.stop()
                    fluxo.close()
                except Exception:
                    pass
        self.entrada = self.saida = None
        with self.trava:
            self.buf.clear()
        self.tocando = False
        self.pico = 0.0

    def vivo(self):
        try:
            return bool(self.ativo and self.entrada.active and self.saida.active)
        except Exception:
            return False

    def ler_pico(self):
        p, self.pico = self.pico, 0.0
        return p

    def _ao_entrar(self, indata, frames, tempo, status):
        dados = bytes(indata)
        a = array("h")
        a.frombytes(dados)
        if a:
            self.pico = max(self.pico, max(max(a), -min(a)) / 32768)
        with self.trava:
            self.buf += dados
            excesso = len(self.buf) - self.max_bytes
            if excesso > 0:
                del self.buf[:excesso - excesso % self.bytes_quadro]

    def _ao_sair(self, outdata, frames, tempo, status):
        n = frames * self.bytes_quadro
        pedaco = None
        with self.trava:
            if not self.tocando and len(self.buf) >= self.min_bytes:
                self.tocando = True
            if self.tocando:
                if len(self.buf) >= n:
                    pedaco = bytes(self.buf[:n])
                    del self.buf[:n]
                else:
                    self.tocando = False  # faltou áudio: espera encher de novo
        ganho = 0.0 if self.mudo else self.volume ** 2
        if pedaco is None or ganho <= 0:
            outdata[:] = bytes(n)
            return
        if ganho < 0.999:
            a = array("h")
            a.frombytes(pedaco)
            pedaco = array("h", [int(x * ganho) for x in a]).tobytes()
        outdata[:] = pedaco


motor_audio = MotorAudio()


def tocar_teste(nome_saida):
    """Toca dois 'plins' na saída escolhida. Devolve (ok, mensagem)."""
    if sd is None:
        return False, "A biblioteca de áudio não está disponível."
    try:
        atualizar_lista_audio()
        _, saidas = listar_dispositivos()
        idx = achar_dispositivo(saidas, nome_saida) if nome_saida else saida_padrao()
        if idx is None:
            return False, "Não achei essa saída de áudio."
        info = sd.query_devices(idx)
        if e_cabo(info["name"]):
            return False, "Escolha seus fones ou caixas, não o cabo virtual."
        taxa = int(info["default_samplerate"]) or 48000
        canais = max(1, min(2, info["max_output_channels"]))
        quadros = []
        for freq, dur in ((880, 0.18), (1320, 0.30)):
            n = int(taxa * dur)
            for i in range(n):
                envelope = min(1.0, i / 300, (n - i) / (taxa * 0.06))
                v = int(32767 * 0.35 * envelope * math.sin(2 * math.pi * freq * i / taxa))
                quadros.extend([v] * canais)
        with sd.RawOutputStream(samplerate=taxa, channels=canais, dtype="int16", device=idx,
                                extra_settings=config_wasapi(idx)) as fluxo:
            fluxo.write(array("h", quadros).tobytes())
            time.sleep(0.25)
        return True, f"Tocou em: {info['name']}"
    except Exception as e:
        return False, f"Não foi possível tocar: {str(e)[:80]}"


# ------------------------------ INTERFACE (PySide6) ------------------------------
# tema "Neon Roxo": grafite com bordas roxas luminosas
FUNDO, CARTAO, CAIXA = "#17171b", "#24242b", "#1a1a1f"
ROXO, ROXO_ESC, ROXO_CLARO, ROXO_SOMBRA = "#a55bff", "#7a3fd1", "#c58bff", "#3b2766"
TEXTO, TEXTO_SUAVE = "#ececf4", "#9b9ba8"
FONTE_UI = '"Segoe UI", "Inter", "Roboto", "Helvetica Neue", sans-serif'

QSS = f"""
* {{ font-family: {FONTE_UI}; font-size: 13px; color: {TEXTO}; }}
QMainWindow, QDialog, QMessageBox {{ background: {FUNDO}; }}
#raiz {{ background: {FUNDO}; }}
QLabel {{ background: transparent; }}
QLineEdit {{ background: {CAIXA}; border: 2px solid {ROXO_ESC}; border-radius: 14px;
            padding: 8px 14px; selection-background-color: {ROXO_ESC}; }}
QLineEdit:focus {{ border-color: {ROXO_CLARO}; }}
QComboBox {{ background: {CAIXA}; border: 2px solid {ROXO_ESC}; border-radius: 14px; padding: 8px 14px; }}
QComboBox:hover, QComboBox:focus {{ border-color: {ROXO_CLARO}; }}
QComboBox::drop-down {{ border: none; width: 30px; }}
QComboBox QAbstractItemView {{ background: {CARTAO}; border: 2px solid {ROXO};
                              selection-background-color: {ROXO_ESC}; outline: 0; padding: 4px; }}
QTextEdit {{ background: {CAIXA}; border: none; border-radius: 14px; padding: 8px 10px;
            selection-background-color: {ROXO_ESC}; }}
QScrollArea {{ background: transparent; border: none; }}
QScrollBar:vertical {{ background: transparent; width: 12px; margin: 4px 2px; }}
QScrollBar::handle:vertical {{ background: {ROXO_ESC}; border-radius: 4px; min-height: 30px; }}
QScrollBar::handle:vertical:hover {{ background: {ROXO}; }}
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height: 0; }}
QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {{ background: transparent; }}
QToolTip {{ background: {CARTAO}; color: {TEXTO}; border: 1px solid {ROXO}; padding: 4px 8px; }}
QMessageBox QPushButton {{ background: {CARTAO}; border: 2px solid {ROXO}; border-radius: 14px;
                          padding: 6px 20px; min-width: 70px; }}
QMessageBox QPushButton:hover {{ background: {ROXO_SOMBRA}; }}
"""


def qcor(hexa, alfa=255):
    c = QColor(hexa)
    c.setAlpha(int(max(0, min(255, alfa))))
    return c


def misturar(a, b, t):
    ca, cb = QColor(a), QColor(b)
    t = max(0.0, min(1.0, t))
    return QColor(
        round(ca.red() + (cb.red() - ca.red()) * t),
        round(ca.green() + (cb.green() - ca.green()) * t),
        round(ca.blue() + (cb.blue() - ca.blue()) * t),
    )


def cor_clara(cor):
    c = QColor(cor)
    return 0.299 * c.red() + 0.587 * c.green() + 0.114 * c.blue() > 170


def animar(widget, atributo, para, dur=180, curva=QEasingCurve.OutCubic):
    """Leva um número do widget até o valor desejado, de forma suave."""
    antiga = getattr(widget, "_anim_" + atributo, None)
    if antiga is not None:
        antiga.stop()
    a = QVariantAnimation(widget)
    a.setStartValue(float(getattr(widget, atributo)))
    a.setEndValue(float(para))
    a.setDuration(dur)
    a.setEasingCurve(curva)

    def passo(v):
        setattr(widget, atributo, float(v))
        widget.update()

    a.valueChanged.connect(passo)
    setattr(widget, "_anim_" + atributo, a)
    a.start()
    return a


def rotulo(texto="", tam=13, negrito=False, cor=TEXTO, alinhar=None, quebrar=False):
    lb = QLabel(texto)
    lb.setStyleSheet(
        f"color:{cor}; font-size:{tam}px; font-weight:{'700' if negrito else '400'};")
    if alinhar is not None:
        lb.setAlignment(alinhar)
    lb.setWordWrap(quebrar)
    return lb


def brilho_neon(p, r, raio, forca, cor=ROXO):
    """Desenha o brilho em volta de um retângulo arredondado."""
    p.setBrush(Qt.NoBrush)
    base = 40 + 150 * forca
    for larg, f in ((10, 0.25), (7, 0.45), (4, 0.8)):
        p.setPen(QPen(qcor(cor, base * f), larg))
        p.drawRoundedRect(r, raio, raio)


class BotaoNeon(QPushButton):
    """Botão com brilho ao passar o mouse, 'afundar' e onda ao clicar."""

    def __init__(self, texto="", cheio=False, pulsar=False, altura=40, parent=None):
        super().__init__(texto, parent)
        self.cheio, self.pulsar, self.altura = cheio, pulsar, altura
        self.hover = self.aperto = self.onda = self.pulso = 0.0
        self.onda_pos = QPointF()
        self.anel = False
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.TabFocus)
        self.setMinimumHeight(altura)
        self.setAttribute(Qt.WA_Hover, True)
        self._pulsador = None
        if pulsar:
            self._pulsador = QVariantAnimation(self)
            self._pulsador.setStartValue(0.0)
            self._pulsador.setKeyValueAt(0.5, 1.0)
            self._pulsador.setEndValue(0.0)
            self._pulsador.setDuration(1700)
            self._pulsador.setLoopCount(-1)
            self._pulsador.valueChanged.connect(self._passo_pulso)

    def _passo_pulso(self, v):
        self.pulso = float(v)
        self.update()

    def focusInEvent(self, e):
        self.anel = e.reason() in (Qt.TabFocusReason, Qt.BacktabFocusReason)
        super().focusInEvent(e)

    def showEvent(self, e):
        if self._pulsador is not None:
            self._pulsador.start()
        super().showEvent(e)

    def hideEvent(self, e):
        if self._pulsador is not None:
            self._pulsador.stop()
        super().hideEvent(e)

    def sizeHint(self):
        return QSize(self.fontMetrics().horizontalAdvance(self.text()) + 48, self.altura)

    def enterEvent(self, e):
        animar(self, "hover", 1.0)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animar(self, "hover", 0.0, 240)
        super().leaveEvent(e)

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton and self.isEnabled():
            self.onda_pos = e.position()
            self.onda = 0.0
            animar(self, "onda", 1.0, 520, QEasingCurve.OutQuad)
            animar(self, "aperto", 1.0, 90)
        super().mousePressEvent(e)

    def mouseReleaseEvent(self, e):
        animar(self, "aperto", 0.0, 240, QEasingCurve.OutBack)
        super().mouseReleaseEvent(e)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        d = 1.5 * self.aperto
        r = QRectF(self.rect()).adjusted(5 + d, 5 + d, -5 - d, -5 - d)
        raio = r.height() / 2
        ativo = self.isEnabled()
        cheio = self.cheio or self.isChecked()
        h = self.hover
        forca = h + (self.pulso * 0.8 if self.pulsar else 0.0)
        if cheio:
            forca = max(forca, 0.3)
        if not ativo:
            forca = 0.0
        brilho_neon(p, r, raio, forca)

        if not ativo:
            fundo = QBrush(QColor("#2a2a31"))
        elif cheio:
            g = QLinearGradient(r.topLeft(), r.bottomRight())
            g.setColorAt(0, misturar(ROXO, ROXO_CLARO, h * 0.6))
            g.setColorAt(1, misturar(ROXO_ESC, ROXO, h * 0.6))
            fundo = QBrush(g)
        else:
            fundo = QBrush(misturar(CARTAO, ROXO_SOMBRA, h))
        p.setBrush(fundo)
        p.setPen(QPen(QColor("#4a3a6a") if not ativo
                      else misturar(ROXO_CLARO if cheio else ROXO, ROXO_CLARO, h), 2))
        p.drawRoundedRect(r, raio, raio)

        if 0.0 < self.onda < 1.0:  # onda do clique
            p.save()
            caminho = QPainterPath()
            caminho.addRoundedRect(r, raio, raio)
            p.setClipPath(caminho)
            rad = self.onda * max(r.width(), r.height()) * 1.1
            p.setPen(Qt.NoPen)
            p.setBrush(qcor("#ffffff", 75 * (1 - self.onda)))
            p.drawEllipse(self.onda_pos, rad, rad)
            p.restore()

        f = QFont(self.font())
        f.setWeight(QFont.DemiBold)
        p.setFont(f)
        p.setPen(qcor("#ffffff" if ativo else "#8d84a3"))
        txt = QFontMetrics(f).elidedText(self.text(), Qt.ElideRight, int(r.width() - 20))
        p.drawText(r, Qt.AlignCenter, txt)
        if self.hasFocus() and self.anel:
            p.setBrush(Qt.NoBrush)
            p.setPen(QPen(qcor("#ffffff", 150), 1.4, Qt.DashLine))
            p.drawRoundedRect(r.adjusted(3, 3, -3, -3), raio - 3, raio - 3)


class Interruptor(QAbstractButton):
    """Chave liga/desliga com o botão deslizando."""

    def __init__(self, texto="", ligado=False, parent=None):
        super().__init__(parent)
        self.setText(texto)
        self.setCheckable(True)
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.TabFocus)
        self.t = 0.0
        self.anel = False
        self.definir(ligado)
        self.toggled.connect(lambda ligado: animar(self, "t", 1.0 if ligado else 0.0, 200))

    def focusInEvent(self, e):
        self.anel = e.reason() in (Qt.TabFocusReason, Qt.BacktabFocusReason)
        super().focusInEvent(e)

    def definir(self, ligado):
        self.blockSignals(True)
        self.setChecked(bool(ligado))
        self.blockSignals(False)
        self.t = 1.0 if ligado else 0.0
        self.update()

    def sizeHint(self):
        return QSize(52 + self.fontMetrics().horizontalAdvance(self.text()) + 6, 30)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        h = self.height()
        trilho = QRectF(3, (h - 20) / 2, 40, 20)
        if self.t > 0.01:
            brilho_neon(p, trilho, 10, 0.2 * self.t)
        p.setPen(Qt.NoPen)
        p.setBrush(misturar("#3a3a44", ROXO, self.t))
        p.drawRoundedRect(trilho, 10, 10)
        x = trilho.left() + 2 + 20 * self.t
        p.setBrush(QColor("#f2f2fa"))
        p.drawEllipse(QRectF(x, trilho.top() + 2, 16, 16))
        p.setPen(qcor(TEXTO))
        p.drawText(QRectF(52, 0, self.width() - 52, h), Qt.AlignVCenter | Qt.AlignLeft, self.text())
        if self.hasFocus() and self.anel:
            p.setBrush(Qt.NoBrush)
            p.setPen(QPen(qcor("#ffffff", 150), 1.2, Qt.DashLine))
            p.drawRoundedRect(trilho.adjusted(-2, -2, 2, 2), 12, 12)


class Cartao(QFrame):
    """Quadro arredondado com borda roxa que brilha ao passar o mouse."""

    def __init__(self, raio=18, margens=(18, 14, 18, 14), espaco=6, parent=None):
        super().__init__(parent)
        self.raio = raio
        self.hover = 0.0
        self.setAttribute(Qt.WA_Hover, True)
        self.corpo = QVBoxLayout(self)
        self.corpo.setContentsMargins(*margens)
        self.corpo.setSpacing(espaco)

    def enterEvent(self, e):
        animar(self, "hover", 1.0, 220)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animar(self, "hover", 0.0, 320)
        super().leaveEvent(e)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(5, 5, -5, -5)
        brilho_neon(p, r, self.raio, self.hover * 0.8 - 0.1 if self.hover else -0.1)
        p.setBrush(qcor(CARTAO))
        p.setPen(QPen(misturar(ROXO, ROXO_CLARO, self.hover), 2))
        p.drawRoundedRect(r, self.raio, self.raio)


class CartaoClicavel(Cartao):
    clicado = Signal()

    def __init__(self, *args, **kw):
        super().__init__(*args, **kw)
        self.setCursor(Qt.PointingHandCursor)

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.clicado.emit()
        super().mousePressEvent(e)


class PilulaStatus(QWidget):
    """Faixa de status: muda de cor com suavidade e pulsa quando está ao vivo."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.texto = "OFFLINE"
        self.cor_atual = QColor(COR_NEUTRA)
        self.cor_alvo = QColor(COR_NEUTRA)
        self.vivo = False
        self.pulso = 0.0
        self.setMinimumHeight(54)
        self._anim_cor = None
        self._pulsador = QVariantAnimation(self)
        self._pulsador.setStartValue(0.0)
        self._pulsador.setKeyValueAt(0.5, 1.0)
        self._pulsador.setEndValue(0.0)
        self._pulsador.setDuration(1400)
        self._pulsador.setLoopCount(-1)
        self._pulsador.valueChanged.connect(self._passo_pulso)

    def _passo_pulso(self, v):
        self.pulso = float(v)
        self.update()

    def definir(self, texto, cor, vivo=False):
        self.texto = texto
        novo = QColor(cor)
        if novo != self.cor_alvo:
            self.cor_alvo = novo
            if self._anim_cor is not None:
                self._anim_cor.stop()
            a = QVariantAnimation(self)
            a.setStartValue(self.cor_atual)
            a.setEndValue(novo)
            a.setDuration(350)
            a.valueChanged.connect(self._passo_cor)
            self._anim_cor = a
            a.start()
        if vivo != self.vivo:
            self.vivo = vivo
            if vivo:
                self._pulsador.start()
            else:
                self._pulsador.stop()
                self.pulso = 0.0
        self.update()

    def _passo_cor(self, c):
        self.cor_atual = QColor(c)
        self.update()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(5, 5, -5, -5)
        raio = r.height() / 2
        cor = self.cor_atual
        brilho_neon(p, r, raio, 0.1 + 0.25 * self.pulso, cor.name())
        g = QLinearGradient(r.topLeft(), r.bottomLeft())
        g.setColorAt(0, cor.lighter(118))
        g.setColorAt(1, cor)
        p.setBrush(QBrush(g))
        p.setPen(Qt.NoPen)
        p.drawRoundedRect(r, raio, raio)

        escuro = cor_clara(cor)
        f = QFont(self.font())
        f.setPixelSize(21)
        f.setWeight(QFont.Bold)
        p.setFont(f)
        larg_txt = QFontMetrics(f).horizontalAdvance(self.texto)
        extra = 22 if self.vivo else 0
        x0 = r.center().x() - (larg_txt + extra) / 2
        corx = QColor("#10231a") if escuro else QColor("#ffffff")
        if self.vivo:
            p.setPen(Qt.NoPen)
            p.setBrush(qcor(corx.name(), 110 + 145 * self.pulso))
            p.drawEllipse(QPointF(x0 + 6, r.center().y()), 6, 6)
        p.setPen(corx)
        p.drawText(QRectF(x0 + extra, r.top(), larg_txt + 4, r.height()),
                   Qt.AlignVCenter | Qt.AlignLeft, self.texto)


class LinhaNeon(QWidget):
    """Linha com brilho roxo que some nas pontas."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedHeight(8)

    def paintEvent(self, _):
        p = QPainter(self)
        w, y = self.width(), self.height() / 2
        g = QLinearGradient(0, 0, w, 0)
        g.setColorAt(0, qcor(ROXO, 0))
        g.setColorAt(0.5, qcor(ROXO_CLARO, 255))
        g.setColorAt(1, qcor(ROXO, 0))
        p.setPen(QPen(QBrush(g), 6))
        p.setOpacity(0.18)
        p.drawLine(0, int(y), w, int(y))
        p.setOpacity(1.0)
        p.setPen(QPen(QBrush(g), 2))
        p.drawLine(0, int(y), w, int(y))


class Valor(QLabel):
    def __init__(self, parent=None):
        super().__init__("--", parent)
        self.setAlignment(Qt.AlignCenter)
        self._cor = None
        self._aplicar(COR_NEUTRA)

    def _aplicar(self, cor):
        self._cor = cor
        self.setStyleSheet(f"color:{cor}; font-size:20px; font-weight:700;")

    def definir(self, texto, cor):
        cor = TEXTO if cor == "white" else cor
        if texto != self.text():
            self.setText(texto)
        if cor != self._cor:
            self._aplicar(cor)


class Segmentado(QWidget):
    """Grupo de botões em que só um fica marcado."""

    def __init__(self, opcoes, atual, parent=None):
        super().__init__(parent)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)
        self.grupo = QButtonGroup(self)
        self.grupo.setExclusive(True)
        self.botoes = {}
        for o in opcoes:
            b = BotaoNeon(o, altura=38)
            b.setCheckable(True)
            b.setChecked(o == atual)
            self.grupo.addButton(b)
            lay.addWidget(b)
            self.botoes[o] = b

    def valor(self):
        return next((k for k, b in self.botoes.items() if b.isChecked()), None)


class Deslizante(QWidget):
    """Controle de volume: barra com brilho e botão que desliza."""
    mudou = Signal(int)

    def __init__(self, valor=80, parent=None):
        super().__init__(parent)
        self.valor = int(valor)
        self.apagado = False
        self.hover = 0.0
        self.setFixedHeight(28)
        self.setMinimumWidth(80)
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.TabFocus)
        self.setAttribute(Qt.WA_Hover, True)

    def definir(self, valor):
        self.valor = max(0, min(100, int(valor)))
        self.update()

    def _por_x(self, x):
        m = 12
        v = round((x - m) / max(1, self.width() - 2 * m) * 100)
        v = max(0, min(100, v))
        if v != self.valor:
            self.valor = v
            self.update()
            self.mudou.emit(v)

    def enterEvent(self, e):
        animar(self, "hover", 1.0)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animar(self, "hover", 0.0, 260)
        super().leaveEvent(e)

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self._por_x(e.position().x())

    def mouseMoveEvent(self, e):
        if e.buttons() & Qt.LeftButton:
            self._por_x(e.position().x())

    def wheelEvent(self, e):
        passo = 5 if e.angleDelta().y() > 0 else -5
        novo = max(0, min(100, self.valor + passo))
        if novo != self.valor:
            self.valor = novo
            self.update()
            self.mudou.emit(novo)

    def keyPressEvent(self, e):
        passo = {Qt.Key_Left: -5, Qt.Key_Down: -5, Qt.Key_Right: 5, Qt.Key_Up: 5}.get(e.key())
        if passo is None:
            super().keyPressEvent(e)
            return
        novo = max(0, min(100, self.valor + passo))
        if novo != self.valor:
            self.valor = novo
            self.update()
            self.mudou.emit(novo)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        m, h = 12, self.height()
        trilho = QRectF(m, h / 2 - 3, self.width() - 2 * m, 6)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor("#3a3a44"))
        p.drawRoundedRect(trilho, 3, 3)
        x = m + trilho.width() * self.valor / 100
        if self.valor > 0:
            cheio = QRectF(trilho.left(), trilho.top(), x - trilho.left(), trilho.height())
            g = QLinearGradient(cheio.topLeft(), cheio.topRight())
            if self.apagado:
                g.setColorAt(0, QColor("#4a4a55"))
                g.setColorAt(1, QColor("#5a5a66"))
            else:
                g.setColorAt(0, QColor(ROXO_ESC))
                g.setColorAt(1, QColor(ROXO_CLARO))
            p.setBrush(QBrush(g))
            p.drawRoundedRect(cheio, 3, 3)
        if not self.apagado:
            for raio, a in ((12, 20 + 40 * self.hover), (9, 45 + 60 * self.hover)):
                p.setBrush(qcor(ROXO, a))
                p.drawEllipse(QPointF(x, h / 2), raio, raio)
        p.setBrush(QColor("#4a4a55") if self.apagado else QColor("#f2f2fa"))
        p.drawEllipse(QPointF(x, h / 2), 7, 7)
        if self.hasFocus():
            p.setBrush(Qt.NoBrush)
            p.setPen(QPen(qcor("#ffffff", 150), 1.2, Qt.DashLine))
            p.drawRoundedRect(QRectF(self.rect()).adjusted(1, 1, -1, -1), 10, 10)


class Medidor(QWidget):
    """Barra que sobe e desce com o som que chega do OBS."""
    SEGMENTOS = 28

    def __init__(self, parent=None):
        super().__init__(parent)
        self.nivel = 0.0
        self.setFixedHeight(10)

    def definir(self, novo):
        if novo > self.nivel:
            self.nivel = novo
        else:
            self.nivel = max(novo, self.nivel - 0.05)  # cai devagar, fica fácil de ver
        self.update()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        n = self.SEGMENTOS
        larg = self.width() / n
        acesos = round(self.nivel * n)
        p.setPen(Qt.NoPen)
        for i in range(n):
            if i < acesos:
                t = i / n
                cor = QColor(COR_RUIM) if t > 0.9 else QColor(COR_AVISO) if t > 0.75 \
                    else misturar(ROXO_ESC, ROXO_CLARO, t / 0.75)
            else:
                cor = QColor("#33333b")
            p.setBrush(cor)
            p.drawRoundedRect(QRectF(i * larg + 1, 0, larg - 2, self.height()), 2, 2)


class Lista(QComboBox):
    """Lista de escolha com uma setinha roxa à direita."""

    def paintEvent(self, ev):
        super().paintEvent(ev)
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        x, y = self.width() - 24, self.height() / 2
        seta = QPainterPath()
        seta.moveTo(x - 5, y - 2.5)
        seta.lineTo(x + 5, y - 2.5)
        seta.lineTo(x, y + 3.5)
        seta.closeSubpath()
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(ROXO_CLARO))
        p.drawPath(seta)


class Previa(QWidget):
    """Imagem da live com cantos arredondados."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.img = None
        self.mensagem = "Aguardando imagem do OBS..."

    def ajustar(self, larg, alt):
        if (self.width(), self.height()) != (larg, alt):
            self.setFixedSize(larg, alt)

    def definir(self, img, mensagem=""):
        self.img = img
        if mensagem:
            self.mensagem = mensagem
        self.update()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setRenderHint(QPainter.SmoothPixmapTransform)
        caminho = QPainterPath()
        caminho.addRoundedRect(QRectF(self.rect()), 12, 12)
        p.setClipPath(caminho)
        p.fillRect(self.rect(), QColor(CAIXA))
        if self.img is not None and not self.img.isNull():
            p.drawImage(QRectF(self.rect()), self.img)
        else:
            p.setPen(qcor(TEXTO_SUAVE))
            p.drawText(QRectF(self.rect()), Qt.AlignCenter | Qt.TextWordWrap, self.mensagem)


def barra_escura(janela):
    """No Windows, deixa a barra de título escura, combinando com o painel."""
    if sys.platform != "win32":
        return
    try:
        import ctypes
        hwnd = int(janela.winId())
        for attr, valor in ((20, 1), (19, 1), (35, 0x001B1717)):
            v = ctypes.c_int(valor)
            ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(v), ctypes.sizeof(v))
    except Exception:
        pass


# ------------------------------ ÍCONE ------------------------------
# Desenhado pelo próprio programa (nada de arquivo de imagem para carregar):
# um ponto de "ao vivo" com ondas de transmissão, em neon roxo sobre grafite.
def desenhar_icone(tam):
    img = QImage(tam, tam, QImage.Format_ARGB32)
    img.fill(Qt.transparent)
    p = QPainter(img)
    p.setRenderHint(QPainter.Antialiasing)
    s = float(tam)
    pequeno = tam <= 32

    # fundo: quadrado arredondado grafite com um toque de roxo
    fundo = QRectF(s * 0.05, s * 0.05, s * 0.90, s * 0.90)
    g = QLinearGradient(0, fundo.top(), 0, fundo.bottom())
    g.setColorAt(0, QColor("#2b2145"))
    g.setColorAt(1, QColor("#121216"))
    p.setPen(Qt.NoPen)
    p.setBrush(QBrush(g))
    p.drawRoundedRect(fundo, s * 0.22, s * 0.22)

    # borda neon
    borda = fundo.adjusted(s * 0.02, s * 0.02, -s * 0.02, -s * 0.02)
    if not pequeno:
        for larg, alfa in ((0.07, 28), (0.05, 55)):
            p.setPen(QPen(qcor(ROXO, alfa), s * larg))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(borda, s * 0.20, s * 0.20)
    gb = QLinearGradient(borda.topLeft(), borda.bottomRight())
    gb.setColorAt(0, QColor(ROXO_CLARO))
    gb.setColorAt(1, QColor(ROXO_ESC))
    p.setPen(QPen(QBrush(gb), s * (0.07 if pequeno else 0.04)))
    p.setBrush(Qt.NoBrush)
    p.drawRoundedRect(borda, s * 0.20, s * 0.20)

    # ondas de transmissão (dos dois lados)
    centro = QPointF(s * 0.5, s * 0.5)
    ondas = ((0.24, 1.0),) if pequeno else ((0.22, 1.0), (0.33, 0.8))
    larg_onda = s * (0.10 if pequeno else 0.058)
    for raio, forca in ondas:
        r = QRectF(centro.x() - s * raio, centro.y() - s * raio, s * raio * 2, s * raio * 2)
        for inicio in (145.0, -35.0):
            caminho = QPainterPath()
            caminho.arcMoveTo(r, inicio)
            caminho.arcTo(r, inicio, 70.0)
            if not pequeno:
                p.setPen(QPen(qcor(ROXO, 50 * forca), larg_onda * 2.2, Qt.SolidLine, Qt.RoundCap))
                p.drawPath(caminho)
            p.setPen(QPen(qcor(ROXO_CLARO, 255 * forca), larg_onda, Qt.SolidLine, Qt.RoundCap))
            p.drawPath(caminho)

    # ponto central ("ao vivo")
    raio_ponto = s * (0.14 if pequeno else 0.125)
    if not pequeno:
        brilho = QRadialGradient(centro, s * 0.26)
        brilho.setColorAt(0, qcor(ROXO, 120))
        brilho.setColorAt(1, qcor(ROXO, 0))
        p.setPen(Qt.NoPen)
        p.setBrush(QBrush(brilho))
        p.drawEllipse(centro, s * 0.26, s * 0.26)
    gp = QRadialGradient(QPointF(centro.x() - raio_ponto * 0.3, centro.y() - raio_ponto * 0.35), raio_ponto * 1.4)
    gp.setColorAt(0, QColor("#ffffff"))
    gp.setColorAt(0.35, QColor(ROXO_CLARO))
    gp.setColorAt(1, QColor(ROXO))
    p.setPen(Qt.NoPen)
    p.setBrush(QBrush(gp))
    p.drawEllipse(centro, raio_ponto, raio_ponto)
    p.end()
    return img


TAMANHOS_ICONE = (16, 24, 32, 48, 64, 128, 256)


def icone_app():
    icone = QIcon()
    for t in TAMANHOS_ICONE:
        icone.addPixmap(QPixmap.fromImage(desenhar_icone(t)))
    return icone


def salvar_ico(caminho):
    """Grava um .ico com vários tamanhos (usado ao gerar o .exe)."""
    pngs = []
    for t in TAMANHOS_ICONE:
        ba = QByteArray()
        buf = QBuffer(ba)
        buf.open(QIODevice.WriteOnly)
        desenhar_icone(t).save(buf, "PNG")
        buf.close()
        pngs.append((t, bytes(ba)))
    cabecalho = struct.pack("<HHH", 0, 1, len(pngs))
    entradas, dados = b"", b""
    inicio = 6 + 16 * len(pngs)
    for t, png in pngs:
        lado = 0 if t >= 256 else t
        entradas += struct.pack("<BBBBHHII", lado, lado, 0, 0, 1, 32, len(png), inicio + len(dados))
        dados += png
    with open(caminho, "wb") as f:
        f.write(cabecalho + entradas + dados)


# ------------------------------ CONFIGURAÇÕES (janela) ------------------------------
class Configuracoes(QDialog):
    teste_pronto = Signal(str, str)
    audio_teste_pronto = Signal(bool, str)
    login_codigo = Signal(str, str)
    login_resultado = Signal(bool, str)

    def __init__(self, app):
        super().__init__(app)
        self.app = app
        self.setWindowTitle("Configurações")
        self.setFixedWidth(470)
        self.resize(470, 780)
        self.setAttribute(Qt.WA_DeleteOnClose, True)
        self.teste_pronto.connect(self._mostrar_teste)
        self.audio_teste_pronto.connect(self._mostrar_teste_audio)
        self.login_codigo.connect(self._mostrar_codigo)
        self.login_resultado.connect(self._fim_login)
        self._cancelar_login = threading.Event()

        raiz = QVBoxLayout(self)
        raiz.setContentsMargins(12, 12, 12, 12)
        raiz.setSpacing(6)
        rolagem = QScrollArea()
        rolagem.setWidgetResizable(True)
        rolagem.viewport().setAutoFillBackground(False)
        conteudo = QWidget()
        conteudo.setObjectName("conteudo")
        conteudo.setStyleSheet("#conteudo { background: transparent; }")
        corpo = QVBoxLayout(conteudo)
        corpo.setContentsMargins(6, 0, 10, 0)
        corpo.setSpacing(4)
        rolagem.setWidget(conteudo)
        conteudo.setAutoFillBackground(False)
        raiz.addWidget(rolagem, 1)

        def titulo(txt):
            corpo.addSpacing(10)
            corpo.addWidget(rotulo(txt.upper(), 12, True, ROXO_CLARO))

        def campo(nome, valor, dica=""):
            corpo.addWidget(rotulo(nome, 12, False, TEXTO_SUAVE))
            e = QLineEdit(str(valor))
            e.setPlaceholderText(dica)
            corpo.addWidget(e)
            return e

        # --- Chat
        titulo("Chat")
        corpo.addWidget(rotulo("Plataforma", 12, False, TEXTO_SUAVE))
        self.seg_plat = Segmentado(["twitch", "youtube"], str(CFG["plataforma"]).lower())
        corpo.addWidget(self.seg_plat)
        self.e_canal = campo("Canal da Twitch (nome ou link)", CFG["twitch_canal"], "ex: meucanal")
        self.e_yt = campo("Live do YouTube (ID ou link)", CFG["youtube_video_id"], "ex: dQw4w9WgXcQ")

        # --- Twitch (espectadores e seguidores)
        titulo("Twitch: espectadores e seguidores")
        ajuda_t = Cartao(raio=14, margens=(16, 12, 16, 12))
        ajuda_t.corpo.addWidget(rotulo(
            "A Twitch exige um cadastro gratuito, uma vez só:\n\n"
            "1. Entre em dev.twitch.tv/console com a sua conta da Twitch (ela pode pedir "
            "para ativar a verificação em duas etapas).\n"
            "2. Clique em \"Register Your Application\".\n"
            "3. Nome: qualquer um (precisa ser único, ex.: PainelLive-SeuNome). "
            "URL de redirecionamento OAuth: http://localhost:3000. "
            "Categoria: Application Integration. Tipo de cliente: Public.\n"
            "4. Clique em Create e depois em Manage. Copie o \"Client ID\" e cole abaixo.\n"
            "5. Clique em \"Conectar com a Twitch\". O navegador abre: confirme com a conta "
            "dona do canal (ou moderadora dele).\n\n"
            "O painel só pede permissão para ler os seguidores. Sem esse login, espectadores "
            "e seguidores não aparecem, mas os eventos (subs, raids e bits) funcionam.",
            12, False, TEXTO, quebrar=True))
        corpo.addWidget(ajuda_t)
        self.e_cid = campo("Client ID do aplicativo", CFG["twitch_client_id"], "cole aqui")
        corpo.addSpacing(6)
        self.bt_conectar = BotaoNeon("🔗 Conectar com a Twitch")
        self.bt_conectar.clicked.connect(self.conectar_twitch)
        corpo.addWidget(self.bt_conectar)
        self.bt_desconectar = BotaoNeon("Desconectar")
        self.bt_desconectar.clicked.connect(self.desconectar_twitch)
        corpo.addWidget(self.bt_desconectar)
        self.lbl_login = rotulo("", 12, False, TEXTO_SUAVE, quebrar=True)
        corpo.addWidget(self.lbl_login)
        self._atualizar_login_ui()

        # --- OBS
        titulo("OBS (WebSocket)")
        ajuda = Cartao(raio=14, margens=(16, 12, 16, 12))
        ajuda.corpo.addWidget(rotulo(
            "Onde pegar esses dados no OBS:\n\n"
            "1. Abra o OBS.\n"
            "2. No menu de cima, clique em Ferramentas > "
            "Configurações do Servidor WebSocket.\n"
            "3. Marque \"Ativar servidor WebSocket\".\n"
            "4. Clique em Aplicar.\n"
            "5. Clique em \"Mostrar Informações de Conexão\".\n"
            "6. Copie a Porta e a Senha para os campos abaixo.\n\n"
            "Endereço: deixe localhost se o OBS está neste computador.\n\n"
            "FPS: no OBS, vá em Configurações > Vídeo e veja o valor de FPS.",
            12, False, TEXTO, quebrar=True))
        corpo.addWidget(ajuda)
        self.e_host = campo("Endereço", CFG["obs_host"], "localhost")
        self.e_porta = campo("Porta", CFG["obs_porta"], "4455")
        self.e_senha = campo("Senha", CFG["obs_senha"])
        self.e_senha.setEchoMode(QLineEdit.Password)
        self.sw_senha = Interruptor("Mostrar senha")
        self.sw_senha.toggled.connect(lambda v: self.e_senha.setEchoMode(
            QLineEdit.Normal if v else QLineEdit.Password))
        corpo.addSpacing(4)
        corpo.addWidget(self.sw_senha)
        self.e_fps = campo("FPS configurado no OBS", CFG["fps_alvo"], "60")

        corpo.addSpacing(8)
        self.bt_testar = BotaoNeon("Testar conexão com o OBS")
        self.bt_testar.clicked.connect(self.testar)
        corpo.addWidget(self.bt_testar)
        self.lbl_teste = rotulo("", 12, False, TEXTO_SUAVE, quebrar=True)
        corpo.addWidget(self.lbl_teste)

        # --- Prévia
        titulo("Prévia da live (ao lado do painel)")
        self.sw_prev = Interruptor("Mostrar prévia", bool(CFG["preview_ativo"]))
        corpo.addWidget(self.sw_prev)
        corpo.addWidget(rotulo("Atualizações por segundo", 12, False, TEXTO_SUAVE))
        self.seg_pfps = Segmentado(["1", "2", "5"], nome_fps(CFG["preview_fps"]))
        corpo.addWidget(self.seg_pfps)
        corpo.addWidget(rotulo("Tamanho da imagem", 12, False, TEXTO_SUAVE))
        self.seg_ptam = Segmentado(list(TAMANHOS), nome_tamanho(CFG["preview_largura"]))
        corpo.addWidget(self.seg_ptam)
        corpo.addWidget(rotulo("Menos atualizações e tamanho menor deixam o OBS mais leve.",
                               12, False, TEXTO_SUAVE, quebrar=True))

        # --- Áudio
        titulo("Áudio do OBS (alertas)")
        self.sw_audio = Interruptor("Ouvir o áudio do OBS neste painel", bool(CFG["audio_ativo"]))
        corpo.addWidget(self.sw_audio)
        ajuda_a = Cartao(raio=14, margens=(16, 12, 16, 12))
        ajuda_a.corpo.addWidget(rotulo(
            "Como configurar (só uma vez):\n\n"
            "1. Instale o VB-Cable (gratuito, em vb-audio.com/Cable) e reinicie o computador.\n"
            "2. No OBS: Configurações > Áudio > Avançado > Dispositivo de monitoramento = "
            "\"CABLE Input\".\n"
            "3. No OBS: clique com o botão direito numa fonte de áudio (por exemplo, a dos "
            "alertas) > Propriedades avançadas de áudio > Monitoramento de áudio = "
            "\"Monitorar e Saída\" (em inglês: Monitor and Output).\n"
            "4. Abaixo, escolha onde você quer ouvir (fones ou caixas).\n\n"
            "Cuidado: não use \"Apenas monitorar\", porque isso silencia a fonte na live.\n"
            "Dica: ative só nas fontes que você não ouve no computador (alertas, navegador). "
            "Se ativar no jogo, você o ouve em dobro.",
            12, False, TEXTO, quebrar=True))
        corpo.addWidget(ajuda_a)
        entradas, saidas = listar_dispositivos()
        corpo.addWidget(rotulo("Entrada (de onde vem o som do OBS)", 12, False, TEXTO_SUAVE))
        self.cb_ent = Lista()
        self.cb_ent.addItem("Automático (procura o CABLE Output)", "")
        for _, nome in entradas:
            self.cb_ent.addItem(nome, nome)
        self.cb_ent.setCurrentIndex(max(0, self.cb_ent.findData(CFG["audio_entrada"])))
        corpo.addWidget(self.cb_ent)
        corpo.addWidget(rotulo("Saída (onde você escuta)", 12, False, TEXTO_SUAVE))
        self.cb_sai = Lista()
        self.cb_sai.addItem("Padrão do Windows", "")
        for _, nome in saidas:
            self.cb_sai.addItem(nome, nome)
        self.cb_sai.setCurrentIndex(max(0, self.cb_sai.findData(CFG["audio_saida"])))
        corpo.addWidget(self.cb_sai)
        corpo.addSpacing(6)
        self.bt_som = BotaoNeon("🔔 Tocar som de teste")
        self.bt_som.clicked.connect(self.testar_som)
        corpo.addWidget(self.bt_som)
        self.lbl_som = rotulo("", 12, False, TEXTO_SUAVE, quebrar=True)
        corpo.addWidget(self.lbl_som)
        if sd is None:
            corpo.addWidget(rotulo("A biblioteca de áudio não foi encontrada: reinstale o programa.",
                                   12, False, COR_AVISO, quebrar=True))
        corpo.addStretch(1)

        # --- Rodapé
        self.lbl_erro = rotulo("", 12, False, COR_RUIM, Qt.AlignCenter, True)
        raiz.addWidget(self.lbl_erro)
        rodape = QHBoxLayout()
        rodape.setSpacing(8)
        bt_cancelar = BotaoNeon("Cancelar")
        bt_cancelar.clicked.connect(self.close)
        bt_salvar = BotaoNeon("Salvar e aplicar", cheio=True)
        bt_salvar.clicked.connect(self.salvar)
        rodape.addWidget(bt_cancelar)
        rodape.addWidget(bt_salvar)
        raiz.addLayout(rodape)

    def _ler_obs(self):
        host = self.e_host.text().strip() or "localhost"
        porta = int(self.e_porta.text().strip() or 4455)
        return host, porta, self.e_senha.text()

    def testar(self):
        try:
            dados = self._ler_obs()
        except ValueError:
            self._mostrar_teste("erro", "A porta precisa ser um número.")
            return
        self.lbl_teste.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")
        self.lbl_teste.setText("Testando...")
        threading.Thread(target=self._testar_fundo, args=dados, daemon=True).start()

    def _testar_fundo(self, host, porta, senha):
        try:
            if obs is None:
                raise RuntimeError("biblioteca obsws-python não instalada")
            c = obs.ReqClient(host=host, port=porta, password=senha, timeout=3)
            versao = getattr(c.get_version(), "obs_version", "?")
            try:
                c.disconnect()
            except Exception:
                pass
            resposta = ("ok", f"Conectado ao OBS {versao}")
        except Exception as e:
            resposta = ("erro", "Não conectou. Confira se o OBS está aberto, o WebSocket "
                                f"ativado, a porta e a senha. ({str(e)[:60]})")
        try:
            self.teste_pronto.emit(*resposta)
        except RuntimeError:
            pass  # a janela foi fechada antes do fim do teste

    def _mostrar_teste(self, tipo, msg):
        cor = COR_OK if tipo == "ok" else COR_RUIM
        self.lbl_teste.setStyleSheet(f"color:{cor}; font-size:12px;")
        self.lbl_teste.setText(msg)

    def _atualizar_login_ui(self):
        conectado = bool(CFG["twitch_token"] and CFG["twitch_client_id"])
        self.bt_desconectar.setVisible(conectado)
        self.bt_conectar.setText("🔗 Reconectar" if conectado else "🔗 Conectar com a Twitch")
        self.bt_conectar.setEnabled(True)
        if conectado:
            quem = f" como {CFG['twitch_login']}" if CFG["twitch_login"] else ""
            self.lbl_login.setStyleSheet(f"color:{COR_OK}; font-size:12px;")
            self.lbl_login.setText(f"✅ Conectado{quem}.")
        else:
            self.lbl_login.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")
            self.lbl_login.setText("Não conectado.")

    def conectar_twitch(self):
        cid = self.e_cid.text().strip()
        if not re.fullmatch(r"[A-Za-z0-9]{20,40}", cid):
            self.lbl_login.setStyleSheet(f"color:{COR_RUIM}; font-size:12px;")
            self.lbl_login.setText("Cole o Client ID do seu aplicativo (letras e números, uns 30 caracteres).")
            return
        CFG["twitch_client_id"] = cid
        self._cancelar_login.set()
        self._cancelar_login = threading.Event()
        self.bt_conectar.setEnabled(False)
        self.lbl_login.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")
        self.lbl_login.setText("Pedindo o código à Twitch...")
        threading.Thread(target=self._login_fundo, args=(cid, self._cancelar_login), daemon=True).start()

    def _login_fundo(self, cid, cancelar):
        try:
            info = twitch_iniciar_login(cid)
            self.login_codigo.emit(info.get("user_code", ""), info.get("verification_uri", ""))
            tokens = twitch_esperar_login(cid, info, cancelar)
            CFG["twitch_token"] = tokens["access_token"]
            CFG["twitch_refresh"] = tokens.get("refresh_token", "")
            CFG["twitch_login"] = twitch_quem_sou()
            salvar_config()
            api_acordar.set()
            resposta = (True, CFG["twitch_login"])
        except Exception as e:
            resposta = (False, str(e)[:140])
        if not cancelar.is_set():
            try:
                self.login_resultado.emit(*resposta)
            except RuntimeError:
                pass  # a janela foi fechada

    def _mostrar_codigo(self, codigo, endereco):
        try:
            webbrowser.open(endereco)
        except Exception:
            pass
        self.lbl_login.setStyleSheet(f"color:{TEXTO}; font-size:12px;")
        self.lbl_login.setText("Abri o navegador. Clique em Autorizar na página da Twitch"
                               + (f" (se pedir um código, digite: {codigo})." if codigo else "."))

    def _fim_login(self, ok, msg):
        if ok:
            self._atualizar_login_ui()
        else:
            self.bt_conectar.setEnabled(True)
            self.lbl_login.setStyleSheet(f"color:{COR_RUIM}; font-size:12px;")
            self.lbl_login.setText("Não deu certo: " + msg)

    def desconectar_twitch(self):
        self._cancelar_login.set()
        CFG.update(twitch_token="", twitch_refresh="", twitch_login="")
        salvar_config()
        zerar_estado_twitch(estado_twitch.get("canal", ""))
        api_acordar.set()
        self._atualizar_login_ui()

    def closeEvent(self, e):
        self._cancelar_login.set()
        super().closeEvent(e)

    def testar_som(self):
        self.lbl_som.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")
        self.lbl_som.setText("Tocando...")
        saida = self.cb_sai.currentData() or ""
        threading.Thread(target=self._testar_som_fundo, args=(saida,), daemon=True).start()

    def _testar_som_fundo(self, saida):
        resposta = tocar_teste(saida)
        try:
            self.audio_teste_pronto.emit(*resposta)
        except RuntimeError:
            pass  # a janela foi fechada antes do fim

    def _mostrar_teste_audio(self, ok, msg):
        self.lbl_som.setStyleSheet(f"color:{COR_OK if ok else COR_RUIM}; font-size:12px;")
        self.lbl_som.setText(msg)

    def salvar(self):
        try:
            host, porta, senha = self._ler_obs()
            fps = float(self.e_fps.text().strip().replace(",", ".") or 60)
        except ValueError:
            self.lbl_erro.setText("Porta e FPS precisam ser números.")
            return
        if not 1 <= porta <= 65535:
            self.lbl_erro.setText("Porta inválida (use um número de 1 a 65535).")
            return
        if fps <= 0:
            self.lbl_erro.setText("O FPS precisa ser maior que zero.")
            return
        CFG.update({
            "plataforma": self.seg_plat.valor(),
            "twitch_canal": limpar_canal_twitch(self.e_canal.text()),
            "youtube_video_id": limpar_video_youtube(self.e_yt.text()),
            "obs_host": host,
            "obs_porta": porta,
            "obs_senha": senha,
            "fps_alvo": fps,
            "preview_ativo": bool(self.sw_prev.isChecked()),
            "preview_fps": int(self.seg_pfps.valor()),
            "preview_largura": TAMANHOS[self.seg_ptam.valor()],
            "twitch_client_id": self.e_cid.text().strip(),
            "audio_ativo": bool(self.sw_audio.isChecked()),
            "audio_entrada": self.cb_ent.currentData() or "",
            "audio_saida": self.cb_sai.currentData() or "",
        })
        validar_config(CFG)
        salvou = salvar_config()
        api_acordar.set()
        self.app.aplicar_config()
        if not salvou:
            self.lbl_erro.setText("Aplicado, mas não deu para gravar o config.json. Vale só até fechar.")
            return
        self.close()


# ------------------------------ JANELA PRINCIPAL ------------------------------
class Painel(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle(f"Painel da Live {VERSAO}")
        self.janela_cfg = None
        self._ultimo_n = 0
        self._tem_quadro = False
        self._balao_visivel = False

        raiz = QWidget()
        raiz.setObjectName("raiz")
        self.setCentralWidget(raiz)
        geral = QHBoxLayout(raiz)
        geral.setContentsMargins(0, 0, 0, 0)
        geral.setSpacing(0)

        # ===== coluna da esquerda: métricas + chat =====
        esq = QWidget()
        esq.setMinimumWidth(LARGURA_PAINEL)
        col = QVBoxLayout(esq)
        col.setContentsMargins(10, 12, 10, 8)
        col.setSpacing(6)
        geral.addWidget(esq, 1)

        titulo = rotulo("P A I N E L   D A   L I V E", 14, True, "#e6e6ee", Qt.AlignCenter)
        col.addWidget(titulo)
        col.addWidget(LinhaNeon())

        # balão de atualização: só aparece quando existe versão nova
        self.balao = BotaoNeon("", cheio=True, pulsar=True, altura=50)
        self.balao.setMinimumHeight(0)
        self.balao.setMaximumHeight(0)
        self.balao.setFont(QFont(self.balao.font().family(), 11))
        self.balao.setCursor(Qt.PointingHandCursor)
        self.balao.clicked.connect(self.atualizar_agora)
        self.balao.hide()
        col.addWidget(self.balao)

        # aviso de evento (sub, raid, bits): aparece uns segundos e some
        self.aviso = BotaoNeon("", cheio=True, altura=46)
        self.aviso.setMinimumHeight(0)
        self.aviso.setMaximumHeight(0)
        self.aviso.hide()
        self.aviso.clicked.connect(lambda: self.mostrar_aba(1))
        col.addWidget(self.aviso)
        self._avisos = deque()
        self._aviso_ativo = False

        linha = QHBoxLayout()
        linha.setSpacing(4)
        self.pilula = PilulaStatus()
        linha.addWidget(self.pilula, 1)
        self.bt_config = BotaoNeon("⚙ Configurações", altura=54)
        self.bt_config.clicked.connect(self.abrir_config)
        linha.addWidget(self.bt_config)
        col.addLayout(linha)

        self.lbl_detalhe = rotulo("", 12, False, TEXTO_SUAVE, Qt.AlignCenter, True)
        col.addWidget(self.lbl_detalhe)

        grade = QGridLayout()
        grade.setSpacing(2)
        self.cartoes = {}
        nomes = [
            ("bitrate", "Bitrate"), ("fps", "FPS"), ("perdidos", "Perdidos (30 s)"),
            ("congest", "Congestão"), ("cpu", "CPU OBS"), ("tempo", "Tempo no ar"),
        ]
        for i, (chave, nome) in enumerate(nomes):
            quadro = Cartao(raio=16, margens=(10, 12, 10, 12), espaco=2)
            quadro.corpo.addWidget(rotulo(nome, 12, False, TEXTO_SUAVE, Qt.AlignCenter))
            valor = Valor()
            quadro.corpo.addWidget(valor)
            grade.addWidget(quadro, i // 3, i % 3)
            self.cartoes[chave] = valor
        self.cartoes_tw, self.subs_tw = {}, {}
        for j, (chave, nome) in enumerate((("espect", "👁 Espectadores"), ("segui", "💜 Seguidores"),
                                           ("evt", "🎉 Eventos"))):
            quadro = CartaoClicavel(raio=16, margens=(10, 10, 10, 10), espaco=0)
            quadro.corpo.addWidget(rotulo(nome, 12, False, TEXTO_SUAVE, Qt.AlignCenter))
            valor = Valor()
            sub = rotulo("", 11, False, TEXTO_SUAVE, Qt.AlignCenter)
            quadro.corpo.addWidget(valor)
            quadro.corpo.addWidget(sub)
            quadro.clicado.connect(self.clique_cartao_twitch if chave != "evt" else (lambda: self.mostrar_aba(1)))
            grade.addWidget(quadro, 2, j)
            self.cartoes_tw[chave], self.subs_tw[chave] = valor, sub
        for c in range(3):
            grade.setColumnStretch(c, 1)
        col.addLayout(grade)
        self.cont_eventos = {"total": 0, "subs": 0, "bits": 0, "raids": 0}
        self.nao_lidos = 0

        # áudio do OBS
        self.cartao_audio = Cartao(raio=16, margens=(14, 8, 14, 8), espaco=0)
        self.pilha_audio = QStackedWidget()
        pag_off = QWidget()
        l_off = QHBoxLayout(pag_off)
        l_off.setContentsMargins(0, 0, 0, 0)
        l_off.setSpacing(8)
        self.lbl_audio = rotulo("🔈  Áudio do OBS desligado", 12, False, TEXTO_SUAVE, quebrar=True)
        l_off.addWidget(self.lbl_audio, 1)
        bt_audio = BotaoNeon("Configurar", altura=38)
        bt_audio.clicked.connect(self.abrir_config)
        l_off.addWidget(bt_audio)
        pag_on = QWidget()
        l_on = QHBoxLayout(pag_on)
        l_on.setContentsMargins(0, 0, 0, 0)
        l_on.setSpacing(8)
        self.bt_mudo = BotaoNeon("🔊", altura=40)
        self.bt_mudo.setFixedWidth(56)
        self.bt_mudo.setToolTip("Mudo / som")
        self.bt_mudo.clicked.connect(self.alternar_mudo)
        centro = QVBoxLayout()
        centro.setSpacing(2)
        self.sl_volume = Deslizante(CFG["audio_volume"])
        self.sl_volume.mudou.connect(self.mudar_volume)
        self.medidor = Medidor()
        centro.addWidget(self.sl_volume)
        centro.addWidget(self.medidor)
        self.lbl_vol = rotulo("", 12, True, TEXTO, Qt.AlignCenter)
        self.lbl_vol.setFixedWidth(48)
        l_on.addWidget(self.bt_mudo)
        l_on.addLayout(centro, 1)
        l_on.addWidget(self.lbl_vol)
        self.pilha_audio.addWidget(pag_off)
        self.pilha_audio.addWidget(pag_on)
        self.cartao_audio.corpo.addWidget(self.pilha_audio)
        col.addWidget(self.cartao_audio)
        self._audio_tentativa = 0.0
        self._t_cfg = QTimer(self)  # grava o volume um instante depois de parar de mexer
        self._t_cfg.setSingleShot(True)
        self._t_cfg.setInterval(700)
        self._t_cfg.timeout.connect(salvar_config)

        # chat e eventos (abas)
        self.cartao_chat = Cartao(raio=18, margens=(14, 12, 14, 14), espaco=6)
        topo_chat = QHBoxLayout()
        topo_chat.setSpacing(6)
        self.bt_aba_chat = BotaoNeon("💬 Chat", altura=36)
        self.bt_aba_evt = BotaoNeon("🎉 Eventos", altura=36)
        grupo = QButtonGroup(self)
        grupo.setExclusive(True)
        for k, b in enumerate((self.bt_aba_chat, self.bt_aba_evt)):
            b.setCheckable(True)
            grupo.addButton(b)
            b.toggled.connect(lambda marcado, k=k: self.mostrar_aba(k) if marcado else None)
            topo_chat.addWidget(b)
        topo_chat.addStretch(1)
        bt_menos = BotaoNeon("A−", altura=36)
        bt_mais = BotaoNeon("A+", altura=36)
        bt_menos.setFixedWidth(54)
        bt_mais.setFixedWidth(54)
        bt_menos.clicked.connect(lambda: self.mudar_fonte(-2))
        bt_mais.clicked.connect(lambda: self.mudar_fonte(2))
        topo_chat.addWidget(bt_menos)
        topo_chat.addWidget(bt_mais)
        self.cartao_chat.corpo.addLayout(topo_chat)
        self.lbl_chat = rotulo("", 11, False, TEXTO_SUAVE)
        self.lbl_chat.setTextFormat(Qt.RichText)
        self.cartao_chat.corpo.addWidget(self.lbl_chat)
        self.pilha_chat = QStackedWidget()
        self.chat = QTextEdit()
        self.chat.setReadOnly(True)
        self.chat.setFrameShape(QFrame.NoFrame)
        self.chat.document().setMaximumBlockCount(int(CFG["max_linhas_chat"]))
        self.eventos = QTextEdit()
        self.eventos.setReadOnly(True)
        self.eventos.setFrameShape(QFrame.NoFrame)
        self.eventos.document().setMaximumBlockCount(300)
        self.eventos.setPlaceholderText("Subs, presentes, raids e bits vão aparecer aqui.")
        self.pilha_chat.addWidget(self.chat)
        self.pilha_chat.addWidget(self.eventos)
        self.cartao_chat.corpo.addWidget(self.pilha_chat, 1)
        self.bt_aba_chat.setChecked(True)
        col.addWidget(self.cartao_chat, 1)
        self.aplicar_fonte()

        rodape = QHBoxLayout()
        rodape.addStretch(1)
        self.sw_topo = Interruptor("Sempre no topo")
        self.sw_topo.toggled.connect(self.alternar_topo)
        self.sw_prev = Interruptor("Mostrar prévia", bool(CFG["preview_ativo"]))
        self.sw_prev.toggled.connect(self.alternar_previa)
        rodape.addWidget(self.sw_topo)
        rodape.addSpacing(18)
        rodape.addWidget(self.sw_prev)
        rodape.addStretch(1)
        col.addLayout(rodape)

        # ===== coluna da direita: prévia da live =====
        self.dir_wrap = QWidget()
        envolt = QVBoxLayout(self.dir_wrap)
        envolt.setContentsMargins(0, 12, 12, 8)
        self.dir = Cartao(raio=18, margens=(18, 16, 18, 16), espaco=8)
        self.dir.corpo.addWidget(rotulo("🎥  Prévia da live (OBS)", 13, True, "#e6e6ee"))
        self.previa_w = Previa()
        self.dir.corpo.addWidget(self.previa_w, 0, Qt.AlignHCenter)
        self.lbl_info = rotulo("", 12, False, TEXTO_SUAVE, quebrar=True)
        self.dir.corpo.addWidget(self.lbl_info)
        self.dir.corpo.addWidget(rotulo(
            "Imagem reduzida, só para conferir. Vem direto do OBS: sem som e sem o "
            "atraso que os espectadores veem.", 11, False, TEXTO_SUAVE, quebrar=True))
        self.dir.corpo.addStretch(1)
        envolt.addWidget(self.dir)
        geral.addWidget(self.dir_wrap)

        tela = QApplication.primaryScreen().availableGeometry().height()
        self.resize(LARGURA_PAINEL, max(640, min(ALTURA_JANELA, tela - 40)))
        self.ajustar_janela()

        # tarefas que se repetem
        for intervalo, funcao in ((1000, self.atualizar_status), (200, self.atualizar_previa),
                                  (200, self.drenar_chat), (40, self.atualizar_audio)):
            t = QTimer(self)
            t.timeout.connect(funcao)
            t.start(intervalo)
        self.atualizar_status()
        self.iniciar_audio()

        # Primeira vez (nada configurado): abre as configurações sozinho
        precisa = (not limpar_canal_twitch(CFG["twitch_canal"])
                   and not limpar_video_youtube(CFG["youtube_video_id"]))
        if precisa:
            QTimer.singleShot(400, self.abrir_config)

    # -- eventos da live (subs, raids, bits) e aviso na tela
    def mostrar_aba(self, i):
        self.pilha_chat.setCurrentIndex(i)
        for k, b in enumerate((self.bt_aba_chat, self.bt_aba_evt)):
            if b.isChecked() != (k == i):
                b.setChecked(k == i)
        if i == 1:
            self.nao_lidos = 0
            self._texto_aba_eventos()
            barra = self.eventos.verticalScrollBar()
            barra.setValue(barra.maximum())

    def _texto_aba_eventos(self):
        self.bt_aba_evt.setText("🎉 Eventos" + (f" ({self.nao_lidos})" if self.nao_lidos else ""))

    def drenar_eventos(self):
        try:
            while True:
                self._registrar_evento(eventos_fila.get_nowait())
        except queue.Empty:
            pass
        except Exception:
            pass

    def _registrar_evento(self, ev):
        icone, frase, cor = descrever_evento(ev)
        hora = time.strftime("%H:%M", time.localtime(ev.get("t", time.time())))
        extra = ""
        if ev.get("texto"):
            extra = f'<br><span style="color:{TEXTO_SUAVE};"><i>{html.escape(ev["texto"])}</i></span>'
        barra = self.eventos.verticalScrollBar()
        no_fim = barra.value() >= barra.maximum() - 6
        self.eventos.append(
            f'<p style="margin:0 0 7px 0;">{icone} <span style="color:{cor}; font-weight:600;">'
            f'{html.escape(frase)}</span> <span style="color:{TEXTO_SUAVE};">· {hora}</span>{extra}</p>')
        if no_fim:
            barra.setValue(barra.maximum())
        c = self.cont_eventos
        c["total"] += 1
        t, n = ev["tipo"], ev.get("n", 0)
        if t in ("sub", "resub", "subgift"):
            c["subs"] += 1
        elif t == "massa":
            c["subs"] += n
        elif t == "bits":
            c["bits"] += n
        elif t == "raid":
            c["raids"] += 1
        if self.pilha_chat.currentIndex() != 1:
            self.nao_lidos += 1
            self._texto_aba_eventos()
        self.aviso_evento(f"{icone}  {frase}")

    def aviso_evento(self, texto):
        self._avisos.append(texto)
        while len(self._avisos) > 5:
            self._avisos.popleft()  # em enxurrada, mantém só os mais recentes
        if not self._aviso_ativo:
            self._proximo_aviso()

    def _proximo_aviso(self):
        if not self._avisos:
            self._aviso_ativo = False
            a = QPropertyAnimation(self.aviso, b"maximumHeight", self)
            a.setStartValue(self.aviso.maximumHeight())
            a.setEndValue(0)
            a.setDuration(300)
            a.finished.connect(lambda: None if self._aviso_ativo else self.aviso.hide())
            a.start()
            self._anim_aviso = a
            return
        self._aviso_ativo = True
        self.aviso.setText(self._avisos.popleft())
        if not self.aviso.isVisible() or self.aviso.maximumHeight() < 46:
            self.aviso.show()
            a = QPropertyAnimation(self.aviso, b"maximumHeight", self)
            a.setStartValue(self.aviso.maximumHeight())
            a.setEndValue(46)
            a.setDuration(380)
            a.setEasingCurve(QEasingCurve.OutBack)
            a.start()
            self._anim_aviso = a
        QTimer.singleShot(5500, self._proximo_aviso)

    # -- espectadores e seguidores
    def clique_cartao_twitch(self):
        if not (CFG["twitch_token"] and CFG["twitch_client_id"]):
            self.abrir_config()

    def _twitch_corpo(self):
        t = estado_twitch
        tem_login = bool(CFG["twitch_token"] and CFG["twitch_client_id"])
        esp, seg = self.cartoes_tw["espect"], self.cartoes_tw["segui"]
        sub_e, sub_s = self.subs_tw["espect"], self.subs_tw["segui"]
        if str(CFG["plataforma"]).lower() != "twitch":
            esp.definir("--", COR_NEUTRA); seg.definir("--", COR_NEUTRA)
            sub_e.setText("só na Twitch"); sub_s.setText("só na Twitch")
        elif not tem_login:
            esp.definir("--", COR_NEUTRA); seg.definir("--", COR_NEUTRA)
            sub_e.setText("clique para conectar"); sub_s.setText("clique para conectar")
        else:
            if t["status"] == "login_expirou":
                esp.definir("--", COR_AVISO)
                sub_e.setText("reconecte em ⚙")
            elif t["status"] == "conectado":
                if t["ao_vivo"]:
                    esp.definir(fmt_num(t["espectadores"] or 0), "white")
                    sub_e.setText(f"pico {fmt_num(t['pico'])}")
                else:
                    esp.definir("Offline", COR_NEUTRA)
                    sub_e.setText("")
            elif t["status"]:
                esp.definir("--", COR_NEUTRA)
                sub_e.setText(t["status"][:22])
            else:
                esp.definir("--", COR_NEUTRA)
                sub_e.setText("carregando...")
            if t["seguidores"] is not None:
                seg.definir(fmt_num(t["seguidores"]), "white")
                novos = t["seguidores"] - (t["seguidores_inicio"] or t["seguidores"])
                sub_s.setText(f"{novos:+d} desde que abriu" if novos else "")
            elif t["seguidores_erro"]:
                seg.definir("--", COR_AVISO)
                sub_s.setText("use a conta do canal")
            else:
                seg.definir("--", COR_NEUTRA)
                sub_s.setText("carregando..." if t["status"] == "conectado" else "")
        c = self.cont_eventos
        self.cartoes_tw["evt"].definir(str(c["total"]), "white" if c["total"] else COR_NEUTRA)
        partes = []
        if c["subs"]:
            partes.append(f"{c['subs']} subs")
        if c["bits"]:
            partes.append(f"{fmt_num(c['bits'])} bits")
        self.subs_tw["evt"].setText(" · ".join(partes))

    # -- áudio do OBS
    def _audio_pagina(self, ligado, texto="", cor=TEXTO_SUAVE):
        self.pilha_audio.setCurrentIndex(1 if ligado else 0)
        if not ligado:
            self.lbl_audio.setText(texto)
            self.lbl_audio.setStyleSheet(f"color:{cor}; font-size:12px;")

    def _aplicar_audio_ui(self):
        mudo = CFG["audio_mudo"] or CFG["audio_volume"] == 0
        motor_audio.definir_volume(CFG["audio_volume"], CFG["audio_mudo"])
        self.bt_mudo.setText("🔇" if mudo else "🔊")
        self.sl_volume.definir(CFG["audio_volume"])
        self.sl_volume.apagado = bool(mudo)
        self.lbl_vol.setText("mudo" if mudo else f"{CFG['audio_volume']}%")
        self.sl_volume.update()

    def iniciar_audio(self):
        self._audio_tentativa = time.time()
        if not CFG["audio_ativo"]:
            motor_audio.parar()
            self._audio_pagina(False, "🔈  Áudio do OBS desligado. Ative em Configurações.")
            return
        motor_audio.definir_volume(CFG["audio_volume"], CFG["audio_mudo"])
        if motor_audio.iniciar(CFG["audio_entrada"], CFG["audio_saida"]):
            self._aplicar_audio_ui()
            self._audio_pagina(True)
        else:
            self._audio_pagina(False, "⚠  " + motor_audio.erro, COR_AVISO)

    def atualizar_audio(self):
        try:
            if not CFG["audio_ativo"]:
                return
            if motor_audio.ativo:
                self.medidor.definir(nivel_db(motor_audio.ler_pico()))
                if not motor_audio.vivo() and time.time() - self._audio_tentativa > 1:
                    motor_audio.parar()
                    motor_audio.erro = "O dispositivo de áudio foi desconectado."
                    self._audio_pagina(False, "⚠  " + motor_audio.erro, COR_AVISO)
                    self._audio_tentativa = time.time()
            elif time.time() - self._audio_tentativa > 5:
                self.iniciar_audio()  # tenta de novo sozinho (cabo ligado depois, fone plugado...)
        except Exception:
            pass

    def alternar_mudo(self):
        CFG["audio_mudo"] = not CFG["audio_mudo"]
        self._aplicar_audio_ui()
        self._t_cfg.start()

    def mudar_volume(self, v):
        CFG["audio_volume"] = int(v)
        if v > 0:
            CFG["audio_mudo"] = False  # mexer no volume tira do mudo
        self._aplicar_audio_ui()
        self._t_cfg.start()

    # -- atualização do programa
    def iniciar_vigia_atualizacao(self):
        t = QTimer(self)
        t.timeout.connect(self.verificar_atualizacao)
        t.start(1000)

    def verificar_atualizacao(self):
        info = atualizacao["nova"]
        if info is not None and not self._balao_visivel:
            self._balao_visivel = True
            self.balao.setText(f"🎁  Nova versão {info['versao']}! Clique para atualizar")
            self.balao.show()
            a = QPropertyAnimation(self.balao, b"maximumHeight", self)
            a.setStartValue(0)
            a.setEndValue(50)
            a.setDuration(450)
            a.setEasingCurve(QEasingCurve.OutBack)
            a.start()
            self._anim_balao = a

    def atualizar_agora(self):
        self.balao.setText("Baixando atualização, aguarde...")
        self.balao.setEnabled(False)
        atualizacao["status"] = ""
        threading.Thread(target=baixar_atualizacao, args=(atualizacao["nova"],), daemon=True).start()
        QTimer.singleShot(500, self.acompanhar_atualizacao)

    def acompanhar_atualizacao(self):
        if atualizacao["pronta"]:
            # faz o novo .exe iniciar do zero, sem herdar os arquivos temporários deste
            ambiente = dict(os.environ, PYINSTALLER_RESET_ENVIRONMENT="1")
            try:
                subprocess.Popen([sys.executable], env=ambiente, close_fds=True)
            except Exception:
                QMessageBox.information(self, "Atualizado", "Abra o programa novamente.")
            QApplication.quit()
        elif atualizacao["status"]:
            QMessageBox.warning(self, "Não foi possível atualizar", atualizacao["status"])
            self.balao.setText("🎁  Tentar atualizar de novo")
            self.balao.setEnabled(True)
        else:
            QTimer.singleShot(500, self.acompanhar_atualizacao)

    # -- janela / prévia
    def ajustar_janela(self):
        if CFG.get("preview_ativo", True):
            lp = int(CFG["preview_largura"])
            self.dir.setFixedWidth(lp + 46)
            self.dir_wrap.setFixedWidth(lp + 46 + 12)
            self.previa_w.ajustar(*dimensoes_previa(previa.get("aspect") or 16 / 9))
            self.lbl_info.setFixedWidth(lp)
            self.dir_wrap.show()
            largura = LARGURA_PAINEL + lp + 58
        else:
            self.dir_wrap.hide()
            largura = LARGURA_PAINEL
        self.setMinimumSize(largura, 640)
        self.resize(largura, max(self.height(), 640))

    def alternar_previa(self, ligado):
        CFG["preview_ativo"] = bool(ligado)
        salvar_config()
        self._tem_quadro = False
        previa.update(img=None, erro="", t=0.0)
        self.previa_w.definir(None, "Aguardando imagem do OBS...")
        self.ajustar_janela()
        if ligado:  # a prévia aparece suavemente
            efeito = QGraphicsOpacityEffect(self.dir)
            self.dir.setGraphicsEffect(efeito)
            a = QPropertyAnimation(efeito, b"opacity", self)
            a.setStartValue(0.0)
            a.setEndValue(1.0)
            a.setDuration(350)
            a.finished.connect(lambda: self.dir.setGraphicsEffect(None))
            a.start()
            self._anim_previa = a

    def alternar_topo(self, ligado):
        self.setWindowFlag(Qt.WindowStaysOnTopHint, bool(ligado))
        self.show()  # mudar a opção esconde a janela; mostra de novo
        barra_escura(self)

    def atualizar_previa(self):
        try:
            self._previa_corpo()
        except Exception:
            pass

    def _previa_corpo(self):
        if not CFG.get("preview_ativo", True):
            return
        p = previa
        self.previa_w.ajustar(*dimensoes_previa(p.get("aspect") or 16 / 9))
        idade = (time.time() - p["t"]) if p["t"] else None

        if p["erro"] or p["img"] is None or (idade is not None and idade > 5):
            # sem imagem válida: mostra um quadro escuro e explica o motivo
            if self._tem_quadro or self.previa_w.img is not None:
                self.previa_w.definir(None, "Aguardando imagem do OBS...")
                self._tem_quadro = False
            if p["erro"]:
                self.lbl_info.setText(f"Sem imagem: {p['erro']}")
                self.lbl_info.setStyleSheet(f"color:{COR_RUIM}; font-size:12px;")
            elif p["img"] is None:
                self.lbl_info.setText("Aguardando imagem do OBS...")
                self.lbl_info.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")
            else:
                self.lbl_info.setText("A imagem parou de atualizar.")
                self.lbl_info.setStyleSheet(f"color:{COR_AVISO}; font-size:12px;")
        else:
            if p["n"] != self._ultimo_n or not self._tem_quadro:
                self.previa_w.definir(p["img"])
                self._ultimo_n = p["n"]
                self._tem_quadro = True
            self.lbl_info.setText(f"Cena: {p['cena']}  •  {int(CFG['preview_fps'])} img/s")
            self.lbl_info.setStyleSheet(f"color:{TEXTO_SUAVE}; font-size:12px;")

    # -- configurações
    def abrir_config(self):
        if self.janela_cfg is not None:
            try:
                self.janela_cfg.raise_()
                self.janela_cfg.activateWindow()
                return
            except RuntimeError:
                self.janela_cfg = None  # a janela já foi fechada
        self.janela_cfg = Configuracoes(self)
        self.janela_cfg.show()
        barra_escura(self.janela_cfg)

    def aplicar_config(self):
        # limpa o chat antigo e reinicia a conexão com os novos dados
        try:
            while True:
                chat_fila.get_nowait()
        except queue.Empty:
            pass
        self.chat.clear()
        self.chat.document().setMaximumBlockCount(int(CFG["max_linhas_chat"]))
        try:
            while True:
                eventos_fila.get_nowait()
        except queue.Empty:
            pass
        self.eventos.clear()
        self.cont_eventos.update(total=0, subs=0, bits=0, raids=0)
        self.nao_lidos = 0
        self._texto_aba_eventos()
        iniciar_chat()
        self.sw_prev.definir(bool(CFG["preview_ativo"]))
        self._tem_quadro = False
        previa.update(img=None, erro="", t=0.0)
        self.previa_w.definir(None, "Aguardando imagem do OBS...")
        self.ajustar_janela()
        self.iniciar_audio()

    # -- status
    def definir(self, chave, texto, cor):
        self.cartoes[chave].definir(texto, cor)

    def atualizar_status(self):
        try:
            self._status_corpo()
        except Exception:
            pass
        try:
            self._twitch_corpo()
        except Exception:
            pass

    def _status_corpo(self):
        e = estado
        problemas = []
        fps_alvo = float(CFG["fps_alvo"] or 60)

        if not e["obs_conectado"]:
            self.pilula.definir("OBS DESCONECTADO", COR_RUIM)
            self.lbl_detalhe.setText("Abra o OBS. Precisa de ajuda? Clique em ⚙ Configurações.")
            for k in self.cartoes:
                self.definir(k, "--", COR_NEUTRA)
        else:
            transmitindo = e["transmitindo"]

            cor_br = COR_OK if e["bitrate_kbps"] > 300 else COR_RUIM
            self.definir("bitrate", f"{e['bitrate_kbps']:.0f} kbps" if transmitindo else "--",
                         cor_br if transmitindo else COR_NEUTRA)
            if transmitindo and e["bitrate_kbps"] <= 300:
                problemas.append("bitrate muito baixo")

            fps_ok = e["fps"] >= fps_alvo * 0.97
            cor_fps = COR_OK if fps_ok else (COR_AVISO if e["fps"] >= fps_alvo * 0.85 else COR_RUIM)
            self.definir("fps", f"{e['fps']:.1f}", cor_fps)
            if cor_fps == COR_RUIM:
                problemas.append("FPS baixo")

            p = e["perdidos_pct"]
            cor_p = COR_OK if p < 1 else (COR_AVISO if p < 5 else COR_RUIM)
            self.definir("perdidos", f"{p:.1f}%", cor_p)
            if cor_p == COR_RUIM:
                problemas.append("muitos frames perdidos (rede)")

            c = e["congestionamento"]
            cor_c = COR_OK if c < 0.3 else (COR_AVISO if c < 0.7 else COR_RUIM)
            self.definir("congest", f"{c * 100:.0f}%", cor_c)
            if cor_c == COR_RUIM:
                problemas.append("rede congestionada")

            cpu = e["cpu"]
            cor_cpu = COR_OK if cpu < 60 else (COR_AVISO if cpu < 85 else COR_RUIM)
            self.definir("cpu", f"{cpu:.0f}%", cor_cpu)
            if cor_cpu == COR_RUIM:
                problemas.append("CPU alta")

            if e["render_perdidos_pct"] >= 2:
                problemas.append("OBS perdendo frames de render (GPU/CPU)")

            self.definir("tempo", e["tempo"] if transmitindo else "--",
                         COR_NEUTRA if not transmitindo else "white")

            if e["reconectando"]:
                self.pilula.definir("RECONECTANDO...", COR_RUIM)
            elif not transmitindo:
                self.pilula.definir("OFFLINE (OBS ok)", COR_NEUTRA)
            elif problemas:
                self.pilula.definir("ATENÇÃO", COR_AVISO if len(problemas) == 1 else COR_RUIM)
            else:
                self.pilula.definir("AO VIVO - TUDO OK", COR_OK, vivo=True)
            self.lbl_detalhe.setText(" | ".join(problemas))

        plat = str(CFG["plataforma"]).lower()
        status = e["chat_status"]
        if status == "conectado":
            cor_ponto = COR_OK
        elif "conectando" in status:
            cor_ponto = COR_AVISO
        else:
            cor_ponto = COR_RUIM
        self.lbl_chat.setText(f'<span style="color:{cor_ponto};">●</span>  {plat}: {html.escape(status)}')

    # -- chat
    def aplicar_fonte(self):
        px = round(CFG["fonte_chat"] * 1.2)
        fonte = QFont(self.chat.font())
        fonte.setPixelSize(px)
        self.chat.document().setDefaultFont(fonte)
        self.eventos.document().setDefaultFont(fonte)

    def mudar_fonte(self, passo):
        CFG["fonte_chat"] = max(12, min(40, CFG["fonte_chat"] + passo))
        self.aplicar_fonte()
        for caixa in (self.chat, self.eventos):
            barra = caixa.verticalScrollBar()
            barra.setValue(barra.maximum())
        salvar_config()  # se a pasta for protegida, vale só até fechar

    def drenar_chat(self):
        try:
            self._chat_corpo()
        except Exception:
            pass
        self.drenar_eventos()

    def _chat_corpo(self):
        novas = []
        try:
            while True:
                novas.append(chat_fila.get_nowait())
        except queue.Empty:
            pass
        if not novas:
            return
        barra = self.chat.verticalScrollBar()
        no_fim = barra.value() >= barra.maximum() - 6  # só rola se já estava embaixo
        for usuario, texto, cor in novas:
            cor_msg = COR_AVISO if "?" in texto else TEXTO
            self.chat.append(
                f'<p style="margin:0 0 5px 0;"><span style="color:{clarear_cor(cor)}; '
                f'font-weight:600;">{html.escape(usuario)}:</span> '
                f'<span style="color:{cor_msg};">{html.escape(texto)}</span></p>')
        if no_fim:
            barra.setValue(barra.maximum())


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "--gerar-icone":  # usado só ao montar o .exe
        os.environ["QT_QPA_PLATFORM"] = "offscreen"
        QApplication(sys.argv[:1])
        salvar_ico(sys.argv[2])
        return

    if sys.platform == "win32":  # faz o ícone aparecer certo na barra de tarefas
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("PainelLive.App")
        except Exception:
            pass
    app = QApplication(sys.argv)
    app.setWindowIcon(icone_app())
    app.setStyle("Fusion")
    app.setStyleSheet(QSS)

    threading.Thread(target=thread_obs, daemon=True).start()
    threading.Thread(target=thread_previa, daemon=True).start()
    threading.Thread(target=thread_api_twitch, daemon=True).start()
    iniciar_chat()

    janela = Painel()
    janela.show()
    barra_escura(janela)
    if getattr(sys, "frozen", False):  # só o .exe se atualiza sozinho
        threading.Thread(target=limpar_versao_antiga, daemon=True).start()
        threading.Thread(target=vigiar_atualizacao, daemon=True).start()
        janela.iniciar_vigia_atualizacao()

    def finalizar():
        motor_audio.parar()
        parar.set()
        api_acordar.set()
        if chat_evt is not None:
            chat_evt.set()

    app.aboutToQuit.connect(finalizar)
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
