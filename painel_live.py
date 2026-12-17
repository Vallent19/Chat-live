"""
Painel leve para monitorar a própria live: saúde do OBS + chat ao vivo
+ prévia reduzida da live ao lado (sem precisar deixar o OBS aberto na tela).

Instalação:
    pip install customtkinter obsws-python pillow
    pip install pytchat        # só se for usar YouTube

No OBS: Ferramentas > Configurações do Servidor WebSocket
        (ative o servidor e defina a porta e a senha).

Uso: rode  python painel_live.py  e clique em "Configurações" no painel.
As opções ficam salvas no arquivo config.json (mesma pasta do programa).
"""

import base64
import hashlib
import io
import json
import logging
import os
import queue
import random
import re
import subprocess
import sys
import threading
import time
import urllib.request
from collections import deque
from tkinter import messagebox

import customtkinter as ctk

try:
    import obsws_python as obs
except ImportError:
    obs = None

try:
    import websocket  # pacote websocket-client (já vem com o obsws-python)
except ImportError:
    websocket = None

try:
    from PIL import Image
except ImportError:
    Image = None

# a biblioteca do OBS imprime erros enormes a cada tentativa de conexão: silencia
logging.getLogger("obsws_python").setLevel(logging.CRITICAL)

# mude este número a cada atualização que quiser publicar (ex.: 1.0.1)
VERSAO = "1.2.1-correcao"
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
}

LARGURA_PAINEL = 460
ALTURA_JANELA = 740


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
}


def validar_config(cfg):
    """Troca valores inválidos do config.json pelos padrões, para nada quebrar."""
    for k, (tipo, mn, mx) in NUMEROS.items():
        try:
            v = tipo(float(cfg[k]))
            cfg[k] = v if mn <= v <= mx else PADRAO[k]
        except Exception:
            cfg[k] = PADRAO[k]
    for k in ("twitch_canal", "youtube_video_id", "obs_host", "obs_senha"):
        cfg[k] = "" if cfg.get(k) is None else str(cfg[k])
    if not cfg["obs_host"].strip():
        cfg["obs_host"] = PADRAO["obs_host"]
    cfg["plataforma"] = "youtube" if str(cfg.get("plataforma")).lower() == "youtube" else "twitch"
    cfg["preview_ativo"] = bool(cfg.get("preview_ativo", True))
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
            if Image is None:
                raise RuntimeError("Instale: pip install pillow")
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
            img = Image.open(io.BytesIO(bruto))
            img.load()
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
                "CAP REQ :twitch.tv/tags",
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


# ------------------------------ CONFIGURAÇÕES (janela) ------------------------------
TAMANHOS = {"Pequeno": 320, "Médio": 480, "Grande": 640}


def nome_tamanho(largura):
    return min(TAMANHOS, key=lambda k: abs(TAMANHOS[k] - int(largura)))


def nome_fps(fps):
    return min(("1", "2", "5"), key=lambda k: abs(int(k) - float(fps)))


class Configuracoes(ctk.CTkToplevel):
    def __init__(self, app):
        super().__init__(app)
        self.app = app
        self.title("Configurações")
        self.geometry("400x760")
        self.resizable(False, False)
        self.transient(app)
        self.after(150, self.focus)

        corpo = ctk.CTkScrollableFrame(self, fg_color="transparent")
        corpo.pack(fill="both", expand=True, padx=8, pady=(8, 0))

        def titulo(txt):
            ctk.CTkLabel(corpo, text=txt, anchor="w",
                         font=ctk.CTkFont(size=14, weight="bold")).pack(fill="x", pady=(12, 2))

        def campo(rotulo, valor, dica=""):
            ctk.CTkLabel(corpo, text=rotulo, anchor="w").pack(fill="x", pady=(6, 0))
            e = ctk.CTkEntry(corpo, placeholder_text=dica)
            e.pack(fill="x")
            e.insert(0, str(valor))
            return e

        # --- Chat
        titulo("Chat")
        ctk.CTkLabel(corpo, text="Plataforma", anchor="w").pack(fill="x")
        self.var_plat = ctk.StringVar(value=str(CFG["plataforma"]).lower())
        ctk.CTkSegmentedButton(corpo, values=["twitch", "youtube"],
                               variable=self.var_plat).pack(fill="x", pady=(2, 0))
        self.e_canal = campo("Canal da Twitch (nome ou link)", CFG["twitch_canal"], "ex: meucanal")
        self.e_yt = campo("Live do YouTube (ID ou link)", CFG["youtube_video_id"], "ex: dQw4w9WgXcQ")

        # --- OBS
        titulo("OBS (WebSocket)")
        ajuda = ctk.CTkFrame(corpo, corner_radius=8)
        ajuda.pack(fill="x", pady=(2, 4))
        ctk.CTkLabel(
            ajuda, wraplength=320, justify="left", anchor="w",
            text="Onde pegar esses dados no OBS:\n\n"
                 "1. Abra o OBS.\n"
                 "2. No menu de cima, clique em Ferramentas > "
                 "Configurações do Servidor WebSocket.\n"
                 "3. Marque \"Ativar servidor WebSocket\".\n"
                 "4. Clique em Aplicar.\n"
                 "5. Clique em \"Mostrar Informações de Conexão\".\n"
                 "6. Copie a Porta e a Senha para os campos abaixo.\n\n"
                 "Endereço: deixe localhost se o OBS está neste computador.\n\n"
                 "FPS: no OBS, vá em Configurações > Vídeo e veja o valor de FPS.",
        ).pack(fill="x", padx=10, pady=8)
        self.e_host = campo("Endereço", CFG["obs_host"], "localhost")
        self.e_porta = campo("Porta", CFG["obs_porta"], "4455")
        self.e_senha = campo("Senha", CFG["obs_senha"])
        self.e_senha.configure(show="*")
        self.var_mostrar = ctk.BooleanVar(value=False)
        ctk.CTkCheckBox(corpo, text="Mostrar senha", variable=self.var_mostrar,
                        command=lambda: self.e_senha.configure(
                            show="" if self.var_mostrar.get() else "*")
                        ).pack(anchor="w", pady=(6, 0))
        self.e_fps = campo("FPS configurado no OBS", CFG["fps_alvo"], "60")

        ctk.CTkButton(corpo, text="Testar conexão com o OBS", command=self.testar,
                      fg_color="#3a3f47", hover_color="#4a505a").pack(fill="x", pady=(14, 2))
        self.lbl_teste = ctk.CTkLabel(corpo, text="", wraplength=340, justify="left")
        self.lbl_teste.pack(fill="x")

        # --- Prévia
        titulo("Prévia da live (ao lado do painel)")
        self.var_prev = ctk.BooleanVar(value=bool(CFG["preview_ativo"]))
        ctk.CTkCheckBox(corpo, text="Mostrar prévia", variable=self.var_prev).pack(anchor="w", pady=(2, 0))
        ctk.CTkLabel(corpo, text="Atualizações por segundo", anchor="w").pack(fill="x", pady=(8, 0))
        self.var_pfps = ctk.StringVar(value=nome_fps(CFG["preview_fps"]))
        ctk.CTkSegmentedButton(corpo, values=["1", "2", "5"],
                               variable=self.var_pfps).pack(fill="x", pady=(2, 0))
        ctk.CTkLabel(corpo, text="Tamanho da imagem", anchor="w").pack(fill="x", pady=(8, 0))
        self.var_ptam = ctk.StringVar(value=nome_tamanho(CFG["preview_largura"]))
        ctk.CTkSegmentedButton(corpo, values=list(TAMANHOS),
                               variable=self.var_ptam).pack(fill="x", pady=(2, 0))
        ctk.CTkLabel(
            corpo, text_color=COR_NEUTRA, wraplength=340, justify="left", anchor="w",
            text="Menos atualizações e tamanho menor deixam o OBS mais leve.",
        ).pack(fill="x", pady=(6, 0))

        # --- Rodapé
        self.lbl_erro = ctk.CTkLabel(self, text="", text_color=COR_RUIM)
        self.lbl_erro.pack(pady=(4, 0))
        rodape = ctk.CTkFrame(self, fg_color="transparent")
        rodape.pack(fill="x", padx=12, pady=(2, 12))
        ctk.CTkButton(rodape, text="Cancelar", fg_color="#3a3f47", hover_color="#4a505a",
                      command=self.destroy).pack(side="left", expand=True, fill="x", padx=(0, 4))
        ctk.CTkButton(rodape, text="Salvar e aplicar",
                      command=self.salvar).pack(side="left", expand=True, fill="x", padx=(4, 0))

    def _ler_obs(self):
        host = self.e_host.get().strip() or "localhost"
        porta = int(self.e_porta.get().strip() or 4455)
        return host, porta, self.e_senha.get()

    def testar(self):
        self.lbl_teste.configure(text="Testando...", text_color=COR_NEUTRA)
        self.update_idletasks()
        try:
            if obs is None:
                raise RuntimeError("biblioteca obsws-python não instalada")
            host, porta, senha = self._ler_obs()
            c = obs.ReqClient(host=host, port=porta, password=senha, timeout=3)
            versao = getattr(c.get_version(), "obs_version", "?")
            try:
                c.disconnect()
            except Exception:
                pass
            self.lbl_teste.configure(text=f"Conectado ao OBS {versao}", text_color=COR_OK)
        except ValueError:
            self.lbl_teste.configure(text="A porta precisa ser um número.", text_color=COR_RUIM)
        except Exception as e:
            self.lbl_teste.configure(
                text=f"Não conectou. Confira se o OBS está aberto, o WebSocket ativado, "
                     f"a porta e a senha. ({str(e)[:60]})",
                text_color=COR_RUIM,
            )

    def salvar(self):
        try:
            host, porta, senha = self._ler_obs()
            fps = float(self.e_fps.get().strip().replace(",", ".") or 60)
        except ValueError:
            self.lbl_erro.configure(text="Porta e FPS precisam ser números.")
            return
        if not 1 <= porta <= 65535:
            self.lbl_erro.configure(text="Porta inválida (use um número de 1 a 65535).")
            return
        if fps <= 0:
            self.lbl_erro.configure(text="O FPS precisa ser maior que zero.")
            return
        CFG.update({
            "plataforma": self.var_plat.get(),
            "twitch_canal": limpar_canal_twitch(self.e_canal.get()),
            "youtube_video_id": limpar_video_youtube(self.e_yt.get()),
            "obs_host": host,
            "obs_porta": porta,
            "obs_senha": senha,
            "fps_alvo": fps,
            "preview_ativo": bool(self.var_prev.get()),
            "preview_fps": int(self.var_pfps.get()),
            "preview_largura": TAMANHOS[self.var_ptam.get()],
        })
        validar_config(CFG)
        salvou = salvar_config()
        self.app.aplicar_config()
        if not salvou:
            self.lbl_erro.configure(
                text="Aplicado, mas não deu para gravar o config.json. Vale só até fechar.")
            return
        self.destroy()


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


# ------------------------------ INTERFACE ------------------------------
# tema de Natal
VERMELHO, VERMELHO_ESC = "#b3202a", "#861820"
VERDE, DOURADO = "#1e7a46", "#f2c14e"
FUNDO, PAINEL_VERDE, CAIXA = "#0f2418", "#17382a", "#0a1a11"


def aplicar_tema_natal():
    cores = {
        "CTk": {"fg_color": FUNDO},
        "CTkToplevel": {"fg_color": FUNDO},
        "CTkFrame": {"fg_color": PAINEL_VERDE, "top_fg_color": PAINEL_VERDE},
        "CTkButton": {"fg_color": VERMELHO, "hover_color": VERMELHO_ESC, "text_color": "#ffffff"},
        "CTkSwitch": {"progress_color": VERMELHO},
        "CTkCheckBox": {"fg_color": VERMELHO, "hover_color": VERMELHO_ESC},
        "CTkEntry": {"fg_color": CAIXA, "border_color": VERDE},
        "CTkTextbox": {"fg_color": CAIXA},
        "CTkSegmentedButton": {"selected_color": VERMELHO, "selected_hover_color": VERMELHO_ESC},
        "CTkOptionMenu": {"fg_color": VERDE, "button_color": VERMELHO, "button_hover_color": VERMELHO_ESC},
    }
    for widget, valores in cores.items():
        for chave, cor in valores.items():
            ctk.ThemeManager.theme[widget][chave] = [cor, cor]


class EnfeiteNatal(ctk.CTkCanvas):
    """Faixa com pisca-pisca no alto do painel."""
    CORES = ("#ff4d4d", "#f2c14e", "#4dd2ff", "#5dff7a")

    def __init__(self, pai):
        super().__init__(pai, height=42, width=10, bg=FUNDO, highlightthickness=0)
        self.passo = 0
        self.bind("<Configure>", lambda e: self.desenhar())
        self.piscar()

    def desenhar(self):
        self.delete("all")
        larg = self.winfo_width()
        for i, x in enumerate(range(12, larg, 28)):
            self.create_line(x - 28, 4, x, 8, fill=VERDE, width=2)
            cor = self.CORES[(i + self.passo) % len(self.CORES)]
            self.create_oval(x - 4, 7, x + 4, 17, fill=cor, outline="")
        self.create_text(larg // 2, 30, text="❄  Boas Festas  ❄", fill=DOURADO,
                         font=("Segoe UI", 13, "bold"))

    def piscar(self):
        self.passo += 1
        self.desenhar()
        self.after(700, self.piscar)


class Painel(ctk.CTk):
    def __init__(self):
        ctk.set_appearance_mode("dark")
        aplicar_tema_natal()
        super().__init__()
        self.title(f"Painel da Live {VERSAO}")
        self.janela_cfg = None
        self._ultimo_n = 0
        self._img_ref = None
        self._tem_quadro = False
        self._placeholder = {}

        # ===== coluna da esquerda: métricas + chat =====
        self.esq = ctk.CTkFrame(self, fg_color="transparent", width=LARGURA_PAINEL)
        self.esq.pack(side="left", fill="both", expand=True)
        esq = self.esq

        EnfeiteNatal(esq).pack(fill="x", padx=10, pady=(6, 0))

        # balão de atualização: só aparece quando existe versão nova
        self.balao = ctk.CTkButton(
            esq, height=46, corner_radius=22, fg_color=DOURADO, hover_color="#ffd978",
            text_color="#3a1500", text_color_disabled="#3a1500",
            font=ctk.CTkFont(size=15, weight="bold"), command=self.atualizar_agora)

        topo = ctk.CTkFrame(esq, fg_color="transparent")
        self.topo = topo
        topo.pack(fill="x", padx=10, pady=(10, 4))
        self.lbl_geral = ctk.CTkLabel(
            topo, text="OFFLINE", font=ctk.CTkFont(size=22, weight="bold"),
            fg_color=COR_NEUTRA, corner_radius=8, height=44,
        )
        self.lbl_geral.pack(side="left", fill="x", expand=True)
        ctk.CTkButton(topo, text="⚙ Configurações", width=130, height=44,
                      command=self.abrir_config).pack(side="left", padx=(8, 0))

        self.lbl_detalhe = ctk.CTkLabel(esq, text="", text_color=COR_NEUTRA)
        self.lbl_detalhe.pack(pady=(0, 6))

        grade = ctk.CTkFrame(esq, fg_color="transparent")
        grade.pack(fill="x", padx=6)
        grade.columnconfigure((0, 1, 2), weight=1)
        self.cartoes = {}
        nomes = [
            ("bitrate", "Bitrate"), ("fps", "FPS"), ("perdidos", "Perdidos (30 s)"),
            ("congest", "Congestão"), ("cpu", "CPU OBS"), ("tempo", "Tempo no ar"),
        ]
        for i, (chave, nome) in enumerate(nomes):
            quadro = ctk.CTkFrame(grade, corner_radius=8)
            quadro.grid(row=i // 3, column=i % 3, padx=4, pady=4, sticky="nsew")
            ctk.CTkLabel(quadro, text=nome, font=ctk.CTkFont(size=11),
                         text_color=COR_NEUTRA).pack(pady=(6, 0))
            valor = ctk.CTkLabel(quadro, text="--", font=ctk.CTkFont(size=18, weight="bold"))
            valor.pack(pady=(0, 6))
            self.cartoes[chave] = valor

        barra_chat = ctk.CTkFrame(esq, fg_color="transparent")
        barra_chat.pack(fill="x", padx=10, pady=(10, 0))
        # botões primeiro, para continuarem visíveis em janela estreita
        ctk.CTkButton(barra_chat, text="A+", width=44, font=ctk.CTkFont(size=18, weight="bold"),
                      command=lambda: self.mudar_fonte(2)).pack(side="right")
        ctk.CTkButton(barra_chat, text="A−", width=44, font=ctk.CTkFont(size=14, weight="bold"),
                      command=lambda: self.mudar_fonte(-2)).pack(side="right", padx=(0, 6))
        self.lbl_chat = ctk.CTkLabel(barra_chat, text="Chat", anchor="w",
                                     font=ctk.CTkFont(size=13, weight="bold"))
        self.lbl_chat.pack(side="left", fill="x", expand=True, padx=2)
        self.fonte_chat = ctk.CTkFont(size=CFG["fonte_chat"])
        self.chat = ctk.CTkTextbox(esq, wrap="word", font=self.fonte_chat)
        self.chat.pack(fill="both", expand=True, padx=10, pady=(2, 6))
        self.chat.tag_config("pergunta", foreground=COR_AVISO)
        self.chat.configure(state="disabled")

        rodape = ctk.CTkFrame(esq, fg_color="transparent")
        rodape.pack(pady=(0, 10))
        self.var_top = ctk.BooleanVar(value=False)
        ctk.CTkSwitch(rodape, text="Sempre no topo", variable=self.var_top,
                      command=lambda: self.attributes("-topmost", self.var_top.get())
                      ).pack(side="left", padx=8)
        self.var_prev = ctk.BooleanVar(value=bool(CFG["preview_ativo"]))
        ctk.CTkSwitch(rodape, text="Mostrar prévia", variable=self.var_prev,
                      command=self.alternar_previa).pack(side="left", padx=8)

        # ===== coluna da direita: prévia da live =====
        self.dir = ctk.CTkFrame(self, corner_radius=10)
        ctk.CTkLabel(self.dir, text="Prévia da live (OBS)", anchor="w",
                     font=ctk.CTkFont(size=13, weight="bold")).pack(fill="x", padx=12, pady=(12, 6))
        self.lbl_img = ctk.CTkLabel(self.dir, text="")
        self.lbl_img.pack(padx=10)
        self.lbl_info = ctk.CTkLabel(self.dir, text="", anchor="w", justify="left", wraplength=300)
        self.lbl_info.pack(fill="x", padx=12, pady=(8, 0))
        ctk.CTkLabel(
            self.dir, anchor="w", justify="left", text_color=COR_NEUTRA, wraplength=300,
            text="Imagem reduzida, só para conferir. Vem direto do OBS: sem som e sem o "
                 "atraso que os espectadores veem.",
        ).pack(fill="x", padx=12, pady=(6, 12))

        self.ajustar_janela()
        self.atualizar_status()
        self.atualizar_previa()
        self.drenar_chat()

        # Primeira vez (nada configurado): abre as configurações sozinho
        precisa = (not limpar_canal_twitch(CFG["twitch_canal"])
                   and not limpar_video_youtube(CFG["youtube_video_id"]))
        if precisa:
            self.after(400, self.abrir_config)

    # -- atualização
    def verificar_atualizacao(self):
        info = atualizacao["nova"]
        if info is not None and not self.balao.winfo_manager():
            self.balao.configure(text=f"🎁 Nova versão {info['versao']}! Clique para atualizar")
            self.balao.pack(fill="x", padx=10, pady=(6, 0), before=self.topo)
        self.after(1000, self.verificar_atualizacao)

    def atualizar_agora(self):
        self.balao.configure(text="Baixando atualização, aguarde...", state="disabled")
        atualizacao["status"] = ""
        threading.Thread(target=baixar_atualizacao, args=(atualizacao["nova"],), daemon=True).start()
        self.after(500, self.acompanhar_atualizacao)

    def acompanhar_atualizacao(self):
        if atualizacao["pronta"]:
            # faz o novo .exe iniciar do zero, sem herdar os arquivos temporários deste
            ambiente = dict(os.environ, PYINSTALLER_RESET_ENVIRONMENT="1")
            try:
                subprocess.Popen([sys.executable], env=ambiente, close_fds=True)
            except Exception:
                messagebox.showinfo("Atualizado", "Abra o programa novamente.")
            self.destroy()
        elif atualizacao["status"]:
            messagebox.showerror("Não foi possível atualizar", atualizacao["status"])
            self.balao.configure(text="🎁 Tentar atualizar de novo", state="normal")
        else:
            self.after(500, self.acompanhar_atualizacao)

    # -- janela / prévia
    def largura_previa(self):
        return int(CFG["preview_largura"])

    def ajustar_janela(self):
        if CFG.get("preview_ativo", True):
            lp = self.largura_previa()
            self.dir.configure(width=lp + 24)
            self.dir.pack(side="left", fill="y", padx=(0, 10), pady=10)
            self.dir.pack_propagate(False)
            largura = LARGURA_PAINEL + lp + 44
            self.wraplength_info(lp)
        else:
            self.dir.pack_forget()
            largura = LARGURA_PAINEL
        self.geometry(f"{largura}x{ALTURA_JANELA}")
        self.minsize(largura, 560)

    def wraplength_info(self, lp):
        self.lbl_info.configure(wraplength=lp - 10)

    def alternar_previa(self):
        CFG["preview_ativo"] = bool(self.var_prev.get())
        salvar_config()
        self._tem_quadro = False
        self._img_ref = None
        previa.update(img=None, erro="", t=0.0)
        self.ajustar_janela()

    def quadro_vazio(self):
        larg, alt = dimensoes_previa(previa.get("aspect") or 16 / 9)
        chave = (larg, alt)
        if chave not in self._placeholder and Image is not None:
            img = Image.new("RGB", (larg, alt), "#1d1e21")
            self._placeholder[chave] = ctk.CTkImage(light_image=img, dark_image=img, size=(larg, alt))
        return self._placeholder.get(chave)

    def atualizar_previa(self):
        try:
            self._previa_corpo()
        except Exception:
            pass
        self.after(200, self.atualizar_previa)

    def _previa_corpo(self):
        if CFG.get("preview_ativo", True):
            p = previa
            agora = time.time()
            idade = (agora - p["t"]) if p["t"] else None

            if p["erro"] or p["img"] is None or (idade is not None and idade > 5):
                # sem imagem válida: mostra um quadro escuro e explica o motivo
                if self._tem_quadro or self._img_ref is None:
                    vazio = self.quadro_vazio()
                    if vazio is not None:
                        self._img_ref = vazio
                        self.lbl_img.configure(image=vazio)
                    self._tem_quadro = False
                if p["erro"]:
                    self.lbl_info.configure(text=f"Sem imagem: {p['erro']}", text_color=COR_RUIM)
                elif p["img"] is None:
                    self.lbl_info.configure(text="Aguardando imagem do OBS...", text_color=COR_NEUTRA)
                else:
                    self.lbl_info.configure(text="A imagem parou de atualizar.", text_color=COR_AVISO)
            else:
                if p["n"] != self._ultimo_n or not self._tem_quadro:
                    img = p["img"]
                    ci = ctk.CTkImage(light_image=img, dark_image=img, size=(img.width, img.height))
                    self._img_ref = ci
                    self.lbl_img.configure(image=ci)
                    self._ultimo_n = p["n"]
                    self._tem_quadro = True
                self.lbl_info.configure(
                    text=f"Cena: {p['cena']}  •  {int(CFG['preview_fps'])} img/s",
                    text_color=COR_NEUTRA,
                )

    # -- configurações
    def abrir_config(self):
        if self.janela_cfg is not None and self.janela_cfg.winfo_exists():
            self.janela_cfg.focus()
            return
        self.janela_cfg = Configuracoes(self)

    def aplicar_config(self):
        # limpa o chat antigo e reinicia a conexão com os novos dados
        try:
            while True:
                chat_fila.get_nowait()
        except queue.Empty:
            pass
        self.chat.configure(state="normal")
        self.chat.delete("1.0", "end")
        self.chat.configure(state="disabled")
        iniciar_chat()
        self.var_prev.set(bool(CFG["preview_ativo"]))
        self._tem_quadro = False
        self._img_ref = None
        self._placeholder.clear()
        previa.update(img=None, erro="", t=0.0)
        self.ajustar_janela()

    # -- helpers
    def definir(self, chave, texto, cor):
        self.cartoes[chave].configure(text=texto, text_color=cor)

    def atualizar_status(self):
        try:
            self._status_corpo()
        except Exception:
            pass
        self.after(1000, self.atualizar_status)

    def _status_corpo(self):
        e = estado
        problemas = []
        fps_alvo = float(CFG["fps_alvo"] or 60)

        if not e["obs_conectado"]:
            self.lbl_geral.configure(text="OBS DESCONECTADO", fg_color=COR_RUIM)
            self.lbl_detalhe.configure(text="Abra o OBS. Precisa de ajuda? Clique em ⚙ Configurações.")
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
                self.lbl_geral.configure(text="RECONECTANDO...", fg_color=COR_RUIM)
            elif not transmitindo:
                self.lbl_geral.configure(text="OFFLINE (OBS ok)", fg_color=COR_NEUTRA)
            elif problemas:
                self.lbl_geral.configure(text="ATENÇÃO",
                                         fg_color=COR_AVISO if len(problemas) == 1 else COR_RUIM)
            else:
                self.lbl_geral.configure(text="AO VIVO - TUDO OK", fg_color=COR_OK)
            self.lbl_detalhe.configure(text=" | ".join(problemas))

        plat = str(CFG["plataforma"]).lower()
        self.lbl_chat.configure(text=f"Chat ({plat}: {e['chat_status']})")

    def mudar_fonte(self, passo):
        CFG["fonte_chat"] = max(12, min(40, CFG["fonte_chat"] + passo))
        self.fonte_chat.configure(size=CFG["fonte_chat"])
        self.chat.see("end")
        try:
            salvar_config()
        except OSError:
            pass  # pasta sem permissão: vale só até fechar

    def drenar_chat(self):
        try:
            self._chat_corpo()
        except Exception:
            pass
        self.after(200, self.drenar_chat)

    def _chat_corpo(self):
        novas = []
        try:
            while True:
                novas.append(chat_fila.get_nowait())
        except queue.Empty:
            pass

        if novas:
            limite = int(CFG["max_linhas_chat"])
            self.chat.configure(state="normal")
            for usuario, texto, cor in novas:
                tag_user = f"u_{cor}" if cor else "u_padrao"
                self.chat.tag_config(tag_user, foreground=clarear_cor(cor))
                self.chat.insert("end", f"{usuario}: ", tag_user)
                self.chat.insert("end", texto + "\n", "pergunta" if "?" in texto else ())
            linhas = int(self.chat.index("end-1c").split(".")[0])
            if linhas > limite:
                self.chat.delete("1.0", f"{linhas - limite}.0")
            self.chat.configure(state="disabled")
            self.chat.see("end")


def main():
    threading.Thread(target=thread_obs, daemon=True).start()
    threading.Thread(target=thread_previa, daemon=True).start()
    iniciar_chat()

    app = Painel()
    if getattr(sys, "frozen", False):  # só o .exe se atualiza sozinho
        threading.Thread(target=limpar_versao_antiga, daemon=True).start()
        threading.Thread(target=vigiar_atualizacao, daemon=True).start()
        app.after(1000, app.verificar_atualizacao)
    try:
        app.mainloop()
    finally:
        parar.set()
        if chat_evt is not None:
            chat_evt.set()


if __name__ == "__main__":
    main()
