#!/usr/bin/env python3
"""
yt-dlp 快速下載器 (GUI 版)
單一 Python 檔案，可直接用 PyInstaller 打包成 .exe：
pyinstaller -F --onefile --noconsole --hidden-import openpyxl --name yt-dlp_快速下載器 yt_dlp_gui.py

需求檔案（放在同一資料夾，缺少時程式會自動偵測並可一鍵下載）：
yt-dlp.exe / yt-dlp
ffmpeg.exe / ffmpeg
deno.exe（yt-dlp 內部會自動呼叫，用於解決 YouTube JS 驗證，需自行準備）
cookies.txt（可選，若選擇「使用 cookies 檔案」模式時使用）

設定記憶：
Cookies 來源設定、輸出格式、音訊格式、儲存目錄、內嵌縮圖，
都會自動存到同資料夾的 gui_settings.json，
下次開啟時自動套用上次的選擇，不需要每次重新設定。
"""

import subprocess
import sys
import os
import atexit
import platform
import re
import json
import shutil
import threading
import signal
import glob
import unicodedata
import random
import time
import queue
import zipfile
import urllib.request
import math
import tempfile
from pathlib import Path
from collections import Counter

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, scrolledtext

try:
    # 拖曳檔案（選用套件）：pip install tkinterdnd2；打包時 --collect-all tkinterdnd2。沒有安裝時只是不能拖曳。
    from tkinterdnd2 import DND_FILES, TkinterDnD
    HAS_DND = True
except Exception:
    DND_FILES = TkinterDnD = None
    HAS_DND = False

try:
    import openpyxl
    from openpyxl.styles import Font, PatternFill
    HAS_OPENPYXL = True
except ImportError:
    HAS_OPENPYXL = False

if getattr(sys, 'frozen', False):
    BASE_DIR = Path(sys.executable).parent
else:
    BASE_DIR = Path(__file__).resolve().parent

APP_VERSION = "20261226"

YTDLP_NAME = "yt-dlp.exe" if platform.system() == "Windows" else "yt-dlp"
FFMPEG_NAME = "ffmpeg.exe" if platform.system() == "Windows" else "ffmpeg"
FFPROBE_NAME = "ffprobe.exe" if platform.system() == "Windows" else "ffprobe"
DENO_NAME = "deno.exe" if platform.system() == "Windows" else "deno"
YTDLP_BIN = str((BASE_DIR / YTDLP_NAME).resolve())
FFMPEG_BIN = str((BASE_DIR / FFMPEG_NAME).resolve())
FFPROBE_BIN = str((BASE_DIR / FFPROBE_NAME).resolve())
DENO_BIN = str((BASE_DIR / DENO_NAME).resolve())
COOKIES_FILE = str((BASE_DIR / "cookies.txt").resolve())
DEFAULT_DOWNLOAD_DIR = BASE_DIR / "downloads"
# 程式資料集中放在主程式旁的 yt-dlp_easydownloader_data\：
#   settings\  程式設定（gui_settings.json）
#   records\   各清單的紀錄檔（records\清單名稱\：下載紀錄、無聊天室紀錄、失敗清單、漏抓排查報告、影片清單.json）
DATA_DIR = BASE_DIR / "yt-dlp_easydownloader_data"
SETTINGS_DIR = DATA_DIR / "settings"
RECORDS_DIR = DATA_DIR / "records"
SETTINGS_FILE = SETTINGS_DIR / "gui_settings.json"
LEGACY_SETTINGS_FILE = BASE_DIR / "gui_settings.json"      # 舊版位置，啟動時自動搬到 settings\

YOUTUBE_EXTRACTOR_ARGS = [
    "--extractor-args", "youtube:player_client=default,web_safari;player_js_version=actual"
]
SUPPORTED_BROWSERS = ["chrome", "firefox", "edge", "brave", "opera", "vivaldi", "chromium", "safari", "whale"]
VIDEO_FORMAT_OPTIONS = ["自動（依編碼組合）", "MP4", "MKV", "原始格式"]
VIDEO_FORMAT_MAP = {"自動（依編碼組合）": "auto", "原始格式": "original", "MP4": "mp4", "MKV": "mkv"}
VIDEO_FORMAT_MAP_REV = {v: k for k, v in VIDEO_FORMAT_MAP.items()}
AUDIO_FORMAT_OPTIONS = ["mp3", "m4a", "aac", "flac", "opus", "wav", "best"]
DEFAULT_SUB_LANGS = "all,-live_chat"     # 內嵌字幕語言；排除聊天室（聊天室另外下載成 JSON）
CONCURRENT_FRAGMENT_MAX = 16

YTDLP_DOWNLOAD_URL = "https://github.com/yt-dlp/yt-dlp/releases/latest/download/yt-dlp.exe"
FFMPEG_DOWNLOAD_URL = "https://github.com/BtbN/FFmpeg-Builds/releases/latest/download/ffmpeg-master-latest-win64-gpl.zip"
DENO_DOWNLOAD_URL = "https://github.com/denoland/deno/releases/latest/download/deno-x86_64-pc-windows-msvc.zip"
# 下載來源由左到右依序嘗試：空字串 "" 代表 GitHub 官方直連（優先），其餘為公益加速鏡像（備援）。
GITHUB_MIRROR_PREFIXES = ["", "https://ghfast.top/", "https://gh-proxy.org/", "https://ghproxy.net/", "https://gh.h233.eu.org/", "https://cdn.gh-proxy.org/"]
# 官方發布的 SHA-256 雜湊檔：下載後比對，不符就不採用（避免鏡像被竄改或檔案損毀）
YTDLP_SUMS_URL = "https://github.com/yt-dlp/yt-dlp/releases/latest/download/SHA2-256SUMS"
FFMPEG_SUMS_URL = "https://github.com/BtbN/FFmpeg-Builds/releases/latest/download/checksums.sha256"
DENO_SUMS_URL = "https://github.com/denoland/deno/releases/latest/download/deno-x86_64-pc-windows-msvc.zip.sha256sum"

_AUTH_KEYWORDS = [
    "video unavailable", "this video is not available",
    "sign in to confirm your age", "sign in to confirm", "this video is available to this channel's members",
    "members-only", "members only", "join this channel", "this video requires payment",
    "requires authentication", "http error 403", "private video", "this video is private",
    "video is members-only", "age-restricted", "age restricted", "confirm you're not a bot",
    "confirm you are not a bot"
]

def _normalize_error_text(text):
    return (text or "").lower().replace("\u2019", "'").replace("\u2018", "'")

def _is_auth_error(text):
    """需要改用 cookies 測試的錯誤（含 Video unavailable：有時只是未登入時被隱藏）。"""
    low = _normalize_error_text(text)
    return any(k in low for k in _AUTH_KEYWORDS) or is_bot_check_error(text)

def is_bot_check_error(text):
    """YouTube 要求登入驗證：Sign in to confirm you're not a bot。"""
    low = _normalize_error_text(text)
    return "not a bot" in low or "sign in to confirm you" in low

def is_unavailable_error(text):
    low = _normalize_error_text(text)
    return "video unavailable" in low or "this video is not available" in low

def is_login_required_error(text):
    """登入/權限類錯誤；重試不會改變結果（排除可能只是暫時性的 HTTP 403 與 Video unavailable）。"""
    low = _normalize_error_text(text)
    skip = ("http error 403", "video unavailable", "this video is not available")
    return is_bot_check_error(text) or any(k in low for k in _AUTH_KEYWORDS if k not in skip)

def sanitize_path_component(name):
    name = re.sub(r'[\\/:*?"<>|]', '_', name)
    while name.endswith('.'):
        name = name[:-1] + '#'
    return name.rstrip() or "_"

def has_ytdlp(): return Path(YTDLP_BIN).is_file()
def has_ffmpeg(): return Path(FFMPEG_BIN).is_file()
def has_ffprobe(): return Path(FFPROBE_BIN).is_file()
def has_deno(): return Path(DENO_BIN).is_file()
def ensure_dir(path): Path(path).mkdir(parents=True, exist_ok=True)

def get_unique_output_path(directory, base_name, extension):
    candidate = Path(directory) / f"{base_name}{extension}"
    index = 1
    while candidate.exists():
        candidate = Path(directory) / f"{base_name} ({index}){extension}"
        index += 1
    return candidate

def _to_float(value):
    """ffprobe 的數值可能是 'N/A' 或缺漏，統一轉成 float，失敗回傳 0。"""
    try:
        return float(value)
    except (TypeError, ValueError):
        return 0.0


def probe_duration_from_packets(input_path):
    """APNG 等格式沒有容器 / 串流時長，改用每個封包的時間戳與長度推算。
    回傳 (時長秒數, 封包數)；失敗回傳 (0.0, 0)。"""
    try:
        r = subprocess.run([FFPROBE_BIN, "-v", "error", "-select_streams", "v:0", "-show_entries", "packet=pts_time,duration_time",
                            "-of", "csv=p=0", str(input_path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=90, **_no_window_kwargs())
        end, count = 0.0, 0
        for line in (r.stdout or "").splitlines():
            parts = line.strip().split(",")
            if len(parts) < 2 or not parts[0]:
                continue
            pts, dur = _to_float(parts[0]), _to_float(parts[1])
            end = max(end, pts + dur)
            count += 1
        return end, count
    except Exception:
        return 0.0, 0


_STATIC_IMAGE_FORMATS = ("png_pipe", "jpeg_pipe", "bmp_pipe", "webp_pipe", "image2", "tiff_pipe")


def probe_media_info(input_path):
    """使用 ffprobe 讀取時長、檔案大小、解析度與來源位元率。
    動態 PNG（APNG）沒有容器時長，會改由封包時間推算；靜態圖片則標記 is_static。"""
    cmd = [
        FFPROBE_BIN,
        "-v", "error",
        "-show_entries", "format=duration,size,bit_rate,format_name:stream=codec_type,codec_name,width,height,bit_rate,duration",
        "-of", "json",
        str(input_path),
    ]
    result = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=45, **_no_window_kwargs())
    if result.returncode != 0:
        raise RuntimeError(result.stderr.strip() or "ffprobe 無法讀取影片資訊")
    data = json.loads(result.stdout)
    fmt = data.get("format", {})
    streams = data.get("streams", [])
    video_stream = next((x for x in streams if x.get("codec_type") == "video"), {})
    audio_stream = next((x for x in streams if x.get("codec_type") == "audio"), {})
    duration = _to_float(fmt.get("duration")) or _to_float(video_stream.get("duration")) or _to_float(audio_stream.get("duration"))
    is_static = False
    if duration <= 0 and video_stream:
        if str(fmt.get("format_name", "")).split(",")[0] in _STATIC_IMAGE_FORMATS:
            is_static = True
        else:
            duration, packet_count = probe_duration_from_packets(input_path)
            if packet_count <= 1:
                duration, is_static = 0.0, True
    size_bytes = int(_to_float(fmt.get("size")) or Path(input_path).stat().st_size)
    bitrate_kbps = int(_to_float(fmt.get("bit_rate")) / 1000)
    if not bitrate_kbps and duration > 0:
        bitrate_kbps = int(size_bytes * 8 / 1000 / duration)
    return {
        "duration": duration,
        "is_static": is_static,
        "size_bytes": size_bytes,
        "width": int(video_stream.get("width") or 0),
        "height": int(video_stream.get("height") or 0),
        "video_codec": video_stream.get("codec_name") or "unknown",
        "audio_codec": audio_stream.get("codec_name") or "unknown",
        "total_bitrate_kbps": bitrate_kbps,
    }


def human_size(num_bytes):
    return f"{num_bytes / (1024 * 1024):.1f} MiB"


SIZE_UNITS = {"KB": 1_000, "MB": 1_000_000, "GB": 1_000_000_000}    # 十進位：1 MB = 1,000,000 位元組


def format_si_size(num_bytes):
    num_bytes = float(num_bytes or 0)
    if num_bytes >= 1_000_000_000:
        return f"{num_bytes / 1_000_000_000:.2f} GB"
    if num_bytes >= 1_000_000:
        return f"{num_bytes / 1_000_000:.1f} MB"
    return f"{num_bytes / 1_000:.0f} KB"


_AUTO_HEIGHT_TIERS = [(1080, 1500), (720, 800), (480, 400), (360, 200), (240, 100), (144, 0)]


def choose_auto_height(short_side, video_kbps):
    """依可用影片位元率挑選解析度（以較短邊計）；不會放大到超過原始解析度。"""
    if not short_side:
        return 0
    for tier, minimum_kbps in _AUTO_HEIGHT_TIERS:
        if video_kbps >= minimum_kbps and tier <= short_side:
            return tier
    return short_side


def build_scale_args(target_short_side, width, height):
    """依較短邊縮放（橫式 / 直式都符合一般對 480p 的認知）；不放大。"""
    if not target_short_side or not width or not height or target_short_side >= min(width, height):
        return []
    if height > width:
        return ["-vf", f"scale={target_short_side}:-2"]
    return ["-vf", f"scale=-2:{target_short_side}"]


def parse_time_ms(text):
    """解析 `時:分:秒.毫秒`、`分:秒.毫秒`、`秒.毫秒`、純秒數；毫秒最多 3 位。回傳毫秒整數，格式不符回傳 None。"""
    text = (text or "").strip()
    if not text:
        return None
    head, dot, frac = text.partition(".")
    parts = head.split(":")
    if not 1 <= len(parts) <= 3 or any((not p.isdigit()) for p in parts):
        return None
    if dot and not (frac.isdigit() and 1 <= len(frac) <= 3):
        return None
    nums = [int(p) for p in parts]
    if len(nums) >= 2 and nums[-1] >= 60:
        return None
    if len(nums) == 3 and nums[1] >= 60:
        return None
    seconds = nums[-1]
    minutes = nums[-2] if len(nums) >= 2 else 0
    hours = nums[-3] if len(nums) == 3 else 0
    millis = int(frac.ljust(3, "0")) if frac else 0
    return ((hours * 60 + minutes) * 60 + seconds) * 1000 + millis


def format_time_ms(ms):
    ms = max(0, int(ms))
    hours, rest = divmod(ms, 3_600_000)
    minutes, rest = divmod(rest, 60_000)
    seconds, millis = divmod(rest, 1000)
    return f"{hours}:{minutes:02d}:{seconds:02d}.{millis:03d}"



# ───────── 影片合成：影片連接 / 影片＋音訊合併 ─────────
MERGE_FORMATS = ["mp4", "mkv", "mov", "webm"]
MERGE_MAX_AUDIO = 8
_MP4_VIDEO_OK = ("h264", "hevc", "av1", "mpeg4", "mpeg2video")
_WEBM_VIDEO_OK = ("vp8", "vp9", "av1")
_MP4_AUDIO_OK = ("aac", "mp3", "ac3", "eac3", "alac", "opus")
_WEBM_AUDIO_OK = ("opus", "vorbis")


def _parse_rate(text):
    try:
        num, _, den = str(text).partition("/")
        value = float(num) / float(den or 1)
        return round(value, 3) if value > 0 else 0.0
    except (TypeError, ValueError, ZeroDivisionError):
        return 0.0


def probe_streams_detail(path):
    """讀取合成所需的串流細節：編碼、解析度、幀率、像素格式、取樣率、聲道、時長。"""
    r = subprocess.run([FFPROBE_BIN, "-v", "error", "-show_entries",
                        "stream=codec_type,codec_name,profile,width,height,pix_fmt,avg_frame_rate,r_frame_rate,sample_rate,channels,duration:format=duration",
                        "-of", "json", str(path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                       timeout=45, env=_child_env(), **_no_window_kwargs())
    if r.returncode != 0:
        raise RuntimeError(r.stderr.strip() or "ffprobe 無法讀取檔案")
    data = json.loads(r.stdout)
    streams = data.get("streams", [])
    v = next((x for x in streams if x.get("codec_type") == "video"), None)
    a = next((x for x in streams if x.get("codec_type") == "audio"), None)
    duration = _to_float((data.get("format") or {}).get("duration")) or _to_float((v or {}).get("duration")) or _to_float((a or {}).get("duration"))
    if duration <= 0 and v:
        duration, _count = probe_duration_from_packets(path)
    info = {"path": str(path), "duration": duration, "has_video": bool(v), "has_audio": bool(a)}
    if v:
        fps = _parse_rate(v.get("avg_frame_rate")) or _parse_rate(v.get("r_frame_rate"))
        info.update(vcodec=v.get("codec_name") or "", vprofile=v.get("profile") or "", width=int(v.get("width") or 0),
                    height=int(v.get("height") or 0), pix_fmt=v.get("pix_fmt") or "", fps=fps)
    if a:
        info.update(acodec=a.get("codec_name") or "", sample_rate=int(_to_float(a.get("sample_rate"))), channels=int(a.get("channels") or 0))
    return info


def concat_signature(info):
    """能否直接串接（不重新編碼）的比對鍵：串流參數必須完全相同。"""
    return (info.get("vcodec"), info.get("vprofile"), info.get("width"), info.get("height"), info.get("pix_fmt"),
            round(info.get("fps") or 0, 2), info.get("has_audio"), info.get("acodec"), info.get("sample_rate"), info.get("channels"))


def concat_differences(infos):
    """列出各檔之間哪些參數不一致，供詢問視窗說明。"""
    labels = [("vcodec", "影片編碼"), ("vprofile", "編碼規格"), ("pix_fmt", "像素格式"), ("fps", "幀率"),
              ("acodec", "音訊編碼"), ("sample_rate", "取樣率"), ("channels", "聲道數")]
    diffs = []
    sizes = {(i.get("width"), i.get("height")) for i in infos}
    if len(sizes) > 1:
        diffs.append("解析度：" + " / ".join(sorted(f"{w}×{h}" for w, h in sizes)))
    for key, label in labels:
        values = {i.get(key) for i in infos}
        if len(values) > 1:
            diffs.append(f"{label}：" + " / ".join(sorted(str(x) if x not in (None, "") else "無" for x in values)))
    if len({bool(i.get("has_audio")) for i in infos}) > 1:
        diffs.append("部分影片沒有聲音（重新編碼時會補上靜音）")
    return diffs


def container_accepts(container, vcodec=None, acodec=None):
    """該容器能否原樣放入這些編碼（不重新編碼）。未知編碼視為可放。"""
    v, a = (vcodec or "").lower(), (acodec or "").lower()
    if container in ("mp4", "mov"):
        return (not v or v in _MP4_VIDEO_OK) and (not a or a in _MP4_AUDIO_OK)
    if container == "webm":
        return (not v or v in _WEBM_VIDEO_OK) and (not a or a in _WEBM_AUDIO_OK)
    return True


def pick_reference(infos, mode):
    """依「以第一支／最大者／最小者為準」挑出作為基準的影片。"""
    def area(i):
        return (i.get("width") or 0) * (i.get("height") or 0)
    if mode == "largest":       # 像素數相同時，寬度較大者優先（例如 1280×720 優先於 960×960）
        return max(infos, key=lambda i: (area(i), i.get("width") or 0))
    if mode == "smallest":      # 像素數相同時，寬度較小者優先
        return min(infos, key=lambda i: (area(i), i.get("width") or 0))
    return infos[0]


def _even(value):
    value = int(value)
    return max(2, value - (value % 2))


def write_concat_list(paths, list_path):
    """寫出 concat demuxer 的清單檔：路徑改用斜線，單引號依規則跳脫。"""
    lines = []
    for p in paths:
        safe = str(Path(p).resolve()).replace("\\", "/").replace("'", "'\\''")
        lines.append(f"file '{safe}'")
    Path(list_path).write_text("\n".join(lines) + "\n", encoding="utf-8")


def _container_av_args(container, hw, crf=21):
    """重新編碼用的影音編碼參數與需要的編碼器。回傳 (參數, 需要的編碼器清單)。"""
    if container == "webm":
        return (["-c:v", "libvpx-vp9", "-b:v", "0", "-crf", "31", "-row-mt", "1", "-pix_fmt", "yuv420p", "-c:a", "libopus", "-b:a", "128k"],
                ["libvpx-vp9", "libopus"])
    video = video_encode_args(hw, "crf", crf)
    need = [HW_ENCODER_NAME[hw] if hw else "libx264", "aac"]
    args = video + ["-c:a", "aac", "-b:a", "192k"]
    if container in ("mp4", "mov"):
        args += ["-movflags", "+faststart"]
    return args, need


def build_concat_copy_command(list_path, target, container):
    cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-f", "concat", "-safe", "0", "-i", str(list_path),
           "-map", "0:v:0", "-map", "0:a:0?", "-c", "copy"]
    if container in ("mp4", "mov"):
        cmd += ["-movflags", "+faststart"]
    return cmd + ["-n", str(target)]


def build_concat_reencode_command(infos, target, container, width, height, fps, hw):
    """concat 濾鏡：每支影片先縮放並補黑邊到相同解析度（不拉伸）、統一幀率與音訊格式，再接起來並重新編碼。"""
    width, height, fps = _even(width), _even(height), min(max(float(fps or 30), 1.0), 60.0)
    cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner"]
    for info in infos:
        cmd += ["-i", str(info["path"])]
    any_audio = any(i.get("has_audio") for i in infos)
    parts, labels = [], []
    for n, info in enumerate(infos):
        parts.append(f"[{n}:v:0]scale={width}:{height}:force_original_aspect_ratio=decrease,pad={width}:{height}:(ow-iw)/2:(oh-ih)/2,"
                     f"setsar=1,fps={fps:g},format=yuv420p[v{n}]")
        labels.append(f"[v{n}]")
        if any_audio:
            if info.get("has_audio"):
                parts.append(f"[{n}:a:0]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo[a{n}]")
            else:
                parts.append(f"anullsrc=r=48000:cl=stereo:d={max(info.get('duration') or 0.1, 0.1):.3f},aformat=sample_fmts=fltp[a{n}]")
            labels.append(f"[a{n}]")
    parts.append("".join(labels) + f"concat=n={len(infos)}:v=1:a={1 if any_audio else 0}[vout]" + ("[aout]" if any_audio else ""))
    enc, need = _container_av_args(container, hw)
    if not any_audio:
        enc = [x for x in enc if x not in ("-c:a", "aac", "-b:a", "192k", "libopus", "128k")]
    cmd += ["-filter_complex", ";".join(parts), "-map", "[vout]"] + (["-map", "[aout]"] if any_audio else []) + enc
    return cmd + ["-n", str(target)], need


def parse_signed_time_ms(text):
    """時間輸入（允許負值）：-1.5、-0:00:02.500。回傳毫秒；空白回傳 None（代表自動）；格式錯誤回傳 'ERR'。"""
    text = (text or "").strip()
    if not text:
        return None
    sign = -1 if text.startswith("-") else 1
    value = parse_time_ms(text.lstrip("+-"))
    return "ERR" if value is None else sign * value


def format_signed_time_ms(ms):
    return ("-" if ms < 0 else "") + format_time_ms(abs(int(ms)))


def compute_audio_starts(items):
    """items: [(手動起始毫秒或 None, 時長毫秒)]。第一個自動音訊從 0 開始，其後每個自動音訊接在前一個結束之後。"""
    starts, prev_end = [], 0
    for manual, dur in items:
        start = prev_end if manual is None else manual
        starts.append(start)
        prev_end = start + int(dur)
    return starts


def timeline_layout(video_ms, tracks):
    """tracks: [(標籤, 起始毫秒, 時長毫秒)]。回傳時間範圍與各軌道的「正常區段 / 超出區段（影片開始前、結尾後）」。"""
    ends = [s + d for _l, s, d in tracks]
    tmin = min([0] + [s for _l, s, _d in tracks])
    tmax = max([video_ms] + ends + [1])
    bars = []
    for label, start, dur in tracks:
        end = start + dur
        inside = (max(start, 0), min(end, video_ms))
        bars.append({"label": label, "start": start, "end": end, "inside": inside if inside[1] > inside[0] else None,
                     "before": (start, min(end, 0)) if start < 0 else None,
                     "after": (max(start, video_ms), end) if end > video_ms else None})
    return {"tmin": tmin, "tmax": tmax, "bars": bars}


def drag_target_index(centers, y):
    """拖曳排序：回傳離指標最近的列索引。"""
    return min(range(len(centers)), key=lambda i: abs(centers[i] - y)) if centers else 0


_AMIX_NORMALIZE = {}


def amix_has_normalize():
    if "v" not in _AMIX_NORMALIZE:
        try:
            r = subprocess.run([FFMPEG_BIN, "-hide_banner", "-h", "filter=amix"], capture_output=True, text=True, encoding="utf-8",
                               errors="replace", timeout=20, env=_child_env(), **_no_window_kwargs())
            _AMIX_NORMALIZE["v"] = "normalize" in (r.stdout or "")
        except Exception:
            _AMIX_NORMALIZE["v"] = False
    return _AMIX_NORMALIZE["v"]


def build_merge_command(video_info, audios, starts, target, container, keep_original, hw, vcopy):
    """影片＋多段音訊：每段音訊依起始時間延遲（負值則裁掉開頭）、調整音量後混成一軌，輸出長度以影片為準（超出截斷）。
    audios: [{'path','volume'(%)}]；starts: 毫秒（可為負）。"""
    dur = float(video_info["duration"])
    cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-i", str(video_info["path"])]
    for a in audios:
        cmd += ["-i", str(a["path"])]
    norm = "aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo"
    chains, labels = [], []
    use_orig = bool(keep_original and video_info.get("has_audio"))
    if use_orig:
        chains.append(f"[0:a:0]{norm}[a0]"); labels.append("[a0]")
    for n, (a, start) in enumerate(zip(audios, starts), start=1):
        pre = ""
        if start < 0:
            pre = f"atrim=start={-start / 1000:.3f},asetpts=PTS-STARTPTS,"
        elif start > 0:
            pre = f"adelay={int(start)}:all=1,"
        vol = max(0.0, float(a.get("volume", 100))) / 100.0
        chains.append(f"[{n}:a:0]{pre}{norm},volume={vol:.3f}[a{n}]"); labels.append(f"[a{n}]")
    if len(labels) == 1:
        chains[-1] = chains[-1].rsplit("[", 1)[0] + "[aout]"
    else:
        extra = ":normalize=0" if amix_has_normalize() else ""
        mix = "".join(labels) + f"amix=inputs={len(labels)}:duration=longest:dropout_transition=0{extra}"
        if not extra:
            mix += f",volume={len(labels)}"
        chains.append(mix + "[aout]")
    cmd += ["-filter_complex", ";".join(chains), "-map", "0:v:0", "-map", "[aout]"]
    need = []
    if vcopy:
        cmd += ["-c:v", "copy"]
    else:
        if container == "webm":
            cmd += ["-c:v", "libvpx-vp9", "-b:v", "0", "-crf", "31", "-row-mt", "1", "-pix_fmt", "yuv420p"]; need.append("libvpx-vp9")
        else:
            cmd += video_encode_args(hw, "crf", 21); need.append(HW_ENCODER_NAME[hw] if hw else "libx264")
    if container == "webm":
        cmd += ["-c:a", "libopus", "-b:a", "160k"]; need.append("libopus")
    else:
        cmd += ["-c:a", "aac", "-b:a", "192k"]; need.append("aac")
    if container in ("mp4", "mov"):
        cmd += ["-movflags", "+faststart"]
    cmd += ["-t", f"{dur:.3f}", "-n", str(target)]
    return cmd, need


# ───────── 顯卡加速 ─────────
HW_MODE_OPTIONS = ["自動", "僅 CPU", "NVIDIA（NVENC）", "Intel（QSV）", "AMD（AMF）"]
HW_MODE_MAP = {"自動": "auto", "僅 CPU": "cpu", "NVIDIA（NVENC）": "nvidia", "Intel（QSV）": "intel", "AMD（AMF）": "amd"}
HW_MODE_REV = {v: k for k, v in HW_MODE_MAP.items()}
HW_LABELS = {"nvidia": "NVIDIA（NVENC）", "intel": "Intel（QSV）", "amd": "AMD（AMF）"}
HW_ENCODER_NAME = {"nvidia": "h264_nvenc", "intel": "h264_qsv", "amd": "h264_amf"}
_ENCODER_CACHE = {}


def ffmpeg_encoders(refresh=False):
    """讀出目前 ffmpeg 支援的編碼器名稱（會快取）。"""
    if refresh:
        _ENCODER_CACHE.clear()
    if "names" in _ENCODER_CACHE:
        return _ENCODER_CACHE["names"]
    names = set()
    try:
        r = subprocess.run([FFMPEG_BIN, "-hide_banner", "-encoders"], capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=30, env=_child_env(), **_no_window_kwargs())
        for line in r.stdout.splitlines():
            m = re.match(r"\s*[VAS][.\w]{5}\s+(\S+)", line)
            if m and m.group(1) != "=":
                names.add(m.group(1))
    except Exception:
        pass
    _ENCODER_CACHE["names"] = names
    return names


def test_hw_encoder(key):
    """先確認 ffmpeg 含有該編碼器，再用極短的測試影片實際編碼一次，確認顯卡與驅動可用。回傳 (是否可用, 說明)。"""
    name = HW_ENCODER_NAME[key]
    if name not in ffmpeg_encoders():
        return False, "此 ffmpeg 不含該編碼器"
    cmd = [FFMPEG_BIN, "-hide_banner", "-loglevel", "error", "-nostdin", "-f", "lavfi",
           "-i", "color=c=black:s=320x240:r=30:d=0.4", "-c:v", name, "-pix_fmt", "yuv420p", "-f", "null", os.devnull]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=40,
                           env=_child_env(), **_no_window_kwargs())
    except Exception as exc:
        return False, str(exc)
    if r.returncode == 0:
        return True, "可用"
    lines = [x.strip() for x in (r.stderr or "").splitlines() if x.strip()]
    return False, (lines[-1] if lines else f"returncode={r.returncode}")[:80]


def video_encode_args(hw, mode, crf=23, video_kbps=None):
    """H.264 編碼參數。hw=None 為 CPU（libx264）。mode: 'crf'（固定品質）或 'abr'（目標位元率）。"""
    q = str(crf)
    k = int(video_kbps or 0)
    if hw is None:
        if mode == "crf":
            return ["-c:v", "libx264", "-preset", "medium", "-crf", q, "-pix_fmt", "yuv420p"]
        return ["-c:v", "libx264", "-preset", "medium", "-b:v", f"{k}k", "-pix_fmt", "yuv420p"]
    name = HW_ENCODER_NAME[hw]
    if hw == "nvidia":
        if mode == "crf":
            return ["-c:v", name, "-preset", "p5", "-rc", "vbr", "-cq", q, "-b:v", "0", "-pix_fmt", "yuv420p"]
        return ["-c:v", name, "-preset", "p5", "-rc", "vbr", "-b:v", f"{k}k", "-maxrate", f"{int(k * 1.5)}k",
                "-bufsize", f"{k * 2}k", "-pix_fmt", "yuv420p"]
    if hw == "intel":
        if mode == "crf":
            return ["-c:v", name, "-preset", "medium", "-global_quality", q, "-pix_fmt", "nv12"]
        return ["-c:v", name, "-preset", "medium", "-b:v", f"{k}k", "-maxrate", f"{int(k * 1.5)}k", "-pix_fmt", "nv12"]
    if mode == "crf":     # AMD
        return ["-c:v", name, "-quality", "balanced", "-rc", "cqp", "-qp_i", q, "-qp_p", q, "-qp_b", q, "-pix_fmt", "yuv420p"]
    return ["-c:v", name, "-quality", "balanced", "-rc", "vbr_peak", "-b:v", f"{k}k", "-maxrate", f"{int(k * 1.5)}k",
            "-pix_fmt", "yuv420p"]


# ───────── 轉檔設定 ─────────
CONVERT_TYPES = ["影片", "動態圖片", "純音檔"]
CONVERT_FORMATS = {
    "影片": ["mp4", "mkv", "mov", "avi", "flv", "webm"],
    "動態圖片": ["gif", "apng"],
    "純音檔": ["mp3", "m4a (AAC)", "flac", "wav", "opus", "ogg"],
}
H264_CONTAINERS = ("mp4", "mkv", "mov", "avi", "flv")
CONVERT_QUALITY = {"高畫質": (19, 24), "標準": (23, 31), "較小檔案": (28, 36)}     # (H.264 CRF, VP9 CRF)
AUDIO_CODECS = {
    "mp3": (".mp3", "libmp3lame", True), "m4a (AAC)": (".m4a", "aac", True), "flac": (".flac", "flac", False),
    "wav": (".wav", "pcm_s16le", False), "opus": (".opus", "libopus", True), "ogg": (".ogg", "libvorbis", True),
}


def build_convert_command(kind, fmt, source, target, opts, hw):
    """回傳 (指令, 需要的編碼器清單)。"""
    base = [FFMPEG_BIN, "-nostdin", "-hide_banner"]
    src = str(source)
    if kind == "影片":
        crf_h264, crf_vp9 = CONVERT_QUALITY.get(opts.get("quality", "標準"), (23, 31))
        cmd = base + (["-hwaccel", "auto"] if hw else []) + ["-i", src, "-map", "0:v:0", "-map", "0:a?"]
        if fmt == "webm":
            cmd += ["-c:v", "libvpx-vp9", "-b:v", "0", "-crf", str(crf_vp9), "-row-mt", "1", "-c:a", "libopus", "-b:a", "128k"]
            need = ["libvpx-vp9", "libopus"]
        else:
            cmd += video_encode_args(hw, "crf", crf_h264)
            if fmt == "avi":
                cmd += ["-c:a", "libmp3lame", "-b:a", "192k"]
                need = ["libmp3lame"]
            else:
                cmd += ["-c:a", "aac", "-b:a", "192k"]
                need = ["aac"]
            if fmt in ("mp4", "mov"):
                cmd += ["-movflags", "+faststart"]
            need = [HW_ENCODER_NAME[hw] if hw else "libx264"] + need
        return cmd + ["-n", str(target)], need
    if kind == "動態圖片":
        fps = int(opts.get("fps", 12)); width = int(opts.get("width", 480)); loop = bool(opts.get("loop", True))
        vf = f"fps={fps}" + (f",scale='min({width},iw)':-1:flags=lanczos" if width else "")
        if fmt == "gif":
            vf += ",split[s0][s1];[s0]palettegen[p];[s1][p]paletteuse"
            return base + ["-i", src, "-vf", vf, "-an", "-loop", "0" if loop else "-1", "-n", str(target)], ["gif"]
        return base + ["-i", src, "-vf", vf, "-an", "-plays", "0" if loop else "1", "-f", "apng", "-n", str(target)], ["apng"]
    ext, codec, lossy = AUDIO_CODECS[fmt]
    cmd = base + ["-i", src, "-vn", "-map", "0:a:0", "-c:a", codec]
    if lossy:
        cmd += ["-b:a", f"{int(opts.get('abr', 192))}k"]
    return cmd + ["-n", str(target)], [codec]


def convert_target_ext(kind, fmt):
    if kind == "影片":
        return "." + fmt
    if kind == "動態圖片":
        return ".png" if fmt == "apng" else "." + fmt     # APNG 慣用副檔名為 .png（指令已用 -f apng 指定封裝格式）
    return AUDIO_CODECS[fmt][0]



# ───────── 動態圖片（GIF / APNG）寬度與壓縮輔助 ─────────
ANIM_WIDTH_MODES_CONVERT = ["原始", "自訂"]
ANIM_WIDTH_MODES_COMPRESS = ["自動", "原始", "自訂"]
ANIM_FPS_OPTIONS = ["自動", "30", "24", "20", "15", "12", "10", "8", "5"]
ANIM_FPS_STEPS = [30, 24, 20, 15, 12, 10, 8, 5]
ANIM_MIN_WIDTH, ANIM_MIN_FPS, ANIM_MAX_ATTEMPTS, ANIM_LONG_SECONDS = 120, 5, 8, 30
ANIM_WIDTH_LIMITS = (16, 7680)
CMP_TYPES = ["影片（MP4）", "GIF", "APNG（.png）"]
CMP_TYPE_KEY = {"影片（MP4）": "video", "GIF": "gif", "APNG（.png）": "apng"}


def parse_width_entry(text):
    """自訂寬度：16～7680 的整數；不合法回傳 None。"""
    try:
        value = int(str(text).strip())
    except (TypeError, ValueError):
        return None
    return value if ANIM_WIDTH_LIMITS[0] <= value <= ANIM_WIDTH_LIMITS[1] else None


def even_floor(value):
    value = int(value)
    return value - (value % 2)


def anim_dither(colors):
    """色數越少，抖動越簡單，檔案越小。"""
    if colors >= 128:
        return "sierra2_4a"
    return "bayer:bayer_scale=3" if colors >= 64 else "none"


def probe_video_fps(path):
    """用 ffprobe 讀取第一條影像串流的幀率；失敗回傳 None。"""
    try:
        r = subprocess.run([FFPROBE_BIN, "-v", "error", "-select_streams", "v:0", "-show_entries", "stream=avg_frame_rate",
                            "-of", "csv=p=0", str(path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=30, **_no_window_kwargs())
        text = (r.stdout or "").strip().splitlines()[0]
        num, _, den = text.partition("/")
        value = float(num) / float(den or 1)
        return value if value > 0 else None
    except Exception:
        return None


def build_anim_compress_command(kind, source, out, width, fps, colors, palette, loop):
    """動圖壓縮的單次嘗試指令。width=0 代表不縮放；GIF 一律使用調色盤，APNG 只有允許縮色時才使用。"""
    vf = f"fps={fps}"
    if width:
        vf += f",scale='min({width},iw)':-1:flags=lanczos"
    if palette:
        vf += (f",split[s0][s1];[s0]palettegen=max_colors={colors}:stats_mode=diff[p];"
               f"[s1][p]paletteuse=dither={anim_dither(colors)}")
    cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-y", "-i", str(source), "-vf", vf, "-an"]
    if kind == "gif":
        cmd += ["-loop", "0" if loop else "-1", "-f", "gif"]
    else:
        cmd += ["-plays", "0" if loop else "1", "-f", "apng"]
    return cmd + [str(out)]


def next_anim_step(width, fps, colors, palette, size, target):
    """超過目標容量時，決定下一次嘗試的參數：先縮小寬度（不低於下限），再降幀率，最後減色數。無法再降回傳 None。"""
    ratio = max(0.05, min(0.98, target * 0.92 / max(size, 1)))
    if width > ANIM_MIN_WIDTH:
        new_w = even_floor(width * math.sqrt(ratio))
        new_w = max(ANIM_MIN_WIDTH, min(new_w, even_floor(width * 0.95)))
        if new_w < width:
            return new_w, fps, colors
    if fps > ANIM_MIN_FPS:
        lower = [x for x in ANIM_FPS_STEPS if x < fps]
        return width, (lower[0] if lower else ANIM_MIN_FPS), colors
    if palette and colors > 32:
        return width, fps, colors // 2
    return None


def parse_time_to_seconds(text):
    text = (text or "").strip()
    if not text:
        return None
    parts = text.split(":")
    if not 1 <= len(parts) <= 3:
        return None
    try:
        values = [int(x) for x in parts]
    except ValueError:
        return None
    while len(values) < 3:
        values.insert(0, 0)
    h, m, s = values
    if h < 0 or not 0 <= m <= 59 or not 0 <= s <= 59:
        return None
    return h * 3600 + m * 60 + s

def validate_time_range(start, end):
    s, e = parse_time_to_seconds(start), parse_time_to_seconds(end)
    return s is not None and e is not None and e > s

def validate_wait_interval(text):
    text = (text or "").strip()
    if not re.match(r'^\d+(-\d+)?$', text):
        return False
    p = text.split("-")
    return int(p[0]) >= 1 and (len(p) == 1 or int(p[1]) >= int(p[0]))

def parse_checksum(text, filename):
    """從雜湊檔取出指定檔案的 SHA-256。支援「雜湊  檔名」格式，以及只含單一雜湊的檔案（如 deno 的 .sha256sum）。"""
    hashes = []
    for line in (text or "").splitlines():
        m = re.search(r"\b([0-9a-fA-F]{64})\b", line)
        if not m:
            continue
        hashes.append(m.group(1).lower())
        if filename and line.strip().lower().endswith(filename.lower()):
            return m.group(1).lower()
    return hashes[0] if len(hashes) == 1 else None


def sha256_of(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def fetch_expected_sha256(sums_url, filename, log):
    """依來源順序下載官方雜湊檔（很小），取得預期的 SHA-256；全部失敗回傳 None。"""
    for prefix in GITHUB_MIRROR_PREFIXES:
        try:
            req = urllib.request.Request(prefix + sums_url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=15) as response:
                text = response.read(1024 * 1024).decode("utf-8", "replace")
            value = parse_checksum(text, filename)
            if value:
                log(f"  [驗證] 已取得官方 SHA-256（{'官方直連' if not prefix else prefix}）")
                return value
        except Exception:
            continue
    return None


def _atomic_write_text(path, text):
    """先寫暫存檔再取代，避免寫到一半當機造成設定檔損毀。"""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def _move_if_absent(src, dst):
    """把舊位置的檔案搬到新位置；新位置已有同名檔案時不覆蓋（回傳 False）。"""
    src, dst = Path(src), Path(dst)
    try:
        if not src.is_file() or dst.exists():
            return False
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(src), str(dst))
        return True
    except Exception:
        return False


def migrate_legacy_settings():
    """舊版的 gui_settings.json 放在主程式旁；第一次啟動新版時搬進 settings/。"""
    try:
        SETTINGS_DIR.mkdir(parents=True, exist_ok=True)
    except Exception:
        return
    _move_if_absent(LEGACY_SETTINGS_FILE, SETTINGS_FILE)


def load_settings():
    try:
        return json.loads(SETTINGS_FILE.read_text(encoding="utf-8")) if SETTINGS_FILE.exists() else {}
    except Exception:
        return {}

def save_settings(data):
    try:
        current = load_settings()
        current.update(data)
        _atomic_write_text(SETTINGS_FILE, json.dumps(current, ensure_ascii=False, indent=2))
    except Exception:
        pass

_IS_WINDOWS = platform.system() == "Windows"
if _IS_WINDOWS:
    _NO_WINDOW_FLAGS = subprocess.CREATE_NO_WINDOW
    _STARTUPINFO = subprocess.STARTUPINFO()
    _STARTUPINFO.dwFlags |= subprocess.STARTF_USESHOWWINDOW
    _STARTUPINFO.wShowWindow = subprocess.SW_HIDE
else:
    _NO_WINDOW_FLAGS, _STARTUPINFO = 0, None

def _no_window_kwargs():
    return {"creationflags": _NO_WINDOW_FLAGS, "startupinfo": _STARTUPINFO} if _IS_WINDOWS else {}

def download_file_with_progress(url, destination, log, cancel_event=None, timeout=15):
    tmp = Path(str(destination) + ".downloading")
    log(f"  下載來源：{url}")
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=timeout) as response:
            total = int(response.headers.get("Content-Length", 0) or 0)
            downloaded, last_pct = 0, -1
            with open(tmp, "wb") as f:
                while True:
                    if cancel_event and cancel_event.is_set():
                        return False
                    chunk = response.read(262144)
                    if not chunk:
                        break
                    f.write(chunk)
                    downloaded += len(chunk)
                    if total:
                        pct = int(downloaded * 100 / total)
                        if pct != last_pct and pct % 10 == 0:
                            log(f"  下載進度：{pct}%")
                            last_pct = pct
        os.replace(tmp, destination)
        return True
    except Exception as e:
        log(f"  [錯誤] 下載失敗或逾時：{e}")
        try:
            if tmp.exists(): tmp.unlink()
        except Exception:
            pass
        return False

def download_file_with_mirrors(url, destination, log, cancel_event=None, sums_url=None, asset_name=None):
    """依序嘗試官方直連與鏡像。有 sums_url 時先取得官方 SHA-256，下載後比對：
    不符 → 丟棄並換下一個來源；取不到官方雜湊時只接受官方直連下載的檔案，不採用鏡像。
    檔案先下載到暫存名稱，驗證通過才取代正式檔案（舊的 yt-dlp.exe 不會先被覆蓋掉）。"""
    destination = Path(destination)
    expected = None
    if sums_url:
        expected = fetch_expected_sha256(sums_url, asset_name or Path(url).name, log)
        if not expected:
            log("  [驗證] 無法取得官方 SHA-256：只接受官方直連下載的檔案，不採用鏡像。")
    staging = destination.with_name(destination.name + ".verify")
    for idx, prefix in enumerate(GITHUB_MIRROR_PREFIXES, 1):
        if cancel_event and cancel_event.is_set():
            return False
        if sums_url and not expected and prefix:
            continue
        target = prefix + url if prefix else url
        log(f"  [來源 {idx}/{len(GITHUB_MIRROR_PREFIXES)}] {'官方直連' if not prefix else prefix}")
        if not download_file_with_progress(target, staging, log, cancel_event):
            continue
        if expected:
            try:
                actual = sha256_of(staging)
            except Exception as exc:
                actual = f"(無法計算：{exc})"
            if actual != expected:
                log(f"  [驗證] SHA-256 不符，已丟棄這個來源的檔案（預期 {expected[:16]}…，實際 {actual[:16]}…）")
                try: staging.unlink(missing_ok=True)
                except Exception: pass
                continue
            log("  [驗證] SHA-256 相符。")
        try:
            os.replace(staging, destination)
            return True
        except PermissionError:
            log(f"  [錯誤] 無法覆蓋 {destination.name}，請先關閉正在使用它的程式後再試。")
            try: staging.unlink(missing_ok=True)
            except Exception: pass
            return False
    return False

def _extract_zip_exe(zip_path, suffix, destination, log):
    temp_destination = str(destination) + ".new"
    try:
        with zipfile.ZipFile(zip_path) as zf:
            names = [x for x in zf.namelist() if x.lower().replace("\\", "/").endswith(suffix)]
            if not names:
                log(f"  [錯誤] 壓縮檔內找不到 {suffix}")
                return False
            with zf.open(names[0]) as src, open(temp_destination, "wb") as dst:
                shutil.copyfileobj(src, dst)
        os.replace(temp_destination, destination)
        return True
    except PermissionError:
        log(f"  [錯誤] 無法覆蓋 {Path(destination).name}，請先關閉正在使用它的程式後再試。")
        return False
    except Exception as e:
        log(f"  [錯誤] 解壓縮失敗：{e}")
        return False
    finally:
        try: Path(temp_destination).unlink(missing_ok=True)
        except Exception: pass

def download_yt_dlp(log, cancel_event=None):
    return download_file_with_mirrors(YTDLP_DOWNLOAD_URL, Path(YTDLP_BIN), log, cancel_event,
                                      sums_url=YTDLP_SUMS_URL, asset_name="yt-dlp.exe")

def download_and_extract_ffmpeg(log, cancel_event=None):
    tmp = BASE_DIR / "_ffmpeg_download.zip"
    try:
        if not download_file_with_mirrors(FFMPEG_DOWNLOAD_URL, tmp, log, cancel_event,
                                          sums_url=FFMPEG_SUMS_URL, asset_name=Path(FFMPEG_DOWNLOAD_URL).name):
            return False
        ok = _extract_zip_exe(tmp, "bin/ffmpeg.exe", FFMPEG_BIN, log)
        if ok:
            _extract_zip_exe(tmp, "bin/ffprobe.exe", str(BASE_DIR / "ffprobe.exe"), log)
        return ok
    finally:
        if tmp.exists():
            try: tmp.unlink()
            except Exception: pass

def download_and_extract_deno(log, cancel_event=None):
    tmp = BASE_DIR / "_deno_download.zip"
    try:
        if not download_file_with_mirrors(DENO_DOWNLOAD_URL, tmp, log, cancel_event,
                                          sums_url=DENO_SUMS_URL, asset_name=Path(DENO_DOWNLOAD_URL).name):
            return False
        return _extract_zip_exe(tmp, "deno.exe", DENO_BIN, log)
    finally:
        if tmp.exists():
            try: tmp.unlink()
            except Exception: pass

def get_tool_version(path, args):
    try:
        r = subprocess.run([str(path)] + list(args), capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=20, **_no_window_kwargs())
        text = (r.stdout or r.stderr or "").strip()
        return text.splitlines()[0] if text else "(未知版本)"
    except Exception:
        return "(無法取得版本)"


TOOL_VERSION_ARGS = {
    "yt-dlp.exe": lambda: (YTDLP_BIN, ["--version"]),
    "ffmpeg.exe": lambda: (FFMPEG_BIN, ["-version"]),
    "ffprobe.exe": lambda: (FFPROBE_BIN, ["-version"]),
    "deno.exe": lambda: (DENO_BIN, ["--version"]),
}


def tool_version(name):
    path, args = TOOL_VERSION_ARGS[name]()
    return get_tool_version(path, args) if Path(path).is_file() else "未安裝"


class CookieSettings:
    def __init__(self):
        self.mode, self.browser, self.profile, self.cookie_file_path = "none", "chrome", "", COOKIES_FILE
    def cookie_args(self):
        if self.mode == "browser":
            return ["--cookies-from-browser", self.browser + (f":{self.profile.strip()}" if self.profile.strip() else "")]
        if self.mode == "file" and Path(self.cookie_file_path).is_file():
            return ["--cookies", self._readonly_cookie_copy()]
        return []

    def _readonly_cookie_copy(self):
        """yt-dlp 結束時會把 cookie jar 寫回 --cookies 指定的檔案，可能改寫原始 cookies.txt。
        因此改把原檔複製到暫存檔再交給 yt-dlp，原始 cookies.txt 只會被讀取、不會被修改。"""
        source = Path(self.cookie_file_path)
        try:
            stat = source.stat()
            key = (str(source.resolve()), stat.st_mtime_ns, stat.st_size)
            copy_path = getattr(self, "_cookie_copy_path", None)
            if getattr(self, "_cookie_copy_key", None) == key and copy_path and Path(copy_path).is_file():
                return copy_path
            self.cleanup_cookie_copy()
            fd, tmp_path = tempfile.mkstemp(prefix="ytdlp_cookies_", suffix=".txt")
            os.close(fd)
            shutil.copyfile(source, tmp_path)
            self._cookie_copy_path, self._cookie_copy_key = tmp_path, key
            return tmp_path
        except Exception:
            # 無法建立暫存副本時才退回原檔，避免會員影片因缺少 cookies 而無法下載。
            return str(source)

    def cleanup_cookie_copy(self):
        copy_path = getattr(self, "_cookie_copy_path", None)
        if copy_path:
            try: Path(copy_path).unlink(missing_ok=True)
            except Exception: pass
        self._cookie_copy_path = None
        self._cookie_copy_key = None
    def is_available(self):
        return self.mode == "browser" or (self.mode == "file" and Path(self.cookie_file_path).is_file())
    def describe(self):
        return f"瀏覽器 cookies ({self.browser})" if self.mode == "browser" else (f"cookies 檔案 ({self.cookie_file_path})" if self.mode == "file" else "不使用 cookies")

class OutputSettings:
    def __init__(self):
        self.save_dir, self.video_format, self.audio_format = DEFAULT_DOWNLOAD_DIR, "mp4", "m4a"
        self.embed_thumbnail, self.filename_order = False, ["date", "title", "id"]
        self.codec_mode, self.codec_preset, self.expert_rule = "simple", "balanced", None
        # 進階設定 → 下載選項（皆為可選，預設關閉）
        self.use_archive = False          # --download-archive（僅頻道 / 播放清單 / 文字檔）
        self.resume = False               # 允許續傳（直播錄製不適用）
        self.embed_metadata = False       # --embed-metadata
        self.embed_chapters = False       # --embed-chapters
        self.embed_subs = False           # --embed-subs
        self.sub_langs = DEFAULT_SUB_LANGS
        self.concurrent_fragments = 1     # -N
    def partial_args(self, live=False):
        """未完成檔案的處理：直播一律不續傳；一般影片依「允許續傳」設定。"""
        if self.resume and not live:
            return ["--continue"]
        return ["--no-part", "--no-continue"]
    def keeps_partial(self, live=False):
        return bool(self.resume and not live)
    def embed_args(self, audio=False):
        args = []
        if self.embed_metadata: args += ["--embed-metadata"]
        if self.embed_chapters: args += ["--embed-chapters"]
        if self.embed_subs and not audio:
            args += ["--embed-subs", "--sub-langs", (self.sub_langs or DEFAULT_SUB_LANGS).strip()]
        return args
    def fragment_args(self):
        return ["-N", str(self.concurrent_fragments)] if self.concurrent_fragments and self.concurrent_fragments > 1 else []
    def merge_format_args(self): return [] if self.video_format == "original" else ["--merge-output-format", self.video_format]
    def audio_format_args(self): return ["--audio-format", self.audio_format]
    def thumbnail_args(self): return ["--embed-thumbnail"] if self.embed_thumbnail else []
    def build_filename_template(self, date_prefix):
        """清單模式缺少日期時，讓 yt-dlp 在實際下載時再展開 upload_date。"""
        parts = []
        for c in self.filename_order:
            if c == "date":
                parts.append(date_prefix or "%(upload_date>%Y-%m-%d)s")
            elif c == "title":
                parts.append("%(title)s")
            elif c == "id":
                parts.append("%(id)s")
        return "-".join(parts or ["%(title)s"]) + ".%(ext)s"

COOKIES, OUTPUT = CookieSettings(), OutputSettings()
atexit.register(COOKIES.cleanup_cookie_copy)

# ───────── 畫質選項 / 畫質檢查 ─────────
QUALITY_OPTIONS = ["最高（自動）", "4K（2160p）", "2K（1440p）", "1080p", "720p", "480p", "360p", "純音檔", "僅聊天室（不下載影片）"]
QUALITY_KEY_MAP = {"最高（自動）": "best", "4K（2160p）": "2160", "2K（1440p）": "1440", "1080p": "1080",
                   "720p": "720", "480p": "480", "360p": "360", "純音檔": "audio", "僅聊天室（不下載影片）": "chat"}
QUALITY_LABEL_MAP = {v: k for k, v in QUALITY_KEY_MAP.items()}
# 畫質 -> (短邊解析度, 預期長邊)
_QUALITY_TIER = {"2160": (2160, 3840), "1440": (1440, 2560), "1080": (1080, 1920),
                 "720": (720, 1280), "480": (480, 854), "360": (360, 640)}

GUARD_PRINT_ARGS = ["--no-quiet", "--no-simulate",
                    "--print", "before_dl:__QCHK__|%(id)s|%(width)s|%(height)s|%(format_id)s|%(vcodec)s|%(acodec)s",
                    "--print", "after_move:__FILE__|%(filepath)s"]


def quality_label(key):
    return QUALITY_LABEL_MAP.get(key, key)


def resolution_ok(width, height, key):
    """檢查實際畫質是否達到所選畫質。同時支援橫式、直式、寬銀幕與 4:3 影片。"""
    if key not in _QUALITY_TIER or not width or not height:
        return True
    tier, expected_long = _QUALITY_TIER[key]
    return max(width, height) >= expected_long * 0.95 or min(width, height) >= tier * 0.95


def _to_int(text):
    try:
        return int(str(text).strip())
    except (TypeError, ValueError):
        return None


# ───────── 編碼組合（簡易模式）與專家模式 ─────────
CODEC_PRESETS = [
    ("balanced", "平衡（預設）", "1080p 以下優先 H.264＋AAC（m4a），2K / 4K 為 VP9；容器依實際編碼自動選擇（MP4 或 MKV）。"),
    ("best", "最佳畫質＋音質", "同畫質下取位元率最高的影片與音訊（通常為 VP9 / AV1 ＋ Opus）；容器 MKV，檔案較大。"),
    ("compat", "相容性優先", "H.264＋AAC（m4a），容器 MP4，最高 1080p；適合舊電腦、手機、電視。"),
    ("small", "最小檔案", "優先 AV1（其次 VP9）＋低位元率 Opus；容器 MKV；AV1 需要裝置或播放器支援。"),
]
PRESET_KEY_TO_LABEL = {k: label for k, label, _d in CODEC_PRESETS}
PRESET_LABEL_TO_KEY = {label: k for k, label, _d in CODEC_PRESETS}
PRESET_KEY_TO_DESC = {k: d for k, _l, d in CODEC_PRESETS}

_CODEC_FRIENDLY = {"avc1": "H.264", "avc": "H.264", "vp09": "VP9", "vp9": "VP9", "av01": "AV1", "mp4a": "AAC", "opus": "Opus",
                   "vorbis": "Vorbis", "ec-3": "E-AC3", "ac-3": "AC3", "hev1": "H.265", "hvc1": "H.265"}


def codec_prefix(codec):
    return (codec or "").split(".")[0].strip().lower()


def codec_friendly(codec):
    p = codec_prefix(codec)
    return _CODEC_FRIENDLY.get(p, p.upper() or "未知")


def quality_tier(key):
    return _QUALITY_TIER[key][0] if key in _QUALITY_TIER else None


def preset_available(preset, key):
    """相容性優先（H.264）在 YouTube 通常只到 1080p；2K / 4K 沒有 H.264 可用。"""
    tier = quality_tier(key)
    return not (preset == "compat" and tier and tier >= 1440)


_MP4_VIDEO = ("avc1", "avc3", "h264", "av01", "av1", "hev1", "hvc1", "hevc", "h265")
_MP4_AUDIO = ("mp4a", "aac", "ac-3", "ec-3", "ac-4", "alac", "mp3")


def mp4_compatible(vcodec, acodec):
    """所選影片 / 音訊編碼能否放進 MP4（VP9、Opus 不行）。未知（NA）視為相容，不阻擋。"""
    v, a = (vcodec or "").lower(), (acodec or "").lower()
    ok_v = (not v) or v in ("none", "na") or v.startswith(_MP4_VIDEO)
    ok_a = (not a) or a in ("none", "na") or a.startswith(_MP4_AUDIO)
    return ok_v and ok_a


def height_ok(width, height, wanted_height):
    if not width or not height or not wanted_height:
        return True
    return min(width, height) >= wanted_height * 0.95 or max(width, height) >= wanted_height * (16 / 9) * 0.95


def expert_rule_short_side(rule):
    """專家規則的解析度一律以「短邊」表示（1080×1920 的直式影片 = 1080p）。
    新規則存有 short；舊設定檔只有 height 時，有 width 就取較小者，否則沿用 height。"""
    if not rule:
        return None
    short = _to_int(rule.get("short"))
    if short:
        return short
    w, h = _to_int(rule.get("width")), _to_int(rule.get("height"))
    if w and h:
        return min(w, h)
    return h


def _expert_format_args(rule, exact):
    if exact and (rule.get("vid") or rule.get("aid")):
        return ["-f", f"{rule.get('vid') or 'bv*'}+{rule.get('aid') or 'ba'}"]
    vsel = "bv*"
    if rule.get("vcodec"):
        vsel += f"[vcodec^={rule['vcodec']}]"
    asel = "ba"
    if rule.get("acodec"):
        asel += f"[acodec^={rule['acodec']}]"
    # 不用 [height<=N] 篩選：直式影片的 height 是長邊，會把 1080×1920 誤排除。
    # 改用 -S res:N，yt-dlp 的 res 取短邊，橫式、直式都會挑到不超過 N 的最高解析度。
    short = expert_rule_short_side(rule)
    return ["-f", f"{vsel}+{asel}", "-S", f"res:{short},fps,br" if short else "res,fps,br"]


_NO_DRC = "[format_id!$=-drc]"      # 排除 YouTube 的「穩定音量（DRC）」音訊變體


def _preset_format_args(key, preset):
    """批次下載用的格式條件。
    容器選 MP4 時，用「硬性過濾」只留下能放進 MP4 的編碼（影片：非 VP8/VP9，也就是 H.264 / AV1；音訊：AAC），
    再用排序在其中挑最好的；不再靠偏好，避免被位元率較高的 VP9＋Opus 搶走。"""
    tier = quality_tier(key)
    mp4 = OUTPUT.video_format == "mp4"
    if preset == "compat" and not preset_available(preset, key):
        preset = "balanced"
    res = f"res:{tier}" if tier else "res"
    if preset == "compat":      # 相容性優先：不論容器，一律 H.264＋AAC，最高 1080p
        cap = f"res:{tier or 1080}"
        spec = f"bv*[vcodec^=avc1]+ba[acodec^=mp4a]{_NO_DRC}/bv*+ba{_NO_DRC}/bv*+ba/b"
        return ["-f", spec, "-S", f"{cap},fps,br"]
    if mp4:
        spec = f"bv*[vcodec!^=vp]+ba[acodec^=mp4a]{_NO_DRC}/bv*+ba{_NO_DRC}/bv*+ba/b"
        sorts = {"best": f"{res},fps,vcodec:h264,br,abr", "balanced": f"{res},fps,vcodec:h264,br",
                 "small": f"{res},fps,vcodec:av01,+size,+br"}
        return ["-f", spec, "-S", sorts.get(preset, sorts["balanced"])]
    spec = f"bv*+ba{_NO_DRC}/bv*+ba/b"
    if preset == "best":
        return ["-f", spec, "-S", f"{res},fps,br,abr"]
    if preset == "small":
        return ["-f", spec, "-S", f"{res},vcodec:av01,+size,+br"]
    # balanced
    if key == "best" or tier is None:
        return ["-f", spec]
    if tier >= 1440:
        return ["-f", spec, "-S", f"res:{tier},vcodec:vp9"]
    return ["-f", spec, "-S", f"res:{tier},vcodec:h264,acodec:m4a"]


# ───────── 單一影片：依掃描到的格式清單，在本機直接挑出最適合的影片 + 音訊 ─────────
def _res_of(entry):
    w, h = entry.get("width"), entry.get("height")
    return min(w, h) if (w and h) else (h or 0)


def _codec_family(codec):
    p = codec_prefix(codec)
    if p in ("avc1", "avc3", "avc", "h264"):
        return "h264"
    if p in ("av01", "av1"):
        return "av1"
    if p in ("vp09", "vp9", "vp8"):
        return "vp9"
    return p


def _is_drc(entry):
    return "drc" in str(entry.get("id", "")).lower()


def _bitrate_metric(entry, duration=0):
    """用位元率比較畫質；沒有位元率時才用「檔案大小 ÷ 時長」換算，避免單位混用。"""
    if entry.get("tbr"):
        return float(entry["tbr"])
    if entry.get("size") and duration:
        return entry["size"] * 8 / 1000 / duration
    return 0.0


def _pick_one(info, key, preset, mp4):
    """在符合條件的格式中挑一組影片＋音訊；MP4 模式下若沒有相容的影片或音訊則回傳 None。"""
    duration = float(info.get("duration") or 0)
    tier = quality_tier(key)
    if preset == "compat" and not preset_available(preset, key):
        preset = "balanced"
    cap = (tier or 1080) if preset == "compat" else tier
    videos = [v for v in info.get("videos", []) if v.get("vcodec") not in (None, "none")]
    audios = [a for a in info.get("audios", []) if not _is_drc(a)] or list(info.get("audios", []))
    if mp4 or preset == "compat":
        videos = [v for v in videos if mp4_compatible(v["vcodec"], None)]
    if preset == "compat":
        videos = [v for v in videos if _codec_family(v["vcodec"]) == "h264"]
    if mp4 or preset == "compat":
        audios = [a for a in audios if mp4_compatible(None, a["acodec"])]
    if not videos or not audios:
        return None
    if cap:
        under = [v for v in videos if _res_of(v) <= cap]
        videos = under or [min(videos, key=_res_of)]

    def video_rank(v):
        fam, metric = _codec_family(v["vcodec"]), _bitrate_metric(v, duration)
        res, fps = _res_of(v), v.get("fps") or 0
        if preset == "small":
            order = {"av1": 3, "vp9": 2, "h264": 1}
            size_metric = v.get("size") or metric * 1000
            return (res, fps, order.get(fam, 0), -size_metric)
        if preset == "compat":
            return (res, fps, metric)
        if preset == "balanced":
            if cap and cap >= 1440:
                order = {"av1": 3, "h264": 2} if mp4 else {"vp9": 3, "av1": 2, "h264": 1}
            else:
                order = {"h264": 3, "av1": 2, "vp9": 1}
            return (res, fps, order.get(fam, 0), metric)
        order = {"h264": 2, "av1": 1} if mp4 else {}      # best：MP4 下同解析度優先 H.264（相容性較好）
        return (res, fps, order.get(fam, 0), metric)

    video = max(videos, key=video_rank)

    def audio_rank(a):
        abr = a.get("abr") or a.get("tbr") or 0
        is_aac = 1 if mp4_compatible(None, a["acodec"]) else 0
        if preset == "small":
            return (-abr,)
        if preset in ("balanced", "compat"):
            return (is_aac, abr)
        return (abr,)

    audio = max(audios, key=audio_rank)
    return {"vid": video["id"], "aid": audio["id"], "video": video, "audio": audio, "res": _res_of(video),
            "fps": video.get("fps") or 0, "mp4_ok": mp4_compatible(video["vcodec"], audio["acodec"])}


def pick_formats(info, key, preset, container):
    """回傳 {'chosen': 實際採用, 'any': 不限容器時的最佳, 'compat': MP4 相容的最佳（可能為 None）}。
    container=='mp4' 時 chosen 為 compat；其餘情況 chosen 為 any。"""
    any_pick = _pick_one(info, key, preset, False)
    if container == "mp4":
        compat = _pick_one(info, key, preset, True)
        return {"chosen": compat, "any": any_pick, "compat": compat}
    return {"chosen": any_pick, "any": any_pick, "compat": None}


def describe_pick(pick):
    if not pick:
        return ""
    v, a = pick["video"], pick["audio"]
    fps = f"{int(pick['fps'])}" if pick.get("fps") and pick["fps"] > 30 else ""
    return (f"{pick['res']}p{fps} {codec_friendly(v['vcodec'])}＋{codec_friendly(a['acodec'])}"
            f"（格式 {pick['vid']}+{pick['aid']}）")


def build_video_format_args(key, exact=False, plain=False):
    """依畫質、簡易組合或專家規則產生格式參數。plain=True 代表忽略所有偏好，直接取最高畫質。"""
    if plain:
        return ["-f", "bv*+ba/b"]
    if OUTPUT.codec_mode == "expert" and OUTPUT.expert_rule:
        return _expert_format_args(OUTPUT.expert_rule, exact)
    return _preset_format_args(key, OUTPUT.codec_preset)


def build_merge_args(key, plain=False, force=None):
    """決定合併容器。MP4 為嚴格 MP4（不會再悄悄改成 MKV）；force 用於使用者選擇「改用 MKV」時。"""
    if force:
        return ["--merge-output-format", force]
    fmt = OUTPUT.video_format
    tier = quality_tier(key)
    expert = bool(OUTPUT.codec_mode == "expert" and OUTPUT.expert_rule)
    if plain:
        if fmt == "original":
            return []
        return ["--merge-output-format", "mkv" if fmt == "mkv" else "mp4/mkv"]
    if fmt == "mp4":
        return ["--merge-output-format", "mp4"]
    if tier and tier >= 1440 and not expert:
        return ["--merge-output-format", "mkv"]
    if fmt == "original":
        return []
    if fmt == "mkv":
        return ["--merge-output-format", "mkv"]
    # 自動：依編碼組合決定容器
    if expert:
        rule = OUTPUT.expert_rule
        modern = any((rule.get(k) or "").lower().startswith(("vp9", "vp09", "av01", "opus")) for k in ("vcodec", "acodec"))
        return ["--merge-output-format", "mkv" if modern else "mp4/mkv"]
    if OUTPUT.codec_preset in ("best", "small"):
        return ["--merge-output-format", "mkv"]
    return ["--merge-output-format", "mp4/mkv"]


def make_guard(quality, log, allow_conflict=False):
    """專家模式以所選格式的解析度為畫質門檻；容器選 MP4 時，所選編碼若放不進 MP4 會提前中止並詢問。"""
    guard = None
    if (quality in _QUALITY_TIER or quality == "best") and OUTPUT.codec_mode == "expert" and OUTPUT.expert_rule:
        guard = DownloadGuard(None, log, min_height=expert_rule_short_side(OUTPUT.expert_rule))
    if guard is None:
        guard = DownloadGuard(quality, log)
    guard.require_mp4 = bool(OUTPUT.video_format == "mp4" and quality not in ("audio", "chat") and not allow_conflict)
    return guard


def fetch_formats_info(url, use_cookies):
    """用 yt-dlp -J 掃描影片所有格式，分成影片（僅影像）與音訊（僅聲音）兩份清單。失敗回傳 None。"""
    # 與實際下載使用相同的 extractor-args，掃到的格式代碼才會和下載時一致
    r = run_capture(build_base_cmd(use_cookies) + ["--no-playlist", "--skip-download", "--no-warnings", "-J"]
                    + YOUTUBE_EXTRACTOR_ARGS + [url], timeout=180)
    if not r.ok or not r.stdout.strip():
        return None
    try:
        o = json.loads(r.stdout)
    except Exception:
        return None
    videos, audios = [], []
    for f in o.get("formats") or []:
        vc, ac = (f.get("vcodec") or "none"), (f.get("acodec") or "none")
        if f.get("format_note") == "storyboard" or f.get("ext") == "mhtml":
            continue
        entry = {"id": str(f.get("format_id", "")), "ext": f.get("ext", ""), "vcodec": vc, "acodec": ac,
                 "height": f.get("height"), "width": f.get("width"), "fps": f.get("fps"), "tbr": f.get("tbr"),
                 "abr": f.get("abr"), "size": f.get("filesize") or f.get("filesize_approx"), "note": f.get("format_note") or ""}
        if vc != "none" and ac == "none":
            videos.append(entry)
        elif ac != "none" and vc == "none":
            audios.append(entry)
    videos.sort(key=lambda e: (e["height"] or 0, e["fps"] or 0, e["tbr"] or 0), reverse=True)
    audios.sort(key=lambda e: (e["abr"] or e["tbr"] or 0), reverse=True)
    return {"title": o.get("title", ""), "videos": videos, "audios": audios,
            "live_status": o.get("live_status") or "", "duration": o.get("duration") or 0,
            # 檔名日期直接沿用這次 -J 的結果，下載前不必再向 YouTube 查詢一次
            "dates": {"live_start_time": str(o.get("live_start_time") or ""), "upload_date": o.get("upload_date") or "",
                      "release_date": o.get("release_date") or ""}}


def is_rate_limited_text(text):
    low = _normalize_error_text(text)
    return "rate-limited by youtube" in low or "rate limited by youtube" in low


class DownloadGuard:
    """解析 yt-dlp 輸出：實際畫質、輸出檔案路徑、限流訊息。回傳 'abort' 會提前中止下載。"""
    def __init__(self, quality_key=None, log=None, min_height=None):
        self.quality = quality_key
        self.min_height = min_height
        self.required = (quality_key in _QUALITY_TIER) or bool(min_height)
        self.log = log
        self.reason = None
        self.width = self.height = None
        self.format_id = ""
        self.filepath = ""
        self.video_id = ""
        self.vcodec = self.acodec = ""
        self.require_mp4 = False
        self.start_time = time.time()
        self.dest_paths = []     # yt-dlp 回報的輸出 / 暫存檔路徑
        self.thumb_paths = []
        self.merge_target = ""

    def actual_label(self):
        if self.width and self.height:
            return f"{self.width}×{self.height}"
        return "找不到符合所選編碼的格式" if getattr(self, "not_found", False) else "未知"

    def acceptable(self, width, height):
        if self.min_height:
            return height_ok(width, height, self.min_height)
        return resolution_ok(width, height, self.quality)

    def __call__(self, line):
        if line.startswith("__QCHK__|"):
            parts = line.split("|")
            if len(parts) >= 5:
                self.video_id = parts[1].strip()
                self.width, self.height, self.format_id = _to_int(parts[2]), _to_int(parts[3]), parts[4]
                self.vcodec = parts[5].strip() if len(parts) > 5 else ""
                self.acodec = parts[6].strip() if len(parts) > 6 else ""
                if self.log:
                    codec_text = f"；影片 {codec_friendly(self.vcodec)}、音訊 {codec_friendly(self.acodec)}" if (self.vcodec or self.acodec) else ""
                    self.log(f"  [畫質] 實際選到 {self.actual_label()}（格式 {self.format_id}{codec_text}）")
                if self.required and not self.acceptable(self.width, self.height):
                    self.reason = "low_quality"
                    return "abort"
                if self.require_mp4 and not mp4_compatible(self.vcodec, self.acodec):
                    self.reason = "container_incompatible"
                    return "abort"
            return "hide"
        if line.startswith("__FILE__|"):
            self.filepath = line.split("|", 1)[1].strip()
            return "hide"
        m = re.match(r"\[download\] Destination:\s*(.+)$", line)
        if m:
            self.dest_paths.append(m.group(1).strip())
        m = re.search(r"Writing video thumbnail .*? to:\s*(.+)$", line)
        if m:
            self.thumb_paths.append(m.group(1).strip())
        m = re.search(r'\[Merger\] Merging formats into "(.+)"', line)
        if m:
            self.merge_target = m.group(1).strip()
        low = _normalize_error_text(line)
        if "rate-limited by youtube" in low or "rate limited by youtube" in low:
            self.reason = "rate_limited"
            return "abort"
        return None

# ───────── deno：明確告訴 yt-dlp 使用同資料夾的 deno.exe ─────────
# 從捷徑啟動時工作目錄可能不是程式資料夾，yt-dlp 自行尋找 deno 可能失敗；
# --js-runtimes 自 yt-dlp 2025.11.12 起才有，舊版帶這個參數會直接報錯，因此先檢查版本。
_JS_RUNTIME_MIN_VERSION = (2025, 11, 12)
_JS_RUNTIME_CACHE = {"key": None, "ok": False}
_JS_RUNTIME_LOCK = threading.Lock()


def _parse_ytdlp_version(text):
    m = re.search(r"(\d{4})\.(\d{1,2})\.(\d{1,2})", text or "")
    return tuple(int(x) for x in m.groups()) if m else None


def ytdlp_supports_js_runtimes():
    """依 yt-dlp.exe 的修改時間與大小快取版本判斷結果；更新 yt-dlp 後會自動重新判斷。"""
    try:
        st = Path(YTDLP_BIN).stat()
    except OSError:
        return False
    key = (st.st_mtime_ns, st.st_size)
    with _JS_RUNTIME_LOCK:
        if _JS_RUNTIME_CACHE["key"] != key:
            ver = _parse_ytdlp_version(get_tool_version(YTDLP_BIN, ["--version"]))
            _JS_RUNTIME_CACHE["key"], _JS_RUNTIME_CACHE["ok"] = key, bool(ver and ver >= _JS_RUNTIME_MIN_VERSION)
        return _JS_RUNTIME_CACHE["ok"]


def js_runtime_args():
    if has_deno() and ytdlp_supports_js_runtimes():
        return ["--js-runtimes", f"deno:{DENO_BIN}"]
    return []


def build_base_cmd(use_cookies): return [YTDLP_BIN] + js_runtime_args() + (COOKIES.cookie_args() if use_cookies else [])
def _cmd_has_cookie_args(cmd): return "--cookies" in cmd or "--cookies-from-browser" in cmd


# ───────── 讀取型指令（分析、取名稱、取狀態）：統一編碼、逾時、可被「停止」中斷 ─────────
CANCEL_EVENT = None      # 由 App 啟動時指定為 self.cancel_event


class CaptureResult:
    def __init__(self, returncode, stdout="", stderr="", status="ok"):
        self.returncode, self.stdout, self.stderr, self.status = returncode, stdout, stderr, status

    @property
    def ok(self):
        return self.status == "ok" and self.returncode == 0

    def error_text(self):
        if self.status == "timeout":
            return "執行逾時（網路可能卡住）"
        if self.status == "cancelled":
            return "已被使用者停止"
        if self.status == "error":
            return self.stderr or "無法執行程式"
        return summarize_ytdlp_error((self.stderr or "") + "\n" + (self.stdout or ""), self.returncode)


def run_capture(cmd, timeout=120, cancel_event=None):
    """執行外部程式並收集輸出（不即時顯示）。
    與 run_stream 相同的環境變數與解碼方式（UTF-8 失敗再退回系統編碼），避免日文標題變亂碼；
    逾時或按「停止」時結束整個程序樹。"""
    if cancel_event is None:
        cancel_event = CANCEL_EVENT
    try:
        extra_kwargs = {} if _IS_WINDOWS else {"start_new_session": True}
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                             env=_child_env(), **_no_window_kwargs(), **extra_kwargs)
    except Exception as exc:
        return CaptureResult(1, "", str(exc), "error")
    box = {}

    def _reader():
        try:
            box["out"], box["err"] = p.communicate()
        except Exception as exc:
            box["exc"] = exc

    t = threading.Thread(target=_reader, daemon=True)
    t.start()
    deadline = time.time() + timeout if timeout else None
    status = "ok"
    while t.is_alive():
        t.join(0.3)
        if not t.is_alive():
            break
        if cancel_event is not None and cancel_event.is_set():
            status = "cancelled"
        elif deadline and time.time() > deadline:
            status = "timeout"
        if status != "ok":
            _kill_process_tree(p)
            t.join(5)
            break
    for pipe in (p.stdout, p.stderr):       # 逾時 / 停止時 communicate 可能沒跑完，確保管線關閉
        try:
            if pipe and not pipe.closed: pipe.close()
        except Exception:
            pass
    out = _decode_output(box.get("out") or b"")
    err = _decode_output(box.get("err") or b"")
    rc = p.returncode if p.returncode is not None else 1
    return CaptureResult(rc if status == "ok" else (rc or 1), out, err, status)


# ───────── 下載紀錄（--download-archive） ─────────
ARCHIVE_VIDEO_NAME = "download_archive.txt"
ARCHIVE_AUDIO_NAME = "download_archive_audio.txt"     # 純音檔另外記錄，避免下載過音檔後影片被略過
_ARCHIVE_SKIP_MARK = "already been recorded in the archive"


def archive_path_for(records_dir, quality):
    """下載紀錄放在 records/清單名稱/ 底下。"""
    return Path(records_dir) / (ARCHIVE_AUDIO_NAME if quality == "audio" else ARCHIVE_VIDEO_NAME)


# ───────── 各清單的紀錄檔資料夾 ─────────
NOCHAT_ARCHIVE_NAME = "nochat_archive.txt"    # 確認沒有聊天室重播的影片 ID（漏抓排查不會再判定缺聊天室）
FAILED_LIST_NAME = "failed_list.txt"
VIDEO_LIST_NAME = "video_list.json"           # 每次分析完自動保存，可用「載入清單紀錄」離線排查


def list_records_dir(list_name, save_dir=None, log=None):
    """回傳 records/清單名稱/（必要時建立），並把舊版放在下載資料夾內的紀錄檔搬過來（不覆蓋）。"""
    name = sanitize_path_component(list_name or "list")
    rec = RECORDS_DIR / name
    try:
        rec.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
    legacy_root = Path(save_dir if save_dir is not None else OUTPUT.save_dir) / name
    moved = []
    for old, new in ((legacy_root / ARCHIVE_VIDEO_NAME, rec / ARCHIVE_VIDEO_NAME),
                     (legacy_root / ARCHIVE_AUDIO_NAME, rec / ARCHIVE_AUDIO_NAME),
                     (legacy_root / f"{name}_失敗清單.txt", rec / FAILED_LIST_NAME)):
        if _move_if_absent(old, new):
            moved.append(old.name)
    if moved and log:
        log(f"[紀錄檔] 已把舊位置的 {', '.join(moved)} 搬到 {rec}")
    return rec


def append_ids(path, ids, prefix="youtube"):
    """把影片 ID 追加到紀錄檔（已存在的不重複寫）。回傳實際新增的數量。"""
    path = Path(path)
    have = archive_ids(path) if prefix == "youtube" else set()
    new = [i for i in dict.fromkeys(ids) if i and i not in have]
    if not new:
        return 0
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        for i in new:
            f.write(f"{prefix} {i}\n")
    return len(new)


def save_video_list(rec_dir, list_name, mode, use_category_subdir, items, source=""):
    """把分析結果存成 video_list.json，之後不必再向 YouTube 抓清單也能做漏抓排查。"""
    data = {"name": list_name, "mode": mode, "use_category_subdir": bool(use_category_subdir), "source": source,
            "saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "items": [dict(v, category=c) for v, c in items]}
    _atomic_write_text(Path(rec_dir) / VIDEO_LIST_NAME, json.dumps(data, ensure_ascii=False, indent=1))


def load_video_list(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    items = []
    for v in data.get("items") or []:
        v = dict(v)
        cat = v.pop("category", "videos")
        items.append((v, cat))
    return data, items


def archive_ids(path):
    """讀取下載紀錄檔內的 YouTube 影片 ID。"""
    ids = set()
    try:
        for line in Path(path).read_text(encoding="utf-8", errors="ignore").splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[0].lower() == "youtube":
                ids.add(parts[1])
    except Exception:
        pass
    return ids


def archive_remove(path, video_id):
    """把影片從下載紀錄移除（例如下載後才發現畫質不足而刪檔時，讓之後還能重新下載）。"""
    path = Path(path)
    if not video_id or not path.is_file():
        return False
    try:
        lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
        kept = [x for x in lines if not (len(x.split()) >= 2 and x.split()[1] == video_id)]
        if len(kept) == len(lines):
            return False
        tmp = path.with_name(path.name + ".tmp")
        tmp.write_text("\n".join(kept) + ("\n" if kept else ""), encoding="utf-8")
        os.replace(tmp, path)
        return True
    except Exception:
        return False


def is_archive_skip_text(text):
    return _ARCHIVE_SKIP_MARK in (text or "").lower()


# ───────── 漏抓排查（比對本機檔案與清單的影片 ID） ─────────
GAP_VIDEO_EXTS = (".mp4", ".mkv", ".webm", ".mov", ".ts", ".flv", ".avi", ".m4v")
GAP_AUDIO_EXTS = (".m4a", ".mp3", ".opus", ".aac", ".flac", ".wav", ".ogg")
# 未完成 / 中間檔：.part、.ytdl、-FragN、.temp.、分離串流 .f137.mp4
_GAP_PARTIAL_RE = re.compile(r"(\.part(-Frag\d+)?$)|(\.ytdl$)|(-Frag\d+$)|(\.temp\.)|(\.f\d+(?:-[\w]+)?\.[A-Za-z0-9]+(\.part)?$)", re.I)
WIN_PATH_MAX = 259          # Windows 傳統路徑上限（MAX_PATH 260 含結尾字元）
NAME_BYTES_MAX = 255        # NAS（ext4 / Btrfs）單一檔名上限為 255 位元組，日文一字 3 位元組
GAP_DEFAULT_CHAT_CATEGORIES = ("streams", "videos")


def classify_media_name(name):
    """依檔名判斷種類：video / audio / chat / chat? (.json 需看內容) / partial / None（不相關）。"""
    low = name.lower()
    if low.endswith(".info.json"):
        return None
    if _GAP_PARTIAL_RE.search(name):
        return "partial"
    if low.endswith(".live_chat.json"):
        return "chat"
    if low.endswith(".json"):
        return "chat?"
    if low.endswith(GAP_VIDEO_EXTS):
        return "video"
    if low.endswith(GAP_AUDIO_EXTS):
        return "audio"
    return None


def looks_like_chat_json(path):
    """長檔名改存成「原檔名.json」的聊天室：讀開頭確認是 yt-dlp 的聊天室格式。"""
    try:
        with open(path, "rb") as f:
            head = f.read(8192)
        return b"ChatItemAction" in head or b"liveChatTextMessageRenderer" in head
    except Exception:
        return False


def find_ids_in_name(name, idset):
    """只認清單裡的影片 ID：逐一取檔名中所有 11 字元片段比對，避免把一般單字誤認成 ID。"""
    found = set()
    for i in range(0, max(0, len(name) - 10)):
        piece = name[i:i + 11]
        if piece in idset:
            found.add(piece)
    return found


def chat_stem_of(name):
    low = name.lower()
    if low.endswith(".live_chat.json"):
        return name[:-len(".live_chat.json")]
    if low.endswith(".json"):
        return name[:-len(".json")]
    return Path(name).stem


def scan_gap_folders(folders, idset, cancel_event=None, progress=None):
    """掃描資料夾，回傳 ({影片ID: {"video","audio","chat","partial": [路徑...]}}, 掃描檔案數)。
    folders: [(資料夾, 是否包含子資料夾)]。"""
    found = {}
    count = 0
    seen_dirs = set()

    def handle(dirpath, name):
        nonlocal count
        count += 1
        if progress and count % 500 == 0:
            progress(count)
        ids = find_ids_in_name(name, idset)
        if not ids:
            return
        kind = classify_media_name(name)
        if kind is None:
            return
        full = os.path.join(dirpath, name)
        try:
            size = os.path.getsize(full)
        except OSError:
            return
        if kind == "chat?":
            if size == 0 or not looks_like_chat_json(full):
                return
            kind = "chat"
        if size == 0:
            kind = "partial"
        for vid in ids:
            slot = found.setdefault(vid, {"video": [], "audio": [], "chat": [], "partial": []})
            if full not in slot[kind]:
                slot[kind].append(full)

    for folder, recursive in folders:
        if cancel_event is not None and cancel_event.is_set():
            break
        folder = os.path.abspath(str(folder))
        if not os.path.isdir(folder):
            continue
        if recursive:
            for dirpath, dirnames, filenames in os.walk(folder):
                if cancel_event is not None and cancel_event.is_set():
                    break
                real = os.path.normcase(os.path.abspath(dirpath))
                if real in seen_dirs:
                    dirnames[:] = []
                    continue
                seen_dirs.add(real)
                # 不掃描本程式的紀錄檔資料夾
                dirnames[:] = [d for d in dirnames if d != DATA_DIR.name]
                for name in filenames:
                    handle(dirpath, name)
        else:
            real = os.path.normcase(folder)
            if real in seen_dirs:
                continue
            seen_dirs.add(real)
            try:
                names = [n for n in os.listdir(folder) if os.path.isfile(os.path.join(folder, n))]
            except OSError:
                continue
            for name in names:
                handle(folder, name)
    return found, count


def evaluate_gap(items, found, chat_categories, audio_counts=False, nochat_ids=(), archived_ids=(), probe_duration=None):
    """依掃描結果判定每部影片的狀態與補抓方式。
    mode：None＝完整、chat＝只補聊天室、video＝只補影片（放在聊天室旁）、
          redo＝疑似不完整，另存一份、both＝依正常結構下載（需要時含聊天室）。"""
    results = {}
    empty = {"video": [], "audio": [], "chat": [], "partial": []}
    nochat_ids, archived_ids = set(nochat_ids), set(archived_ids)
    for video, category in items:
        vid = video.get("id") or ""
        if not vid:
            continue
        f = found.get(vid, empty)
        media = list(f["video"]) + (list(f["audio"]) if audio_counts else [])
        suspect = []
        expected = float(video.get("duration") or 0)
        if probe_duration and expected > 0:
            for p in media:
                d = probe_duration(p)
                if d and d < expected * 0.97 - 5:
                    suspect.append(p)
        good = [p for p in media if p not in suspect]
        check_chat = category in chat_categories and vid not in nochat_ids
        has_chat = bool(f["chat"])
        r = {"mode": None, "anchor": "", "anchor_stem": "", "check_chat": check_chat, "checked": False,
             "category": category, "files": f, "suspect": suspect}
        if good:
            if has_chat or not check_chat:
                r["status"] = "✓ 完整"
            else:
                r.update(status="缺聊天室", mode="chat", anchor=good[0], anchor_stem=Path(good[0]).stem, checked=True)
        elif suspect:
            r.update(status="疑似不完整", mode="redo", anchor=suspect[0], anchor_stem=Path(suspect[0]).stem, checked=True)
            r["check_chat"] = check_chat and not has_chat
        elif has_chat:
            chat = f["chat"][0]
            r.update(status="只有聊天室", mode="video", anchor=chat, anchor_stem=chat_stem_of(os.path.basename(chat)), checked=True)
        elif f["partial"]:
            r.update(status="有殘檔", mode="both", checked=True)
        elif vid in archived_ids:
            r.update(status="紀錄有、檔案不在", mode="both", checked=False)    # 可能搬走或刪除，由使用者決定
        else:
            r.update(status="未下載", mode="both", checked=True)
        if not audio_counts and f["audio"] and not good:
            r["status"] += "（另有純音檔）"
        if len(good) > 1:
            r["status"] += f"（重複 {len(good)} 份）"
        results[vid] = r
    return results


def anchor_dir_of(plan):
    return Path(plan["anchor"]).parent


def path_fits(path):
    p = Path(path)
    return len(str(p)) <= WIN_PATH_MAX and len(p.name.encode("utf-8")) <= NAME_BYTES_MAX


def _unique_path(path):
    path = Path(path)
    if not path.exists():
        return path
    name = path.name
    base, ext = (name[:-len(".live_chat.json")], ".live_chat.json") if name.lower().endswith(".live_chat.json") else (path.stem, path.suffix)
    n = 1
    while True:
        cand = path.with_name(f"{base} ({n}){ext}")
        if not cand.exists():
            return cand
        n += 1


def choose_chat_target(final_dir, stem, video_id=""):
    """聊天室檔名：原檔名.live_chat.json → 太長改原檔名.json → 仍太長則縮短標題並保留影片 ID。
    回傳 (路徑, 方式)；方式為 live_chat / json / truncated。"""
    final_dir = Path(final_dir)
    for name, kind in ((f"{stem}.live_chat.json", "live_chat"), (f"{stem}.json", "json")):
        if path_fits(final_dir / name):
            return _unique_path(final_dir / name), kind
    head = stem.replace(video_id, "").rstrip(" -_[]()") if video_id else stem
    tail = f"-{video_id}.json" if video_id else ".json"
    while head:
        cand = final_dir / f"{head}{tail}"
        if path_fits(cand):
            return _unique_path(cand), "truncated"
        head = head[:-1].rstrip(" -_")
    return _unique_path(final_dir / (f"{video_id}.json" if video_id else "chat.json")), "truncated"


def video_template_next_to(anchor_dir, stem):
    """補影片時沿用聊天室檔名；預留中間檔名（.f399-1.webm.part）的長度。
    放不下時回傳 (None, 可用字元數)，改用一般檔名模板並以 --trim-filenames 截短。"""
    anchor_dir = Path(anchor_dir)
    probe = anchor_dir / f"{stem}.f999-10.webm.part"
    if path_fits(probe):
        return str(anchor_dir / f"{stem}.%(ext)s"), None
    room = WIN_PATH_MAX - len(str(anchor_dir)) - 1 - 20
    return None, max(20, min(room, 80))


def write_gap_report(path, list_name, folders, options, items, results, scanned):
    lines = [f"漏抓排查報告：{list_name}", f"時間：{time.strftime('%Y-%m-%d %H:%M:%S')}",
             f"掃描檔案數：{scanned}", "排查資料夾："]
    lines += [f"  {'[含子資料夾] ' if rec else '[僅此層]　　 '}{d}" for d, rec in folders]
    lines += [f"選項：{options}", ""]
    groups = {}
    for video, _cat in items:
        r = results.get(video.get("id") or "")
        if r:
            groups.setdefault(r["status"].split("（")[0], []).append((video, r))
    order = ["缺聊天室", "只有聊天室", "疑似不完整", "有殘檔", "紀錄有、檔案不在", "未下載", "✓ 完整"]
    for key in order + [k for k in groups if k not in order]:
        rows = groups.get(key)
        if not rows:
            continue
        lines.append(f"■ {key}（{len(rows)} 部）")
        for video, r in rows:
            lines.append(f"  - [{r['category']}] {video.get('title', '')} | ID={video.get('id', '')} | {r['status']}")
            for kind in ("video", "audio", "chat", "partial"):
                for p in r["files"][kind]:
                    lines.append(f"      {kind}: {p}")
            for p in r["suspect"]:
                lines.append(f"      疑似不完整: {p}")
        lines.append("")
    _atomic_write_text(path, "\n".join(lines) + "\n")


# ───────── 片段下載（yt-dlp --download-sections） ─────────
SEGMENT_DIR_NAME = "segments"
SEGMENT_QUEUE_FILE = SETTINGS_DIR / "segment_queue.json"
_YT_T_RE = re.compile(r"^(?:(\d+)h)?(?:(\d+)m)?(?:(\d+(?:\.\d+)?)s?)?$", re.I)


def parse_youtube_time_param(value):
    """YouTube 網址的 t= / start= 參數：123、123s、1h2m3s、2m30s。回傳毫秒，無法解析回傳 None。"""
    value = (value or "").strip()
    if not value:
        return None
    m = _YT_T_RE.match(value)
    if not m or not any(m.groups()):
        return parse_time_ms(value)          # 也接受 1:02:03 這類寫法
    h, mi, sec = (float(x) if x else 0 for x in m.groups())
    return int(round((h * 3600 + mi * 60 + sec) * 1000))


# ───────── 片段批次貼上（格式同 ffmpeg 裁切工具、yt-enhancer 的「複製片段格式」） ─────────
# 每行：開始~結束 檔名（檔名可省略、可含空格）；分隔符號接受 ~ - ～ 〜；時間需含冒號（MM:SS 或 HH:MM:SS，毫秒可省略）
# 起訖時間先寬鬆擷取，再交給 parse_time_ms() 判斷，錯誤訊息才能指出是哪個時間不正確
_SEG_BATCH_LINE_RE = re.compile(r"^\s*([^\s~\-\uFF5E\u301C]+)\s*[~\-\uFF5E\u301C]\s*(\S+)(?:\s+(.*?))?\s*$")


def segment_video_key(url):
    """重複判斷用：同一部影片的不同網址寫法（youtu.be、watch?v=…&t=）視為相同；取不到 ID 時用網址本身。"""
    return extract_video_id(url) or (url or "").strip()


def parse_segment_batch(text, url="", existing=()):
    """解析批次貼上的多行片段。
    existing：佇列中已有的項目（含 url、start_ms、end_ms），用來略過重複。
    回傳 {"items": [{"line", "start_ms", "end_ms", "name"}], "errors": [(行號, 原因)], "duplicates": [(行號, 原因)]}。"""
    key = segment_video_key(url)
    queued = {(segment_video_key(it.get("url")), it.get("start_ms") or 0, it.get("end_ms")) for it in existing}
    seen = {}
    items, errors, duplicates = [], [], []
    for n, raw in enumerate((text or "").splitlines(), 1):
        line = raw.replace("\ufeff", "").strip()
        if not line:
            continue                                     # 空白行直接略過
        m = _SEG_BATCH_LINE_RE.match(line)
        if not m:
            errors.append((n, "格式不符，應為「開始~結束 檔名」")); continue
        st_text, en_text, name = m.group(1), m.group(2), (m.group(3) or "").strip()
        st = parse_time_ms(st_text) if ":" in st_text else None    # 不接受純秒數，避免把一般文字誤判成時間
        en = parse_time_ms(en_text) if ":" in en_text else None
        if st is None:
            errors.append((n, f"開始時間格式不正確（{st_text}）")); continue
        if en is None:
            errors.append((n, f"結束時間格式不正確（{en_text}）")); continue
        if en <= st:
            errors.append((n, "結束時間必須晚於開始時間")); continue
        ident = (key, st, en)
        if ident in queued:
            duplicates.append((n, "與佇列中的項目重複")); continue
        if ident in seen:
            duplicates.append((n, f"與第 {seen[ident]} 行重複")); continue
        seen[ident] = n
        items.append({"line": n, "start_ms": st, "end_ms": en, "name": name})
    return {"items": items, "errors": errors, "duplicates": duplicates}


def parse_segment_url(text):
    """解析片段網址：回傳 {"url", "start_ms", "is_clip"}。
    t= / start= 參數會帶入開始時間；/clip/ 剪輯片段連結的時間由 yt-dlp 讀取（下載時再取得）。"""
    from urllib.parse import urlparse, parse_qs
    text = (text or "").strip()
    if re.fullmatch(r"[\w-]{11}", text):
        text = f"https://youtu.be/{text}"
    result = {"url": text, "start_ms": None, "is_clip": "/clip/" in text}
    try:
        u = urlparse(text)
        qs = parse_qs(u.query)
        for key in ("t", "start"):
            if key in qs:
                result["start_ms"] = parse_youtube_time_param(qs[key][0])
                break
        if result["start_ms"] is None and u.fragment.startswith("t="):
            result["start_ms"] = parse_youtube_time_param(u.fragment[2:])
    except Exception:
        pass
    return result


def section_seconds(ms):
    """毫秒 → yt-dlp --download-sections 使用的秒數字串（去掉多餘的 0）。"""
    text = f"{ms / 1000:.3f}".rstrip("0").rstrip(".")
    return text or "0"


def build_section_arg(start_ms, end_ms):
    return f"*{section_seconds(start_ms or 0)}-{section_seconds(end_ms) if end_ms else 'inf'}"


def segment_tag(start_ms, end_ms):
    """檔名用的時間標記：01h23m45s-01h25m10s（有毫秒時寫成 45.5s）；結束留空寫 end。"""
    def one(ms):
        h, rest = divmod(int(ms), 3_600_000)
        mi, rest = divmod(rest, 60_000)
        sec = rest / 1000
        s = f"{sec:06.3f}".rstrip("0").rstrip(".") if rest % 1000 else f"{int(sec):02d}"
        return f"{h:02d}h{mi:02d}m{s}s"
    return f"{one(start_ms or 0)}-{one(end_ms) if end_ms else 'end'}"


def format_clock(ms):
    """佇列顯示用：H:MM:SS，有毫秒才顯示小數。"""
    if ms is None:
        return "（到結尾）"
    text = format_time_ms(ms)
    return text[:-4] if text.endswith(".000") else text.rstrip("0")


def fetch_segment_info(url, use_cookies):
    """讀取片段來源影片資訊；剪輯片段（/clip/）會帶回 section_start / section_end。失敗回傳 (None, 原因)。"""
    r = run_capture(build_base_cmd(use_cookies) + ["--no-playlist", "--skip-download", "--no-warnings", "-J"]
                    + YOUTUBE_EXTRACTOR_ARGS + [url], timeout=180)
    if not r.ok or not r.stdout.strip():
        return None, r.error_text()
    try:
        o = json.loads(r.stdout)
    except Exception as exc:
        return None, f"無法解析影片資訊：{exc}"
    def ms(v):
        return int(round(float(v) * 1000)) if v not in (None, "") else None
    return {"id": o.get("id") or "", "title": o.get("title") or "(無標題)",
            "webpage_url": o.get("webpage_url") or url, "duration": o.get("duration") or 0,
            "live_status": o.get("live_status") or "", "upload_date": o.get("upload_date") or "",
            "availability": o.get("availability") or "",
            "section_start_ms": ms(o.get("section_start")), "section_end_ms": ms(o.get("section_end"))}, ""


# ───────── 片段成品檢查 / 本機裁切 ─────────
NOTHING_ENCODED_MARK = "nothing was encoded"     # ffmpeg：時間範圍內沒有任何內容
POST_LIVE_RECHECK_SECONDS = 600                  # 等待 YouTube 處理直播存檔：每 10 分鐘重查
POST_LIVE_MAX_WAIT_SECONDS = 24 * 3600           # 最多等 24 小時
FULL_SOURCE_DIR_NAME = "_full_source"            # 「整部下載再裁切」的整部影片暫存資料夾（在片段輸出資料夾內）


def probe_playable(path):
    """讀取檔案中「真正可播放」的影像 / 音訊（內嵌縮圖 attached_pic 不算影像）與時長。"""
    cmd = [FFPROBE_BIN, "-v", "error", "-show_entries",
           "format=duration:stream=codec_type,duration:stream_disposition=attached_pic", "-of", "json", str(path)]
    r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=60, **_no_window_kwargs())
    if r.returncode != 0:
        raise RuntimeError(r.stderr.strip() or "ffprobe 無法讀取")
    data = json.loads(r.stdout or "{}")
    streams = data.get("streams") or []
    video = [s for s in streams if s.get("codec_type") == "video" and not (s.get("disposition") or {}).get("attached_pic")]
    audio = [s for s in streams if s.get("codec_type") == "audio"]
    duration = _to_float((data.get("format") or {}).get("duration"))
    if duration <= 0:
        duration = max([_to_float(s.get("duration")) for s in video + audio] or [0.0])
    return {"video": bool(video), "audio": bool(audio), "duration": duration}


def validate_clip(path, expected_seconds=None, audio_only=False, probe=None):
    """片段成品檢查：檔案存在、有真正的影像（純音檔則看音訊）、時長達到預期的 90%。回傳 (是否合格, 原因)。"""
    p = Path(path) if path else None
    if not p or not p.is_file() or p.stat().st_size == 0:
        return False, "沒有產生檔案"
    try:
        info = (probe or probe_playable)(p)
    except Exception as exc:
        return False, f"無法讀取成品：{exc}"
    if audio_only:
        if not info["audio"]:
            return False, "檔案裡沒有音訊"
    elif not info["video"]:
        return False, "檔案裡沒有影像（只有縮圖或空檔）"
    dur = info["duration"] or 0
    if expected_seconds and expected_seconds > 0:
        if dur < expected_seconds * 0.9 - 1:
            return False, f"時長只有 {dur:.1f} 秒（預期約 {expected_seconds:.1f} 秒）"
    elif dur <= 0.5:
        return False, "時長為 0"
    return True, ""


def local_segment_stem(name, info, filename_order, tag):
    """本機裁切的片段檔名（不含副檔名）：有自訂名稱用「名稱 [時間]」，否則依檔名模板順序組「日期-標題-ID [時間]」。"""
    if name:
        return f"{sanitize_path_component(name)} [{tag}]"
    d = info.get("upload_date") or ""
    values = {"date": f"{d[:4]}-{d[4:6]}-{d[6:8]}" if len(d) == 8 else "",
              "title": sanitize_path_component(info.get("title") or ""), "id": info.get("id") or ""}
    parts = [values[k] for k in (filename_order or ["date", "title", "id"]) if values.get(k)]
    return f"{'-'.join(parts) or values['id'] or 'segment'} [{tag}]"


def clip_output_ext(src_ext, precise):
    """本機裁切的副檔名：沿用整部影片；精確模式要重新編碼成 H.264，WebM 放不下，改用 MKV。"""
    ext = (src_ext or ".mp4").lower()
    return ".mkv" if (precise and ext == ".webm") else ext


def build_cut_command(src, dst, start_ms, end_ms, precise, has_video=True):
    """從整部影片切出片段。精確：-ss 放在 -i 前並重新編碼（準確到格）；快速：直接複製（起點對齊關鍵影格）。"""
    cmd = [FFMPEG_BIN, "-hide_banner", "-nostdin", "-y", "-ss", section_seconds(start_ms or 0), "-i", str(src)]
    if end_ms:
        cmd += ["-t", section_seconds(end_ms - (start_ms or 0))]
    cmd += ["-map", "0:v:0?", "-map", "0:a:0?"]
    if precise and has_video:
        cmd += ["-c:v", "libx264", "-preset", "veryfast", "-crf", "18", "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "192k"]
    else:
        cmd += ["-c", "copy", "-avoid_negative_ts", "make_zero"]
    if str(dst).lower().endswith((".mp4", ".m4a", ".mov")):
        cmd += ["-movflags", "+faststart"]
    return cmd + [str(dst)]


# ───────── Shorts 判斷 ─────────
SHORTS_MAX_SECONDS = 180          # YouTube 自 2024-10 起 Shorts 上限 3 分鐘（需搭配直式畫面判斷）
SHORTS_FALLBACK_SECONDS = 60      # 拿不到長寬時的保守判斷


def is_short_video(video):
    """網址含 /shorts/ → Shorts；有長寬 → 直式（含方形）且 ≤180 秒；拿不到長寬 → ≤60 秒。"""
    for key in ("source_url", "url", "webpage_url"):
        if "/shorts/" in (video.get(key) or ""):
            return True
    try:
        duration = float(video.get("duration") or 0)
    except (TypeError, ValueError):
        duration = 0
    if duration <= 0:
        return False
    w, h = _to_int(video.get("width")), _to_int(video.get("height"))
    if w and h:
        return h >= w and duration <= SHORTS_MAX_SECONDS
    return duration <= SHORTS_FALLBACK_SECONDS

def _child_env():
    env = os.environ.copy()
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    return env


def _decode_output(raw):
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        import locale
        return raw.decode(locale.getpreferredencoding(False) or "cp950", errors="replace")


def _progress_percent(line):
    m = re.search(r"(\d+(?:\.\d+)?)%", line)
    return float(m.group(1)) if m else None


DISK_FULL_CALLBACK = None
PROGRESS_CALLBACK = None     # 由 App 指定：收到 yt-dlp 進度列時更新進度條（參數：百分比或 None＝無法計算）
_DISK_FULL_MARKERS = ("no space left on device", "errno 28", "not enough space on the disk",
                      "there is not enough space", "disk full", "disk quota exceeded")


def is_disk_full_text(text):
    low = (text or "").lower()
    return any(marker in low for marker in _DISK_FULL_MARKERS)


def _kill_process_tree(p):
    """強制結束程序及其所有子程序。
    yt-dlp.exe 是打包版，真正的下載與 ffmpeg 都是子程序；只 terminate 外層，ffmpeg 會繼續錄製並鎖住檔案。"""
    try:
        if _IS_WINDOWS:
            subprocess.run(["taskkill", "/PID", str(p.pid), "/T", "/F"], capture_output=True, timeout=20, **_no_window_kwargs())
        else:
            os.killpg(os.getpgid(p.pid), signal.SIGKILL)
    except Exception:
        pass
    try:
        p.kill()
    except Exception:
        pass


def run_stream(cmd, log, cancel_event=None, line_hook=None):
    """執行外部程式並即時輸出。進度列會節流（每 10% 或每 15 秒一次），避免刷出上萬行。"""
    log("  " + " ".join(map(str, cmd)))
    output = []
    last_bucket = -1
    last_log_time = 0.0
    disk_full_hit = False
    hook_abort = False
    last_bar_time = 0.0
    stop_watch = threading.Event()
    try:
        extra_kwargs = {} if _IS_WINDOWS else {"start_new_session": True}
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, bufsize=0,
                             env=_child_env(), **_no_window_kwargs(), **extra_kwargs)
        if cancel_event is not None:
            def _watch_cancel():
                # 即使程式一直沒有輸出（讀取被卡住），按「停止」也能立刻結束整個程序樹
                while not stop_watch.is_set():
                    if cancel_event.is_set():
                        _kill_process_tree(p)
                        return
                    time.sleep(0.3)
            threading.Thread(target=_watch_cancel, daemon=True).start()
        buffer = b""
        while True:
            chunk = p.stdout.read(4096)
            if not chunk:
                break
            buffer += chunk
            parts = re.split(rb"[\r\n]+", buffer)
            buffer = parts.pop()
            for raw in parts:
                line = _decode_output(raw).rstrip()
                if not line:
                    continue
                if is_disk_full_text(line):
                    disk_full_hit = True
                    output.append(line); log(line)
                    break
                if line_hook is not None:
                    verdict = line_hook(line)
                    if verdict == "hide":
                        continue
                    if verdict == "abort":
                        hook_abort = True
                        output.append(line); log(line)
                        break
                if "] Opening '" in line and "' for reading" in line:
                    continue
                is_progress = (line.startswith("[download]") and ("% of" in line or "(frag" in line or " at " in line)
                               and "Destination" not in line and "Got error" not in line
                               and _ARCHIVE_SKIP_MARK not in line.lower()) or line.startswith("frame=")
                if is_progress:
                    pct = _progress_percent(line)
                    now = time.time()
                    if PROGRESS_CALLBACK and line.startswith("[download]") and (now - last_bar_time >= 0.3 or (pct or 0) >= 100):
                        last_bar_time = now      # 進度條每 0.3 秒最多更新一次（紀錄視窗仍維持 10% / 15 秒節流）
                        try: PROGRESS_CALLBACK(pct)
                        except Exception: pass
                    bucket = int(pct // 10) if pct is not None else -1
                    if (pct is not None and bucket != last_bucket) or now - last_log_time >= 15 or (pct is not None and pct >= 100):
                        last_bucket = bucket if pct is not None else last_bucket
                        last_log_time = now
                        log(line)
                    continue
                last_bucket = -1
                output.append(line)
                log(line)
            if disk_full_hit:
                log("[錯誤] 偵測到儲存空間已滿（No space left on device），已中止目前作業。")
                _kill_process_tree(p)
                if DISK_FULL_CALLBACK:
                    try: DISK_FULL_CALLBACK()
                    except Exception: pass
                break
            if hook_abort:
                _kill_process_tree(p)
                break
            if cancel_event and cancel_event.is_set():
                _kill_process_tree(p)
                break
        if buffer.strip() and not disk_full_hit and not hook_abort:
            line = _decode_output(buffer).rstrip()
            output.append(line); log(line)
        p.wait()
        return (p.returncode or (1 if (disk_full_hit or hook_abort) else 0)), "\n".join(output)
    except Exception as e:
        return 1, str(e)
    finally:
        stop_watch.set()


def summarize_ytdlp_error(text, returncode=None):
    """從 yt-dlp 輸出取出真正的錯誤原因，而不是最後一行進度。"""
    lines = [x.strip() for x in (text or "").splitlines() if x.strip()]
    for i in range(len(lines) - 1, -1, -1):
        if lines[i].startswith("ERROR"):
            msg = lines[i]
            if msg.rstrip(":") == "ERROR" and i + 1 < len(lines):
                msg = "ERROR: " + lines[i + 1]
            return msg
    for line in reversed(lines):
        if "Got error" in line or "error" in line.lower():
            return line
    return f"returncode={returncode}" if returncode is not None else "未知錯誤"


def get_live_status(url, use_cookies):
    r = run_capture(build_base_cmd(use_cookies)+["--no-warnings","-O","live_status",url], timeout=180)
    return r.stdout.strip().splitlines()[0].strip() if r.ok and r.stdout.strip() else ""

def get_dates_for_live(url, use_cookies):
    r = run_capture(build_base_cmd(use_cookies)+["--no-warnings","-O","live_start_time","-O","upload_date","-O","release_date",url], timeout=180)
    x = [s.strip() for s in r.stdout.strip().splitlines()] if r.ok else []
    x = [("" if s in ("NA", "None") else s) for s in x]
    return {"live_start_time":x[0] if len(x)>0 else "", "upload_date":x[1] if len(x)>1 else "", "release_date":x[2] if len(x)>2 else ""}

def choose_date_prefix(status, dates):
    raw = dates.get("live_start_time") if status == "is_live" else dates.get("upload_date")
    raw = raw or dates.get("upload_date") or dates.get("release_date") or ""
    if re.fullmatch(r"\d{9,11}(?:\.\d+)?", raw or ""):
        # live_start_time 是 Unix 時間戳（秒），轉成本機日期
        try: return time.strftime("%Y-%m-%d", time.localtime(float(raw)))
        except (OverflowError, OSError, ValueError): return ""
    return f"{raw[:4]}-{raw[4:6]}-{raw[6:8]}" if len(raw) >= 8 and raw[:8].isdigit() else ""

def is_members_video(v): return (v.get("availability") or "").lower() in ("subscriber_only", "members_only", "needs_auth")

def extract_video_id(url):
    m = re.search(r'(?:v=|youtu\.be/|shorts/|live/)([\w\-]{11})', url or "")
    return m.group(1) if m else ""


def _video_info_from_json(o, url):
    return {"id": o.get("id", ""), "title": o.get("title") or "(無標題)",
            "url": o.get("webpage_url") or url, "upload_date": o.get("upload_date", "") or "",
            "duration_string": o.get("duration_string", "") or "", "duration": o.get("duration") or 0,
            "availability": o.get("availability", "") or "", "live_status": o.get("live_status", "") or "",
            "was_live": bool(o.get("was_live")), "width": o.get("width"), "height": o.get("height")}


BATCH_INFO_CHUNK = 40     # 文字檔分析：每次啟動 yt-dlp 處理的網址數


def fetch_videos_info_batch(urls, use_cookies, log, on_progress=None, cancel_event=None):
    """一次啟動 yt-dlp 讀取多個網址的影片資訊（-j -i），省下每個網址各啟動一次 yt-dlp.exe 的時間。
    回傳 {網址: 影片資訊或 None}。讀不到的網址會記下 yt-dlp 回報的原因。"""
    if cancel_event is None:
        cancel_event = CANCEL_EVENT
    by_id = {}
    for u in urls:
        by_id.setdefault(extract_video_id(u), []).append(u)
    results = {u: None for u in urls}
    done = 0
    for start in range(0, len(urls), BATCH_INFO_CHUNK):
        if cancel_event is not None and cancel_event.is_set():
            break
        chunk = urls[start:start + BATCH_INFO_CHUNK]
        cmd = (build_base_cmd(use_cookies) + ["--no-playlist", "--skip-download", "--no-warnings", "-j", "-i"]
               + YOUTUBE_EXTRACTOR_ARGS + chunk)
        try:
            extra_kwargs = {} if _IS_WINDOWS else {"start_new_session": True}
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 env=_child_env(), **_no_window_kwargs(), **extra_kwargs)
        except Exception as exc:
            log(f"   [錯誤] 無法執行 yt-dlp：{exc}")
            break
        stop_watch = threading.Event()
        deadline = time.time() + 120 + 60 * len(chunk)

        def _watch(proc=p):
            while not stop_watch.is_set():
                if (cancel_event is not None and cancel_event.is_set()) or time.time() > deadline:
                    _kill_process_tree(proc)
                    return
                time.sleep(0.3)

        threading.Thread(target=_watch, daemon=True).start()
        try:
            for raw in p.stdout:
                line = _decode_output(raw).strip()
                if line.startswith("{"):
                    try:
                        o = json.loads(line)
                    except Exception:
                        continue
                    for u in by_id.get(o.get("id", ""), []):
                        if results.get(u) is None:
                            results[u] = _video_info_from_json(o, u)
                            done += 1
                            log(f"   [{done}/{len(urls)}] ✓ {results[u]['title']}")
                            if on_progress: on_progress(done, len(urls))
                elif line.startswith("ERROR"):
                    m = re.search(r"\[youtube\]\s*([\w-]{11})", line)
                    for u in by_id.get(m.group(1) if m else "", []):
                        done += 1
                        log(f"   [{done}/{len(urls)}] ✗ {u}：{line[:200]}")
                        if on_progress: on_progress(done, len(urls))
            p.wait()
        finally:
            stop_watch.set()
            try: p.stdout.close()
            except Exception: pass
        if time.time() > deadline:
            log("   [錯誤] 讀取影片資訊逾時，這一批剩餘的網址會標示為「無法取得資訊」。")
    return results


def fetch_channel_videos_json(url, use_cookies, log):
    log(f"   - 正在抓取清單：{url}")
    # 大型頻道翻頁需要較久，逾時放寬；按「停止」仍可隨時中斷
    r = run_capture(build_base_cmd(use_cookies)+["--flat-playlist","--no-warnings","--print-json",url], timeout=1800)
    result=[]
    for line in r.stdout.splitlines():
        try:
            o=json.loads(line); ls=o.get("live_status", "") or ""
            if ls in ("is_live","is_upcoming") or o.get("is_live") or o.get("is_upcoming"): continue
            result.append({"id":o.get("id",""),"title":o.get("title") or "(無標題)","url":o.get("url") or o.get("webpage_url",""),"upload_date":o.get("upload_date", "") or "","duration_string":o.get("duration_string", "") or "","duration":o.get("duration") or 0,"availability":o.get("availability", "") or "","live_status":ls,"width":o.get("width"),"height":o.get("height")})
        except Exception: pass
    if r.status != "ok" or r.returncode != 0:
        # 失敗時明確告知原因，而不是只回傳空清單
        if r.status == "cancelled":
            log("   [中止] 已停止抓取清單。")
        else:
            log(f"   [錯誤] 抓取清單失敗：{r.error_text()}" + (f"（已取得 {len(result)} 部，清單可能不完整）" if result else ""))
    elif not result:
        log("   [提示] 這個來源沒有可下載的影片（可能為空、全部是直播中／預告，或需要 cookies）。")
    return result

def get_channel_name(url, use_cookies):
    for f in ("channel","uploader"):
        r=run_capture(build_base_cmd(use_cookies)+["--no-warnings","--playlist-items","1","-O",f,url], timeout=180)
        if r.status == "cancelled": break
        name = r.stdout.strip().splitlines()[0].strip() if r.stdout.strip() else ""
        if name and name != "NA": return name
    return "channel"

_CHANNEL_ID_RE = re.compile(r'/channel/(UC[\w\-]{22})', re.I)


def get_channel_meta(url, use_cookies):
    """一次取得頻道名稱與頻道 ID（--flat-playlist 只讀清單第一頁，不解析個別影片）。
    取不到時退回舊的逐欄位查詢；網址本身是 /channel/UC... 時直接從網址取 ID。"""
    m = _CHANNEL_ID_RE.search(url or "")
    channel_id = m.group(1) if m else ""
    name = ""
    r = run_capture(build_base_cmd(use_cookies) + ["--flat-playlist", "-J", "--playlist-items", "1", "--no-warnings", url], timeout=180)
    if r.status == "cancelled":
        return "channel", channel_id
    if r.ok and r.stdout.strip():
        try:
            o = json.loads(r.stdout)
            name = (o.get("channel") or o.get("uploader") or "").strip()
            cid = o.get("channel_id") or ""
            if not channel_id and cid.startswith("UC"):
                channel_id = cid
        except Exception:
            pass
    if not name:
        name = get_channel_name(url, use_cookies)
    return name, channel_id


def membership_playlist_url(channel_id):
    """頻道會員專區 → 會員限定影片播放清單：頻道 ID 開頭 UC 換成 UUMO。"""
    if not channel_id or not channel_id.startswith("UC"):
        return ""
    return f"https://www.youtube.com/playlist?list=UUMO{channel_id[2:]}"


def get_playlist_name(url, use_cookies):
    r=run_capture(build_base_cmd(use_cookies)+["--no-warnings","--playlist-items","1","-O","playlist_title",url], timeout=180)
    name = r.stdout.strip().splitlines()[0].strip() if r.stdout.strip() else ""
    return name if name and name != "NA" else "playlist"

# Excel：不顯示上傳日期，依分類分工作表，時長統一 HH:MM:SS，標題列具篩選。
def format_duration_hhmmss(seconds):
    try: total=int(seconds or 0)
    except (TypeError,ValueError): total=0
    if total <= 0: return ""
    h,r=divmod(total,3600); m,s=divmod(r,60)
    return f"{h:02d}:{m:02d}:{s:02d}"

CATEGORY_SHEET_ORDER=[("streams","直播存檔"),("videos","影片"),("shorts","Shorts"),("membership","會員專區")]
EXCEL_HEADERS=["編號","分類","時長","標題","影片ID","網址","會員限定"]
EXCEL_COL_WIDTHS=[6,10,10,60,14,45,10]

def _write_excel_sheet(ws,videos,label,status_map=None):
    # status_map：有漏抓排查結果時多一欄「排查狀態」
    headers=EXCEL_HEADERS+(["排查狀態"] if status_map else [])
    widths=EXCEL_COL_WIDTHS+([22] if status_map else [])
    for col,header in enumerate(headers,1):
        cell=ws.cell(1,col,header); cell.font=Font(bold=True,color="FFFFFF"); cell.fill=PatternFill("solid",fgColor="1F4E79")
    for row,v in enumerate(videos,2):
        vid=v.get("id",""); url=v.get("url") or f"https://youtu.be/{vid}"
        values=[row-1,label,format_duration_hhmmss(v.get("duration",0)),v.get("title",""),vid,url,"★ 是" if is_members_video(v) else "否"]
        if status_map: values.append(status_map.get(vid,""))
        for col,val in enumerate(values,1): ws.cell(row,col,val)
        ws.cell(row,6).hyperlink=url
    last=ws.cell(1,len(headers)).column_letter
    ws.auto_filter.ref=f"A1:{last}1"; ws.freeze_panes="A2"
    for i,width in enumerate(widths,1): ws.column_dimensions[ws.cell(1,i).column_letter].width=width

def export_to_excel(items,name,log,status_map=None):
    if not HAS_OPENPYXL: log("[錯誤] 缺少 openpyxl，無法匯出 Excel。"); return
    ensure_dir(OUTPUT.save_dir)
    path=OUTPUT.save_dir/f"{sanitize_path_component(name)}_影片清單.xlsx"
    grouped={k:[] for k,_ in CATEGORY_SHEET_ORDER}; others=[]
    for v,c in items:
        (grouped[c] if c in grouped else others).append(v)
    wb=openpyxl.Workbook(); used=False
    for key,label in CATEGORY_SHEET_ORDER:
        if not grouped[key]: continue
        ws=wb.active if not used else wb.create_sheet(); ws.title=label; used=True; _write_excel_sheet(ws,grouped[key],label,status_map)
    if others:
        ws=wb.active if not used else wb.create_sheet(); ws.title="其他"; used=True; _write_excel_sheet(ws,others,"其他",status_map)
    if not used:
        ws=wb.active; ws.title="影片清單"
        for i,h in enumerate(EXCEL_HEADERS,1): ws.cell(1,i,h)
        ws.auto_filter.ref=f"A1:{ws.cell(1,len(EXCEL_HEADERS)).column_letter}1"
    wb.save(path); log(f"[匯出完成] {path}")

_PLAYLIST_RE=re.compile(r'https?://(?:www\.)?youtube\.com/playlist\?list=',re.I)
_CHANNEL_RE=re.compile(r'https?://(?:www\.)?youtube\.com/(?:@[\w.\-]+|channel/UC[\w\-]+)',re.I)
_CHANNEL_TAB_RE=re.compile(r'/(streams|shorts|videos|membership)/?(?:\?.*)?$',re.I)
_YT_URL_RE=re.compile(r'https?://(?:www\.)?(?:youtube\.com/(?:watch\?v=|shorts/|live/)|youtu\.be/)[\w\-]{11}',re.I)
def is_playlist_url(u): return bool(_PLAYLIST_RE.match(u))
def is_channel_url(u): return bool(_CHANNEL_RE.match(u))
def get_channel_tab_from_url(u):
    m=_CHANNEL_TAB_RE.search(u); return m.group(1).lower() if m else None

def parse_urls_from_file(path):
    try: lines=Path(path).read_text(encoding="utf-8",errors="ignore").splitlines()
    except Exception: return []
    urls=[]
    for line in lines:
        if line.strip() and not line.strip().startswith("#"): urls+=_YT_URL_RE.findall(line)
    return list(dict.fromkeys(urls))

class QueueLogger:
    def __init__(self,q): self.q=q
    def __call__(self,msg): self.q.put(msg)

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.dnd_ok = False
        if HAS_DND:
            try:
                TkinterDnD._require(self)      # 在現有的 Tk 視窗載入 tkdnd，之後各元件即可註冊拖放目標
                self.dnd_ok = True
            except Exception:
                self.dnd_ok = False
        self.title(f"yt-dlp 快速下載器 v{APP_VERSION}"); self.geometry("1040x900"); self.minsize(920,720)
        self.log_queue = queue.Queue()
        self.ui_queue = queue.Queue()
        self.log = QueueLogger(self.log_queue)
        self.cancel_event = threading.Event()
        self.pause_event = threading.Event()
        self.disk_full_event = threading.Event()
        global DISK_FULL_CALLBACK, CANCEL_EVENT, PROGRESS_CALLBACK
        DISK_FULL_CALLBACK = self._on_disk_full
        PROGRESS_CALLBACK = lambda pct: self._run_on_ui_thread(self._set_bar, pct)
        CANCEL_EVENT = self.cancel_event      # 分析類指令也能被「停止」中斷
        self.worker_thread = None
        self.mode = None; self.all_videos_with_cat = []; self.channel_or_playlist_name = ""
        self.use_category_subdir = True; self.video_checked = {}; self.batch_urls = []
        self._channel_context = None; self._single_video_info = None
        self.gap_plan = {}; self._last_input = ""      # 漏抓排查結果、目前清單的來源網址
        self.item_status = {}; self.last_failed = {"video": [], "chat": []}
        self.batch_sleep_range = (5, 15); self._chat_forced = False
        self._last_view = None; self._scanning = False; self._preferred_preset = "balanced"
        migrate_legacy_settings()      # 舊版 gui_settings.json → yt-dlp_easydownloader_data\settings\
        self._build_ui(); self._load_settings()
        self._setup_drag_and_drop(); self._dnd_ready = True
        self.after(100, self._poll_ui_queue)
        self.after(150, self._poll_log); self.after(500, self._check_tools)
        self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _build_ui(self):
        bar=ttk.Frame(self); bar.pack(fill="x",padx=8,pady=(8,0))
        ttk.Button(bar,text="檢查/下載必要程式",command=self._manual_check_tools).pack(side="left")
        ttk.Button(bar,text="更新 yt-dlp",command=self._update_ytdlp).pack(side="left",padx=6)
        ttk.Button(bar,text="更新 ffmpeg/ffprobe",command=self._update_ffmpeg).pack(side="left")
        ttk.Button(bar,text="更新 deno",command=self._update_deno).pack(side="left",padx=6)
        ttk.Button(bar,text="開啟下載資料夾",command=self._open_download_folder).pack(side="left")
        self.tools_status=ttk.Label(bar,text="",foreground="gray"); self.tools_status.pack(side="left",padx=8)
        # 底部狀態列先 pack（side=bottom），視窗高度不足時也永遠看得到進度、暫停與停止
        row=ttk.Frame(self); row.pack(side="bottom",fill="x",padx=8,pady=(2,8))
        self.stop_btn=ttk.Button(row,text="停止",command=self._stop,state="disabled"); self.stop_btn.pack(side="right")
        self.pause_btn=ttk.Button(row,text="暫停",command=self._toggle_pause,state="disabled"); self.pause_btn.pack(side="right",padx=(0,6))
        self.progress=ttk.Label(row,text=""); self.progress.pack(side="left")
        self.bar=ttk.Progressbar(row,orient="horizontal",mode="determinate",maximum=100,length=180); self.bar.pack(side="left",padx=(10,4))
        self.bar_text=ttk.Label(row,text="",width=6); self.bar_text.pack(side="left")
        self._bar_mode="determinate"
        self.result_label=tk.Label(row,text="",anchor="w",justify="left",font=("Microsoft JhengHei UI",10,"bold")); self.result_label.pack(side="left",fill="x",expand=True,padx=(10,8))
        self._result_pending=None
        # 分頁與紀錄視窗之間可上下拖曳調整高度
        self.main_pane=ttk.Panedwindow(self,orient="vertical"); self.main_pane.pack(fill="both",expand=True,padx=8,pady=(6,0))
        self.notebook=ttk.Notebook(self.main_pane); self.main_pane.add(self.notebook,weight=4)
        self.download_tab=ttk.Frame(self.notebook); self.segment_tab=ttk.Frame(self.notebook); self.edit_tab=ttk.Frame(self.notebook); self.advanced_tab=ttk.Frame(self.notebook)
        self.notebook.add(self.download_tab,text="下載"); self.notebook.add(self.segment_tab,text="片段下載"); self.notebook.add(self.edit_tab,text="影片後製"); self.notebook.add(self.advanced_tab,text="進階設定")
        self._build_advanced_tab(); self._build_download_tab(); self._build_segment_tab(); self._build_edit_tab()
        self.notebook.bind("<<NotebookTabChanged>>", lambda e: self._seg_refresh_summary())
        log_frame=ttk.Frame(self.main_pane); self.main_pane.add(log_frame,weight=1)
        self.log_text=scrolledtext.ScrolledText(log_frame,height=8,font=("Consolas",9)); self.log_text.pack(fill="both",expand=True,pady=(4,0)); self.log_text.configure(state="disabled")
        self.after(300,self._init_log_pane)

    def _open_download_folder(self):
        """開啟下載資料夾：清單畫面時開啟該清單的資料夾，否則開啟儲存目錄。"""
        target = Path(OUTPUT.save_dir)
        if self._last_view == "list" and self.channel_or_playlist_name:
            sub = target / sanitize_path_component(self.channel_or_playlist_name)
            if sub.is_dir():
                target = sub
        try:
            ensure_dir(target)
            if _IS_WINDOWS:
                os.startfile(str(target))
            elif platform.system() == "Darwin":
                subprocess.Popen(["open", str(target)])
            else:
                subprocess.Popen(["xdg-open", str(target)])
        except Exception as exc:
            messagebox.showerror("錯誤", f"無法開啟資料夾：{target}\n{exc}")

    def _init_log_pane(self):
        """預設給紀錄視窗約 170 px，其餘給分頁；使用者可拖曳分隔線調整。"""
        try:
            self.update_idletasks()
            h=self.main_pane.winfo_height()
            if h>400: self.main_pane.sashpos(0,h-170)
        except tk.TclError:
            pass

    def _set_bar(self, pct):
        """更新目前檔案進度條；pct=None 代表無法計算百分比（例如直播），改用循環動畫。"""
        try:
            if pct is None:
                if self._bar_mode!="indeterminate":
                    self.bar.configure(mode="indeterminate"); self.bar.start(15); self._bar_mode="indeterminate"
                self.bar_text.configure(text="錄製中")
                return
            if self._bar_mode!="determinate":
                self.bar.stop(); self.bar.configure(mode="determinate"); self._bar_mode="determinate"
            pct=max(0.0,min(100.0,float(pct)))
            self.bar["value"]=pct; self.bar_text.configure(text=f"{pct:.0f}%")
        except tk.TclError:
            pass

    def _reset_bar(self):
        try:
            self.bar.stop(); self.bar.configure(mode="determinate"); self._bar_mode="determinate"
            self.bar["value"]=0; self.bar_text.configure(text="")
        except tk.TclError:
            pass

    def _build_download_tab(self):
        pad={"padx":8,"pady":6}; cf=ttk.LabelFrame(self.download_tab,text="Cookies 設定（會自動記住上次選擇）"); cf.pack(fill="x",**pad); self._cookie_frame=cf
        self.cookie_mode=tk.StringVar(value="none")
        for i,(txt,val) in enumerate([("不使用 cookies","none"),("使用 cookies 檔案","file"),("使用瀏覽器 cookies","browser")]): ttk.Radiobutton(cf,text=txt,variable=self.cookie_mode,value=val,command=self._sync_cookie).grid(row=0,column=i,sticky="w",padx=6,pady=4)
        ttk.Label(cf,text="瀏覽器：").grid(row=1,column=0,sticky="e"); self.browser_var=tk.StringVar(value="chrome"); self.browser_combo=ttk.Combobox(cf,textvariable=self.browser_var,values=SUPPORTED_BROWSERS,state="disabled",width=14); self.browser_combo.grid(row=1,column=1,sticky="w",padx=6)
        ttk.Label(cf,text="Profile：").grid(row=1,column=2,sticky="e"); self.profile_var=tk.StringVar(); self.profile_entry=ttk.Entry(cf,textvariable=self.profile_var,width=18,state="disabled"); self.profile_entry.grid(row=1,column=3,sticky="w",padx=6)
        ttk.Label(cf,text="Cookies 檔案：").grid(row=2,column=0,sticky="e"); self.cookie_file_var=tk.StringVar(value=COOKIES_FILE); self.cookie_file_entry=ttk.Entry(cf,textvariable=self.cookie_file_var,width=42,state="disabled"); self.cookie_file_entry.grid(row=2,column=1,columnspan=2,sticky="we",padx=6,pady=4); self.cookie_file_btn=ttk.Button(cf,text="選擇檔案...",command=self._browse_cookie,state="disabled"); self.cookie_file_btn.grid(row=2,column=3,padx=6)
        self.cookie_status=ttk.Label(cf,text="目前：不使用 cookies",foreground="gray"); self.cookie_status.grid(row=3,column=0,columnspan=4,sticky="w",padx=6)
        of=ttk.LabelFrame(self.download_tab,text="常用輸出設定"); of.pack(fill="x",**pad); self._output_frame=of
        ttk.Label(of,text="影片容器格式：").grid(row=0,column=0,sticky="e",padx=6,pady=4); self.video_fmt_var=tk.StringVar(value=VIDEO_FORMAT_OPTIONS[0]); self.video_fmt_combo=ttk.Combobox(of,textvariable=self.video_fmt_var,values=VIDEO_FORMAT_OPTIONS,state="readonly",width=18); self.video_fmt_combo.grid(row=0,column=1,sticky="w",padx=6); self.video_fmt_combo.bind("<<ComboboxSelected>>",self._on_output_change)
        ttk.Label(of,text="純音檔輸出格式：").grid(row=0,column=2,sticky="e",padx=6); self.audio_fmt_var=tk.StringVar(value="m4a"); self.audio_fmt_combo=ttk.Combobox(of,textvariable=self.audio_fmt_var,values=AUDIO_FORMAT_OPTIONS,state="readonly",width=10); self.audio_fmt_combo.grid(row=0,column=3,sticky="w",padx=6); self.audio_fmt_combo.bind("<<ComboboxSelected>>",self._on_output_change)
        ttk.Label(of,text="畫質：").grid(row=1,column=0,sticky="e",padx=6,pady=4); self.quality_var=tk.StringVar(value=QUALITY_OPTIONS[0]); self.quality_combo=ttk.Combobox(of,textvariable=self.quality_var,values=QUALITY_OPTIONS,state="readonly",width=22); self.quality_combo.grid(row=1,column=1,columnspan=2,sticky="w",padx=6); self.quality_combo.bind("<<ComboboxSelected>>",self._on_quality_change)
        ttk.Label(of,text="畫質不足會暫停並詢問。容器選 MP4 時只挑可放入 MP4 的編碼；「自動」下 2K/4K 輸出 MKV。",foreground="gray").grid(row=1,column=3,sticky="w",padx=6)
        ttk.Label(of,text="編碼組合：").grid(row=2,column=0,sticky="e",padx=6,pady=4)
        cm=ttk.Frame(of); cm.grid(row=2,column=1,columnspan=3,sticky="w",padx=6)
        self.codec_mode_var=tk.StringVar(value="simple")
        self.codec_rb_simple=ttk.Radiobutton(cm,text="簡易模式",variable=self.codec_mode_var,value="simple",command=self._on_codec_mode_change); self.codec_rb_simple.pack(side="left")
        self.preset_var=tk.StringVar(value=PRESET_KEY_TO_LABEL["balanced"]); self.preset_combo=ttk.Combobox(cm,textvariable=self.preset_var,values=[label for _k,label,_d in CODEC_PRESETS],state="readonly",width=16); self.preset_combo.pack(side="left",padx=(4,14)); self.preset_combo.bind("<<ComboboxSelected>>",self._on_preset_change)
        self.codec_rb_expert=ttk.Radiobutton(cm,text="專家模式",variable=self.codec_mode_var,value="expert",command=self._on_codec_mode_change); self.codec_rb_expert.pack(side="left")
        self.scan_btn=ttk.Button(cm,text="掃描可用格式…",command=self._scan_formats); self.scan_btn.pack(side="left",padx=6)
        self.codec_desc_var=tk.StringVar(value=""); ttk.Label(of,textvariable=self.codec_desc_var,foreground="gray",wraplength=780,justify="left").grid(row=3,column=0,columnspan=4,sticky="w",padx=10,pady=(0,4))
        self.embed_thumb_var=tk.BooleanVar(value=False); self.embed_check=ttk.Checkbutton(of,text="內嵌縮圖（需要 ffmpeg）",variable=self.embed_thumb_var,command=self._sync_output); self.embed_check.grid(row=4,column=0,columnspan=4,sticky="w",padx=6)
        ttk.Label(of,text="💡 儲存目錄 / 檔名模板 / 預約直播秒數 / 批次下載間隔請到「進階設定」。",foreground="gray").grid(row=5,column=0,columnspan=4,sticky="w",padx=6)
        self.mode_hint_var=tk.StringVar(value=""); ttk.Label(of,textvariable=self.mode_hint_var,foreground="#b9770e").grid(row=6,column=0,columnspan=4,sticky="w",padx=6,pady=(0,4))
        # 收合時只顯示一行摘要，把高度讓給影片清單
        self._settings_summary=ttk.Frame(self.download_tab); self._settings_summary_var=tk.StringVar(value="")
        ttk.Label(self._settings_summary,textvariable=self._settings_summary_var,foreground="#1f4e79").pack(side="left",padx=(4,0))
        self._settings_collapsed=False
        inp=ttk.LabelFrame(self.download_tab,text="輸入網址 / 影片ID / 頻道 / 播放清單 / 文字檔"); inp.pack(fill="x",**pad); self._input_frame=inp; self.url_var=tk.StringVar(); ent=ttk.Entry(inp,textvariable=self.url_var); ent.pack(side="left",fill="x",expand=True,padx=6,pady=8); ent.bind("<Return>",lambda e:self._analyze())
        self.settings_toggle_btn=ttk.Button(inp,text="收合設定 ▲",command=self._toggle_settings); self.settings_toggle_btn.pack(side="left",padx=3)
        ttk.Button(inp,text="清除",command=self._clear).pack(side="left",padx=3); ttk.Button(inp,text="載入清單紀錄...",command=self._load_list_record).pack(side="left",padx=3); ttk.Button(inp,text="選擇文字檔...",command=self._browse_txt).pack(side="left",padx=3); self.analyze_btn=ttk.Button(inp,text="分析",command=self._analyze); self.analyze_btn.pack(side="left",padx=6)
        self.dynamic=ttk.Frame(self.download_tab); self.dynamic.pack(fill="both",expand=True,**pad); self._placeholder()

    def _settings_summary_text(self):
        if self._current_quality() in ("audio","chat"):
            fmt = f"音檔 {self.audio_fmt_var.get()}" if self._current_quality()=="audio" else "僅聊天室"
        else:
            codec = "專家模式" if self.codec_mode_var.get()=="expert" else self.preset_var.get()
            fmt = f"容器 {self.video_fmt_var.get()}｜編碼 {codec}"
        return f"目前設定：畫質 {self.quality_var.get()}｜{fmt}｜{COOKIES.describe()}"

    def _set_settings_collapsed(self, collapsed):
        """收合 / 展開「Cookies 設定」與「常用輸出設定」。"""
        pad={"padx":8,"pady":6}
        try:
            if collapsed:
                self._cookie_frame.pack_forget(); self._output_frame.pack_forget()
                self._settings_summary_var.set(self._settings_summary_text())
                self._settings_summary.pack(fill="x",padx=8,pady=(6,0),before=self._input_frame)
                self.settings_toggle_btn.configure(text="展開設定 ▼")
            else:
                self._settings_summary.pack_forget()
                self._cookie_frame.pack(fill="x",before=self._input_frame,**pad)
                self._output_frame.pack(fill="x",before=self._input_frame,**pad)
                self.settings_toggle_btn.configure(text="收合設定 ▲")
            self._settings_collapsed=collapsed
        except tk.TclError:
            pass

    def _toggle_settings(self):
        self._set_settings_collapsed(not self._settings_collapsed)

    def _build_advanced_tab(self):
        pad = {"padx": 8, "pady": 6}

        dir_frame = ttk.LabelFrame(self.advanced_tab, text="儲存目錄")
        dir_frame.pack(fill="x", **pad)
        ttk.Label(dir_frame, text="儲存目錄：").pack(side="left", padx=6)
        self.save_dir_var = tk.StringVar(value=str(DEFAULT_DOWNLOAD_DIR))
        self.save_dir_entry = ttk.Entry(dir_frame, textvariable=self.save_dir_var)
        self.save_dir_entry.pack(side="left", fill="x", expand=True, padx=6, pady=8)
        ttk.Button(dir_frame, text="瀏覽...", command=self._browse_save_dir).pack(side="left", padx=6)
        self.save_dir_btn = ttk.Button(dir_frame, text="套用並保存", command=self._apply_advanced_settings)
        self.save_dir_btn.pack(side="left", padx=(0, 6))

        self.advanced_status_var = tk.StringVar(value="尚未套用新的進階設定。")
        ttk.Label(
            self.advanced_tab,
            textvariable=self.advanced_status_var,
            foreground="gray",
        ).pack(anchor="w", padx=14, pady=(0, 4))

        nf=ttk.LabelFrame(self.advanced_tab,text="自訂檔名模板")
        nf.pack(fill="x",**pad)
        ttk.Label(nf,text="預設：日期-影片標題-ID。可勾選欄位並用上下按鈕調整順序。",foreground="gray").pack(anchor="w",padx=10,pady=(8,2))
        r=ttk.Frame(nf); r.pack(anchor="w",padx=10)
        self.fn_date=tk.BooleanVar(value=True); self.fn_title=tk.BooleanVar(value=True); self.fn_id=tk.BooleanVar(value=True)
        ttk.Checkbutton(r,text="上傳日期",variable=self.fn_date,command=self._sync_filename).pack(side="left",padx=5)
        ttk.Checkbutton(r,text="影片標題",variable=self.fn_title,command=self._sync_filename).pack(side="left",padx=5)
        ttk.Checkbutton(r,text="影片ID",variable=self.fn_id,command=self._sync_filename).pack(side="left",padx=5)
        r2=ttk.Frame(nf); r2.pack(anchor="w",padx=10,pady=4)
        self.order_box=tk.Listbox(r2,height=3,width=22,exportselection=False); self.order_box.pack(side="left")
        b=ttk.Frame(r2); b.pack(side="left",padx=8)
        ttk.Button(b,text="上移",command=lambda:self._move_template(-1)).pack(fill="x",pady=2)
        ttk.Button(b,text="下移",command=lambda:self._move_template(1)).pack(fill="x",pady=2)
        self.template_preview=ttk.Label(nf,text="",foreground="gray"); self.template_preview.pack(anchor="w",padx=10,pady=(0,8))

        wf=ttk.LabelFrame(self.advanced_tab,text="預約下載直播（等待開播）")
        wf.pack(fill="x",**pad)
        r3=ttk.Frame(wf); r3.pack(anchor="w",padx=10,pady=8)
        ttk.Label(r3,text="預設檢查秒數：").pack(side="left")
        self.default_wait_var=tk.StringVar(value="60")
        ttk.Entry(r3,textvariable=self.default_wait_var,width=10).pack(side="left",padx=6)
        ttk.Label(wf,text="填正整數（例如 60）或範圍（例如 30-60）。",foreground="gray").pack(anchor="w",padx=10,pady=(0,8))

        sf2=ttk.LabelFrame(self.advanced_tab,text="批次下載間隔（降低被 YouTube 限流的機率）")
        sf2.pack(fill="x",**pad)
        r4=ttk.Frame(sf2); r4.pack(anchor="w",padx=10,pady=8)
        ttk.Label(r4,text="每部影片之間隨機等待：").pack(side="left")
        self.sleep_min_var=tk.StringVar(value="5"); self.sleep_max_var=tk.StringVar(value="15")
        ttk.Entry(r4,textvariable=self.sleep_min_var,width=6).pack(side="left",padx=(6,2))
        ttk.Label(r4,text="～").pack(side="left")
        ttk.Entry(r4,textvariable=self.sleep_max_var,width=6).pack(side="left",padx=(2,2))
        ttk.Label(r4,text="秒").pack(side="left")
        ttk.Label(sf2,text="兩個都填 0 代表不等待。只影響頻道、播放清單、文字檔的多影片下載；按「套用並保存」生效。",foreground="gray").pack(anchor="w",padx=10,pady=(0,8))

        self._build_download_options(pad)

    def _build_download_options(self, pad):
        """進階設定 → 下載選項：全部可選、預設關閉，勾選或修改後立即生效並保存。"""
        df = ttk.LabelFrame(self.advanced_tab, text="下載選項（可選，勾選即生效並自動保存）")
        df.pack(fill="x", **pad)
        self.opt_archive_var = tk.BooleanVar(value=False)
        self.opt_resume_var = tk.BooleanVar(value=False)
        self.opt_meta_var = tk.BooleanVar(value=False)
        self.opt_chapters_var = tk.BooleanVar(value=False)
        self.opt_subs_var = tk.BooleanVar(value=False)
        self.opt_sub_langs_var = tk.StringVar(value=DEFAULT_SUB_LANGS)
        self.opt_frag_var = tk.StringVar(value="1")
        self._dl_opts_loading = False

        r1 = ttk.Frame(df); r1.pack(fill="x", padx=10, pady=(8, 0))
        ttk.Checkbutton(r1, text="略過已下載過的影片（下載紀錄 --download-archive）", variable=self.opt_archive_var,
                        command=self._sync_dl_opts).pack(side="left")
        ttk.Label(r1, text="僅頻道／播放清單／文字檔；紀錄檔放在各清單資料夾", foreground="gray").pack(side="left", padx=8)

        r2 = ttk.Frame(df); r2.pack(fill="x", padx=10, pady=(2, 0))
        ttk.Checkbutton(r2, text="允許續傳未完成的下載", variable=self.opt_resume_var,
                        command=self._sync_dl_opts).pack(side="left")
        ttk.Label(r2, text="停止／失敗時保留未完成檔案，下次接續；直播錄製不適用", foreground="gray").pack(side="left", padx=8)

        r3 = ttk.Frame(df); r3.pack(fill="x", padx=10, pady=(2, 0))
        ttk.Checkbutton(r3, text="內嵌中繼資料", variable=self.opt_meta_var, command=self._sync_dl_opts).pack(side="left")
        ttk.Checkbutton(r3, text="內嵌章節", variable=self.opt_chapters_var, command=self._sync_dl_opts).pack(side="left", padx=(12, 0))
        ttk.Checkbutton(r3, text="內嵌字幕，語言：", variable=self.opt_subs_var, command=self._sync_dl_opts).pack(side="left", padx=(12, 0))
        self.opt_sub_langs_entry = ttk.Entry(r3, textvariable=self.opt_sub_langs_var, width=24)
        self.opt_sub_langs_entry.pack(side="left", padx=(2, 0))
        ttk.Label(r3, text="例：all,-live_chat 或 zh-TW,ja,en", foreground="gray").pack(side="left", padx=8)

        r4 = ttk.Frame(df); r4.pack(fill="x", padx=10, pady=(2, 8))
        ttk.Label(r4, text="並行分段數：").pack(side="left")
        ttk.Spinbox(r4, from_=1, to=CONCURRENT_FRAGMENT_MAX, textvariable=self.opt_frag_var, width=5,
                    command=self._sync_dl_opts).pack(side="left")
        ttk.Label(r4, text="（-N；1＝不並行。對分段下載與從頭錄直播有效，建議 4 以下以免被限流）", foreground="gray").pack(side="left", padx=8)

        self.opt_sub_langs_var.trace_add("write", lambda *_: self._sync_dl_opts())
        self.opt_frag_var.trace_add("write", lambda *_: self._sync_dl_opts())

    def _dl_opts_values(self):
        try:
            frag = int(self.opt_frag_var.get().strip() or "1")
        except ValueError:
            frag = None
        if frag is not None and not (1 <= frag <= CONCURRENT_FRAGMENT_MAX):
            frag = None
        return frag

    def _sync_dl_opts(self):
        if getattr(self, "_dl_opts_loading", False):
            return
        OUTPUT.use_archive = self.opt_archive_var.get()
        OUTPUT.resume = self.opt_resume_var.get()
        OUTPUT.embed_metadata = self.opt_meta_var.get()
        OUTPUT.embed_chapters = self.opt_chapters_var.get()
        OUTPUT.embed_subs = self.opt_subs_var.get()
        OUTPUT.sub_langs = self.opt_sub_langs_var.get().strip() or DEFAULT_SUB_LANGS
        self.opt_sub_langs_entry.configure(state="normal" if OUTPUT.embed_subs else "disabled")
        frag = self._dl_opts_values()
        if frag is not None:
            OUTPUT.concurrent_fragments = frag     # 輸入到一半（空白或超出範圍）時先維持原值
        self._save_settings()

    def _dl_opts_settings_dict(self):
        return {"use_archive": OUTPUT.use_archive, "resume": OUTPUT.resume,
                "embed_metadata": OUTPUT.embed_metadata, "embed_chapters": OUTPUT.embed_chapters,
                "embed_subs": OUTPUT.embed_subs, "sub_langs": OUTPUT.sub_langs,
                "concurrent_fragments": OUTPUT.concurrent_fragments}

    def _dl_opts_load(self, d):
        self._dl_opts_loading = True
        try:
            self.opt_archive_var.set(bool(d.get("use_archive", False)))
            self.opt_resume_var.set(bool(d.get("resume", False)))
            self.opt_meta_var.set(bool(d.get("embed_metadata", False)))
            self.opt_chapters_var.set(bool(d.get("embed_chapters", False)))
            self.opt_subs_var.set(bool(d.get("embed_subs", False)))
            self.opt_sub_langs_var.set(str(d.get("sub_langs") or DEFAULT_SUB_LANGS))
            try: frag = int(d.get("concurrent_fragments", 1))
            except (TypeError, ValueError): frag = 1
            self.opt_frag_var.set(str(min(max(frag, 1), CONCURRENT_FRAGMENT_MAX)))
        finally:
            self._dl_opts_loading = False
        # 只同步到 OUTPUT，不在載入途中寫檔（其餘設定尚未載入）
        OUTPUT.use_archive = self.opt_archive_var.get(); OUTPUT.resume = self.opt_resume_var.get()
        OUTPUT.embed_metadata = self.opt_meta_var.get(); OUTPUT.embed_chapters = self.opt_chapters_var.get()
        OUTPUT.embed_subs = self.opt_subs_var.get(); OUTPUT.sub_langs = self.opt_sub_langs_var.get().strip() or DEFAULT_SUB_LANGS
        OUTPUT.concurrent_fragments = self._dl_opts_values() or 1
        self.opt_sub_langs_entry.configure(state="normal" if OUTPUT.embed_subs else "disabled")

    def _apply_advanced_settings(self):
        raw_path = self.save_dir_var.get().strip()
        if not raw_path:
            messagebox.showwarning("提示", "請輸入或選擇儲存目錄。")
            return
        try:
            target = Path(raw_path)
            ensure_dir(target)
        except Exception as exc:
            messagebox.showerror("錯誤", f"無法建立或存取儲存目錄：{exc}")
            return

        wait_value = self.default_wait_var.get().strip()
        if not validate_wait_interval(wait_value):
            messagebox.showwarning("提示", "預約直播的預設秒數格式不正確，請填 60 或 30-60。")
            return

        if not self._sync_sleep(True):
            return

        OUTPUT.save_dir = target
        self.save_dir_var.set(str(target))
        self._sync_output()
        self._save_settings()
        self.advanced_status_var.set(f"✓ 已套用並保存。新的下載與 Excel 輸出位置：{target}")
        self.log(f"[設定] 儲存目錄已套用：{target}")

    # ═════════════ 片段下載 ═════════════
    def _build_segment_tab(self):
        t = self.segment_tab
        pad = {"padx": 8, "pady": 4}
        self.seg_queue = []
        self._seg_uid = 0

        af = ttk.LabelFrame(t, text="新增片段（可加入多部影片、多個片段，排好後一次下載）")
        af.pack(fill="x", **pad)
        r = ttk.Frame(af); r.pack(fill="x", padx=6, pady=(6, 2))
        ttk.Label(r, text="網址：", width=6).pack(side="left")
        self.seg_url_var = tk.StringVar()
        ttk.Entry(r, textvariable=self.seg_url_var).pack(side="left", fill="x", expand=True, padx=4)
        r = ttk.Frame(af); r.pack(fill="x", padx=6, pady=2)
        ttk.Label(r, text="開始：", width=6).pack(side="left")
        self.seg_start_var = tk.StringVar()
        ttk.Entry(r, textvariable=self.seg_start_var, width=14).pack(side="left", padx=4)
        ttk.Label(r, text="結束：").pack(side="left", padx=(10, 0))
        self.seg_end_var = tk.StringVar()
        ttk.Entry(r, textvariable=self.seg_end_var, width=14).pack(side="left", padx=4)
        ttk.Label(r, text="名稱（選填）：").pack(side="left", padx=(10, 0))
        self.seg_name_var = tk.StringVar()
        ttk.Entry(r, textvariable=self.seg_name_var, width=24).pack(side="left", padx=4)
        ttk.Button(r, text="加入佇列", command=self._seg_add).pack(side="left", padx=8)
        ttk.Button(r, text="批次貼上…", command=self._seg_batch_dialog).pack(side="left")
        ttk.Label(af, text="時間格式：1:23:45.5、5:30、330（秒）。結束留空＝到影片結尾。"
                           "網址帶 &t=1h2m3s 會自動填入開始時間；YouTube「剪輯片段」(/clip/) 連結的時間在下載時自動讀取。",
                  foreground="gray", wraplength=900, justify="left").pack(anchor="w", padx=10, pady=(0, 6))
        self.seg_url_var.trace_add("write", lambda *a: self._seg_url_changed())

        qf = ttk.LabelFrame(t, text="片段佇列（會自動保存，關閉程式後仍保留）")
        qf.pack(fill="both", expand=True, **pad)
        bar = ttk.Frame(qf); bar.pack(side="bottom", fill="x", padx=6, pady=(2, 6))
        ttk.Button(bar, text="移除所選", command=self._seg_remove_selected).pack(side="left")
        ttk.Button(bar, text="上移", command=lambda: self._seg_move(-1)).pack(side="left", padx=(12, 2))
        ttk.Button(bar, text="下移", command=lambda: self._seg_move(1)).pack(side="left", padx=2)
        ttk.Button(bar, text="清除已完成", command=self._seg_clear_done).pack(side="left", padx=(12, 2))
        ttk.Button(bar, text="全部清空", command=self._seg_clear_all).pack(side="left", padx=2)
        self.seg_start_btn = ttk.Button(bar, text="開始下載佇列", command=self._seg_start)
        self.seg_start_btn.pack(side="right")
        lr = ttk.Frame(qf); lr.pack(fill="both", expand=True, padx=6, pady=(6, 2))
        cols = ("status", "video", "start", "end", "name")
        self.seg_tree = ttk.Treeview(lr, columns=cols, show="headings", height=6, selectmode="extended")
        for c, label, w, anchor in (("status", "狀態", 110, "center"), ("video", "影片", 380, "w"), ("start", "開始", 100, "center"),
                                    ("end", "結束", 100, "center"), ("name", "名稱", 160, "w")):
            self.seg_tree.heading(c, text=label); self.seg_tree.column(c, width=w, anchor=anchor)
        sb = ttk.Scrollbar(lr, orient="vertical", command=self.seg_tree.yview); self.seg_tree.configure(yscrollcommand=sb.set)
        self.seg_tree.pack(side="left", fill="both", expand=True); sb.pack(side="right", fill="y")

        of = ttk.LabelFrame(t, text="片段選項"); of.pack(fill="x", **pad)
        r = ttk.Frame(of); r.pack(fill="x", padx=6, pady=(6, 2))
        ttk.Label(r, text="裁切模式：").pack(side="left")
        self.seg_precise_var = tk.BooleanVar(value=True)
        ttk.Radiobutton(r, text="精確（重新編碼，起訖點準確到格；片段越長越慢）", variable=self.seg_precise_var, value=True,
                        command=self._save_settings).pack(side="left", padx=4)
        ttk.Radiobutton(r, text="快速（不重新編碼，起點可能提前幾秒）", variable=self.seg_precise_var, value=False,
                        command=self._save_settings).pack(side="left", padx=4)
        r = ttk.Frame(of); r.pack(fill="x", padx=6, pady=2)
        ttk.Label(r, text="輸出資料夾：").pack(side="left")
        self.seg_out_var = tk.StringVar(value="")
        ttk.Entry(r, textvariable=self.seg_out_var).pack(side="left", fill="x", expand=True, padx=4)
        ttk.Button(r, text="瀏覽...", command=self._seg_browse_out).pack(side="left", padx=2)
        ttk.Button(r, text="預設", command=lambda: (self.seg_out_var.set(""), self._save_settings())).pack(side="left", padx=2)
        ttk.Label(of, text="留空＝儲存目錄\\segments\\。", foreground="gray").pack(anchor="w", padx=10)
        self.seg_keep_full_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(of, text="直播存檔處理中改用「整部下載再裁切」時，保留整部影片（存在輸出資料夾的 _full_source\\）",
                        variable=self.seg_keep_full_var, command=self._save_settings).pack(anchor="w", padx=6)
        self.seg_summary_var = tk.StringVar(value="")
        ttk.Label(of, textvariable=self.seg_summary_var, foreground="#1f4e79", wraplength=900, justify="left").pack(anchor="w", padx=10, pady=(2, 6))
        self._seg_load_queue()

    def _seg_settings_dict(self):
        if not hasattr(self, "seg_out_var"):          # 片段分頁建立前就保存設定時略過
            return {}
        return {"seg_precise": bool(self.seg_precise_var.get()), "seg_out_dir": self.seg_out_var.get().strip(),
                "seg_keep_full": bool(self.seg_keep_full_var.get())}

    def _seg_load(self, d):
        self.seg_precise_var.set(bool(d.get("seg_precise", True)))
        self.seg_out_var.set(str(d.get("seg_out_dir") or ""))
        self.seg_keep_full_var.set(bool(d.get("seg_keep_full", False)))

    def _seg_refresh_summary(self):
        try:
            self.seg_summary_var.set(self._settings_summary_text().replace("目前設定：", "畫質、容器、編碼、cookies 沿用【下載】分頁：")
                                     + "。會員限定影片會自動帶 cookies。")
        except Exception:
            pass

    def _seg_out_dir(self):
        custom = self.seg_out_var.get().strip()
        return Path(custom) if custom else Path(OUTPUT.save_dir) / SEGMENT_DIR_NAME

    def _seg_browse_out(self):
        p = filedialog.askdirectory(initialdir=str(self._seg_out_dir()) if self._seg_out_dir().is_dir() else str(OUTPUT.save_dir))
        if p:
            self.seg_out_var.set(p); self._save_settings()

    def _seg_url_changed(self):
        info = parse_segment_url(self.seg_url_var.get())
        if info["start_ms"] is not None and not self.seg_start_var.get().strip():
            self.seg_start_var.set(format_clock(info["start_ms"]))

    def _seg_add(self):
        raw = self.seg_url_var.get().strip()
        if not raw:
            messagebox.showwarning("提示", "請輸入影片網址。"); return
        info = parse_segment_url(raw)
        if not (info["url"].startswith("http") or re.fullmatch(r"[\w-]{11}", raw)):
            messagebox.showwarning("提示", "網址格式不正確。"); return
        st, en = self.seg_start_var.get().strip(), self.seg_end_var.get().strip()
        start_ms = parse_time_ms(st) if st else (info["start_ms"] if not info["is_clip"] else None)
        end_ms = parse_time_ms(en) if en else None
        if st and start_ms is None or en and end_ms is None:
            messagebox.showwarning("提示", "時間格式不正確，請用 1:23:45.5、5:30 或 330 這類格式。"); return
        if start_ms is None and not info["is_clip"]:
            start_ms = 0
        if end_ms is not None and (start_ms or 0) >= end_ms:
            messagebox.showwarning("提示", "結束時間必須晚於開始時間。"); return
        if not info["is_clip"] and not st and not en and info["start_ms"] is None:
            if not messagebox.askyesno("確認", "沒有填開始與結束時間，會下載整部影片。\n\n要加入佇列嗎？"):
                return
        self._seg_uid += 1
        item = {"uid": str(self._seg_uid), "url": info["url"], "start_ms": start_ms, "end_ms": end_ms,
                "name": self.seg_name_var.get().strip(), "is_clip": info["is_clip"], "status": "等待中", "title": ""}
        self.seg_queue.append(item)
        self.seg_start_var.set(""); self.seg_end_var.set(""); self.seg_name_var.set("")   # 網址保留，方便同一部影片再加片段
        self._seg_refresh_tree(); self._seg_save_queue()

    def _seg_batch_dialog(self):
        """批次貼上：多行「開始~結束 檔名」，網址使用目前網址欄的影片。"""
        raw = self.seg_url_var.get().strip()
        if not raw:
            messagebox.showwarning("提示", "請先在網址欄輸入影片網址，批次貼上的片段都會套用這部影片。"); return
        info = parse_segment_url(raw)
        if not (info["url"].startswith("http") or re.fullmatch(r"[\w-]{11}", raw)):
            messagebox.showwarning("提示", "網址格式不正確。"); return
        if info["is_clip"]:
            messagebox.showwarning("提示", "剪輯片段（/clip/）連結不支援批次貼上，請改用原影片網址。"); return
        url = info["url"]
        dlg = tk.Toplevel(self); dlg.title("批次貼上片段"); dlg.transient(self); dlg.grab_set()
        ttk.Label(dlg, text=f"影片：{url}", foreground="#1f4e79").pack(anchor="w", padx=10, pady=(10, 2))
        ttk.Label(dlg, text="每行一段：開始~結束 檔名（例：00:02:01.500~00:03:02.250 曲名）。"
                            "分隔符號可用 ~ 或 -；時間用 MM:SS 或 HH:MM:SS，毫秒可省略；檔名可省略。"
                            "網址帶的 t= 參數不會使用，以貼上的時間為準。",
                  foreground="gray", wraplength=640, justify="left").pack(anchor="w", padx=10)
        box = scrolledtext.ScrolledText(dlg, width=80, height=12, font=("Consolas", 10))
        box.pack(fill="both", expand=True, padx=10, pady=6)
        preview_var = tk.StringVar(value="")
        ttk.Label(dlg, textvariable=preview_var, justify="left", wraplength=640).pack(anchor="w", padx=10)
        bf = ttk.Frame(dlg); bf.pack(fill="x", padx=10, pady=10)
        state = {"result": None}

        def refresh(_e=None):
            res = parse_segment_batch(box.get("1.0", "end"), url, self.seg_queue)
            state["result"] = res
            lines = [f"可加入 {len(res['items'])} 筆｜無法解析 {len(res['errors'])} 行｜重複略過 {len(res['duplicates'])} 行"]
            problems = sorted(res["errors"] + res["duplicates"])
            lines += [f"第 {n} 行：{why}" for n, why in problems[:12]]
            if len(problems) > 12:
                lines.append(f"……另有 {len(problems) - 12} 行")
            preview_var.set("\n".join(lines))
            add_btn.configure(text=f"加入 {len(res['items'])} 筆", state="normal" if res["items"] else "disabled")
            box.edit_modified(False)

        def add():
            res = state["result"] or parse_segment_batch(box.get("1.0", "end"), url, self.seg_queue)
            for row in res["items"]:
                self._seg_uid += 1
                self.seg_queue.append({"uid": str(self._seg_uid), "url": url, "start_ms": row["start_ms"],
                                       "end_ms": row["end_ms"], "name": row["name"], "is_clip": False,
                                       "status": "等待中", "title": ""})
            self._seg_refresh_tree(); self._seg_save_queue()
            skipped = len(res["errors"]) + len(res["duplicates"])
            self.log(f"[片段] 批次貼上：加入 {len(res['items'])} 筆" + (f"，略過 {skipped} 行（無法解析 {len(res['errors'])}、重複 {len(res['duplicates'])}）" if skipped else "") + "。")
            if res["duplicates"]:
                messagebox.showinfo("批次貼上", f"已加入 {len(res['items'])} 筆。\n有 {len(res['duplicates'])} 行與佇列或同批內容重複，已略過。", parent=dlg)
            dlg.destroy()

        add_btn = ttk.Button(bf, text="加入 0 筆", command=add, state="disabled"); add_btn.pack(side="right")
        ttk.Button(bf, text="取消", command=dlg.destroy).pack(side="right", padx=6)
        box.bind("<<Modified>>", lambda e: box.edit_modified() and refresh())
        box.focus_set()
        refresh()

    def _seg_row_values(self, it):
        start = "（剪輯片段）" if it["is_clip"] and it["start_ms"] is None else format_clock(it["start_ms"] or 0)
        end = "（剪輯片段）" if it["is_clip"] and it["start_ms"] is None and it["end_ms"] is None else format_clock(it["end_ms"])
        return (it["status"], it.get("title") or it["url"], start, end, it.get("name", ""))

    def _seg_refresh_tree(self):
        sel = set(self.seg_tree.selection())
        self.seg_tree.delete(*self.seg_tree.get_children())
        for it in self.seg_queue:
            self.seg_tree.insert("", "end", iid=it["uid"], values=self._seg_row_values(it))
        for uid in sel:
            if self.seg_tree.exists(uid):
                self.seg_tree.selection_add(uid)

    def _seg_update_item(self, it):
        try:
            if self.seg_tree.exists(it["uid"]):
                self.seg_tree.item(it["uid"], values=self._seg_row_values(it))
        except tk.TclError:
            pass

    def _seg_busy(self):
        if self.worker_thread and self.worker_thread.is_alive():
            messagebox.showwarning("提示", "目前已有作業正在執行。")
            return True
        return False

    def _seg_remove_selected(self):
        if self._seg_busy(): return
        sel = set(self.seg_tree.selection())
        self.seg_queue = [it for it in self.seg_queue if it["uid"] not in sel]
        self._seg_refresh_tree(); self._seg_save_queue()

    def _seg_move(self, d):
        if self._seg_busy(): return
        sel = self.seg_tree.selection()
        if len(sel) != 1: return
        i = next(n for n, it in enumerate(self.seg_queue) if it["uid"] == sel[0]); j = i + d
        if 0 <= j < len(self.seg_queue):
            self.seg_queue[i], self.seg_queue[j] = self.seg_queue[j], self.seg_queue[i]
            self._seg_refresh_tree(); self._seg_save_queue()

    def _seg_clear_done(self):
        if self._seg_busy(): return
        self.seg_queue = [it for it in self.seg_queue if not it["status"].startswith("✓")]
        self._seg_refresh_tree(); self._seg_save_queue()

    def _seg_clear_all(self):
        if self._seg_busy(): return
        if self.seg_queue and messagebox.askyesno("確認", "要清空整個片段佇列嗎？"):
            self.seg_queue = []; self._seg_refresh_tree(); self._seg_save_queue()

    def _seg_save_queue(self):
        try:
            data = [{k: it.get(k) for k in ("url", "start_ms", "end_ms", "name", "is_clip", "status", "title", "output")}
                    for it in self.seg_queue]
            _atomic_write_text(SEGMENT_QUEUE_FILE, json.dumps(data, ensure_ascii=False, indent=1))
        except Exception:
            pass

    def _seg_load_queue(self):
        try:
            data = json.loads(SEGMENT_QUEUE_FILE.read_text(encoding="utf-8"))
        except Exception:
            data = []
        for d in data if isinstance(data, list) else []:
            self._seg_uid += 1
            status = d.get("status") or "等待中"
            if not status.startswith(("✓", "✗")):
                status = "等待中"              # 上次中斷的項目回到等待中
            self.seg_queue.append({"uid": str(self._seg_uid), "url": d.get("url", ""), "start_ms": d.get("start_ms"),
                                   "end_ms": d.get("end_ms"), "name": d.get("name") or "", "is_clip": bool(d.get("is_clip")),
                                   "status": status, "title": d.get("title") or "", "output": d.get("output") or ""})
        self._seg_refresh_tree()

    def _seg_start(self):
        if self._seg_busy(): return
        todo = [it for it in self.seg_queue if not it["status"].startswith("✓")]
        if not todo:
            messagebox.showinfo("提示", "佇列中沒有待下載的片段。"); return
        if not has_ffmpeg():
            messagebox.showwarning("提示", "片段下載需要 ffmpeg.exe，請先按「檢查/下載必要程式」。"); return
        self._sync_cookie(); self._sync_output(); self._sync_sleep(False)
        quality = self._current_quality()
        self._thread(self._seg_worker, todo, quality, bool(self.seg_precise_var.get()), self._seg_out_dir(), bool(self.seg_keep_full_var.get()))

    def _seg_set(self, it, status, title=None):
        it["status"] = status
        if title is not None:
            it["title"] = title
        self._run_on_ui_thread(self._seg_update_item, it)

    def _seg_worker(self, items, quality, precise, out_dir, keep_full=False):
        if quality == "chat":
            self.log("[片段] 畫質為「僅聊天室」不適用片段下載，改用「最高（自動）」。")
            quality = "best"
        ensure_dir(out_dir)
        total, ok, fail = len(items), 0, 0
        sleep_min, sleep_max = self.batch_sleep_range
        # 本次執行中：post_live 影片的處理方式（依影片 ID 記住，同一部影片只問一次）與已下載的整部影片
        self._seg_post_choice, self._seg_full_files = {}, {}
        waiting = []
        self.log(f"\n[片段] 共 {total} 個片段｜{'精確（重新編碼）' if precise else '快速（不重新編碼）'}｜輸出：{out_dir}")
        self._run_on_ui_thread(self._set_pause_ui, True, False)
        try:
            for n, it in enumerate(items, 1):
                if self._wait_while_paused(n, total, ok, fail) or self.cancel_event.is_set():
                    break
                if n > 1 and sleep_max > 0:
                    self._interruptible_sleep(random.uniform(sleep_min, sleep_max))
                    if self.cancel_event.is_set():
                        break
                self._run_on_ui_thread(self._set_progress, f"片段 [{n}/{total}]　成功/失敗 [{ok}/{fail}]")
                self._run_on_ui_thread(self._set_bar, 0)
                result = self._seg_download_one(it, quality, precise, out_dir, n, total)
                if result == "stopped":
                    self._seg_set(it, "■ 已停止")
                    break
                if result == "wait":
                    waiting.append(it)
                elif result == "ok":
                    ok += 1
                else:
                    fail += 1
                self._seg_save_queue()
            # 等待 YouTube 處理完直播存檔：定時重查，處理完就用一般方式下載片段
            if waiting and not self.cancel_event.is_set():
                w_ok, w_fail = self._seg_wait_post_live(waiting, quality, precise, out_dir)
                ok += w_ok; fail += w_fail
        finally:
            self._run_on_ui_thread(self._set_pause_ui, False, False)
            for it in items:
                if it["status"] in ("處理中", "下載中", "裁切中") or it["status"].startswith("⏳"):
                    self._seg_set(it, "等待中")
            self._seg_save_queue()
            self._seg_cleanup_full(keep_full)
        self._run_on_ui_thread(self._set_progress, f"片段完成　成功/失敗 [{ok}/{fail}]")
        self.log(f"[片段] 完成：成功 {ok} 個 / 失敗 {fail} 個｜{out_dir}")
        if self.cancel_event.is_set():
            self._report("stopped", f"■ 已停止：成功 {ok}／失敗 {fail}")
        else:
            self._report("warn" if fail else "ok", f"{'⚠' if fail else '✓'} 片段下載：成功 {ok}／失敗 {fail}")

    def _seg_wait_post_live(self, waiting, quality, precise, out_dir):
        ok = fail = 0
        deadline = time.time() + POST_LIVE_MAX_WAIT_SECONDS
        self.log(f"\n[片段] 有 {len(waiting)} 個片段在等 YouTube 處理直播存檔，每 {POST_LIVE_RECHECK_SECONDS // 60} 分鐘檢查一次（按「停止」可取消）。")
        while waiting and not self.cancel_event.is_set():
            if time.time() > deadline:
                for it in waiting:
                    self._seg_set(it, "✗ 等待處理逾時"); fail += 1
                self.log("[片段] 已等待 24 小時仍在處理中，請之後再下載（或改用「整部下載再裁切」）。")
                break
            next_at = time.strftime("%H:%M", time.localtime(time.time() + POST_LIVE_RECHECK_SECONDS))
            for it in waiting:
                self._seg_set(it, f"⏳ 等待處理（{next_at}）")
            self._run_on_ui_thread(self._set_progress, f"片段：{len(waiting)} 個等待 YouTube 處理，下次檢查 {next_at}")
            self._interruptible_sleep(POST_LIVE_RECHECK_SECONDS)
            if self.cancel_event.is_set():
                break
            still = []
            for n, it in enumerate(waiting, 1):
                if self.cancel_event.is_set():
                    still.append(it); continue
                result = self._seg_download_one(it, quality, precise, out_dir, n, len(waiting), recheck=True)
                if result == "wait":
                    still.append(it)
                elif result == "ok":
                    ok += 1
                elif result == "stopped":
                    still.append(it)
                else:
                    fail += 1
                self._seg_save_queue()
            waiting = still
        return ok, fail

    def _seg_ask_post_live(self, info):
        """post_live 影片：詢問「整部下載再裁切」或「等處理完自動下載」。同一部影片本次只問一次。"""
        vid = info["id"]
        if vid in self._seg_post_choice:
            return self._seg_post_choice[vid]
        dur = float(info.get("duration") or 0)
        size_hint = f"（整部約 {format_clock(int(dur * 1000))}，1080p60 每小時約 1.5～2 GB）" if dur else ""
        msg = (f"{info['title']}\n\n"
               "YouTube 還在處理這場直播的存檔（post_live），現在無法直接下載片段，"
               "強行下載只會得到沒有畫面的空檔。\n\n"
               f"是(Y)：整部下載再裁切 —— 立即開始，先下載整部影片{size_hint}，較慢且佔空間\n"
               f"否(N)：等 YouTube 處理完再自動下載 —— 每 {POST_LIVE_RECHECK_SECONDS // 60} 分鐘檢查一次，最多等 24 小時\n"
               "取消：跳過這部影片的片段")
        ans = self._ui_call(messagebox.askyesnocancel, "直播存檔處理中", msg)
        choice = "full" if ans else ("wait" if ans is False else "skip")
        self._seg_post_choice[vid] = choice
        return choice

    def _seg_download_one(self, it, quality, precise, out_dir, n, total, recheck=False):
        """下載單一片段。回傳 ok / fail / stopped / wait（等 YouTube 處理直播存檔）。"""
        self.log(f"\n[片段 {n}/{total}] {it['url']}" + ("（重新檢查處理狀態）" if recheck else ""))
        if not recheck:
            self._seg_set(it, "處理中")
        use_cookies = False
        info, err = fetch_segment_info(it["url"], False)
        if info is None and COOKIES.is_available() and not self.cancel_event.is_set():
            self.log("  [提示] 不帶 cookies 讀不到影片資訊，改用 cookies 重試...")
            info, err = fetch_segment_info(it["url"], True); use_cookies = info is not None
        if self.cancel_event.is_set():
            return "stopped"
        if info is None:
            if recheck:
                self.log(f"  [提示] 暫時讀不到影片資訊（{err}），下次再檢查。")
                return "wait"
            self.log(f"  [失敗] 無法取得影片資訊：{err}")
            self._seg_set(it, "✗ 讀不到影片"); return "fail"
        if is_members_video(info) and COOKIES.is_available():
            use_cookies = True
        title = info["title"]
        if info["live_status"] in ("is_live", "is_upcoming"):
            self.log("  [失敗] 直播中 / 預告中的影片不支援片段下載，請等直播結束後再下載。")
            self._seg_set(it, "✗ 直播中不支援", title); return "fail"
        start_ms, end_ms = it["start_ms"], it["end_ms"]
        if it["is_clip"] and start_ms is None:
            start_ms, end_ms = info["section_start_ms"], info["section_end_ms"]
            if start_ms is None:
                self.log("  [失敗] 讀不到剪輯片段的時間範圍，請改用原影片網址並自行填入時間。")
                self._seg_set(it, "✗ 讀不到剪輯時間", title); return "fail"
            it["start_ms"], it["end_ms"] = start_ms, end_ms
            self.log(f"  [剪輯片段] 時間範圍：{format_clock(start_ms)} → {format_clock(end_ms)}")
        start_ms = start_ms or 0
        dur_ms = int(float(info["duration"] or 0) * 1000)
        if dur_ms:
            if start_ms >= dur_ms:
                self.log(f"  [失敗] 開始時間 {format_clock(start_ms)} 超過影片長度 {format_clock(dur_ms)}。")
                self._seg_set(it, "✗ 時間超出影片", title); return "fail"
            if end_ms and end_ms > dur_ms:
                self.log(f"  [提示] 結束時間超過影片長度，改為到影片結尾（{format_clock(dur_ms)}）。")
                end_ms = None
        expected_s = ((end_ms or dur_ms) - start_ms) / 1000 if (end_ms or dur_ms) else None
        tag = segment_tag(start_ms, end_ms)
        if it.get("name"):
            template = str(Path(out_dir) / f"{sanitize_path_component(it['name'])} [{tag}].%(ext)s")
        else:
            d = info["upload_date"]
            prefix = f"{d[:4]}-{d[4:6]}-{d[6:8]}" if len(d) == 8 else ""
            template = str(Path(out_dir) / OUTPUT.build_filename_template(prefix).replace(".%(ext)s", f" [{tag}].%(ext)s"))
        self.log(f"  [片段] {title}｜{format_clock(start_ms)} → {format_clock(end_ms)}")

        # YouTube 還在處理直播存檔：直接用 --download-sections 只會拿到直播尾端，得到空檔
        if info["live_status"] == "post_live":
            self.log("  [提示] 這場直播的存檔 YouTube 還在處理中（post_live），無法直接下載片段。")
            choice = self._seg_ask_post_live(info)
            if choice == "skip":
                self._seg_set(it, "✗ 已跳過（處理中）", title); return "fail"
            if choice == "wait":
                self._seg_set(it, "⏳ 等待處理", title); return "wait"
            return self._seg_cut_from_full(it, info, quality, precise, out_dir, start_ms, end_ms, template, expected_s, use_cookies)
        self._seg_set(it, "處理中", title)

        def make_cmd(cookies, force=None):
            cmd = (build_base_cmd(cookies) + ["-o", template, "--download-sections", build_section_arg(start_ms, end_ms),
                                              "--socket-timeout", "30", "--retries", "3", "--fragment-retries", "10"]
                   + (["--force-keyframes-at-cuts"] if precise else []) + YOUTUBE_EXTRACTOR_ARGS)
            if quality == "audio":
                cmd += ["-f", "ba/b", "-x"] + OUTPUT.audio_format_args()
            else:
                cmd += build_video_format_args(quality) + build_merge_args(quality, force=force) + GUARD_PRINT_ARGS
            cmd += OUTPUT.thumbnail_args() + (["--embed-metadata"] if OUTPUT.embed_metadata else [])
            return cmd + [info["webpage_url"]]

        def run(cookies, force=None):
            guard = make_guard(quality, self.log, allow_conflict=bool(force)) if quality != "audio" else DownloadGuard(None, self.log)
            self._seg_set(it, "下載中")
            rc, text = run_stream(make_cmd(cookies, force), self.log, self.cancel_event, line_hook=guard)
            return rc, text, guard

        rc, text, guard = run(use_cookies)
        if rc != 0 and not self.cancel_event.is_set() and not guard.reason and not use_cookies and COOKIES.is_available() and _is_auth_error(text):
            self.log("  [重試] 需要登入，改用 cookies 再試一次...")
            use_cookies = True
            rc, text, guard = run(True)
        if guard.reason == "container_incompatible" and not self.cancel_event.is_set():
            self.log("  [容器] 所選編碼無法放進 MP4，這個片段改用 MKV。")
            rc, text, guard = run(use_cookies, force="mkv")
        if self.cancel_event.is_set():
            self._cleanup_after_stop(guard, False, keep_partial=False)
            return "stopped"
        if guard.reason == "rate_limited":
            self.log("  [限流] YouTube 回報目前被限流，已暫停佇列。建議等待 30～60 分鐘後按「繼續」。")
            self._seg_set(it, "✗ 限流")
            self.pause_event.set()
            return "fail"
        if guard.reason == "low_quality":
            self.log(f"  [畫質不足] 目標 {quality_label(quality)}，實際 {guard.actual_label()}。可把畫質改成「最高（自動）」後重新下載。")
            self._seg_set(it, "✗ 畫質不足"); return "fail"
        if rc != 0:
            self.log(f"  [失敗] {summarize_ytdlp_error(text, rc)}")
            self._cleanup_after_stop(guard, False, keep_partial=False)
            self._seg_set(it, "✗ 失敗"); return "fail"
        return self._seg_finish(it, guard.filepath, expected_s, quality == "audio", text)

    def _seg_finish(self, it, path, expected_s, audio_only, text=""):
        """成品檢查：yt-dlp 結束代碼 0 也可能只產生空殼檔（例如時間範圍內沒有內容），不合格就刪檔並標示失敗。"""
        ok, reason = (False, "ffmpeg 回報時間範圍內沒有任何內容（nothing was encoded）") if NOTHING_ENCODED_MARK in (text or "").lower() else (True, "")
        if ok:
            if has_ffprobe():
                ok, reason = validate_clip(path, expected_s, audio_only)
            elif not path or not Path(path).is_file() or Path(path).stat().st_size == 0:
                ok, reason = False, "沒有產生檔案"
        if not ok:
            self.log(f"  [失敗] 片段檔案無效：{reason}")
            if path and Path(path).is_file():
                try:
                    Path(path).unlink(); self.log(f"  [清理] 已刪除無效檔案：{Path(path).name}")
                except Exception as exc:
                    self.log(f"  [提示] 無法刪除無效檔案：{exc}")
            self._seg_set(it, "✗ 檔案無效"); return "fail"
        it["output"] = str(path)
        self.log(f"  [完成] {path}")
        self._seg_set(it, "✓ 完成")
        return "ok"

    def _seg_cut_from_full(self, it, info, quality, precise, out_dir, start_ms, end_ms, template, expected_s, use_cookies):
        """整部下載再裁切：同一部影片本次只下載一次，之後的片段直接從這份檔案切。"""
        vid = info["id"]
        full = self._seg_full_files.get(vid)
        if not full or not Path(full).is_file():
            src_dir = Path(out_dir) / FULL_SOURCE_DIR_NAME
            ensure_dir(src_dir)
            d = info["upload_date"]
            prefix = f"{d[:4]}-{d[4:6]}-{d[6:8]}" if len(d) == 8 else ""
            full_tmpl = str(src_dir / OUTPUT.build_filename_template(prefix))
            self._seg_set(it, "下載整部中", info["title"])
            self.log(f"  [整部下載] 先下載整部影片到 {src_dir}（直播存檔處理中，YouTube 會逐段提供，時間較長）...")

            def make_full_cmd(cookies, force=None):
                cmd = (build_base_cmd(cookies) + ["-o", full_tmpl, "--socket-timeout", "30", "--retries", "3", "--fragment-retries", "10"]
                       + YOUTUBE_EXTRACTOR_ARGS + OUTPUT.fragment_args())
                if quality == "audio":
                    cmd += ["-f", "ba/b"]
                else:
                    cmd += build_video_format_args(quality) + build_merge_args(quality, force=force) + GUARD_PRINT_ARGS
                return cmd + [info["webpage_url"]]       # 不內嵌縮圖：避免裁切時把縮圖當成影像

            guard = make_guard(quality, self.log) if quality != "audio" else DownloadGuard(None, self.log)
            rc, text = run_stream(make_full_cmd(use_cookies), self.log, self.cancel_event, line_hook=guard)
            if guard.reason == "container_incompatible" and not self.cancel_event.is_set():
                self.log("  [容器] 所選編碼無法放進 MP4，整部影片改用 MKV。")
                guard = make_guard(quality, self.log, allow_conflict=True)
                rc, text = run_stream(make_full_cmd(use_cookies, "mkv"), self.log, self.cancel_event, line_hook=guard)
            if self.cancel_event.is_set():
                self._cleanup_after_stop(guard, False, keep_partial=False)
                return "stopped"
            if rc != 0 or not guard.filepath or not Path(guard.filepath).is_file():
                reason = summarize_ytdlp_error(text, rc) if rc != 0 else "找不到下載完成的檔案"
                self.log(f"  [失敗] 整部影片下載失敗：{reason}")
                self._cleanup_after_stop(guard, False, keep_partial=False)
                self._seg_set(it, "✗ 整部下載失敗"); return "fail"
            full = guard.filepath
            self._seg_full_files[vid] = full
            self.log(f"  [整部下載] 完成：{full}")
        else:
            self.log(f"  [整部下載] 沿用本次已下載的整部影片：{Path(full).name}")
        src = Path(full)
        has_video = quality != "audio"
        # 本機裁切不經過 yt-dlp，檔名模板要自己展開（與片段一般下載的命名一致）
        dst = Path(out_dir) / (local_segment_stem(it.get("name"), info, OUTPUT.filename_order, segment_tag(start_ms, end_ms))
                               + clip_output_ext(src.suffix, precise))
        dst = get_unique_output_path(dst.parent, dst.stem, dst.suffix) if dst.exists() else dst
        self._seg_set(it, "裁切中")
        self.log(f"  [裁切] {'精確（重新編碼）' if precise else '快速（直接複製）'} → {dst.name}")
        rc, text = run_stream(build_cut_command(src, dst, start_ms, end_ms, precise, has_video), self.log, self.cancel_event,
                              line_hook=self._make_progress_hook("片段裁切中", expected_s or 0))
        if self.cancel_event.is_set():
            try: dst.unlink(missing_ok=True)
            except Exception: pass
            return "stopped"
        if rc != 0:
            self.log(f"  [失敗] 裁切失敗：{summarize_ytdlp_error(text, rc)}")
            try: dst.unlink(missing_ok=True)
            except Exception: pass
            self._seg_set(it, "✗ 裁切失敗"); return "fail"
        return self._seg_finish(it, str(dst), expected_s, not has_video, text)

    def _seg_cleanup_full(self, keep_full):
        """本次「整部下載再裁切」用的整部影片：預設刪除；勾選保留時留在 _full_source 資料夾。"""
        files = getattr(self, "_seg_full_files", {}) or {}
        for path in files.values():
            p = Path(path)
            if keep_full:
                self.log(f"[片段] 已保留整部影片：{p}")
                continue
            try:
                p.unlink(missing_ok=True)
                self.log(f"[片段] 已刪除裁切用的整部影片：{p.name}")
                if p.parent.name == FULL_SOURCE_DIR_NAME and not any(p.parent.iterdir()):
                    p.parent.rmdir()
            except Exception as exc:
                self.log(f"[提示] 無法刪除整部影片 {p}：{exc}")
        self._seg_full_files = {}

    # ───────── 拖曳檔案（tkinterdnd2） ─────────
    _DROP_VIDEO_EXTS = GAP_VIDEO_EXTS + (".gif", ".png", ".apng")
    _DROP_AUDIO_EXTS = GAP_AUDIO_EXTS

    def _dnd_register(self, widget, handler):
        """把元件註冊為拖放目標；handler 收到檔案路徑清單。"""
        if not self.dnd_ok or widget is None:
            return
        try:
            widget.drop_target_register(DND_FILES)
            widget.dnd_bind("<<Drop>>", lambda e, h=handler: (h(list(self.tk.splitlist(e.data))), e.action)[1])
        except Exception:
            pass

    def _dnd_register_tree(self, widget, handler):
        """連同所有子元件一起註冊（拖到標籤、按鈕上也算數）。"""
        self._dnd_register(widget, handler)
        for child in widget.winfo_children():
            if isinstance(child, (tk.Toplevel, tk.Menu)):
                continue
            self._dnd_register_tree(child, handler)

    def _drop_media_files(self, paths, allow_audio=True):
        """只留下影片 / 動圖 / 音檔，其餘在紀錄視窗提示後略過。"""
        exts = self._DROP_VIDEO_EXTS + (self._DROP_AUDIO_EXTS if allow_audio else ())
        ok, skipped = [], []
        for p in paths:
            (ok if (Path(p).is_file() and p.lower().endswith(exts)) else skipped).append(p)
        for p in skipped:
            self.log(f"[拖曳] 略過不支援的檔案或資料夾：{p}")
        return ok

    def _setup_drag_and_drop(self):
        if not self.dnd_ok:
            if not HAS_DND:
                self.log("[提示] 未安裝 tkinterdnd2，拖曳檔案功能停用（pip install tkinterdnd2）。")
            return
        self._dnd_register_tree(self.edit_tab, self._on_drop_edit)
        for row in self.cc_rows:
            self._dnd_register_cc_row(row)
        for row in self.mg_rows:
            self._dnd_register_mg_row(row)
        self._dnd_register_tree(self._mg_video_row, self._on_drop_mg_video)
        self._dnd_register_tree(self._input_frame, self._on_drop_input)

    def _dnd_register_cc_row(self, row):
        if self.dnd_ok:
            self._dnd_register_tree(row["frame"], lambda paths, r=row: self._on_drop_cc_row(r, paths))

    def _dnd_register_mg_row(self, row):
        if self.dnd_ok:
            self._dnd_register_tree(row["frame"], lambda paths, r=row: self._on_drop_mg_row(r, paths))

    def _on_drop_edit(self, paths):
        """拖到後製區：依目前子分頁決定用途。"""
        try:
            tab = self.pp_notebook.index(self.pp_notebook.select())
        except tk.TclError:
            tab = 0
        if tab == 3:
            return self._cc_fill_from(None, paths)
        if tab == 4:
            return self._mg_fill_from(paths)
        files = self._drop_media_files(paths)
        if not files:
            return
        if len(files) > 1:
            self.log(f"[拖曳] 轉檔 / 剪輯 / 壓縮一次只處理一個檔案，使用第一個：{files[0]}")
        self.edit_path.set(files[0])
        self._probe_compression_source(silent=True)

    def _cc_fill_from(self, row, paths):
        """影片連接：拖到某一列就從那一列開始填；拖到其他地方就接在最後一個有檔案的列之後。"""
        files = self._drop_media_files(paths, allow_audio=False)
        if not files:
            return
        if row is None:
            filled = [i for i, r in enumerate(self.cc_rows) if r["var"].get().strip()]
            idx = (filled[-1] + 1) if filled else 0
        else:
            idx = self.cc_rows.index(row)
            self.cc_rows[idx]["var"].set(files[0]); self._cc_probe_row(self.cc_rows[idx])
            files, idx = files[1:], idx + 1
        for f in files:
            while idx < len(self.cc_rows) and self.cc_rows[idx]["var"].get().strip():
                idx += 1
            target = self.cc_rows[idx] if idx < len(self.cc_rows) else self._cc_add_row()
            target["var"].set(f); self._cc_probe_row(target)
            idx += 1
        self.log(f"[拖曳] 影片連接：已加入 {len(paths)} 個檔案。")

    def _on_drop_cc_row(self, row, paths):
        self._cc_fill_from(row, paths)

    def _mg_fill_from(self, paths, start_row=None):
        """影片＋音訊合成：影片檔放進影片欄（若還沒有），音檔依序放進音訊列。"""
        files = self._drop_media_files(paths)
        if not files:
            return
        audios = []
        for f in files:
            is_video = f.lower().endswith(GAP_VIDEO_EXTS)
            if is_video and start_row is None and not self.mg_video_var.get().strip():
                self.mg_video_var.set(f); self._mg_probe_video()
            else:
                audios.append(f)          # 影片檔也可以當音訊來源（使用第一條音軌）
        idx = self.mg_rows.index(start_row) if start_row is not None else 0
        replace_first = start_row is not None          # 拖到某一列：第一個檔案取代那一列，其餘往後填空列
        for f in audios:
            if not replace_first:
                while idx < len(self.mg_rows) and self.mg_rows[idx]["path"].get().strip():
                    idx += 1
            replace_first = False
            if idx >= len(self.mg_rows):
                if len(self.mg_rows) >= MERGE_MAX_AUDIO:
                    self.log(f"[拖曳] 音訊最多 {MERGE_MAX_AUDIO} 段，其餘檔案略過。")
                    break
                self._mg_add_row()
            self.mg_rows[idx]["path"].set(f); self._mg_probe_audio(self.mg_rows[idx])
            idx += 1

    def _on_drop_mg_row(self, row, paths):
        self._mg_fill_from(paths, start_row=row)

    def _on_drop_mg_video(self, paths):
        files = self._drop_media_files(paths, allow_audio=False)
        if files:
            self.mg_video_var.set(files[0]); self._mg_probe_video()
            if len(files) > 1:
                self._mg_fill_from(files[1:], start_row=None)

    def _on_drop_input(self, paths):
        """下載分頁輸入框：.txt → 文字檔清單；video_list.json → 載入清單紀錄。"""
        if not paths:
            return
        p = paths[0]
        if p.lower().endswith(".json"):
            self._load_list_record(p)
        elif p.lower().endswith(".txt"):
            self.url_var.set(p)
            self.log(f"[拖曳] 已帶入文字檔：{p}（按「分析」開始）")
        else:
            self.log(f"[拖曳] 輸入框只接受 .txt 文字檔或 video_list.json：{p}")

    # ═════════════ 影片後製 ═════════════
    _MEDIA_FILETYPES = [("影音檔", "*.mp4 *.mkv *.avi *.mov *.webm *.flv *.m4v *.ts *.gif *.png *.apng *.mp3 *.m4a *.aac *.flac *.wav *.opus *.ogg"),
                        ("所有檔案", "*.*")]
    _RES_OPTIONS = ["自動", "原始", "1080p", "720p", "480p", "360p", "240p", "144p"]

    def _build_edit_tab(self):
        pad = {"padx": 8, "pady": 4}
        self.postprocess_active = False
        self.compression_info = None
        self.compression_info_path = ""
        self.hw_status = {}
        self.hw_mode = "auto"

        # ── 共用區：來源、輸出目錄、顯卡加速 ──
        top = ttk.LabelFrame(self.edit_tab, text="來源與輸出（轉檔 / 剪輯 / 壓縮共用）")
        top.pack(fill="x", **pad)
        row = ttk.Frame(top); row.pack(fill="x", padx=6, pady=(6, 2))
        ttk.Label(row, text="本機影片：").pack(side="left")
        self.edit_path = tk.StringVar()
        self.edit_entry = ttk.Entry(row, textvariable=self.edit_path)
        self.edit_entry.pack(side="left", fill="x", expand=True, padx=6)
        self.edit_browse_btn = ttk.Button(row, text="瀏覽影片...", command=self._browse_edit)
        self.edit_browse_btn.pack(side="left", padx=3)
        self.edit_probe_btn = ttk.Button(row, text="讀取影片資訊", command=self._probe_compression_source)
        self.edit_probe_btn.pack(side="left", padx=3)

        row = ttk.Frame(top); row.pack(fill="x", padx=6, pady=2)
        ttk.Label(row, text="輸出目錄：").pack(side="left")
        self.pp_out_mode_var = tk.StringVar(value="same")
        ttk.Radiobutton(row, text="與原檔案相同位置", variable=self.pp_out_mode_var, value="same", command=self._on_pp_out_change).pack(side="left", padx=(6, 10))
        ttk.Radiobutton(row, text="自訂：", variable=self.pp_out_mode_var, value="custom", command=self._on_pp_out_change).pack(side="left")
        self.pp_out_dir_var = tk.StringVar()
        self.pp_out_entry = ttk.Entry(row, textvariable=self.pp_out_dir_var, state="disabled")
        self.pp_out_entry.pack(side="left", fill="x", expand=True, padx=6)
        self.pp_out_btn = ttk.Button(row, text="瀏覽...", command=self._browse_pp_out, state="disabled")
        self.pp_out_btn.pack(side="left", padx=3)

        row = ttk.Frame(top); row.pack(fill="x", padx=6, pady=(2, 2))
        ttk.Label(row, text="顯卡加速：").pack(side="left")
        self.pp_hw_var = tk.StringVar(value=HW_MODE_REV["auto"])
        self.pp_hw_combo = ttk.Combobox(row, textvariable=self.pp_hw_var, values=HW_MODE_OPTIONS, state="readonly", width=16)
        self.pp_hw_combo.pack(side="left", padx=6)
        self.pp_hw_combo.bind("<<ComboboxSelected>>", self._on_hw_change)
        ttk.Button(row, text="偵測顯卡", command=self._detect_hw_clicked).pack(side="left", padx=3)
        self.hw_status_var = tk.StringVar(value="尚未偵測")
        ttk.Label(row, textvariable=self.hw_status_var, foreground="gray").pack(side="left", padx=8)
        self.hw_hint_var = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.hw_hint_var, foreground="gray", wraplength=900, justify="left").pack(anchor="w", padx=10, pady=(0, 6))

        self.postprocess_status_var = tk.StringVar(value="請選擇影片，再到下方分頁選擇轉檔 / 剪輯 / 壓縮。")
        ttk.Label(self.edit_tab, textvariable=self.postprocess_status_var, foreground="#1f4e79", wraplength=900, justify="left").pack(anchor="w", padx=12, pady=(0, 2))

        self.pp_notebook = ttk.Notebook(self.edit_tab)
        self.pp_notebook.pack(fill="both", expand=True, padx=8, pady=4)
        conv_tab, cut_tab, comp_tab = ttk.Frame(self.pp_notebook), ttk.Frame(self.pp_notebook), ttk.Frame(self.pp_notebook)
        cc_tab, mg_tab = ttk.Frame(self.pp_notebook), ttk.Frame(self.pp_notebook)
        self.pp_notebook.add(conv_tab, text="轉檔")
        self.pp_notebook.add(cut_tab, text="無損剪輯")
        self.pp_notebook.add(comp_tab, text="影片壓縮")
        self.pp_notebook.add(cc_tab, text="影片連接")
        self.pp_notebook.add(mg_tab, text="影片＋音訊合成")
        self.pp_notebook.bind("<<NotebookTabChanged>>", lambda e: self._on_pp_tab_changed())
        self._build_concat_tab(cc_tab)
        self._build_merge_tab(mg_tab)

        # ── 轉檔 ──
        r = ttk.Frame(conv_tab); r.pack(anchor="w", padx=10, pady=(10, 4))
        ttk.Label(r, text="輸出類型：").pack(side="left")
        self.conv_type_var = tk.StringVar(value=CONVERT_TYPES[0])
        type_combo = ttk.Combobox(r, textvariable=self.conv_type_var, values=CONVERT_TYPES, state="readonly", width=10)
        type_combo.pack(side="left", padx=6)
        type_combo.bind("<<ComboboxSelected>>", lambda e: self._refresh_convert_ui(reset_format=True))
        ttk.Label(r, text="目標格式：").pack(side="left", padx=(12, 0))
        self.convert_fmt = tk.StringVar(value="mp4")
        self.convert_fmt_combo = ttk.Combobox(r, textvariable=self.convert_fmt, values=CONVERT_FORMATS["影片"], state="readonly", width=12)
        self.convert_fmt_combo.pack(side="left", padx=6)
        self.convert_fmt_combo.bind("<<ComboboxSelected>>", lambda e: self._refresh_convert_ui())
        self.convert_btn = ttk.Button(r, text="開始轉檔", command=self._convert)
        self.convert_btn.pack(side="left", padx=14)

        self.conv_opts = ttk.Frame(conv_tab); self.conv_opts.pack(anchor="w", fill="x", padx=10, pady=4)
        self.conv_video_opts = ttk.Frame(self.conv_opts)
        ttk.Label(self.conv_video_opts, text="畫質：").pack(side="left")
        self.conv_quality_var = tk.StringVar(value="標準")
        ttk.Combobox(self.conv_video_opts, textvariable=self.conv_quality_var, values=list(CONVERT_QUALITY), state="readonly", width=10).pack(side="left", padx=6)
        self.conv_anim_opts = ttk.Frame(self.conv_opts)
        ttk.Label(self.conv_anim_opts, text="幀率（fps）：").pack(side="left")
        self.conv_fps_var = tk.StringVar(value="12")
        ttk.Combobox(self.conv_anim_opts, textvariable=self.conv_fps_var, values=["5", "8", "10", "12", "15", "20", "24", "30"], state="readonly", width=5).pack(side="left", padx=6)
        ttk.Label(self.conv_anim_opts, text="寬度：").pack(side="left", padx=(10, 0))
        self.conv_width_var = tk.StringVar(value="自訂")
        self.conv_width_combo = ttk.Combobox(self.conv_anim_opts, textvariable=self.conv_width_var, values=ANIM_WIDTH_MODES_CONVERT, state="readonly", width=7)
        self.conv_width_combo.pack(side="left", padx=6)
        self.conv_width_combo.bind("<<ComboboxSelected>>", lambda e: self._refresh_width_entries())
        self.conv_width_custom_var = tk.StringVar(value="480")
        self.conv_width_entry = ttk.Entry(self.conv_anim_opts, textvariable=self.conv_width_custom_var, width=6)
        self.conv_width_entry.pack(side="left")
        ttk.Label(self.conv_anim_opts, text="px（不會放大超過原寬度）", foreground="gray").pack(side="left", padx=(3, 0))
        self.conv_loop_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(self.conv_anim_opts, text="無限循環", variable=self.conv_loop_var).pack(side="left", padx=10)
        self.conv_audio_opts = ttk.Frame(self.conv_opts)
        ttk.Label(self.conv_audio_opts, text="位元率：").pack(side="left")
        self.conv_abr_var = tk.StringVar(value="192")
        self.conv_abr_combo = ttk.Combobox(self.conv_audio_opts, textvariable=self.conv_abr_var, values=["96", "128", "192", "256", "320"], state="readonly", width=6)
        self.conv_abr_combo.pack(side="left", padx=6)
        ttk.Label(self.conv_audio_opts, text="kbps（flac / wav 為無損，不使用位元率）").pack(side="left")
        self.conv_hint_var = tk.StringVar(value="")
        ttk.Label(conv_tab, textvariable=self.conv_hint_var, foreground="gray", wraplength=880, justify="left").pack(anchor="w", padx=12, pady=(2, 8))

        # ── 無損剪輯 ──
        r = ttk.Frame(cut_tab); r.pack(anchor="w", padx=10, pady=(12, 4))
        ttk.Label(r, text="開始：").pack(side="left")
        self.cut_start = tk.StringVar(value="0:00:00.000")
        ttk.Entry(r, textvariable=self.cut_start, width=14).pack(side="left", padx=4)
        ttk.Label(r, text="結束：").pack(side="left", padx=(10, 0))
        self.cut_end = tk.StringVar(value="0:01:00.000")
        ttk.Entry(r, textvariable=self.cut_end, width=14).pack(side="left", padx=4)
        self.cut_btn = ttk.Button(r, text="開始剪輯", command=self._cut)
        self.cut_btn.pack(side="left", padx=14)
        self.cut_info_var = tk.StringVar(value="")
        ttk.Label(cut_tab, textvariable=self.cut_info_var, foreground="#1f4e79").pack(anchor="w", padx=12)
        ttk.Label(cut_tab, justify="left", foreground="gray", wraplength=880,
                  text=("時間格式：時:分:秒.毫秒，例如 0:02:20.350（2 分 20.35 秒）。\n"
                        "也可省略前面的欄位：分:秒.毫秒（2:20.35）或純秒數（140.35）。毫秒最多 3 位，分與秒必須小於 60。\n"
                        "⚠ 無損剪輯是直接複製資料、不重新編碼，速度快、畫質不變，但切點只能落在關鍵影格上，\n"
                        "實際起點會對齊輸入時間附近的關鍵影格，可能與輸入的時間有些微差異。")).pack(anchor="w", padx=12, pady=(8, 4))
        ttk.Label(cut_tab, text="（無損剪輯不會重新編碼，因此不使用顯卡加速。）", foreground="gray").pack(anchor="w", padx=12)

        # ── 影片壓縮 ──
        self.compress_info_var = tk.StringVar(value="請先選擇影片，再按上方「讀取影片資訊」。")
        ttk.Label(comp_tab, textvariable=self.compress_info_var, foreground="gray", justify="left", wraplength=880).pack(anchor="w", padx=10, pady=(10, 4))
        r = ttk.Frame(comp_tab); r.pack(anchor="w", padx=10, pady=(8, 2))
        ttk.Label(r, text="輸出類型：").pack(side="left")
        self.cmp_type_var = tk.StringVar(value=CMP_TYPES[0])
        cmp_type_combo = ttk.Combobox(r, textvariable=self.cmp_type_var, values=CMP_TYPES, state="readonly", width=12)
        cmp_type_combo.pack(side="left", padx=6)
        cmp_type_combo.bind("<<ComboboxSelected>>", lambda e: self._refresh_compress_ui())
        ttk.Label(r, text="（GIF / APNG 沒有位元率可控制，會自動降低寬度、幀率、色數，盡量不超過目標容量）", foreground="gray").pack(side="left", padx=6)
        r = ttk.Frame(comp_tab); r.pack(anchor="w", padx=10, pady=4)
        self.cmp_size_row = r
        ttk.Label(r, text="目標容量：").pack(side="left")
        self.target_size_var = tk.StringVar(value="2")
        ttk.Entry(r, textvariable=self.target_size_var, width=9).pack(side="left", padx=(4, 2))
        self.size_unit_var = tk.StringVar(value="GB")
        ttk.Combobox(r, textvariable=self.size_unit_var, values=list(SIZE_UNITS), state="readonly", width=5).pack(side="left", padx=(0, 10))
        ttk.Label(r, text="音訊：").pack(side="left")
        self.compress_audio_kbps_var = tk.StringVar(value="128")
        self.cmp_audio_combo = ttk.Combobox(r, textvariable=self.compress_audio_kbps_var, values=["32", "48", "64", "96", "128", "160", "192"], state="readonly", width=5)
        self.cmp_audio_combo.pack(side="left", padx=(4, 2))
        ttk.Label(r, text="kbps").pack(side="left")
        ttk.Label(r, text="目標畫質：").pack(side="left", padx=(14, 0))
        self.compress_resolution_var = tk.StringVar(value="自動")
        self.cmp_res_combo = ttk.Combobox(r, textvariable=self.compress_resolution_var, values=self._RES_OPTIONS, state="readonly", width=8)
        self.cmp_res_combo.pack(side="left", padx=4)
        self.cmp_anim_row = ttk.Frame(comp_tab)     # 僅在 GIF / APNG 時顯示（_refresh_compress_ui 負責排版）
        ttk.Label(self.cmp_anim_row, text="寬度：").pack(side="left")
        self.cmp_width_mode_var = tk.StringVar(value="自動")
        cmp_width_combo = ttk.Combobox(self.cmp_anim_row, textvariable=self.cmp_width_mode_var, values=ANIM_WIDTH_MODES_COMPRESS, state="readonly", width=7)
        cmp_width_combo.pack(side="left", padx=4)
        cmp_width_combo.bind("<<ComboboxSelected>>", lambda e: (self._refresh_width_entries(), self._update_compression_plan(show_warning=False)))
        self.cmp_width_custom_var = tk.StringVar(value="480")
        self.cmp_width_entry = ttk.Entry(self.cmp_anim_row, textvariable=self.cmp_width_custom_var, width=6)
        self.cmp_width_entry.pack(side="left")
        ttk.Label(self.cmp_anim_row, text="px（起始值，需要時會自動縮小）").pack(side="left", padx=(3, 10))
        ttk.Label(self.cmp_anim_row, text="最高幀率：").pack(side="left")
        self.cmp_fps_var = tk.StringVar(value="自動")
        ttk.Combobox(self.cmp_anim_row, textvariable=self.cmp_fps_var, values=ANIM_FPS_OPTIONS, state="readonly", width=6).pack(side="left", padx=4)
        self.cmp_loop_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(self.cmp_anim_row, text="無限循環", variable=self.cmp_loop_var).pack(side="left", padx=8)
        self.cmp_apng_pal_var = tk.BooleanVar(value=False)
        self.cmp_pal_check = ttk.Checkbutton(self.cmp_anim_row, text="允許縮成 256 色（僅 APNG；檔案更小，但部分網站不顯示動畫）", variable=self.cmp_apng_pal_var)
        self.cmp_pal_check.pack(side="left", padx=8)
        self.compress_plan_var = tk.StringVar(value="預估：尚未計算")
        ttk.Label(comp_tab, textvariable=self.compress_plan_var, foreground="gray", justify="left", wraplength=880).pack(anchor="w", padx=10, pady=4)
        r = ttk.Frame(comp_tab); r.pack(anchor="w", padx=10, pady=(0, 6))
        self.compress_btn = ttk.Button(r, text="計算方案並開始壓縮", command=self._start_compression)
        self.compress_btn.pack(side="left")
        ttk.Label(r, text="（容量單位為十進位：1 MB = 1,000,000 位元組；預留約 5% 安全空間）", foreground="gray").pack(side="left", padx=8)
        self._refresh_convert_ui(reset_format=True)
        self._refresh_hw_ui()

    # ---- 共用：來源 / 輸出 / 顯卡 ----
    def _browse_edit(self):
        p = filedialog.askopenfilename(filetypes=self._MEDIA_FILETYPES)
        if p:
            self.edit_path.set(p)
            self._probe_compression_source(silent=True)

    def _browse_pp_out(self):
        p = filedialog.askdirectory(initialdir=self.pp_out_dir_var.get() or str(Path(self.edit_path.get() or BASE_DIR).parent))
        if p:
            self.pp_out_dir_var.set(p); self._save_settings()

    def _on_pp_out_change(self):
        custom = self.pp_out_mode_var.get() == "custom"
        self._set_widget(self.pp_out_entry, custom); self._set_widget(self.pp_out_btn, custom)
        self._save_settings()

    def _resolve_out_dir(self, source):
        """回傳可寫入的輸出目錄（Path）；失敗時顯示訊息並回傳 None。"""
        if self.pp_out_mode_var.get() == "custom":
            raw = self.pp_out_dir_var.get().strip()
            if not raw:
                messagebox.showwarning("提示", "已選擇自訂輸出目錄，但尚未指定資料夾。請按「瀏覽...」選擇，或改回「與原檔案相同位置」。")
                return None
            out_dir = Path(raw)
        else:
            out_dir = Path(source).parent
        try:
            ensure_dir(out_dir)
            probe = out_dir / f".write_test_{os.getpid()}"
            probe.write_bytes(b"")
            probe.unlink()
        except Exception as exc:
            messagebox.showerror("錯誤", f"無法寫入輸出目錄：\n{out_dir}\n\n{exc}")
            return None
        return out_dir

    def _pp_settings_dict(self):
        if not hasattr(self, "pp_out_mode_var"):
            return {}
        return {"pp_out_mode": self.pp_out_mode_var.get(), "pp_out_dir": self.pp_out_dir_var.get(),
                "pp_hw": HW_MODE_MAP.get(self.pp_hw_var.get(), "auto"), "pp_size_unit": self.size_unit_var.get(),
                "pp_target_size": self.target_size_var.get(), "pp_conv_type": self.conv_type_var.get(),
                "pp_conv_width_mode": self.conv_width_var.get(), "pp_conv_width": self.conv_width_custom_var.get(),
                "pp_cmp_type": self.cmp_type_var.get(), "pp_cmp_width_mode": self.cmp_width_mode_var.get(),
                "pp_cmp_width": self.cmp_width_custom_var.get(), "pp_cmp_fps": self.cmp_fps_var.get(),
                "pp_cmp_loop": bool(self.cmp_loop_var.get()), "pp_cmp_apng_pal": bool(self.cmp_apng_pal_var.get()),
                **({"pp_cc_fmt": self.cc_fmt_var.get()} if hasattr(self, "cc_fmt_var") else {}),
                **({"pp_mg_fmt": self.mg_fmt_var.get(), "pp_mg_keep": bool(self.mg_keep_var.get())} if hasattr(self, "mg_fmt_var") else {})}

    def _pp_load_settings(self, d):
        if not hasattr(self, "pp_out_mode_var"):
            return
        self.pp_out_mode_var.set(d.get("pp_out_mode", "same") if d.get("pp_out_mode") in ("same", "custom") else "same")
        self.pp_out_dir_var.set(d.get("pp_out_dir", ""))
        self.pp_hw_var.set(HW_MODE_REV.get(d.get("pp_hw", "auto"), HW_MODE_REV["auto"]))
        self.hw_mode = HW_MODE_MAP.get(self.pp_hw_var.get(), "auto")
        if d.get("pp_size_unit") in SIZE_UNITS:
            self.size_unit_var.set(d["pp_size_unit"])
        if d.get("pp_target_size"):
            self.target_size_var.set(str(d["pp_target_size"]))
        if d.get("pp_conv_type") in CONVERT_TYPES:
            self.conv_type_var.set(d["pp_conv_type"]); self._refresh_convert_ui(reset_format=True)
        if d.get("pp_conv_width_mode") in ANIM_WIDTH_MODES_CONVERT:
            self.conv_width_var.set(d["pp_conv_width_mode"])
        if parse_width_entry(d.get("pp_conv_width", "")) is not None:
            self.conv_width_custom_var.set(str(d["pp_conv_width"]))
        if d.get("pp_cmp_type") in CMP_TYPES:
            self.cmp_type_var.set(d["pp_cmp_type"])
        if d.get("pp_cmp_width_mode") in ANIM_WIDTH_MODES_COMPRESS:
            self.cmp_width_mode_var.set(d["pp_cmp_width_mode"])
        if parse_width_entry(d.get("pp_cmp_width", "")) is not None:
            self.cmp_width_custom_var.set(str(d["pp_cmp_width"]))
        if d.get("pp_cmp_fps") in ANIM_FPS_OPTIONS:
            self.cmp_fps_var.set(d["pp_cmp_fps"])
        if hasattr(self, "cc_fmt_var") and d.get("pp_cc_fmt") in MERGE_FORMATS:
            self.cc_fmt_var.set(d["pp_cc_fmt"])
        if hasattr(self, "mg_fmt_var"):
            if d.get("pp_mg_fmt") in MERGE_FORMATS:
                self.mg_fmt_var.set(d["pp_mg_fmt"])
            self.mg_keep_var.set(bool(d.get("pp_mg_keep", True)))
        self.cmp_loop_var.set(bool(d.get("pp_cmp_loop", True)))
        self.cmp_apng_pal_var.set(bool(d.get("pp_cmp_apng_pal", False)))
        self._on_pp_out_change_nosave()
        self._refresh_width_entries()
        self._refresh_compress_ui()

    def _on_pp_out_change_nosave(self):
        custom = self.pp_out_mode_var.get() == "custom"
        self._set_widget(self.pp_out_entry, custom); self._set_widget(self.pp_out_btn, custom)

    def _on_hw_change(self, event=None):
        self.hw_mode = HW_MODE_MAP.get(self.pp_hw_var.get(), "auto")
        self._save_settings(); self._refresh_hw_ui()

    def _hw_usable_now(self):
        """目前選取的功能是否可能使用顯卡。"""
        try:
            tab = self.pp_notebook.index(self.pp_notebook.select())
        except tk.TclError:
            tab = 0
        if tab == 3:
            return True, "影片連接：格式完全相同時直接串接（不使用顯卡）；格式不一致需要重新編碼時，會依此設定使用顯卡（失敗自動改用 CPU）。"
        if tab == 4:
            return True, "影片＋音訊合成：影片能直接複製時不重新編碼、不使用顯卡；需要重新編碼影片時才會使用。"
        if tab == 1:
            return False, "目前為「無損剪輯」：直接複製資料、不重新編碼，不使用顯卡。"
        if tab == 0:
            kind, fmt = self.conv_type_var.get(), self.convert_fmt.get()
            if kind != "影片":
                return False, "動態圖片 / 純音檔轉檔不使用顯卡。"
            if fmt not in H264_CONTAINERS:
                return False, "WebM（VP9）使用 CPU 編碼，不使用顯卡。"
            return True, "顯卡只用於 H.264 輸出；失敗時會自動改用 CPU 並提示。"
        if CMP_TYPE_KEY.get(self.cmp_type_var.get() if hasattr(self, "cmp_type_var") else CMP_TYPES[0], "video") != "video":
            return False, "GIF / APNG 壓縮不使用顯卡（以降低寬度、幀率、色數控制容量）。"
        return True, "壓縮使用 H.264；顯卡為單階段編碼，若超過目標容量會自動調降位元率重壓，必要時改用 CPU 兩階段。"

    def _refresh_hw_ui(self):
        if not hasattr(self, "pp_hw_combo"):
            return
        usable, hint = self._hw_usable_now()
        self._set_widget(self.pp_hw_combo, usable, True)
        self.hw_hint_var.set(hint)

    def _detect_hw_clicked(self):
        if not has_ffmpeg():
            messagebox.showwarning("提示", "找不到 ffmpeg.exe，請先按「檢查/下載必要程式」。")
            return
        self.hw_status_var.set("偵測中，請稍候...")
        threading.Thread(target=self._detect_hw_worker, daemon=True).start()

    def _detect_hw_worker(self):
        self._detect_hw_all()
        self._run_on_ui_thread(self._show_hw_status)

    def _detect_hw_all(self):
        for key in ("nvidia", "intel", "amd"):
            self.hw_status[key] = test_hw_encoder(key)
        return self.hw_status

    def _show_hw_status(self):
        parts = []
        for key in ("nvidia", "intel", "amd"):
            ok, _msg = self.hw_status.get(key, (False, ""))
            parts.append(f"{HW_LABELS[key].split('（')[0]} {'✓' if ok else '✗'}")
        self.hw_status_var.set("　".join(parts))
        for key in ("nvidia", "intel", "amd"):
            ok, msg = self.hw_status.get(key, (False, ""))
            self.log(f"[顯卡偵測] {HW_LABELS[key]}：{'可用' if ok else '不可用（' + msg + '）'}")

    def _resolve_hw(self, what):
        """（在工作執行緒中呼叫）依設定決定使用的顯卡編碼器；不可用時回傳 None（使用 CPU）。"""
        mode = self.hw_mode
        if mode == "cpu" or not has_ffmpeg():
            return None
        if mode == "auto":
            if not self.hw_status:
                self.log("[顯卡加速] 正在偵測可用的顯卡編碼器...")
                self._detect_hw_all(); self._run_on_ui_thread(self._show_hw_status)
            for key in ("nvidia", "intel", "amd"):
                if self.hw_status.get(key, (False, ""))[0]:
                    self.log(f"[顯卡加速] {what}使用 {HW_LABELS[key]}。")
                    return key
            self.log("[顯卡加速] 沒有偵測到可用的顯卡編碼器，使用 CPU。")
            return None
        if mode not in self.hw_status:
            self.hw_status[mode] = test_hw_encoder(mode)
        ok, msg = self.hw_status[mode]
        if ok:
            self.log(f"[顯卡加速] {what}使用 {HW_LABELS[mode]}。")
            return mode
        self.log(f"[顯卡加速] {HW_LABELS[mode]} 不可用（{msg}），改用 CPU。")
        return None

    # ---- 共用：狀態 / 進度 ----
    def _set_postprocess_status(self, text):
        self.postprocess_status_var.set(text)

    def _set_postprocess_ui(self, text, active):
        self.postprocess_status_var.set(text)
        state = "disabled" if active else "normal"
        for name in ("convert_btn", "cut_btn", "compress_btn", "concat_btn", "merge_btn"):
            button = getattr(self, name, None)
            if button is not None and button.winfo_exists():
                button.configure(state=state)
        self.postprocess_active = active

    def _make_progress_hook(self, label, duration_s):
        """解析 ffmpeg 的 time= 進度，更新狀態文字（每秒最多一次）。"""
        state = {"t": 0.0}
        def hook(line):
            if duration_s and duration_s > 0:
                m = re.search(r"time=(\d+):(\d+):(\d+(?:\.\d+)?)", line)
                if m:
                    now = time.time()
                    if now - state["t"] >= 1.0:
                        state["t"] = now
                        cur = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
                        pct = max(0.0, min(99.0, cur / duration_s * 100))
                        self._run_on_ui_thread(self._set_postprocess_status, f"{label} {pct:.0f}%")
                        self._run_on_ui_thread(self._set_bar, pct)
            return None
        return hook

    # ───────── 影片合成：共用 ─────────
    def _ask_choice(self, title, text, options, default=0, custom_default=None):
        """單選對話框。回傳 (選項索引, 自訂尺寸)；取消回傳 None。
        custom_default=(寬, 高) 時，會在最後多一個「自訂」選項，可自行輸入寬與高（此時索引 = len(options)，自訂尺寸為 (寬, 高)）。"""
        dlg = tk.Toplevel(self); dlg.title(title); dlg.transient(self); dlg.resizable(False, False)
        ttk.Label(dlg, text=text, justify="left", wraplength=560).pack(padx=14, pady=(14, 8), anchor="w")
        var = tk.IntVar(value=default)
        for n, opt in enumerate(options):
            ttk.Radiobutton(dlg, text=opt, variable=var, value=n).pack(anchor="w", padx=26, pady=2)
        custom_index, w_var, h_var = len(options), None, None
        if custom_default:
            crow = ttk.Frame(dlg); crow.pack(anchor="w", padx=26, pady=2)
            ttk.Radiobutton(crow, text="自訂：寬", variable=var, value=custom_index).pack(side="left")
            w_var, h_var = tk.StringVar(value=str(custom_default[0])), tk.StringVar(value=str(custom_default[1]))
            w_entry = ttk.Entry(crow, textvariable=w_var, width=7); w_entry.pack(side="left", padx=4)
            ttk.Label(crow, text="×  高").pack(side="left")
            h_entry = ttk.Entry(crow, textvariable=h_var, width=7); h_entry.pack(side="left", padx=4)
            ttk.Label(crow, text="px").pack(side="left")
            for entry in (w_entry, h_entry):
                entry.bind("<FocusIn>", lambda e: var.set(custom_index))
            ttk.Label(dlg, text="自訂尺寸會等比例縮放並補黑邊，不會拉伸變形。", foreground="gray").pack(anchor="w", padx=48)
        result = {"v": None}
        def ok():
            extra = None
            if custom_default and var.get() == custom_index:
                w, h = parse_width_entry(w_var.get()), parse_width_entry(h_var.get())
                if w is None or h is None:
                    messagebox.showwarning("提示", f"寬與高請填 {ANIM_WIDTH_LIMITS[0]}～{ANIM_WIDTH_LIMITS[1]} 的整數（px）。", parent=dlg)
                    return
                extra = (w, h)
            result["v"] = (var.get(), extra); dlg.destroy()
        bar = ttk.Frame(dlg); bar.pack(fill="x", padx=14, pady=12)
        ttk.Button(bar, text="取消", command=dlg.destroy).pack(side="right")          # 取消在最右邊，確定在它左邊
        ttk.Button(bar, text="確定", command=ok).pack(side="right", padx=6)
        try:
            dlg.grab_set()
        except tk.TclError:
            pass
        self.wait_window(dlg)
        return result["v"]

    def _on_pp_tab_changed(self):
        self._refresh_hw_ui(); self._refresh_source_row()

    def _refresh_source_row(self):
        """影片連接 / 合成分頁各列自行選檔，用不到上方共用的「本機影片」。"""
        try:
            tab = self.pp_notebook.index(self.pp_notebook.select())
        except tk.TclError:
            tab = 0
        enabled = tab < 3
        for name in ("edit_entry", "edit_browse_btn", "edit_probe_btn"):
            self._set_widget(getattr(self, name, None), enabled)

    def _pick_media_files(self, multiple=False):
        if multiple:
            return list(filedialog.askopenfilenames(filetypes=self._MEDIA_FILETYPES))
        p = filedialog.askopenfilename(filetypes=self._MEDIA_FILETYPES)
        return [p] if p else []

    @staticmethod
    def _short_info(info):
        if not info:
            return ""
        parts = []
        if info.get("has_video"):
            parts.append(f"{info['width']}×{info['height']}")
        parts.append(format_time_ms(int(info["duration"] * 1000)))
        parts.append("/".join(x for x in (codec_friendly(info.get("vcodec")) if info.get("has_video") else "",
                                          codec_friendly(info.get("acodec")) if info.get("has_audio") else "無聲音") if x))
        return " · ".join(parts)

    def _probe_for_merge(self, path):
        """讀取單一檔案的串流細節；失敗時回傳 (None, 錯誤訊息)。"""
        if not has_ffprobe():
            return None, "需要 ffprobe.exe，請先按「檢查/下載必要程式」。"
        try:
            return probe_streams_detail(path), ""
        except Exception as exc:
            return None, str(exc)[:80] or "無法讀取"

    # ───────── 影片連接 ─────────
    def _build_concat_tab(self, tab):
        self.cc_rows, self._cc_selected, self._cc_drag_row = [], None, None
        top = ttk.Frame(tab); top.pack(fill="x", padx=10, pady=(10, 4))
        ttk.Label(top, text="輸出檔名：").pack(side="left")
        self.cc_name_var = tk.StringVar(value="連接輸出")
        ttk.Entry(top, textvariable=self.cc_name_var, width=30).pack(side="left", padx=6)
        ttk.Label(top, text="格式：").pack(side="left", padx=(10, 0))
        self.cc_fmt_var = tk.StringVar(value="mp4")
        ttk.Combobox(top, textvariable=self.cc_fmt_var, values=MERGE_FORMATS, state="readonly", width=7).pack(side="left", padx=6)
        self.concat_btn = ttk.Button(top, text="開始連接", command=self._concat_start)
        self.concat_btn.pack(side="left", padx=16)

        head = ttk.Frame(tab); head.pack(fill="x", padx=10, pady=(6, 2))
        ttk.Label(head, text="要連接的影片（依序由上到下；按住左側 ⠿ 拖曳可調整順序）：").pack(side="left")
        ttk.Button(head, text="－", width=3, command=self._cc_remove_row).pack(side="right", padx=(2, 0))
        ttk.Button(head, text="＋", width=3, command=self._cc_add_row).pack(side="right")

        box = ttk.Frame(tab); box.pack(fill="both", expand=True, padx=10, pady=2)
        self.cc_canvas = tk.Canvas(box, height=190, highlightthickness=1, highlightbackground="#b0b0b0")
        sb = ttk.Scrollbar(box, orient="vertical", command=self.cc_canvas.yview)
        self.cc_canvas.configure(yscrollcommand=sb.set)
        self.cc_canvas.pack(side="left", fill="both", expand=True); sb.pack(side="right", fill="y")
        self.cc_inner = tk.Frame(self.cc_canvas)
        self._cc_win = self.cc_canvas.create_window((0, 0), window=self.cc_inner, anchor="nw")
        self.cc_inner.bind("<Configure>", lambda e: self.cc_canvas.configure(scrollregion=self.cc_canvas.bbox("all")))
        self.cc_canvas.bind("<Configure>", lambda e: self.cc_canvas.itemconfigure(self._cc_win, width=e.width))
        for widget in (self.cc_canvas, self.cc_inner):
            widget.bind("<MouseWheel>", lambda e: self.cc_canvas.yview_scroll(int(-e.delta / 120), "units"))

        self.cc_info_var = tk.StringVar(value="")
        ttk.Label(tab, textvariable=self.cc_info_var, foreground="#1f4e79").pack(anchor="w", padx=12, pady=(4, 0))
        ttk.Label(tab, justify="left", foreground="gray", wraplength=880,
                  text=("全部影片的編碼、解析度、幀率、聲音格式完全相同時，直接串接（不重新編碼、速度快、畫質不變）；\n"
                        "只要有差異，會先告訴你差異並詢問，再重新編碼（較慢，可用顯卡加速）。\n"
                        "解析度不同時，可選擇以第一支、最大者或最小者為準；其他影片會等比例縮放並補黑邊，不會拉伸變形。")).pack(anchor="w", padx=12, pady=(2, 6))
        self._cc_add_row(); self._cc_add_row()

    def _cc_add_row(self, path=""):
        row = {"var": tk.StringVar(value=path), "info": tk.StringVar(value=""), "probe": None}
        frame = tk.Frame(self.cc_inner, bd=1, relief="solid", padx=4, pady=3)
        row["frame"], row["bg"] = frame, frame.cget("bg")
        row["handle"] = tk.Label(frame, text="⠿", font=("Segoe UI Symbol", 14), cursor="fleur", width=2)
        row["handle"].pack(side="left")
        row["idx"] = tk.Label(frame, text="1", width=3); row["idx"].pack(side="left")
        entry = ttk.Entry(frame, textvariable=row["var"]); entry.pack(side="left", fill="x", expand=True, padx=4)
        ttk.Button(frame, text="瀏覽...", command=lambda r=row: self._cc_browse(r)).pack(side="left", padx=2)
        info = ttk.Label(frame, textvariable=row["info"], foreground="gray", width=34); info.pack(side="left", padx=6)
        row["handle"].bind("<ButtonPress-1>", lambda e, r=row: self._cc_drag_start(r, e))
        row["handle"].bind("<B1-Motion>", self._cc_drag_motion)
        row["handle"].bind("<ButtonRelease-1>", self._cc_drag_end)
        for w in (frame, row["idx"], info):
            w.bind("<Button-1>", lambda e, r=row: self._cc_select(r))
        entry.bind("<FocusIn>", lambda e, r=row: self._cc_select(r))
        entry.bind("<FocusOut>", lambda e, r=row: self._cc_probe_row(r))
        entry.bind("<Return>", lambda e, r=row: self._cc_probe_row(r))
        for w in (frame, row["handle"], row["idx"], info):
            w.bind("<MouseWheel>", lambda e: self.cc_canvas.yview_scroll(int(-e.delta / 120), "units"))
        self.cc_rows.append(row)
        if getattr(self, "_dnd_ready", False):
            self._dnd_register_cc_row(row)
        self._cc_repack()
        if path:
            self._cc_probe_row(row)
        return row

    def _cc_repack(self):
        for r in self.cc_rows:
            r["frame"].pack_forget()
        for n, r in enumerate(self.cc_rows, 1):
            r["idx"].configure(text=str(n))
            r["frame"].pack(fill="x", padx=2, pady=2)
        self._cc_update_info()

    def _cc_select(self, row):
        self._cc_selected = row
        for r in self.cc_rows:
            r["frame"].configure(bg="#d6eaf8" if r is row else r["bg"])

    def _cc_remove_row(self):
        if len(self.cc_rows) <= 2:
            messagebox.showinfo("提示", "影片連接至少需要保留 2 部影片。")
            return
        row = self._cc_selected if self._cc_selected in self.cc_rows else self.cc_rows[-1]
        row["frame"].destroy(); self.cc_rows.remove(row); self._cc_selected = None
        self._cc_repack()

    def _cc_browse(self, row):
        files = self._pick_media_files(multiple=True)
        if not files:
            return
        row["var"].set(files[0]); self._cc_probe_row(row)
        idx = self.cc_rows.index(row)
        for extra in files[1:]:           # 多選時，其餘檔案依序填入後面的空列，不夠就新增
            idx += 1
            target = None
            while idx < len(self.cc_rows):
                if not self.cc_rows[idx]["var"].get().strip():
                    target = self.cc_rows[idx]; break
                idx += 1
            if target is None:
                target = self._cc_add_row()
            target["var"].set(extra); self._cc_probe_row(target)

    def _cc_probe_row(self, row):
        path = row["var"].get().strip().strip('"')
        if not path:
            row["info"].set(""); row["probe"] = None; self._cc_update_info(); return
        if row["probe"] and row["probe"].get("path") == path:
            return
        if not Path(path).is_file():
            row["info"].set("找不到檔案"); row["probe"] = None; self._cc_update_info(); return
        info, err = self._probe_for_merge(path)
        row["probe"] = info
        row["info"].set(self._short_info(info) if info else err)
        if info and not info["has_video"]:
            row["info"].set("沒有影像串流，無法連接")
        self._cc_update_info()

    def _cc_update_info(self):
        probes = [r["probe"] for r in self.cc_rows if r["probe"] and r["probe"].get("has_video")]
        if probes:
            total = sum(p["duration"] for p in probes)
            self.cc_info_var.set(f"已讀取 {len(probes)} / {len(self.cc_rows)} 部，預估總長度 {format_time_ms(int(total * 1000))}")
        else:
            self.cc_info_var.set("")

    def _cc_drag_start(self, row, event):
        self._cc_drag_row = row; self._cc_select(row)
        row["frame"].configure(relief="raised", bd=3)

    def _cc_drag_motion(self, event):
        row = self._cc_drag_row
        if row is None or row not in self.cc_rows:
            return
        centers = [r["frame"].winfo_rooty() + r["frame"].winfo_height() / 2 for r in self.cc_rows]
        target = drag_target_index(centers, event.y_root)
        current = self.cc_rows.index(row)
        if target != current:
            self.cc_rows.insert(target, self.cc_rows.pop(current))
            self._cc_repack()

    def _cc_drag_end(self, event):
        row, self._cc_drag_row = self._cc_drag_row, None
        if row is not None:
            try:
                row["frame"].configure(relief="solid", bd=1)
            except tk.TclError:
                pass

    def _concat_start(self):
        if self.postprocess_active:
            messagebox.showinfo("提示", "目前已有影片後製作業正在進行，請等待完成。")
            return
        if not has_ffmpeg() or not has_ffprobe():
            messagebox.showwarning("提示", "影片連接需要 ffmpeg.exe 與 ffprobe.exe，請先按「檢查/下載必要程式」。")
            return
        infos = []
        for n, row in enumerate(self.cc_rows, 1):
            path = row["var"].get().strip().strip('"')
            if not path:
                messagebox.showwarning("提示", f"第 {n} 列尚未選擇影片。"); return
            if not Path(path).is_file():
                messagebox.showwarning("提示", f"第 {n} 列找不到檔案：\n{path}"); return
            info, err = self._probe_for_merge(path)
            if info is None:
                messagebox.showerror("錯誤", f"第 {n} 列無法讀取：\n{path}\n\n{err}"); return
            if not info["has_video"] or info["duration"] <= 0:
                messagebox.showwarning("提示", f"第 {n} 列沒有可連接的影像（或讀不到時長）：\n{path}"); return
            row["probe"] = info; infos.append(info)
        fmt = self.cc_fmt_var.get() if self.cc_fmt_var.get() in MERGE_FORMATS else "mp4"
        name = sanitize_path_component((self.cc_name_var.get() or "").strip()) or "連接輸出"
        out_dir = self._resolve_out_dir(Path(infos[0]["path"]))
        if out_dir is None:
            return
        same = len({concat_signature(i) for i in infos}) == 1
        fits = all(container_accepts(fmt, i.get("vcodec"), i.get("acodec")) for i in infos)
        mode, ref = ("copy", None) if (same and fits) else ("reencode", infos[0])
        if mode == "reencode":
            diffs = concat_differences(infos) if not same else [f"目標容器 {fmt.upper()} 無法直接放入原本的編碼，需要轉成相容的編碼"]
            sizes = {(i["width"], i["height"]) for i in infos}
            head = "這些影片的格式不一致，無法直接串接，需要重新編碼（較慢）：\n" + "\n".join(f"・{d}" for d in diffs)
            if len(sizes) > 1:
                big, small = pick_reference(infos, "largest"), pick_reference(infos, "smallest")
                options = [f"以第一支為準（{infos[0]['width']}×{infos[0]['height']}）",
                           f"以最大者為準（{big['width']}×{big['height']}）",
                           f"以最小者為準（{small['width']}×{small['height']}，其他影片會被縮小）"]
                choice = self._ask_choice("影片解析度不同", head + "\n\n請選擇輸出解析度：", options, 0,
                                          custom_default=(infos[0]["width"], infos[0]["height"]))
                if choice is None:
                    return
                idx, custom_wh = choice
                if idx >= len(options):
                    ref = dict(infos[0], width=custom_wh[0], height=custom_wh[1])      # 自訂寬高；幀率沿用第一支
                else:
                    ref = pick_reference(infos, ("first", "largest", "smallest")[idx])
            elif not messagebox.askyesno("需要重新編碼", head + "\n\n要繼續嗎？"):
                return
        self._set_postprocess_ui("連接中...", True)
        self._thread(self._concat_worker, infos, str(out_dir), name, fmt, mode, ref)

    def _concat_worker(self, infos, out_dir, name, fmt, mode, ref):
        target = get_unique_output_path(Path(out_dir), name, "." + fmt)
        total = sum(float(i["duration"]) for i in infos)
        label = f"連接中（{len(infos)} 部）"
        self.log(f"[連接] {len(infos)} 部影片 → {target.name}（{'直接串接，不重新編碼' if mode == 'copy' else '重新編碼'}）")
        tmpdir = Path(tempfile.mkdtemp(prefix="ytdlp_concat_"))
        try:
            if mode == "copy":
                list_path = tmpdir / "list.txt"
                write_concat_list([i["path"] for i in infos], list_path)
                cmd = build_concat_copy_command(list_path, target, fmt)
                rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(label, total))
                self._finish_postprocess("連接", rc, target)
                return
            hw = self._resolve_hw("連接") if fmt != "webm" else None
            available = ffmpeg_encoders()

            def attempt(hw_key):
                cmd, need = build_concat_reencode_command(infos, target, fmt, ref["width"], ref["height"], ref.get("fps") or 30, hw_key)
                missing = [n for n in need if available and n not in available]
                if missing:
                    self.log(f"[連接] 此 ffmpeg 不含所需編碼器：{', '.join(missing)}")
                    return 2, True
                self.log(f"[連接] 輸出解析度 {_even(ref['width'])}×{_even(ref['height'])}，幀率 {min(ref.get('fps') or 30, 60):g}" + (f"（{HW_LABELS[hw_key]}）" if hw_key else ""))
                rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(label, total))
                return rc, False

            rc, missing_enc = attempt(hw)
            if rc != 0 and hw and not self.cancel_event.is_set() and not self.disk_full_event.is_set():
                self._remove_partial(target)
                self.log(f"[顯卡加速] {HW_LABELS[hw]} 連接失敗，改用 CPU 重新處理。")
                self._run_on_ui_thread(self._set_postprocess_status, "顯卡失敗，改用 CPU 重新連接...")
                rc, missing_enc = attempt(None)
            self._finish_postprocess("連接", rc, target, missing_enc)
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

    # ───────── 影片＋音訊合成 ─────────
    def _build_merge_tab(self, tab):
        self.mg_rows, self.mg_video_info, self._mg_drag_row = [], None, None
        top = ttk.Frame(tab); top.pack(fill="x", padx=10, pady=(10, 4))
        ttk.Label(top, text="輸出檔名：").pack(side="left")
        self.mg_name_var = tk.StringVar(value="合成輸出")
        ttk.Entry(top, textvariable=self.mg_name_var, width=30).pack(side="left", padx=6)
        ttk.Label(top, text="格式：").pack(side="left", padx=(10, 0))
        self.mg_fmt_var = tk.StringVar(value="mp4")
        ttk.Combobox(top, textvariable=self.mg_fmt_var, values=MERGE_FORMATS, state="readonly", width=7).pack(side="left", padx=6)
        self.mg_keep_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(top, text="保留影片原本的聲音（與新音訊混合）", variable=self.mg_keep_var).pack(side="left", padx=12)
        self.merge_btn = ttk.Button(top, text="開始合成", command=self._merge_start)
        self.merge_btn.pack(side="left", padx=8)

        vrow = ttk.Frame(tab); vrow.pack(fill="x", padx=10, pady=2); self._mg_video_row = vrow
        ttk.Label(vrow, text="影片：", width=6).pack(side="left")
        self.mg_video_var = tk.StringVar()
        ventry = ttk.Entry(vrow, textvariable=self.mg_video_var); ventry.pack(side="left", fill="x", expand=True, padx=4)
        ventry.bind("<FocusOut>", lambda e: self._mg_probe_video()); ventry.bind("<Return>", lambda e: self._mg_probe_video())
        ttk.Button(vrow, text="瀏覽...", command=self._mg_browse_video).pack(side="left", padx=2)
        self.mg_video_info_var = tk.StringVar(value="")
        ttk.Label(vrow, textvariable=self.mg_video_info_var, foreground="gray", width=34).pack(side="left", padx=6)

        head = ttk.Frame(tab); head.pack(fill="x", padx=10, pady=(6, 0))
        ttk.Label(head, text="音訊（按住左側 ⠿ 拖曳可調整順序；起始時間留空＝自動接在前一個結束後；可填負值）：").pack(side="left")
        ttk.Button(head, text="－", width=3, command=self._mg_remove_row).pack(side="right", padx=(2, 0))
        ttk.Button(head, text="＋", width=3, command=self._mg_add_row).pack(side="right")
        self.mg_rows_frame = ttk.Frame(tab); self.mg_rows_frame.pack(fill="x", padx=10, pady=2)

        self.mg_summary_var = tk.StringVar(value="")
        ttk.Label(tab, textvariable=self.mg_summary_var, foreground="#c0392b").pack(anchor="w", padx=12)
        self.mg_canvas = tk.Canvas(tab, height=130, bg="white", highlightthickness=1, highlightbackground="#b0b0b0")
        self.mg_canvas.pack(fill="x", padx=10, pady=(2, 2))
        self.mg_canvas.bind("<Configure>", lambda e: self._mg_draw_timeline())
        ttk.Label(tab, justify="left", foreground="gray", wraplength=880,
                  text=("時間格式：時:分:秒.毫秒（0:01:05.500）、分:秒（1:05）或秒數（65.5），負值前面加 -（-2.5）。"
                        "輸出長度以影片為準，超出影片結尾的音訊會被截斷（時間軸上以紅色標示）。影片能直接複製時不重新編碼。")).pack(anchor="w", padx=12, pady=(0, 6))
        self._mg_add_row()

    def _mg_add_row(self):
        if len(self.mg_rows) >= MERGE_MAX_AUDIO:
            messagebox.showinfo("提示", f"最多加入 {MERGE_MAX_AUDIO} 段音訊。"); return
        row = {"path": tk.StringVar(), "start": tk.StringVar(), "vol": tk.StringVar(value="100"),
               "eff": tk.StringVar(value=""), "info": tk.StringVar(value=""), "probe": None}
        frame = ttk.Frame(self.mg_rows_frame)
        row["frame"] = frame
        row["handle"] = tk.Label(frame, text="⠿", font=("Segoe UI Symbol", 14), cursor="fleur", width=2)
        row["handle"].pack(side="left")
        row["handle_bg"] = row["handle"].cget("bg")
        row["handle"].bind("<ButtonPress-1>", lambda e, r=row: self._mg_drag_start(r, e))
        row["handle"].bind("<B1-Motion>", self._mg_drag_motion)
        row["handle"].bind("<ButtonRelease-1>", self._mg_drag_end)
        row["label"] = ttk.Label(frame, text="", width=6)
        row["label"].pack(side="left")
        entry = ttk.Entry(frame, textvariable=row["path"]); entry.pack(side="left", fill="x", expand=True, padx=4)
        entry.bind("<FocusOut>", lambda e, r=row: self._mg_probe_audio(r)); entry.bind("<Return>", lambda e, r=row: self._mg_probe_audio(r))
        ttk.Button(frame, text="瀏覽...", command=lambda r=row: self._mg_browse_audio(r)).pack(side="left", padx=2)
        ttk.Label(frame, text="起始：").pack(side="left", padx=(6, 0))
        ttk.Entry(frame, textvariable=row["start"], width=13).pack(side="left")
        ttk.Label(frame, textvariable=row["eff"], foreground="#1f4e79", width=15).pack(side="left", padx=2)
        ttk.Label(frame, text="音量").pack(side="left")
        ttk.Entry(frame, textvariable=row["vol"], width=5).pack(side="left", padx=2)
        ttk.Label(frame, text="%").pack(side="left")
        ttk.Label(frame, textvariable=row["info"], foreground="gray", width=14).pack(side="left", padx=4)
        for key in ("start", "vol"):
            row[key].trace_add("write", lambda *a: self._mg_schedule())
        self.mg_rows.append(row)
        if getattr(self, "_dnd_ready", False):
            self._dnd_register_mg_row(row)
        self._mg_relabel(); self._mg_schedule()

    def _mg_remove_row(self):
        if len(self.mg_rows) <= 1:
            messagebox.showinfo("提示", "影片＋音訊合成至少需要保留 1 個音訊格子。"); return
        row = self.mg_rows.pop(); row["frame"].destroy()
        self._mg_relabel(); self._mg_schedule()

    def _mg_relabel(self):
        self._mg_repack()

    def _mg_repack(self):
        """依目前順序重新排列各音訊列並更新編號。"""
        for r in self.mg_rows:
            r["frame"].pack_forget()
        for n, r in enumerate(self.mg_rows, 1):
            r["label"].configure(text=f"音訊{n}")
            r["frame"].pack(fill="x", pady=1)

    def _mg_drag_start(self, row, event):
        self._mg_drag_row = row
        row["handle"].configure(bg="#aed6f1")

    def _mg_drag_motion(self, event):
        row = getattr(self, "_mg_drag_row", None)
        if row is None or row not in self.mg_rows:
            return
        centers = [r["frame"].winfo_rooty() + r["frame"].winfo_height() / 2 for r in self.mg_rows]
        target = drag_target_index(centers, event.y_root)
        current = self.mg_rows.index(row)
        if target != current:
            self.mg_rows.insert(target, self.mg_rows.pop(current))
            self._mg_repack(); self._mg_schedule()

    def _mg_drag_end(self, event):
        row, self._mg_drag_row = getattr(self, "_mg_drag_row", None), None
        if row is not None:
            try:
                row["handle"].configure(bg=row.get("handle_bg", "#f0f0f0"))
            except tk.TclError:
                pass
            self._mg_schedule()

    def _mg_browse_video(self):
        files = self._pick_media_files()
        if files:
            self.mg_video_var.set(files[0]); self._mg_probe_video()

    def _mg_browse_audio(self, row):
        files = self._pick_media_files()
        if files:
            row["path"].set(files[0]); self._mg_probe_audio(row)

    def _mg_probe_video(self):
        path = self.mg_video_var.get().strip().strip('"')
        if not path:
            self.mg_video_info = None; self.mg_video_info_var.set(""); self._mg_schedule(); return
        if self.mg_video_info and self.mg_video_info.get("path") == path:
            return
        if not Path(path).is_file():
            self.mg_video_info = None; self.mg_video_info_var.set("找不到檔案"); self._mg_schedule(); return
        info, err = self._probe_for_merge(path)
        if info is not None and not info["has_video"]:
            info, err = None, "沒有影像串流"
        self.mg_video_info = info
        self.mg_video_info_var.set(self._short_info(info) if info else err)
        self._mg_schedule()

    def _mg_probe_audio(self, row):
        path = row["path"].get().strip().strip('"')
        if not path:
            row["probe"] = None; row["info"].set(""); self._mg_schedule(); return
        if row["probe"] and row["probe"].get("path") == path:
            return
        if not Path(path).is_file():
            row["probe"] = None; row["info"].set("找不到檔案"); self._mg_schedule(); return
        info, err = self._probe_for_merge(path)
        if info is not None and not info["has_audio"]:
            info, err = None, "沒有音訊串流"
        row["probe"] = info
        row["info"].set(format_time_ms(int(info["duration"] * 1000)) if info else err)
        self._mg_schedule()

    def _mg_schedule(self):
        if getattr(self, "_mg_after", None):
            try:
                self.after_cancel(self._mg_after)
            except Exception:
                pass
        self._mg_after = self.after(80, self._mg_refresh)

    def _mg_compute(self):
        """依目前輸入算出每個音訊的實際起始時間。回傳 (影片毫秒, 音訊清單, 錯誤訊息)。"""
        vms = int((self.mg_video_info or {}).get("duration", 0) * 1000)
        items, entries, error = [], [], ""
        for n, row in enumerate(self.mg_rows, 1):
            probe = row["probe"]
            manual = parse_signed_time_ms(row["start"].get())
            if manual == "ERR":
                error = error or f"音訊{n} 的起始時間格式不正確"; manual = None
            dur = int(probe["duration"] * 1000) if probe else 0
            items.append((manual, dur)); entries.append((n, row, probe))
        starts = compute_audio_starts(items)
        out = []
        for (n, row, probe), start, (_m, dur) in zip(entries, starts, items):
            out.append({"n": n, "row": row, "probe": probe, "start": start, "dur": dur, "manual": _m})
        return vms, out, error

    def _mg_refresh(self):
        self._mg_after = None
        try:
            vms, tracks, error = self._mg_compute()
            for t_ in tracks:
                t_["row"]["eff"].set(f"→ {format_signed_time_ms(t_['start'])}" if t_["probe"] else "")
            self._mg_draw_timeline(vms, tracks, error)
        except tk.TclError:
            pass

    def _mg_draw_timeline(self, vms=None, tracks=None, error=""):
        c = getattr(self, "mg_canvas", None)
        if c is None:
            return
        if vms is None:
            vms, tracks, error = self._mg_compute()
        lane = 26
        c.configure(height=64 + lane * max(1, len(self.mg_rows)))
        c.delete("all")
        W = max(c.winfo_width(), 420); L, R = 64, 14
        if vms <= 0:
            c.create_text(W / 2, 40, text="請先選擇影片，時間軸會以影片總時間為主軸顯示", fill="#808080")
            self.mg_summary_var.set(error); return
        shown = [(t_["n"], t_["start"], t_["dur"], t_["probe"]) for t_ in tracks if t_["probe"] and t_["dur"] > 0]
        layout = timeline_layout(vms, [(f"音訊{n}：{Path(p['path']).name}", s, d) for n, s, d, p in shown])
        tmin, tmax = layout["tmin"], layout["tmax"]
        plot_w = W - L - R
        def X(ms):
            return L + (ms - tmin) / max(tmax - tmin, 1) * plot_w
        span_s = (tmax - tmin) / 1000.0
        step = next((s for s in (0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 1800, 3600) if s * plot_w / max(span_s, 0.001) >= 70), 3600)
        tick = math.ceil(tmin / 1000.0 / step) * step
        while tick <= tmax / 1000.0 + 1e-9:
            x = X(tick * 1000)
            c.create_line(x, 16, x, 22, fill="#808080")
            mins, secs = divmod(abs(tick), 60)
            c.create_text(x, 8, text=("-" if tick < 0 else "") + (f"{int(mins)}:{secs:04.1f}" if step < 1 else f"{int(mins)}:{int(secs):02d}"), font=("Consolas", 8), fill="#505050")
            tick += step
        c.create_line(L, 22, W - R, 22, fill="#808080")
        c.create_text(4, 38, anchor="w", text="影片", fill="#1f4e79")
        c.create_rectangle(X(0), 28, X(vms), 48, fill="#2e86c1", outline="#1b4f72")
        c.create_text((X(0) + X(vms)) / 2, 38, text=Path((self.mg_video_info or {}).get("path", "")).name[:60], fill="white")
        c.create_line(X(0), 22, X(0), 52 + lane * len(self.mg_rows), fill="#2e86c1", dash=(3, 3))
        c.create_line(X(vms), 22, X(vms), 52 + lane * len(self.mg_rows), fill="#c0392b", dash=(3, 3))
        truncated = 0
        for k, bar in enumerate(layout["bars"]):
            n = shown[k][0]
            y0 = 54 + lane * (n - 1); y1 = y0 + 20
            c.create_text(4, y0 + 10, anchor="w", text=f"音訊{n}", fill="#1e8449")
            if bar["inside"]:
                c.create_rectangle(X(bar["inside"][0]), y0, X(bar["inside"][1]), y1, fill="#58b368", outline="#1e8449")
            for key in ("before", "after"):
                if bar[key]:
                    c.create_rectangle(X(bar[key][0]), y0, X(bar[key][1]), y1, fill="#e74c3c", outline="#922b21")
                    truncated += bar[key][1] - bar[key][0]
            x0, x1 = X(max(bar["start"], tmin)), X(bar["end"])
            chars = int((x1 - x0 - 8) // 7)
            if chars >= 4:
                c.create_text(x0 + 4, y0 + 10, anchor="w", text=bar["label"][:chars], fill="black", font=("Microsoft JhengHei UI", 8))
        notes = []
        if truncated:
            notes.append(f"紅色部分共 {truncated / 1000:.1f} 秒落在影片範圍外，輸出時會被截掉")
        if error:
            notes.append(error)
        self.mg_summary_var.set("　".join(notes))

    def _merge_start(self):
        if self.postprocess_active:
            messagebox.showinfo("提示", "目前已有影片後製作業正在進行，請等待完成。")
            return
        if not has_ffmpeg() or not has_ffprobe():
            messagebox.showwarning("提示", "影片合成需要 ffmpeg.exe 與 ffprobe.exe，請先按「檢查/下載必要程式」。")
            return
        vpath = self.mg_video_var.get().strip().strip('"')
        if not vpath or not Path(vpath).is_file():
            messagebox.showwarning("提示", "請先選擇有效的影片檔案。"); return
        self.mg_video_info = None; self._mg_probe_video()
        vinfo = self.mg_video_info
        if not vinfo or vinfo["duration"] <= 0:
            messagebox.showwarning("提示", "讀不到影片的影像或時長，無法合成。"); return
        for row in self.mg_rows:
            self._mg_probe_audio(row)
        vms, tracks, error = self._mg_compute()
        if error:
            messagebox.showwarning("提示", error + "。\n請使用 時:分:秒.毫秒、分:秒 或秒數，負值前面加 -。"); return
        audios, starts, dropped = [], [], []
        filled = [t_ for t_ in tracks if t_["row"]["path"].get().strip()]
        if not filled:
            messagebox.showwarning("提示", "請至少選擇一個音訊檔案。"); return
        for t_ in filled:
            n, row = t_["n"], t_["row"]
            if not t_["probe"]:
                messagebox.showwarning("提示", f"音訊{n} 無法使用：{row['info'].get() or '請確認檔案'}。"); return
            vol_text = row["vol"].get().strip() or "100"
            if not vol_text.isdigit() or not 0 <= int(vol_text) <= 500:
                messagebox.showwarning("提示", f"音訊{n} 的音量請填 0～500 的整數（%）。"); return
            if t_["start"] + t_["dur"] <= 0 or t_["start"] >= vms:
                dropped.append(n); continue
            audios.append({"path": t_["probe"]["path"], "volume": int(vol_text), "n": n}); starts.append(t_["start"])
        if dropped:
            self.log("[合成] 音訊" + "、".join(map(str, dropped)) + " 完全落在影片時間範圍外，已略過。")
        if not audios:
            messagebox.showwarning("提示", "所有音訊都落在影片時間範圍之外，沒有東西可以合成。請調整起始時間。"); return
        fmt = self.mg_fmt_var.get() if self.mg_fmt_var.get() in MERGE_FORMATS else "mp4"
        name = sanitize_path_component((self.mg_name_var.get() or "").strip()) or "合成輸出"
        out_dir = self._resolve_out_dir(Path(vpath))
        if out_dir is None:
            return
        vcopy = container_accepts(fmt, vinfo.get("vcodec"), None)
        if not vcopy and not messagebox.askyesno("需要重新編碼影片", f"影片編碼（{codec_friendly(vinfo.get('vcodec'))}）無法直接放入 {fmt.upper()}，"
                                               "需要重新編碼影片（較慢）。\n\n要繼續嗎？\n（也可以取消後，把格式改成 MKV 就能不重新編碼。）"):
            return
        self._set_postprocess_ui("合成中...", True)
        self._thread(self._merge_worker, vinfo, audios, starts, str(out_dir), name, fmt, bool(self.mg_keep_var.get()), vcopy)

    def _merge_worker(self, vinfo, audios, starts, out_dir, name, fmt, keep, vcopy):
        target = get_unique_output_path(Path(out_dir), name, "." + fmt)
        duration = float(vinfo["duration"])
        label = "合成中"
        available = ffmpeg_encoders()
        hw = None if (vcopy or fmt == "webm") else self._resolve_hw("合成")

        def attempt(hw_key, copy_video):
            cmd, need = build_merge_command(vinfo, audios, starts, target, fmt, keep, hw_key, copy_video)
            missing = [n for n in need if available and n not in available]
            if missing:
                self.log(f"[合成] 此 ffmpeg 不含所需編碼器：{', '.join(missing)}")
                return 2, True
            self.log(f"[合成] {Path(vinfo['path']).name} ＋ {len(audios)} 段音訊 → {target.name}（影片{'直接複製' if copy_video else '重新編碼'}）")
            for a, s in zip(audios, starts):
                self.log(f"   音訊{a['n']}：{Path(a['path']).name}｜起始 {format_signed_time_ms(s)}｜音量 {a['volume']}%")
            rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(label, duration))
            return rc, False

        rc, missing_enc = attempt(hw, vcopy)
        if rc != 0 and hw and not self.cancel_event.is_set() and not self.disk_full_event.is_set():
            self._remove_partial(target)
            self.log(f"[顯卡加速] {HW_LABELS[hw]} 合成失敗，改用 CPU 重新處理。")
            rc, missing_enc = attempt(None, vcopy)
        self._finish_postprocess("合成", rc, target, missing_enc)

    def _validated_source(self):
        text = self.edit_path.get().strip().strip('"')
        if not text or not Path(text).is_file():
            messagebox.showwarning("提示", "請先選擇有效的本機影片 / 音訊檔案。")
            return None
        return Path(text)

    def _probe_quiet(self, path):
        if not has_ffprobe():
            return None
        try:
            return probe_media_info(path)
        except Exception:
            return None

    def _probe_compression_source(self, silent=False):
        source = self._validated_source() if not silent else (Path(self.edit_path.get().strip().strip('"')) if Path(self.edit_path.get().strip().strip('"')).is_file() else None)
        if source is None:
            return
        if not has_ffprobe():
            if not silent:
                messagebox.showwarning("提示", "讀取影片資訊需要 ffprobe.exe，請先按「檢查/下載必要程式」。")
            return
        try:
            info = probe_media_info(source)
        except Exception as exc:
            if not silent:
                messagebox.showerror("錯誤", f"無法讀取影片資訊：{exc}")
            return
        self.compression_info, self.compression_info_path = info, str(source)
        dur = format_time_ms(int(info["duration"] * 1000))
        has_audio = info["audio_codec"] != "unknown"
        self.compress_info_var.set(
            f"來源資訊：時長 {dur}｜解析度 {info['width']}×{info['height']}｜容量 {format_si_size(info['size_bytes'])}｜"
            f"來源總位元率約 {info['total_bitrate_kbps']} kbps｜{'有音訊' if has_audio else '無音訊'}")
        self.cut_info_var.set(f"影片長度：{dur}（結束時間不可超過此長度）")
        self._update_compression_plan(show_warning=False)

    # ---- 轉檔 ----
    def _refresh_convert_ui(self, reset_format=False):
        kind = self.conv_type_var.get()
        if reset_format or self.convert_fmt.get() not in CONVERT_FORMATS[kind]:
            default = {"影片": "mp4", "動態圖片": "gif", "純音檔": "mp3"}[kind]
            self.convert_fmt.set(default)
        self.convert_fmt_combo.configure(values=CONVERT_FORMATS[kind])
        for frame in (self.conv_video_opts, self.conv_anim_opts, self.conv_audio_opts):
            frame.pack_forget()
        fmt = self.convert_fmt.get()
        if kind == "影片":
            self.conv_video_opts.pack(anchor="w")
            note = ("每種格式使用固定編碼：mp4 / mkv / mov / flv＝H.264＋AAC，avi＝H.264＋MP3，webm＝VP9＋Opus（webm 較慢，僅用 CPU）。")
        elif kind == "動態圖片":
            self.conv_anim_opts.pack(anchor="w")
            note = ("動態圖片沒有聲音。GIF 最多 256 色，影片越長檔案越大，建議先用「無損剪輯」截出短片段再轉。"
                    if fmt == "gif" else "APNG 支援全彩與透明，檔案通常比 GIF 大；輸出副檔名為 .png（內容是動態 APNG），多數瀏覽器可直接播放。")
        else:
            self.conv_audio_opts.pack(anchor="w")
            lossless = not AUDIO_CODECS[fmt][2]
            self.conv_abr_combo.configure(state="disabled" if lossless else "readonly")
            note = "純音檔會去掉影像，只保留第一條音軌。" + ("（無損格式，不使用位元率）" if lossless else "")
        self.conv_hint_var.set(note)
        self._refresh_width_entries()
        self._refresh_hw_ui()

    def _refresh_compress_ui(self):
        """依輸出類型切換壓縮區：影片用位元率與目標畫質；GIF / APNG 用寬度、幀率與色數。"""
        if not hasattr(self, "cmp_type_var"):
            return
        kind = CMP_TYPE_KEY.get(self.cmp_type_var.get(), "video")
        anim = kind != "video"
        self._set_widget(self.cmp_audio_combo, not anim, True)
        self._set_widget(self.cmp_res_combo, not anim, True)
        if anim:
            self.cmp_anim_row.pack(anchor="w", padx=10, pady=2, after=self.cmp_size_row)
        else:
            self.cmp_anim_row.pack_forget()
        self._set_widget(self.cmp_pal_check, kind == "apng")
        self._refresh_width_entries()
        self._refresh_hw_ui()
        self._update_compression_plan(show_warning=False)

    def _refresh_width_entries(self):
        """寬度選「自訂」時才可輸入數值。"""
        if hasattr(self, "conv_width_entry"):
            self._set_widget(self.conv_width_entry, self.conv_width_var.get() == "自訂")
        if hasattr(self, "cmp_width_entry"):
            self._set_widget(self.cmp_width_entry, self.cmp_width_mode_var.get() == "自訂")

    def _convert(self):
        if self.postprocess_active:
            messagebox.showinfo("提示", "目前已有影片後製作業正在進行，請等待完成。")
            return
        source = self._validated_source()
        if source is None:
            return
        if not has_ffmpeg():
            messagebox.showwarning("提示", "轉檔需要 ffmpeg.exe。")
            return
        kind, fmt = self.conv_type_var.get(), self.convert_fmt.get()
        out_dir = self._resolve_out_dir(source)
        if out_dir is None:
            return
        info = self._probe_quiet(source)
        if info:
            if kind != "純音檔" and not info["width"]:
                messagebox.showwarning("提示", "這個檔案沒有影像串流，無法轉成影片 / 動態圖片。\n若只想轉聲音，請把「輸出類型」改為「純音檔」。")
                return
            if kind == "純音檔" and info["audio_codec"] == "unknown":
                messagebox.showwarning("提示", "這個檔案沒有音訊串流，無法轉成純音檔。")
                return
        width = 0
        if kind == "動態圖片" and self.conv_width_var.get() == "自訂":
            width = parse_width_entry(self.conv_width_custom_var.get())
            if width is None:
                messagebox.showwarning("提示", f"自訂寬度請填 {ANIM_WIDTH_LIMITS[0]}～{ANIM_WIDTH_LIMITS[1]} 的整數（單位 px），或改選「原始」。")
                return
        opts = {"quality": self.conv_quality_var.get(), "fps": int(self.conv_fps_var.get() or 12),
                "width": width, "loop": bool(self.conv_loop_var.get()),
                "abr": int(self.conv_abr_var.get() or 192)}
        self._set_postprocess_ui("轉檔中...", True)
        self._thread(self._convert_worker, str(source), str(out_dir), kind, fmt, opts, info)

    def _convert_worker(self, src, out_dir, kind, fmt, opts, info):
        source, duration = Path(src), float((info or {}).get("duration") or 0)
        target = get_unique_output_path(Path(out_dir), source.stem + "_converted", convert_target_ext(kind, fmt))
        hw = self._resolve_hw("轉檔") if (kind == "影片" and fmt in H264_CONTAINERS) else None
        label = f"轉檔中（{kind}→{fmt}）"
        available = ffmpeg_encoders()

        def attempt(hw_key):
            cmd, need = build_convert_command(kind, fmt, source, target, opts, hw_key)
            missing = [n for n in need if available and n not in available]
            if missing:
                self.log(f"[轉檔] 此 ffmpeg 不含所需編碼器：{', '.join(missing)}")
                return 2, True
            self.log(f"[轉檔] {source.name} → {target.name}" + (f"（{HW_LABELS[hw_key]}）" if hw_key else ""))
            rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(label, duration))
            return rc, False

        rc, missing_enc = attempt(hw)
        if rc != 0 and hw and not self.cancel_event.is_set() and not self.disk_full_event.is_set():
            self._remove_partial(target)
            self.log(f"[顯卡加速] {HW_LABELS[hw]} 轉檔失敗，改用 CPU 重新處理。")
            self._run_on_ui_thread(self._set_postprocess_status, "顯卡失敗，改用 CPU 重新轉檔...")
            rc, missing_enc = attempt(None)
        self._finish_postprocess("轉檔", rc, target, missing_enc)

    def _remove_partial(self, target):
        for _ in range(5):
            try:
                Path(target).unlink(missing_ok=True)
                return
            except PermissionError:
                time.sleep(0.5)
            except Exception:
                return

    def _finish_postprocess(self, name, rc, target, missing_encoder=False, extra=""):
        target = Path(target)
        if self.cancel_event.is_set():
            self._remove_partial(target)
            self._report("stopped", f"■ {name}已停止")
            self._run_on_ui_thread(self._set_postprocess_ui, f"{name}已停止", False)
            return
        if rc == 0 and target.exists() and target.stat().st_size > 0:
            text = f"{name}完成：{target.name}（{format_si_size(target.stat().st_size)}）\n輸出位置：{target.parent}" + extra
            self.log(f"[{name}完成] {target}")
            self._report("ok", f"✓ {name}完成：{target.name}")
        else:
            self._remove_partial(target)
            reason = "此 ffmpeg 缺少所需編碼器" if missing_encoder else f"returncode={rc}"
            text = f"{name}失敗（{reason}），詳細訊息請看下方紀錄視窗。"
            self._report("error", f"✗ {name}失敗")
        self._run_on_ui_thread(self._set_postprocess_ui, text, False)

    # ---- 無損剪輯 ----
    def _cut(self):
        if self.postprocess_active:
            messagebox.showinfo("提示", "目前已有影片後製作業正在進行，請等待完成。")
            return
        source = self._validated_source()
        if source is None:
            return
        start_ms, end_ms = parse_time_ms(self.cut_start.get()), parse_time_ms(self.cut_end.get())
        if start_ms is None or end_ms is None:
            messagebox.showwarning("提示", "時間格式不正確。\n請使用 時:分:秒.毫秒（例如 0:02:20.350）、分:秒.毫秒（2:20.35）或純秒數（140.35）；毫秒最多 3 位，分與秒須小於 60。")
            return
        if end_ms <= start_ms:
            messagebox.showwarning("提示", "結束時間必須晚於開始時間。")
            return
        info = self._probe_quiet(source)
        if info and info["duration"] > 0 and end_ms > int(info["duration"] * 1000) + 5:
            messagebox.showwarning("提示", f"結束時間超過影片長度（{format_time_ms(int(info['duration'] * 1000))}）。")
            return
        if not has_ffmpeg():
            messagebox.showwarning("提示", "剪輯需要 ffmpeg.exe。")
            return
        out_dir = self._resolve_out_dir(source)
        if out_dir is None:
            return
        self._set_postprocess_ui("剪輯中...", True)
        self._thread(self._cut_worker, str(source), str(out_dir), start_ms, end_ms)

    def _cut_worker(self, src, out_dir, start_ms, end_ms):
        source = Path(src)
        target = get_unique_output_path(Path(out_dir), source.stem + "_cut", source.suffix)
        self.log(f"[剪輯] {source.name} → {target.name}（{format_time_ms(start_ms)} ～ {format_time_ms(end_ms)}）")
        cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-ss", format_time_ms(start_ms), "-to", format_time_ms(end_ms),
               "-i", str(source), "-c", "copy", "-n", str(target)]
        rc, _ = run_stream(cmd, self.log, self.cancel_event,
                           line_hook=self._make_progress_hook("剪輯中", (end_ms - start_ms) / 1000.0))
        self._finish_postprocess("剪輯", rc, target,
                                 extra="\n注意：無損剪輯的切點會對齊關鍵影格，與輸入時間可能略有差異。")

    # ---- 影片壓縮 ----
    def _build_anim_plan(self, kind, value, unit, target_bytes, show_warning):
        """GIF / APNG 壓縮方案：沒有位元率可算，只決定起始參數；實際會自動迭代。"""
        info = self.compression_info
        mode = self.cmp_width_mode_var.get()
        custom = None
        if mode == "自訂":
            custom = parse_width_entry(self.cmp_width_custom_var.get())
            if custom is None:
                msg = f"自訂寬度請填 {ANIM_WIDTH_LIMITS[0]}～{ANIM_WIDTH_LIMITS[1]} 的整數（單位 px），或改選「自動 / 原始」。"
                if show_warning:
                    messagebox.showwarning("提示", msg)
                self.compress_plan_var.set("預估：" + msg)
                return None
        src_w = info["width"] or 0
        if mode == "原始":
            start_w = src_w
        elif mode == "自訂":
            start_w = min(custom, src_w) if src_w else custom
        else:
            start_w = min(src_w, 480) if src_w else 480
        fps_choice = self.cmp_fps_var.get()
        plan = {"anim": kind, "target_bytes": target_bytes, "unit": unit, "value": value, "source_bytes": info["size_bytes"],
                "width_mode": mode, "start_w": start_w, "src_w": src_w, "fps_choice": fps_choice,
                "loop": bool(self.cmp_loop_var.get()), "apng_pal": bool(self.cmp_apng_pal_var.get()) and kind == "apng"}
        name = "GIF" if kind == "gif" else "APNG（.png）"
        warn = f"　⚠ 影片長達 {info['duration']:.0f} 秒，動圖容量會很大、轉換耗時，建議先剪輯" if info["duration"] > ANIM_LONG_SECONDS else ""
        self.compress_plan_var.set(
            f"預估：輸出 {name}｜目標 {value:g} {unit}（約 {target_bytes / 1_048_576:.1f} MiB）｜起始寬度 {start_w or '原始'} px、"
            f"最高幀率 {fps_choice if fps_choice != '自動' else '自動（約 15，不超過原片）'}｜超過目標時依序降低寬度（最低約 {ANIM_MIN_WIDTH} px）、"
            f"幀率（最低 {ANIM_MIN_FPS}）{'、色數' if kind == 'gif' or plan['apng_pal'] else ''}，最多嘗試 {ANIM_MAX_ATTEMPTS} 次{warn}")
        return plan

    def _update_compression_plan(self, show_warning=True):
        info = self.compression_info
        if not info:
            return None
        try:
            value = float(self.target_size_var.get().strip().replace(",", ""))
            audio_kbps = int(self.compress_audio_kbps_var.get())
        except ValueError:
            if show_warning:
                messagebox.showwarning("提示", "目標容量請填數字（可含小數，例如 8.5），音訊位元率請選擇有效值。")
            return None
        unit = self.size_unit_var.get()
        target_bytes = value * SIZE_UNITS.get(unit, 1_000_000)
        if info.get("is_static"):
            msg = "這是靜態圖片（只有一個畫面），沒有時長，無法壓縮成影片或動態圖片。"
            if show_warning:
                messagebox.showwarning("提示", msg)
            self.compress_plan_var.set("預估：" + msg)
            return None
        if info["duration"] <= 0:
            msg = "讀不到這個檔案的時長，無法計算壓縮方案。"
            if show_warning:
                messagebox.showwarning("提示", msg)
            self.compress_plan_var.set("預估：" + msg)
            return None
        if target_bytes <= 0:
            if show_warning:
                messagebox.showwarning("提示", "目標容量必須大於 0。")
            return None
        kind = CMP_TYPE_KEY.get(self.cmp_type_var.get(), "video")
        if kind != "video":
            return self._build_anim_plan(kind, value, unit, target_bytes, show_warning)
        has_audio = info["audio_codec"] != "unknown"
        if not has_audio:
            audio_kbps = 0
        total_kbps = target_bytes * 8 / 1000 / info["duration"] * 0.95      # 預留約 5% 封裝安全空間
        video_kbps = int(total_kbps - audio_kbps)
        short_side = min(info["width"], info["height"]) if info["width"] and info["height"] else 0
        selected = self.compress_resolution_var.get()
        if selected == "自動":
            height = choose_auto_height(short_side, max(video_kbps, 0))
        elif selected == "原始":
            height = short_side
        else:
            height = min(int(selected.rstrip("p")), short_side) if short_side else int(selected.rstrip("p"))
        est_bytes = (max(video_kbps, 0) + audio_kbps) * 1000 / 8 * info["duration"] / 0.95
        plan = {"target_bytes": target_bytes, "unit": unit, "value": value, "audio_kbps": audio_kbps, "video_kbps": video_kbps,
                "height": height, "short_side": short_side, "est_bytes": est_bytes, "source_bytes": info["size_bytes"]}
        res_text = f"{height}p" if height and height < short_side else "原始解析度"
        warn = ""
        if video_kbps < 20:
            warn = "　⚠ 容量太小，影片位元率不足"
        elif video_kbps < 100:
            warn = "　⚠ 位元率偏低，畫質會很差"
        self.compress_plan_var.set(
            f"預估：目標 {value:g} {unit}（約 {target_bytes / 1_048_576:.1f} MiB）｜影片 {max(video_kbps, 0)} kbps｜"
            f"音訊 {audio_kbps} kbps｜輸出 {res_text}｜預估約 {format_si_size(est_bytes)}{warn}")
        return plan

    def _start_anim_compression(self, source, plan):
        info = self.compression_info
        if not info.get("width"):
            messagebox.showwarning("提示", "這個檔案沒有影像串流，無法壓縮成動態圖片。")
            return
        if info["duration"] > ANIM_LONG_SECONDS and not messagebox.askyesno(
                "影片偏長", f"影片長度約 {info['duration']:.0f} 秒（超過 {ANIM_LONG_SECONDS} 秒）。\n動態圖片容量會很大、轉換也很花時間，建議先用「無損剪輯」截出短片段。\n\n仍要繼續嗎？"):
            return
        out_dir = self._resolve_out_dir(source)
        if out_dir is None:
            return
        name = "GIF" if plan["anim"] == "gif" else "APNG（.png）"
        if not messagebox.askyesno("確認壓縮", f"輸出類型：{name}\n目標容量：{plan['value']:g} {plan['unit']}\n"
                                   f"起始寬度：{plan['start_w'] or '原始'} px\n最高幀率：{plan['fps_choice']}\n輸出目錄：{out_dir}\n\n"
                                   "容量只能「盡量不超過」：會自動降低寬度、幀率、色數重轉，最多嘗試約 8 次。\n\n確定開始？"):
            return
        self._set_postprocess_ui("動圖壓縮中：準備中...", True)
        self._thread(self._compress_anim_worker, str(source), str(out_dir), plan, dict(info))

    def _compress_anim_worker(self, input_path, out_dir, plan, info):
        source, kind = Path(input_path), plan["anim"]
        ext = ".gif" if kind == "gif" else ".png"
        target = get_unique_output_path(Path(out_dir), source.stem + "_compressed", ext)
        duration, target_bytes = float(info["duration"]), plan["target_bytes"]
        src_w = int(plan.get("src_w") or info.get("width") or 0)
        src_fps = probe_video_fps(source) or 30.0
        choice = plan["fps_choice"]
        fps = max(1, int(round(min(15.0 if choice == "自動" else float(choice), src_fps))))
        width = int(plan["start_w"] or 0)
        palette = kind == "gif" or bool(plan["apng_pal"])
        colors = 256
        tmpdir = Path(tempfile.mkdtemp(prefix="ytdlp_anim_"))
        best, rc, attempts = None, 1, 0
        try:
            for attempt in range(1, ANIM_MAX_ATTEMPTS + 1):
                if self.cancel_event.is_set():
                    break
                tmp = tmpdir / f"try{attempt}{ext}"
                label = f"動圖壓縮 第 {attempt}/{ANIM_MAX_ATTEMPTS} 次（寬度 {width or '原始'}、幀率 {fps}、{('色數 ' + str(colors)) if palette else '全彩'}）"
                self.log(f"[動圖壓縮] {label}")
                self._run_on_ui_thread(self._set_postprocess_status, label + "...")
                cmd = build_anim_compress_command(kind, source, tmp, width, fps, colors, palette, plan["loop"])
                rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(label, duration))
                attempts = attempt
                if rc != 0 or not tmp.exists() or tmp.stat().st_size <= 0:
                    rc = rc or 1
                    break
                size = tmp.stat().st_size
                self.log(f"[動圖壓縮] 第 {attempt} 次結果：{format_si_size(size)}（目標 {format_si_size(target_bytes)}）")
                if best is None or size < best[0]:
                    best = (size, tmp, (width, fps, colors))
                if size <= target_bytes:
                    break
                step = next_anim_step(width or src_w or 1920, fps, colors, palette, size, target_bytes)
                if step is None:
                    self.log("[動圖壓縮] 已降到最低設定，無法再縮小。")
                    break
                width, fps, colors = step
            if best is not None and not self.cancel_event.is_set():
                shutil.move(str(best[1]), str(target))
                rc = 0
        except Exception as exc:
            self.log(f"[動圖壓縮] 發生錯誤：{exc}")
            rc = 1
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

        if self.cancel_event.is_set() or rc != 0 or not target.exists():
            self._finish_postprocess("壓縮", rc if rc else 1, target)
            return
        out_size = target.stat().st_size
        over = out_size > target_bytes
        w, f, c = best[2]
        name = "GIF" if kind == "gif" else "APNG"
        extra = (f"\n方式：{name} 自動迭代（共嘗試 {attempts} 次）｜最終 寬度 {w or '原始'}、幀率 {f}"
                 + (f"、色數 {c}" if palette else "") + f"｜{format_si_size(out_size)}")
        if over:
            extra += "\n⚠ 已降到最低設定仍超過目標容量，請提高目標、先剪輯變短，" + ("或勾選「允許縮成 256 色」。" if kind == "apng" and not palette else "或改用影片格式。")
            self.log(f"[提醒] 動圖 {format_si_size(out_size)} 仍高於目標 {plan['value']:g} {plan['unit']}。")
        self.log(f"[壓縮完成] {name} {format_si_size(out_size)}（嘗試 {attempts} 次）")
        self._finish_postprocess("壓縮", 0, target, extra=extra)
        if over:
            self._report("warn", f"⚠ 壓縮完成但高於目標：{format_si_size(out_size)}")
        else:
            self._report("ok", f"✓ 壓縮完成：{name} {format_si_size(out_size)}")

    def _start_compression(self):
        if self.postprocess_active:
            messagebox.showinfo("提示", "目前已有影片後製作業正在進行，請等待完成。")
            return
        source = self._validated_source()
        if source is None:
            return
        if not has_ffmpeg() or not has_ffprobe():
            messagebox.showwarning("提示", "壓縮需要 ffmpeg.exe 與 ffprobe.exe，請先按「檢查/下載必要程式」。")
            return
        if not self.compression_info or self.compression_info_path != str(source):
            self._probe_compression_source()
            if not self.compression_info or self.compression_info_path != str(source):
                return
        plan = self._update_compression_plan(show_warning=True)
        if not plan:
            return
        if plan.get("anim"):
            self._start_anim_compression(source, plan)
            return
        if plan["video_kbps"] < 20:
            messagebox.showwarning("目標容量太小", "目標容量太小，扣掉音訊後幾乎沒有空間給影像。\n請提高目標容量，或降低音訊位元率。")
            return
        if plan["video_kbps"] < 100 and not messagebox.askyesno("畫質會很差", f"影片位元率只有 {plan['video_kbps']} kbps，畫質會非常差。\n\n仍要繼續壓縮嗎？"):
            return
        if plan["source_bytes"] <= plan["target_bytes"] and not messagebox.askyesno("確認", "原始檔已小於目標容量，重新壓縮可能降低畫質。仍要壓縮嗎？"):
            return
        out_dir = self._resolve_out_dir(source)
        if out_dir is None:
            return
        res_text = f"{plan['height']}p" if plan["height"] and plan["height"] < plan["short_side"] else "原始解析度"
        if not messagebox.askyesno("確認壓縮", f"目標容量：{plan['value']:g} {plan['unit']}\n影片位元率：{plan['video_kbps']} kbps\n"
                                   f"音訊位元率：{plan['audio_kbps']} kbps\n輸出解析度：{res_text}\n輸出目錄：{out_dir}\n\n確定開始？"):
            return
        self._set_postprocess_ui("壓縮中：準備中...", True)
        self._thread(self._compress_worker, str(source), str(out_dir), plan, dict(self.compression_info))

    def _compress_worker(self, input_path, out_dir, plan, info):
        source = Path(input_path)
        target = get_unique_output_path(Path(out_dir), source.stem + "_compressed", ".mp4")
        duration = float(info["duration"])
        scale_args = build_scale_args(plan["height"], info["width"], info["height"])
        audio_kbps = plan["audio_kbps"]
        audio_args = ["-map", "0:a:0", "-c:a", "aac", "-b:a", f"{audio_kbps}k"] if audio_kbps > 0 else ["-an"]
        target_bytes = plan["target_bytes"]
        passlog = str(Path(tempfile.gettempdir()) / f"ytdlp_pass_{os.getpid()}_{int(time.time())}")
        null_target = os.devnull

        def cleanup_passlog():
            for p in glob.glob(glob.escape(passlog) + "*"):
                try: Path(p).unlink()
                except Exception: pass

        def run_cpu_two_pass(video_kbps):
            self.log(f"[壓縮] CPU 兩階段編碼，影片位元率 {video_kbps} kbps")
            self._run_on_ui_thread(self._set_postprocess_status, "壓縮中：Pass 1/2（分析）...")
            pass1 = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-y", "-i", str(source), "-map", "0:v:0", *scale_args,
                     *video_encode_args(None, "abr", video_kbps=video_kbps), "-pass", "1", "-passlogfile", passlog,
                     "-an", "-f", "null", null_target]
            rc1, _ = run_stream(pass1, self.log, self.cancel_event, line_hook=self._make_progress_hook("壓縮中：Pass 1/2（分析）", duration))
            if rc1 != 0:
                return rc1
            self._run_on_ui_thread(self._set_postprocess_status, "壓縮中：Pass 2/2（正式輸出）...")
            pass2 = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-i", str(source), "-map", "0:v:0", *scale_args,
                     *video_encode_args(None, "abr", video_kbps=video_kbps), "-pass", "2", "-passlogfile", passlog,
                     *audio_args, "-movflags", "+faststart", "-n", str(target)]
            rc2, _ = run_stream(pass2, self.log, self.cancel_event, line_hook=self._make_progress_hook("壓縮中：Pass 2/2（正式輸出）", duration))
            return rc2

        def run_hw_single(hw_key, video_kbps):
            self.log(f"[壓縮] {HW_LABELS[hw_key]} 單階段編碼，影片位元率 {video_kbps} kbps")
            self._run_on_ui_thread(self._set_postprocess_status, f"壓縮中（{HW_LABELS[hw_key].split('（')[0]}）...")
            cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-hwaccel", "auto", "-i", str(source), "-map", "0:v:0", *scale_args,
                   *video_encode_args(hw_key, "abr", video_kbps=video_kbps), *audio_args, "-movflags", "+faststart", "-n", str(target)]
            rc, _ = run_stream(cmd, self.log, self.cancel_event, line_hook=self._make_progress_hook(f"壓縮中（{HW_LABELS[hw_key].split('（')[0]}）", duration))
            return rc

        def size_now():
            return target.stat().st_size if target.exists() else 0

        video_kbps = plan["video_kbps"]
        hw = self._resolve_hw("壓縮")
        rc = 1
        used = "CPU 兩階段"
        try:
            if hw:
                used = HW_LABELS[hw]
                rc = run_hw_single(hw, video_kbps)
                if rc != 0 and not self.cancel_event.is_set() and not self.disk_full_event.is_set():
                    self._remove_partial(target)
                    self.log(f"[顯卡加速] {HW_LABELS[hw]} 壓縮失敗，改用 CPU 兩階段重新處理。")
                    hw = None; used = "CPU 兩階段（顯卡失敗後改用）"
                    rc = run_cpu_two_pass(video_kbps)
                else:
                    tries = 0
                    while rc == 0 and size_now() > target_bytes and tries < 2 and not self.cancel_event.is_set():
                        tries += 1
                        actual = size_now()
                        video_kbps = max(20, int(video_kbps * (target_bytes * 0.96) / actual))
                        self.log(f"[壓縮] 輸出 {format_si_size(actual)} 超過目標，調降位元率至 {video_kbps} kbps 重壓（第 {tries} 次）")
                        self._remove_partial(target)
                        rc = run_hw_single(hw, video_kbps)
                    if rc == 0 and size_now() > target_bytes and not self.cancel_event.is_set():
                        self.log("[壓縮] 顯卡編碼仍超過目標容量，改用 CPU 兩階段精準壓縮。")
                        self._remove_partial(target)
                        used = "CPU 兩階段（顯卡容量不準後改用）"
                        rc = run_cpu_two_pass(plan["video_kbps"])
            else:
                rc = run_cpu_two_pass(video_kbps)
        finally:
            cleanup_passlog()

        out_size = size_now()
        if not self.cancel_event.is_set() and rc == 0 and out_size > 0:
            saved = (1 - out_size / plan["source_bytes"]) * 100 if plan["source_bytes"] else 0
            over = out_size > target_bytes
            extra = (f"\n方式：{used}｜{format_si_size(plan['source_bytes'])} → {format_si_size(out_size)}（減少 {saved:.1f}%）"
                     + ("\n⚠ 輸出略高於目標容量，上傳前請確認檔案大小。" if over else ""))
            self.log(f"[壓縮完成] {format_si_size(plan['source_bytes'])} → {format_si_size(out_size)}（減少 {saved:.1f}%）｜{used}")
            if over:
                self.log(f"[提醒] 輸出 {format_si_size(out_size)} 略高於目標 {plan['value']:g} {plan['unit']}。")
            self._finish_postprocess("壓縮", rc, target, extra=extra)
            if over:
                self._report("warn", f"⚠ 壓縮完成但略高於目標：{format_si_size(out_size)}")
            else:
                self._report("ok", f"✓ 壓縮完成：{format_si_size(plan['source_bytes'])} → {format_si_size(out_size)}")
        else:
            self._finish_postprocess("壓縮", rc, target)

    def _placeholder(self):
        self._last_view=None
        for w in self.dynamic.winfo_children(): w.destroy()
        ttk.Label(self.dynamic,text="請輸入網址並按「分析」開始。",foreground="gray").pack(pady=30)

    def _run_on_ui_thread(self, callback, *args):
        self.ui_queue.put((callback, args))

    def _poll_ui_queue(self):
        try:
            while True:
                callback, args = self.ui_queue.get_nowait()
                try:
                    callback(*args)
                except Exception as exc:
                    self.log(f"[UI 錯誤] 無法顯示影片清單：{exc}")
        except queue.Empty:
            pass
        self.after(100, self._poll_ui_queue)

    def _poll_log(self):
        try:
            while True:
                m=self.log_queue.get_nowait(); self.log_text.configure(state="normal"); self.log_text.insert("end",m+"\n"); self.log_text.see("end"); self.log_text.configure(state="disabled")
        except queue.Empty: pass
        self.after(150,self._poll_log)

    def _load_settings(self):
        d=load_settings(); self._dl_opts_load(d); self._seg_load(d); self._pp_load_settings(d); self.cookie_mode.set(d.get("cookie_mode","none")); self.browser_var.set(d.get("cookie_browser","chrome")); self.profile_var.set(d.get("cookie_profile","")); self.cookie_file_var.set(d.get("cookie_file_path",COOKIES_FILE)); self.save_dir_var.set(d.get("save_dir",str(DEFAULT_DOWNLOAD_DIR))); self.video_fmt_var.set(VIDEO_FORMAT_MAP_REV.get(d.get("video_format","auto"),VIDEO_FORMAT_OPTIONS[0])); self.audio_fmt_var.set(d.get("audio_format","m4a")); self.embed_thumb_var.set(bool(d.get("embed_thumbnail",False))); OUTPUT.filename_order=d.get("filename_order",["date","title","id"]) or ["date","title","id"]; self.default_wait_var.set(d.get("default_wait_interval","60")); self.quality_var.set(QUALITY_LABEL_MAP.get(d.get("quality","best"),QUALITY_OPTIONS[0])); self.sleep_min_var.set(str(d.get("sleep_min","5"))); self.sleep_max_var.set(str(d.get("sleep_max","15"))); self._sync_sleep(False); self.codec_mode_var.set(d.get("codec_mode","simple") if d.get("codec_mode") in ("simple","expert") else "simple"); self._preferred_preset=d.get("codec_preset","balanced") if d.get("codec_preset","balanced") in PRESET_KEY_TO_LABEL else "balanced"; self.preset_var.set(PRESET_KEY_TO_LABEL[self._preferred_preset]); OUTPUT.expert_rule=d.get("expert_rule") if isinstance(d.get("expert_rule"),dict) else None; self._apply_quality_ui(); self._sync_cookie(); self._sync_output(); self._refresh_template()

    def _save_settings(self):
        save_settings({"cookie_mode":self.cookie_mode.get(),"cookie_browser":self.browser_var.get(),"cookie_profile":self.profile_var.get(),"cookie_file_path":self.cookie_file_var.get(),"save_dir":self.save_dir_var.get(),"video_format":VIDEO_FORMAT_MAP.get(self.video_fmt_var.get(),"mp4"),"audio_format":self.audio_fmt_var.get(),"embed_thumbnail":self.embed_thumb_var.get(),"filename_order":OUTPUT.filename_order,"default_wait_interval":self.default_wait_var.get(),"quality":QUALITY_KEY_MAP.get(self.quality_var.get(),"best"),"sleep_min":self.sleep_min_var.get(),"sleep_max":self.sleep_max_var.get(),"codec_mode":self.codec_mode_var.get(),"codec_preset":self._preferred_preset,"expert_rule":OUTPUT.expert_rule,**self._dl_opts_settings_dict(),**self._seg_settings_dict(),**self._pp_settings_dict()})

    def _sync_cookie(self):
        COOKIES.mode=self.cookie_mode.get(); COOKIES.browser=self.browser_var.get(); COOKIES.profile=self.profile_var.get(); COOKIES.cookie_file_path=self.cookie_file_var.get() or COOKIES_FILE
        mode=COOKIES.mode; self.browser_combo.configure(state="readonly" if mode=="browser" else "disabled"); self.profile_entry.configure(state="normal" if mode=="browser" else "disabled"); self.cookie_file_entry.configure(state="normal" if mode=="file" else "disabled"); self.cookie_file_btn.configure(state="normal" if mode=="file" else "disabled"); self.cookie_status.configure(text=f"目前：{COOKIES.describe()}"); self._save_settings()

    def _sync_output(self):
        OUTPUT.save_dir=Path(self.save_dir_var.get() or DEFAULT_DOWNLOAD_DIR); OUTPUT.video_format=VIDEO_FORMAT_MAP.get(self.video_fmt_var.get(),"mp4"); OUTPUT.audio_format=self.audio_fmt_var.get(); OUTPUT.embed_thumbnail=self.embed_thumb_var.get(); OUTPUT.codec_mode=self.codec_mode_var.get(); OUTPUT.codec_preset=PRESET_LABEL_TO_KEY.get(self.preset_var.get(),"balanced"); self._save_settings()

    def _sync_filename(self):
        flags={"date":self.fn_date.get(),"title":self.fn_title.get(),"id":self.fn_id.get()}; OUTPUT.filename_order=[x for x in OUTPUT.filename_order if flags.get(x)]
        for x in ("date","title","id"):
            if flags[x] and x not in OUTPUT.filename_order: OUTPUT.filename_order.append(x)
        self._refresh_template(); self._save_settings()

    def _refresh_template(self):
        if not hasattr(self,"order_box"): return
        self.order_box.delete(0,"end"); labels={"date":"上傳日期","title":"影片標題","id":"影片ID"}
        for x in OUTPUT.filename_order: self.order_box.insert("end",labels[x])
        p=OUTPUT.build_filename_template("2026-09-23").replace("%(title)s","範例標題").replace("%(id)s","dQw4w9WgXcQ").replace("%(ext)s","mp4"); self.template_preview.configure(text=f"範例檔名：{p}")

    def _move_template(self,d):
        sel=self.order_box.curselection()
        if not sel:return
        i=sel[0]; j=i+d
        if 0<=j<len(OUTPUT.filename_order):
            OUTPUT.filename_order[i],OUTPUT.filename_order[j]=OUTPUT.filename_order[j],OUTPUT.filename_order[i]; self._refresh_template(); self.order_box.selection_set(j); self._save_settings()

    def _browse_cookie(self):
        p=filedialog.askopenfilename(filetypes=[("文字檔","*.txt"),("所有檔案","*.*")])
        if p:self.cookie_file_var.set(p); self._sync_cookie()
    def _browse_save_dir(self):
        p=filedialog.askdirectory(initialdir=self.save_dir_var.get() or str(BASE_DIR))
        if p:self.save_dir_var.set(p); self._sync_output()
    def _browse_txt(self):
        p=filedialog.askopenfilename(filetypes=[("文字檔","*.txt"),("所有檔案","*.*")])
        if p:self.url_var.set(p)
    def _clear(self):
        self.url_var.set(""); self.all_videos_with_cat=[]; self.video_checked={}; self.batch_urls=[]; self.mode=None; self.progress.configure(text=""); self._placeholder(); self._set_settings_collapsed(False)
    def _stop(self):
        self.cancel_event.set(); self.pause_event.clear(); self.log("[提示] 已送出停止要求。")

    def _set_progress(self, text):
        self.progress.configure(text=text)

    def _set_pause_ui(self, enabled, paused=False):
        self.pause_btn.configure(state="normal" if enabled else "disabled", text="繼續" if paused else "暫停")

    def _toggle_pause(self):
        if self.pause_event.is_set():
            self.pause_event.clear(); self.pause_btn.configure(text="暫停"); self.log("[繼續] 已恢復下載。")
        else:
            self.pause_event.set(); self.pause_btn.configure(text="繼續")
            self.log("[暫停] 將在目前這部影片完成後暫停，按「繼續」恢復。")
            self.progress.configure(text=self.progress.cget("text").split("　⏸")[0] + "　⏸ 目前影片完成後暫停")

    def _on_disk_full(self):
        self.disk_full_event.set()
        self._run_on_ui_thread(self._show_disk_full_warning)

    def _show_login_required_warning(self, has_cookies):
        if has_cookies:
            messagebox.showwarning("需要重新登入驗證",
                "YouTube 要求登入驗證（Sign in to confirm you're not a bot），\n"
                "但目前設定的 cookies 仍被拒絕，可能已過期或失效。\n\n"
                "請重新匯出 cookies.txt（建議用無痕模式登入後匯出），或改選「使用瀏覽器 cookies」。\n"
                "多影片下載會自動暫停；設定好後按「繼續」，會重新下載目前這部影片。")
        else:
            messagebox.showwarning("需要 cookies",
                "YouTube 要求登入驗證（Sign in to confirm you're not a bot），\n"
                "但目前沒有設定 cookies。\n\n"
                "請到【下載】分頁的「Cookies 設定」選擇「使用 cookies 檔案」或「使用瀏覽器 cookies」。\n"
                "多影片下載會自動暫停；設定好後按「繼續」，會重新下載目前這部影片。")

    def _show_disk_full_warning(self):
        messagebox.showerror("儲存空間已滿",
            "偵測到儲存空間已滿（No space left on device），目前作業已中止。\n\n"
            "請清出磁碟空間，或到【進階設定】更換儲存目錄後按「套用並保存」。\n"
            "多影片下載會自動暫停；清出空間後按「繼續」，會重新下載目前這部影片。")
    def _on_close(self): self._save_settings(); self.destroy()

    def _tool_missing_list(self):
        return [x for x,ok in [("yt-dlp.exe",has_ytdlp()),("ffmpeg.exe",has_ffmpeg()),("ffprobe.exe",has_ffprobe()),("deno.exe",has_deno())] if not ok]

    def _refresh_tools_status(self):
        missing=self._tool_missing_list()
        if missing: self.tools_status.configure(text=f"⚠ 缺少：{', '.join(missing)}",foreground="orange")
        else: self.tools_status.configure(text="✓ yt-dlp / ffmpeg / ffprobe / deno 皆已就緒",foreground="green")
        return missing

    def _check_tools(self,manual=False):
        """檢查必要程式。開機自動檢查只在缺少時提示；手動按鈕一定會顯示結果。"""
        try:
            missing=self._refresh_tools_status()
            if not missing:
                if manual:
                    versions=f"程式版本：{APP_VERSION}\n"+"\n".join(f"{n}：{tool_version(n)}" for n in TOOL_VERSION_ARGS)
                    self.log("[檢查] 必要程式皆已就緒：\n"+versions)
                    messagebox.showinfo("檢查完成","所有必要程式皆已就緒。\n\n"+versions)
                return
            self.log(f"[檢查] 缺少必要程式：{', '.join(missing)}")
            if messagebox.askyesno("缺少必要程式","\n".join(missing)+"\n\ndeno 用於解 YouTube JS 驗證，缺少時部分影片會下載失敗。\nffprobe 用於影片壓縮前讀取影片資訊。\n是否自動下載？"):
                self._thread(self._download_tools,missing)
        except Exception as exc:
            self.log(f"[錯誤] 檢查必要程式失敗：{exc}")
            messagebox.showerror("錯誤",f"檢查必要程式失敗：{exc}")
    def _manual_check_tools(self): self._check_tools(manual=True)

    def _download_tools(self,missing):
        done_ffmpeg=False
        for x in missing:
            try:
                if x=="yt-dlp.exe": ok=download_yt_dlp(self.log,self.cancel_event)
                elif x in ("ffmpeg.exe","ffprobe.exe"):
                    if done_ffmpeg: continue
                    ok=download_and_extract_ffmpeg(self.log,self.cancel_event); done_ffmpeg=True
                else: ok=download_and_extract_deno(self.log,self.cancel_event)
            except Exception as exc:
                self.log(f"[錯誤] {x} 下載時發生例外：{exc}"); ok=False
            self.log(f"[完成] {x} 下載成功。" if ok else f"[失敗] {x} 自動下載失敗。")
        left=self._tool_missing_list()
        self._report("ok" if not left else "warn", "✓ 必要程式已就緒" if not left else f"⚠ 仍缺少：{', '.join(left)}")
        self._run_on_ui_thread(self._after_tools_download)
    def _after_tools_download(self):
        missing=self._refresh_tools_status()
        if missing: messagebox.showwarning("尚未完成",f"仍缺少：{', '.join(missing)}\n請查看下方訊息，確認網路或稍後再試。")
        else: messagebox.showinfo("完成","必要程式已全部就緒。")

    def _update_ytdlp(self):
        if not has_ytdlp():
            messagebox.showwarning("提示","找不到 yt-dlp.exe，請先按「檢查/下載必要程式」。"); return
        self._thread(self._update_ytdlp_worker)
    def _update_ytdlp_worker(self):
        before=tool_version("yt-dlp.exe"); self.log(f"[更新] yt-dlp 目前版本：{before}")
        rc,_=run_stream([YTDLP_BIN,"-U"],self.log,self.cancel_event)
        if rc!=0:
            self.log("[更新] -U 失敗，改用重新下載 yt-dlp.exe...")
            if not download_yt_dlp(self.log,self.cancel_event):
                self.log("[失敗] yt-dlp 更新失敗。"); self._report("error","✗ yt-dlp 更新失敗"); return
        self.log(f"[完成] yt-dlp 版本：{before} → {tool_version('yt-dlp.exe')}")
        self._report("ok","✓ yt-dlp 更新完成")

    def _update_ffmpeg(self):
        self._thread(self._update_ffmpeg_worker)
    def _update_ffmpeg_worker(self):
        before=tool_version("ffmpeg.exe"); self.log(f"[更新] ffmpeg 目前版本：{before}")
        if download_and_extract_ffmpeg(self.log,self.cancel_event):
            self.log(f"[完成] ffmpeg 版本：{before} → {tool_version('ffmpeg.exe')}")
            self.log(f"[完成] ffprobe 版本：{tool_version('ffprobe.exe')}")
            ffmpeg_encoders(refresh=True); self.hw_status = {}
            self._report("ok","✓ ffmpeg 更新完成")
        else:
            self.log("[失敗] ffmpeg / ffprobe 更新失敗（若檔案正在使用中，請先關閉影片後製作業再試）。")
            self._report("error","✗ ffmpeg 更新失敗")
        self._run_on_ui_thread(self._refresh_tools_status)

    def _update_deno(self):
        self._thread(self._update_deno_worker)
    def _update_deno_worker(self):
        before=tool_version("deno.exe"); self.log(f"[更新] deno 目前版本：{before}")
        ok=False
        if has_deno():
            rc,_=run_stream([DENO_BIN,"upgrade"],self.log,self.cancel_event); ok=(rc==0)
        if not ok:
            self.log("[更新] deno upgrade 不可用，改用重新下載 deno.exe...")
            ok=download_and_extract_deno(self.log,self.cancel_event)
        self.log(f"[完成] deno 版本：{before} → {tool_version('deno.exe')}" if ok else "[失敗] deno 更新失敗。")
        self._report("ok" if ok else "error", "✓ deno 更新完成" if ok else "✗ deno 更新失敗")
        self._run_on_ui_thread(self._refresh_tools_status)

    _RESULT_COLORS = {"running": "#1f77b4", "ok": "#1e8449", "warn": "#b9770e", "error": "#c0392b", "stopped": "#7f8c8d"}

    def _set_result(self, level, text):
        """更新「暫停 / 停止」同一排的輸出結果。"""
        label = getattr(self, "result_label", None)
        if label is None:
            return
        try:
            label.configure(text=text, fg=self._RESULT_COLORS.get(level, "#000000"))
        except tk.TclError:
            pass

    def _report(self, level, text):
        """工作執行緒回報結果；作業結束時由 _finish_job 顯示。"""
        self._result_pending = (level, text)

    def _reset_worker_buttons(self):
        self.stop_btn.configure(state="disabled"); self.analyze_btn.configure(state="normal")
        self.pause_event.clear(); self.pause_btn.configure(state="disabled",text="暫停")

    def _finish_job(self, crashed=False, message=""):
        self._reset_worker_buttons()
        self._reset_bar()
        if crashed:
            self._set_result("error", "✗ 發生錯誤：" + (message[:36] or "請查看下方紀錄"))
        elif self._result_pending:
            self._set_result(*self._result_pending)
        elif self.cancel_event.is_set():
            self._set_result("stopped", "■ 已停止")
        else:
            self._set_result("ok", "✓ 作業完成")
        if getattr(self, "postprocess_active", False):
            self._set_postprocess_ui(self.postprocess_status_var.get(), False)

    def _thread(self,fn,*args):
        if self.worker_thread and self.worker_thread.is_alive(): messagebox.showwarning("提示","目前已有作業正在執行。"); return
        self.cancel_event.clear(); self.pause_event.clear(); self.disk_full_event.clear(); self._result_pending=None
        self.stop_btn.configure(state="normal"); self.analyze_btn.configure(state="disabled")
        self._reset_bar()
        self._set_result("running","⏳ 執行中…")
        def wrap():
            crashed, message = False, ""
            try: fn(*args)
            except Exception as exc:
                crashed, message = True, str(exc); self.log(f"[錯誤] 作業發生例外：{exc}")
            finally: self._run_on_ui_thread(self._finish_job, crashed, message)
        self.worker_thread=threading.Thread(target=wrap,daemon=True); self.worker_thread.start()

    def _analyze(self):
        self._sync_cookie(); self._sync_output(); inp=self.url_var.get().strip()
        if not inp:return
        self._thread(self._analyze_worker,inp)
    def _analyze_worker(self,inp):
        self._analyze_core(inp)
        if self._result_pending is None and not self.cancel_event.is_set():
            self._report("ok","✓ 分析完成")
    def _analyze_core(self,inp):
        self.mode=None; self._last_input=inp
        if not has_ytdlp():self.log("[錯誤] 找不到 yt-dlp.exe。"); return
        if inp.lower().endswith(".txt") or (not inp.startswith("http") and Path(inp).exists()): self._batch_analyze(inp); return
        if len(inp)==11 and re.match(r'^[\w-]+$',inp):inp=f"https://youtu.be/{inp}"
        if is_playlist_url(inp):self._playlist_analyze(inp)
        elif is_channel_url(inp):self._channel_analyze(inp)
        else:self._single_analyze(inp)

    def _single_analyze(self,url):
        # 預設先不帶 cookies；只有不帶 cookies 取不到資訊（例如會員限定直播）時才改用 cookies。
        # 用一次 -J 同時取得直播狀態與完整格式清單，之後可在本機直接挑出最適合的影片＋音訊（不增加請求次數）。
        use_cookies=False; status=""; fmts=None
        info=fetch_formats_info(url,False)
        if info and info.get("live_status"): status=info["live_status"]; fmts=info
        if not status: status=get_live_status(url,False)
        if not status and COOKIES.is_available():
            self.log("[提示] 不帶 cookies 無法取得影片資訊，改用 cookies 重試...")
            info=fetch_formats_info(url,True)
            if info and info.get("live_status"): status=info["live_status"]; fmts=info; use_cookies=True
            if not status: status=get_live_status(url,True); use_cookies=bool(status)
        if not status:
            self.log("[錯誤] 無法取得影片資訊。" + ("" if COOKIES.is_available() else "若 YouTube 要求登入驗證（Sign in to confirm you're not a bot），請先在 Cookies 設定選擇 cookies 來源再重試。"))
            self._report("error","✗ 無法取得影片資訊")
            return
        self._single_video_info={"url":url,"status":status,"upcoming":status=="is_upcoming","live":status=="is_live","use_cookies":use_cookies,"formats":fmts}; self._run_on_ui_thread(self._show_single)

    def _show_single(self):
        self._last_view="single"
        for w in self.dynamic.winfo_children():w.destroy()
        info=self._single_video_info; f=ttk.LabelFrame(self.dynamic,text="單一影片下載"); f.pack(fill="x",padx=8,pady=6)
        ttk.Label(f,text="畫質 / 類型請在上方「常用輸出設定 → 畫質」選擇（含純音檔、僅聊天室）。",foreground="gray").pack(anchor="w",padx=8,pady=(6,0))
        if info.get("live"): ttk.Label(f,text="● 偵測到正在直播：會從頭開始錄製（--live-from-start），直播結束後才會完成。",foreground="#c0392b").pack(anchor="w",padx=8,pady=(4,0))
        self.single_preview_var=tk.StringVar(value="")
        ttk.Label(f,textvariable=self.single_preview_var,foreground="#1f4e79",wraplength=860,justify="left").pack(anchor="w",padx=8,pady=(6,0))
        self.single_chat_var=tk.BooleanVar(value=False)
        self.single_chat_cb=ttk.Checkbutton(f,text="同時下載聊天室 JSON（若有，影片下載完成後另外下載）",variable=self.single_chat_var); self.single_chat_cb.pack(anchor="w",padx=8,pady=(6,0))
        self.wait_var=tk.BooleanVar(value=info["upcoming"]); self.wait_interval=tk.StringVar(value=self.default_wait_var.get())
        if info["upcoming"]:
            ttk.Checkbutton(f,text="等待開播後自動下載 (--wait-for-video)",variable=self.wait_var).pack(anchor="w",padx=8,pady=4); ttk.Entry(f,textvariable=self.wait_interval,width=10).pack(anchor="w",padx=8); ttk.Label(f,text="填正整數（例如 60）或範圍（30-60）。",foreground="gray").pack(anchor="w",padx=8)
        ttk.Button(f,text="開始下載",command=self._single_download).pack(pady=8)
        self._apply_quality_ui()
        self._update_single_preview()
    def _update_single_preview(self):
        """單一影片：依目前設定顯示「預計下載」的格式（與實際下載使用同一套挑選規則）。"""
        var = getattr(self, "single_preview_var", None)
        info = getattr(self, "_single_video_info", None)
        if var is None or not info or getattr(self, "_last_view", None) != "single":
            return
        quality = self._current_quality()
        if quality in ("audio", "chat"):
            var.set("")
            return
        if OUTPUT.codec_mode == "expert":
            var.set("專家模式：依你在掃描視窗選擇的格式下載。")
            return
        fmts = info.get("formats")
        if not fmts or info.get("live") or info.get("upcoming"):
            var.set("預計下載：依下載當下可用的格式自動挑選（直播／預告片不預先挑選）。")
            return
        container = OUTPUT.video_format
        picks = pick_formats(fmts, quality, OUTPUT.codec_preset, "mp4" if container == "mp4" else "other")
        chosen = picks["chosen"]
        if not chosen:
            var.set("預計下載：找不到可放進 MP4 的格式；按「開始下載」時會詢問是否改用 MKV。" if container == "mp4" else "預計下載：依下載當下可用的格式自動挑選。")
            return
        if container == "mp4":
            box = "MP4"
        elif container == "mkv":
            box = "MKV"
        elif container == "original":
            box = "原始格式"
        else:
            modern = any(codec_prefix(c) in ("vp09", "vp9", "av01", "opus") for c in (chosen["video"]["vcodec"], chosen["audio"]["acodec"]))
            box = "MKV" if modern else "MP4"
        text = f"預計下載：{describe_pick(chosen)}，容器 {box}。"
        anyp = picks["any"]
        if container == "mp4" and anyp and anyp["res"] > chosen["res"]:
            text += f"　⚠ 這部影片在 MP4 下最高只有 {chosen['res']}p；改用 MKV 可取得 {anyp['res']}p。按「開始下載」時會詢問。"
        var.set(text)

    def _single_download(self):
        quality=self._current_quality(); want_chat=bool(self.single_chat_var.get()) or quality=="chat"
        upcoming=bool(self._single_video_info.get("upcoming")); wait_on=bool(self.wait_var.get()); wait_value=self.wait_interval.get().strip()
        self._thread(self._single_download_worker,want_chat,quality,upcoming,wait_on,wait_value)
    def _single_download_worker(self,want_chat=False,quality="best",upcoming=False,wait_on=False,wait_value=""):
        i=self._single_video_info; state={"cookies":bool(i.get("use_cookies"))}; live=bool(i.get("live"))
        cached=(i.get("formats") or {}).get("dates")
        # 分析時的 -J 已含日期；只有「直播預告中」需要重新查詢（開播後才有實際開播時間）
        dates=cached if (cached and not upcoming) else get_dates_for_live(i["url"],state["cookies"])
        template=OUTPUT.build_filename_template(choose_date_prefix(i["status"],dates)); out=str(OUTPUT.save_dir/template); ensure_dir(OUTPUT.save_dir)
        if upcoming and quality!="chat":
            if not wait_on or not validate_wait_interval(wait_value):return
        pick_state={"fmt":None}
        def new_guard(allow=None):
            g=make_guard(quality,self.log,bool(state.get("force")) if allow is None else allow)
            if state.get("accept_lower"): g.required=False      # 使用者已選擇「維持 MP4（較低畫質）」，不再以畫質不足中止
            return g
        def make_cmd(q, plain=False, force=None):
            cmd=build_base_cmd(state["cookies"])+["-o",out]+OUTPUT.partial_args(live or upcoming)+["--fixup","warn"]+YOUTUBE_EXTRACTOR_ARGS
            if upcoming: cmd+=["--wait-for-video",wait_value]
            if upcoming or live: cmd+=["--live-from-start"]
            if q=="audio": cmd+=["-f","ba/b","-x"]+OUTPUT.audio_format_args()
            else:
                if pick_state["fmt"] and not plain:
                    fmt_args=["-f",pick_state["fmt"]]          # 本機已挑好影片＋音訊：直接指定格式代碼
                else:
                    exact=bool(OUTPUT.expert_rule and OUTPUT.expert_rule.get("scanned_from")==i["url"])
                    fmt_args=build_video_format_args(q,exact=exact,plain=plain)
                cmd+=fmt_args+build_merge_args(q,plain=plain,force=force or state.get("force"))+GUARD_PRINT_ARGS
            return cmd+OUTPUT.thumbnail_args()+OUTPUT.embed_args(audio=(q=="audio"))+OUTPUT.fragment_args()+[i["url"]]
        def make_chat_cmd():
            return build_base_cmd(state["cookies"])+["--skip-download","--write-subs","--sub-format","json","--sub-langs","live_chat","-o",out,"--socket-timeout","30"]+YOUTUBE_EXTRACTOR_ARGS+[i["url"]]
        def run_chat():
            self.log("[聊天室] 下載聊天室 JSON...")
            crc,ctext=run_stream(make_chat_cmd(),self.log,self.cancel_event)
            low=ctext.lower(); has_chat=("downloading live chat" in low) or ("writing video subtitles" in low)
            if crc!=0:
                self.log(f"[聊天室失敗] {summarize_ytdlp_error(ctext,crc)}"); self._report("error","✗ 聊天室下載失敗"); return False
            self.log("[完成] 聊天室下載完成。" if has_chat else "[提示] 這部影片沒有聊天室重播，未產生聊天室檔案。")
            self._report("ok" if has_chat else "warn", "✓ 聊天室下載完成" if has_chat else "⚠ 這部影片沒有聊天室")
            return True
        if quality=="chat":
            run_chat(); return
        # 本機挑格式：MP4 容器只在相容編碼中挑最高畫質；MP4 拿不到想要的畫質時，用白話告訴使用者取捨
        fmts=i.get("formats")
        if quality!="audio" and OUTPUT.codec_mode!="expert" and fmts and not live and not upcoming:
            container=OUTPUT.video_format
            picks=pick_formats(fmts,quality,OUTPUT.codec_preset,"mp4" if container=="mp4" else "other")
            chosen=picks["chosen"]
            if container=="mp4":
                comp,anyp=picks["compat"],picks["any"]
                if (comp is None and anyp) or (comp and anyp and anyp["res"]>comp["res"]):
                    if comp is None:
                        msg=(f"這部影片沒有可放進 MP4 的格式。\n\n是(Y)：改用 MKV（{describe_pick(anyp)}）\n"
                             "否(N)：結束（請改選其他設定）\n取消：取消這次下載")
                    else:
                        msg=(f"這部影片在 MP4 下最高只有 {comp['res']}p（{codec_friendly(comp['video']['vcodec'])}＋{codec_friendly(comp['audio']['acodec'])}）。\n"
                             f"改用 MKV 可取得 {anyp['res']}p（{codec_friendly(anyp['video']['vcodec'])}＋{codec_friendly(anyp['audio']['acodec'])}）。\n\n"
                             f"是(Y)：改用 MKV（{anyp['res']}p）\n否(N)：維持 MP4（{comp['res']}p）\n取消：取消這次下載")
                    ans=self._ui_call(messagebox.askyesnocancel,"MP4 無法達到目標畫質",msg)
                    if ans is None:
                        self.log("[取消] 已取消這次下載。"); self._report("warn","⚠ 已取消下載"); return
                    if ans:
                        state["force"]="mkv"; chosen=anyp
                        self.log(f"[容器] 改用 MKV：{describe_pick(anyp)}")
                    else:
                        if comp is None:
                            self.log("[提示] 沒有可放進 MP4 的格式，請把影片容器格式改成 MKV 或「自動」後再按「開始下載」。"); self._report("warn","⚠ 請改選容器後重新下載"); return
                        chosen=comp; state["accept_lower"]=True
                        self.log(f"[容器] 維持 MP4，使用 {comp['res']}p。")
            if chosen:
                pick_state["fmt"]=f"{chosen['vid']}+{chosen['aid']}"
                self.log(f"[選擇] {describe_pick(chosen)}")
        guard=new_guard()
        rc,text=run_stream(make_cmd(quality),self.log,self.cancel_event,line_hook=guard)
        if self.cancel_event.is_set():
            self.log("[停止] 已停止下載，正在處理未完成的檔案...")
            self._cleanup_after_stop(guard,live,keep_partial=OUTPUT.keeps_partial(live or upcoming)); self.log("[停止] 已停止。"); return
        if rc!=0 and not guard.reason and not state["cookies"] and COOKIES.is_available() and _is_auth_error(text):
            self.log("[重試] 偵測到需要登入 / 無法觀看，改用 cookies 重新下載...")
            state["cookies"]=True
            guard=new_guard()
            rc,text=run_stream(make_cmd(quality),self.log,self.cancel_event,line_hook=guard)
            if self.cancel_event.is_set():
                self.log("[停止] 已停止下載，正在處理未完成的檔案...")
                self._cleanup_after_stop(guard,live,keep_partial=OUTPUT.keeps_partial(live or upcoming)); self.log("[停止] 已停止。"); return
        if rc!=0 and pick_state["fmt"] and not guard.reason and "requested format is not available" in text.lower():
            self.log("[提示] 所選格式代碼已失效，改用自動條件重新挑選...")
            pick_state["fmt"]=None
            guard=new_guard()
            rc,text=run_stream(make_cmd(quality),self.log,self.cancel_event,line_hook=guard)
            if self.cancel_event.is_set():
                self.log("[停止] 已停止下載，正在處理未完成的檔案...")
                self._cleanup_after_stop(guard,live,keep_partial=OUTPUT.keeps_partial(live or upcoming)); self.log("[停止] 已停止。"); return
        if rc==0 and guard.required and self._post_check_quality(guard,quality): rc=1
        if guard.reason=="container_incompatible":
            conflict=f"影片 {codec_friendly(guard.vcodec)}、音訊 {codec_friendly(guard.acodec)}"
            msg=(f"所選組合：{conflict}\n\n這組編碼無法放進 MP4 容器。\n\n"
                 "是(Y)：改用 MKV 繼續下載（只影響這次下載）\n"
                 "否(N)：改選格式（結束這次下載；請在「編碼組合」改選其他格式，或把容器改成 MKV 後再按「開始下載」）\n"
                 "取消：取消這次下載")
            ans=self._ui_call(messagebox.askyesnocancel,"所選編碼無法放入 MP4",msg)
            if ans is None:
                self.log("[取消] 已取消這次下載。"); self._report("warn","⚠ 已取消下載"); return
            if not ans:
                self.log("[提示] 請在「編碼組合」改選其他格式，或把容器改成 MKV，再按「開始下載」。"); self._report("warn","⚠ 請改選格式後重新下載"); return
            state["force"]="mkv"; self.log("[容器] 改用 MKV 重新下載這部影片...")
            guard=new_guard(True)
            rc,text=run_stream(make_cmd(quality),self.log,self.cancel_event,line_hook=guard)
            if self.cancel_event.is_set():
                self.log("[停止] 已停止下載，正在處理未完成的檔案...")
                self._cleanup_after_stop(guard,live,keep_partial=OUTPUT.keeps_partial(live or upcoming)); self.log("[停止] 已停止。"); return
        if guard.reason=="rate_limited":
            self.log("[暫停] 偵測到 YouTube 限流，已中止這次下載。"); self._report("warn","⚠ 疑似被 YouTube 限流")
            self._run_on_ui_thread(messagebox.showwarning,"疑似被 YouTube 限流","YouTube 回報目前連線被限流（可能持續約一小時）。\n\n建議等待 30～60 分鐘、或更換網路 / cookies 後再重試。")
            return
        if guard.reason=="low_quality":
            msg=f"目標畫質：{quality_label(quality)}\n實際取得：{guard.actual_label()}\n\nYouTube 可能正在限流或限制畫質。\n\n是否改用「最高（自動）」下載目前可取得的最高畫質？\n（選「否」會取消這次下載，稍後可再試）"
            if not self._ui_call(messagebox.askyesno,"畫質不足",msg):
                self.log("[取消] 因畫質不足，已取消這次下載。"); self._report("warn","⚠ 畫質不足，已取消"); return
            guard=DownloadGuard("best",self.log)
            rc,text=run_stream(make_cmd("best",plain=True),self.log,self.cancel_event,line_hook=guard)
            if self.cancel_event.is_set():
                self.log("[停止] 已停止下載，正在處理未完成的檔案...")
                self._cleanup_after_stop(guard,live,keep_partial=OUTPUT.keeps_partial(live or upcoming)); self.log("[停止] 已停止。"); return
        if rc!=0:
            self.log(f"[失敗] 影片下載失敗：{summarize_ytdlp_error(text,rc)}")
            self._report("error","✗ 影片下載失敗")
            if is_bot_check_error(text):
                self._run_on_ui_thread(self._show_login_required_warning,COOKIES.is_available())
            return
        self._log_final_container(guard,bool(state.get("force")))
        self.log("[完成] 影片下載完成。")
        self._report("ok","✓ 影片下載完成")
        if want_chat and not self.cancel_event.is_set():
            if run_chat(): self._report("ok","✓ 影片與聊天室下載完成")

    def _channel_analyze(self, url):
        base = re.sub(r'/(streams|shorts|videos|membership)/?.*$', "", url, flags=re.I)
        name, channel_id = get_channel_meta(base, COOKIES.is_available())
        self._channel_context = (base, name, channel_id)
        tab = get_channel_tab_from_url(url)
        if tab:
            self._fetch_channel(base, name, [tab], channel_id)      # /membership 網址會自動改用 UUMO 播放清單
        else:
            self._run_on_ui_thread(self._show_source_picker)

    def _show_source_picker(self):
        for w in self.dynamic.winfo_children():
            w.destroy()
        f = ttk.LabelFrame(self.dynamic, text="選擇頻道來源")
        f.pack(fill="x", padx=8, pady=6)
        self.src_streams = tk.BooleanVar(value=True)
        self.src_shorts = tk.BooleanVar(value=True)
        self.src_videos = tk.BooleanVar(value=True)
        self.src_membership = tk.BooleanVar(value=False)
        ttk.Checkbutton(f, text="直播存檔 streams", variable=self.src_streams).pack(anchor="w", padx=8)
        ttk.Checkbutton(f, text="Shorts", variable=self.src_shorts).pack(anchor="w", padx=8)
        ttk.Checkbutton(f, text="一般影片 videos", variable=self.src_videos).pack(anchor="w", padx=8)
        ttk.Checkbutton(f, text="會員專區 membership（自動改用 UUMO 會員播放清單，需要 cookies）",
                        variable=self.src_membership).pack(anchor="w", padx=8)
        ttk.Label(f, text="同一部影片出現在多個分類時只保留一次（以上方分類優先）。", foreground="gray").pack(anchor="w", padx=8)
        ttk.Button(f, text="開始擷取", command=self._fetch_sources).pack(pady=8)

    def _fetch_sources(self):
        tabs = [x for x, v in [("streams", self.src_streams.get()), ("shorts", self.src_shorts.get()),
                               ("videos", self.src_videos.get()), ("membership", self.src_membership.get())] if v]
        if not tabs:
            messagebox.showwarning("提示", "請至少勾選一項分類。")
            return
        if "membership" in tabs and not COOKIES.is_available():
            if not messagebox.askyesno("需要 cookies", "會員專區需要登入會員帳號的 cookies，目前沒有設定。\n\n仍要繼續嗎？（會員專區可能抓不到任何影片）"):
                return
        base, name, channel_id = self._channel_context
        self._thread(self._fetch_channel, base, name, tabs, channel_id)

    def _fetch_channel(self, base, name, tabs, channel_id=""):
        items = []
        seen = set()
        duplicated = 0
        for cat in tabs:
            if cat == "membership":
                list_url = membership_playlist_url(channel_id)
                if not list_url:
                    self.log("   [錯誤] 取不到頻道 ID，無法組出會員專區（UUMO）播放清單。"
                             "請改貼頻道 ID 網址（https://www.youtube.com/channel/UC...）再試。")
                    continue
                self.log(f"   [會員專區] 改用會員播放清單：{list_url}")
            else:
                list_url = base.rstrip('/') + '/' + cat
            for v in fetch_channel_videos_json(list_url, COOKIES.is_available(), self.log):
                key = v.get("id") or v.get("url")
                if key in seen:
                    duplicated += 1
                    continue
                seen.add(key)
                items.append((v, cat))
            if self.cancel_event.is_set():
                return
        if duplicated:
            self.log(f"   [提示] 有 {duplicated} 部影片同時出現在多個分類，已只保留一次。")
        self.all_videos_with_cat = items
        self.channel_or_playlist_name = name
        self.use_category_subdir = True
        self.mode = "channel"
        self._run_on_ui_thread(self._show_list)

    def _playlist_analyze(self, url):
        name = get_playlist_name(url, COOKIES.is_available())
        vids = fetch_channel_videos_json(url, COOKIES.is_available(), self.log)
        items = [(v, "shorts" if is_short_video(v) else "videos") for v in vids]
        self.all_videos_with_cat = items
        self.channel_or_playlist_name = name
        self.use_category_subdir = False
        self.mode = "playlist"
        self._run_on_ui_thread(self._show_list)

    # -------- 已檢查：影片選單不再顯示日期；有真正的勾選方框，並保留 Ctrl/Shift 多選 --------
    def _show_list(self, save_record=True):
        self._last_view="list"
        self.gap_plan = {}                       # 新的清單：舊的排查結果不再適用
        if save_record:
            self._save_list_record()             # records\清單名稱\video_list.json
        self._set_settings_collapsed(True)      # 清單需要高度：自動收合上方設定（可按「展開設定」）
        # 重新分析時舊的影片清單元件會被 destroy；務必先清掉它們的 Python 參考。
        # 否則 _populate_tree() 會嘗試 configure 已被 destroy 的舊按鈕，導致
        # TclError: invalid command name，並讓聊天室/速度限制區塊來不及建立。
        for widget in self.dynamic.winfo_children():
            widget.destroy()
        self.export_btn = None
        self.download_btn = None
        self.retry_btn = None
        self.gap_btn = None
        self.gap_clear_btn = None
        self.tree = None
        self.item_status = {}
        self.last_failed = {"video": [], "chat": []}
        self.video_checked={(video.get("id") or video.get("url")):True for video,category in self.all_videos_with_cat}; self.sort_key=None; self.sort_reverse=False
        self._mark_archived_items()
        frame=ttk.LabelFrame(self.dynamic,text=f"{'頻道' if self.mode=='channel' else ('文字檔清單' if self.mode=='batch' else '播放清單')}：{self.channel_or_playlist_name}（共 {len(self.all_videos_with_cat)} 部影片）"); frame.pack(fill="both",expand=True,padx=8,pady=6)
        # 按鈕列與下載選項先以 side=bottom 固定在底部；高度不足時縮小的是清單，而不是按鈕
        gap_row = ttk.Frame(frame); gap_row.pack(side="bottom", fill="x", padx=8, pady=(0, 4))
        self.gap_info_var = tk.StringVar(value="")
        ttk.Label(gap_row, textvariable=self.gap_info_var, foreground="#1f4e79").pack(side="left")
        self.gap_clear_btn = ttk.Button(gap_row, text="取消排查結果", command=self._clear_gap_results)
        action_row = ttk.Frame(frame); action_row.pack(side="bottom", fill="x", padx=8, pady=(0, 4))
        options_row = ttk.Frame(frame); options_row.pack(side="bottom", fill="x", padx=8, pady=(0, 6))
        button_row=ttk.Frame(frame); button_row.pack(side="bottom",fill="x",padx=8,pady=(0,6))
        list_row=ttk.Frame(frame); list_row.pack(fill="both",expand=True,padx=8,pady=8)
        columns=("checked","status","duration","category","member","title")
        self.tree=ttk.Treeview(list_row,columns=columns,show="headings",selectmode="extended",height=6)
        # 點欄位標題開啟類似 Excel 的選單：排序＋篩選（篩選只影響顯示，被隱藏但有勾選的影片仍會下載）
        self.list_filters = {}; self.title_query = ""
        self.tree.heading("checked", text="勾選 ☑")
        for column in ("status", "duration", "category", "member", "title"):
            self.tree.heading(column, command=lambda c=column: self._open_column_menu(c))
        self._refresh_headings()
        for column,width in [("checked",60),("status",130),("duration",80),("category",80),("member",90),("title",410)]:self.tree.column(column,width=width,anchor="w" if column=="title" else "center")
        scrollbar=ttk.Scrollbar(list_row,orient="vertical",command=self.tree.yview); self.tree.configure(yscrollcommand=scrollbar.set); self.tree.pack(side="left",fill="both",expand=True); scrollbar.pack(side="right",fill="y")
        self.tree.bind("<Button-1>",self._tree_click)
        ttk.Button(button_row,text="全選",command=self._all_check).pack(side="left"); ttk.Button(button_row,text="取消全選",command=self._none_check).pack(side="left",padx=6)
        ttk.Button(button_row,text="勾選所選列（Ctrl/Shift 多選）",command=self._check_selected_rows).pack(side="left",padx=(16,6)); ttk.Button(button_row,text="取消勾選所選列",command=self._uncheck_selected_rows).pack(side="left")
        self.clear_filter_btn=ttk.Button(button_row,text="清除篩選",command=self._clear_list_filters,state="disabled"); self.clear_filter_btn.pack(side="right")
        self.list_count_var=tk.StringVar(value=""); ttk.Label(button_row,textvariable=self.list_count_var,foreground="#1f4e79").pack(side="right",padx=8)
        self._populate_tree()

        # 頻道 / 播放清單共用下載選項（options_row 已在上方建立並固定在底部）
        self.want_chat_var = tk.BooleanVar(value=False)
        self.want_chat_cb = ttk.Checkbutton(options_row, text="同時下載聊天室 JSON（若有）", variable=self.want_chat_var); self.want_chat_cb.pack(side="left")
        ttk.Label(options_row, text="速度限制：").pack(side="left", padx=(20, 0))
        self.rate_limit_var = tk.StringVar(value="")
        ttk.Entry(options_row, textvariable=self.rate_limit_var, width=8).pack(side="left", padx=(4, 2))
        ttk.Label(options_row, text="M").pack(side="left")
        ttk.Label(options_row, text="（留空 = 不限速，例如 100 = 100M）", foreground="gray").pack(side="left", padx=8)

        # 動作按鈕獨立一列，避免與選取按鈕擠在同一列而被截斷
        self.download_btn=ttk.Button(action_row,text="開始下載選取項目",command=self._download_selected); self.download_btn.pack(side="left"); self.retry_btn=ttk.Button(action_row,text="重新下載失敗項目（0）",command=self._retry_failed,state="disabled"); self.retry_btn.pack(side="left",padx=6); self.gap_btn=ttk.Button(action_row,text="漏抓排查…",command=self._open_gap_dialog); self.gap_btn.pack(side="left",padx=(12,0)); self.export_btn=ttk.Button(action_row,text="匯出清單到 Excel",command=self._export); self.export_btn.pack(side="right"); self._update_buttons(); self._apply_quality_ui(); self._refresh_retry_button()
    def _mark_archived_items(self):
        """開啟下載紀錄時：清單中已下載過的影片標示「已下載過」並預設不勾選（仍可手動勾選，下載時 yt-dlp 會略過）。"""
        if not OUTPUT.use_archive:
            return
        quality = self._current_quality()
        if quality == "chat":
            return
        path = archive_path_for(list_records_dir(self.channel_or_playlist_name, log=self.log), quality)
        done = archive_ids(path)
        if not done:
            return
        n = 0
        for video, _category in self.all_videos_with_cat:
            vid = video.get("id") or ""
            key = vid or video.get("url")
            if vid in done:
                self.video_checked[key] = False
                self.item_status[str(key)] = "↷ 已下載過"
                n += 1
        if n:
            self.log(f"[下載紀錄] 清單中有 {n} 部已下載過，已預設取消勾選（{path.name}）。")

    _LIST_COLUMN_LABELS = {"status": "狀態", "duration": "時長", "category": "分類", "member": "會員限定", "title": "標題"}
    _EMPTY_VALUE = "(空白)"

    def _row_key(self, video, index=0):
        return str(video.get("id") or video.get("url") or f"video_{index}")

    def _column_value(self, video, category, column, index=0):
        """清單各欄位的顯示值（篩選與排序共用）。"""
        if column == "status":
            return self.item_status.get(self._row_key(video, index), "") or self._EMPTY_VALUE
        if column == "category":
            return category or self._EMPTY_VALUE
        if column == "member":
            return "★ 是" if is_members_video(video) else "否"
        if column == "duration":
            return format_duration_hhmmss(video.get("duration")) or "--:--:--"     # 統一 HH:MM:SS
        if column == "title":
            return video.get("title", "") or ""
        return ""

    def _row_visible(self, video, category, index):
        for column, allowed in (getattr(self, "list_filters", None) or {}).items():
            if self._column_value(video, category, column, index) not in allowed:
                return False
        q = (getattr(self, "title_query", "") or "").strip().casefold()
        if q and q not in (video.get("title", "") or "").casefold():
            return False
        return True

    def _populate_tree(self):
        for item_id in self.tree.get_children():
            self.tree.delete(item_id)
        used_iids = set()
        for index, (video, category) in enumerate(self.all_videos_with_cat, 1):
            original_key = self._row_key(video, index)
            item_id = original_key if original_key not in used_iids else f"{original_key}_{index}"
            used_iids.add(item_id)
            checked = self.video_checked.get(original_key, self.video_checked.get(item_id, True))
            self.video_checked[item_id] = checked
            if not self._row_visible(video, category, index):
                continue
            self.tree.insert("", "end", iid=item_id, values=(
                "☑" if checked else "☐",
                self.item_status.get(original_key, ""),
                self._column_value(video, category, "duration"),
                category,
                "★ 是" if is_members_video(video) else "否",
                video.get("title", ""),
            ))
        self.tree.update_idletasks()
        self._update_buttons()
        self._update_list_count()

    def _list_filtered(self):
        return bool(getattr(self, "list_filters", None)) or bool((getattr(self, "title_query", "") or "").strip())

    def _update_list_count(self):
        var = getattr(self, "list_count_var", None)
        if var is None or self.tree is None:
            return
        try:
            shown = set(self.tree.get_children())
        except tk.TclError:
            return
        total = len(self.all_videos_with_cat)
        checked_keys = [k for k, v in self.video_checked.items() if v]
        hidden_checked = sum(1 for k in checked_keys if k not in shown)
        text = f"顯示 {len(shown)}／共 {total} 部　勾選 {len(checked_keys)} 部"
        if hidden_checked:
            text += f"（其中 {hidden_checked} 部被篩選隱藏，仍會下載）"
        var.set(text)
        btn = getattr(self, "clear_filter_btn", None)
        if btn is not None:
            try: btn.configure(state="normal" if self._list_filtered() else "disabled")
            except tk.TclError: pass

    def _refresh_headings(self):
        if self.tree is None:
            return
        for column, label in self._LIST_COLUMN_LABELS.items():
            active = column in self.list_filters or (column == "title" and self.title_query.strip())
            arrow = ""
            if self.sort_key == column:
                arrow = " ↓" if self.sort_reverse else " ↑"
            self.tree.heading(column, text=f"{'● ' if active else ''}{label}{arrow} ▼")

    def _clear_list_filters(self):
        self.list_filters = {}; self.title_query = ""
        self._refresh_headings(); self._populate_tree()

    def _open_column_menu(self, column):
        """類似 Excel 的欄位選單：升冪 / 降冪排序；狀態、分類、會員限定可勾選要顯示的值；標題可輸入關鍵字。"""
        old = getattr(self, "_column_menu", None)
        if old is not None:
            try: old.destroy()
            except tk.TclError: pass
        menu = tk.Toplevel(self); self._column_menu = menu
        menu.title(f"{self._LIST_COLUMN_LABELS[column]}：排序與篩選")
        menu.transient(self); menu.resizable(False, False)
        menu.geometry(f"+{self.winfo_pointerx() - 20}+{self.winfo_pointery() + 10}")
        menu.bind("<Escape>", lambda e: menu.destroy())
        top = ttk.Frame(menu); top.pack(fill="x", padx=10, pady=(10, 4))

        def do_sort(reverse):
            menu.destroy(); self._sort_list(column, reverse)
        ttk.Button(top, text="↑ 升冪排序", command=lambda: do_sort(False)).pack(fill="x", pady=1)
        ttk.Button(top, text="↓ 降冪排序", command=lambda: do_sort(True)).pack(fill="x", pady=1)

        if column == "duration":
            ttk.Button(menu, text="關閉", command=menu.destroy).pack(pady=(4, 10))
            return
        ttk.Separator(menu).pack(fill="x", padx=10, pady=6)
        if column == "title":
            ttk.Label(menu, text="標題包含（不分大小寫）：").pack(anchor="w", padx=10)
            q = tk.StringVar(value=self.title_query)
            ent = ttk.Entry(menu, textvariable=q, width=34); ent.pack(padx=10, pady=4); ent.focus_set()

            def apply_title(_e=None):
                self.title_query = q.get(); menu.destroy(); self._refresh_headings(); self._populate_tree()
            ent.bind("<Return>", apply_title)
            bf = ttk.Frame(menu); bf.pack(fill="x", padx=10, pady=(4, 10))
            ttk.Button(bf, text="確定", command=apply_title).pack(side="left")
            ttk.Button(bf, text="清除篩選", command=lambda: (q.set(""), apply_title())).pack(side="left", padx=6)
            return

        # 依目前其他欄位的篩選結果計數（與 Excel 相同：只列出其他條件下還看得到的值）
        counts = Counter()
        saved = self.list_filters.pop(column, None)
        for index, (video, category) in enumerate(self.all_videos_with_cat, 1):
            if self._row_visible(video, category, index):
                counts[self._column_value(video, category, column, index)] += 1
        if saved is not None:
            self.list_filters[column] = saved
        values = sorted(counts)
        allowed = saved if saved is not None else set(values)
        all_var = tk.BooleanVar(value=all(v in allowed for v in values))
        vars_ = {v: tk.BooleanVar(value=v in allowed) for v in values}

        def toggle_all():
            for var in vars_.values(): var.set(all_var.get())
        ttk.Checkbutton(menu, text="(全選)", variable=all_var, command=toggle_all).pack(anchor="w", padx=10)
        box = ttk.Frame(menu); box.pack(fill="both", padx=10)
        canvas = tk.Canvas(box, height=min(240, 24 * max(1, len(values))), width=260, highlightthickness=0)
        inner = ttk.Frame(canvas); canvas.create_window((0, 0), window=inner, anchor="nw")
        if len(values) > 10:
            sb = ttk.Scrollbar(box, orient="vertical", command=canvas.yview); canvas.configure(yscrollcommand=sb.set); sb.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)
        for v in values:
            ttk.Checkbutton(inner, text=f"{v} ({counts[v]})", variable=vars_[v],
                            command=lambda: all_var.set(all(x.get() for x in vars_.values()))).pack(anchor="w")
        inner.update_idletasks(); canvas.configure(scrollregion=canvas.bbox("all"))

        def apply_values():
            chosen = {v for v, var in vars_.items() if var.get()}
            if len(chosen) == len(values):
                self.list_filters.pop(column, None)          # 全選＝不篩選
            else:
                self.list_filters[column] = chosen
            menu.destroy(); self._refresh_headings(); self._populate_tree()

        def clear_values():
            self.list_filters.pop(column, None); menu.destroy(); self._refresh_headings(); self._populate_tree()
        bf = ttk.Frame(menu); bf.pack(fill="x", padx=10, pady=(6, 10))
        ttk.Button(bf, text="確定", command=apply_values).pack(side="left")
        ttk.Button(bf, text="清除篩選", command=clear_values).pack(side="left", padx=6)
    def _tree_click(self,event):
        if self.tree.identify_column(event.x)!="#1":return
        item_id=self.tree.identify_row(event.y)
        if item_id:
            self.video_checked[item_id]=not self.video_checked.get(item_id,True)
            self.tree.set(item_id,"checked","☑" if self.video_checked[item_id] else "☐")     # 只更新這一列，篩選中也不會跳動
            self._update_buttons(); self._update_list_count()
    def _all_check(self):
        # 篩選中只作用於目前顯示的列（與 Excel 一致）
        for key in (self.tree.get_children() if self._list_filtered() else list(self.video_checked)):self.video_checked[key]=True
        self._populate_tree()
    def _none_check(self):
        for key in (self.tree.get_children() if self._list_filtered() else list(self.video_checked)):self.video_checked[key]=False
        self._populate_tree()
    def _check_selected_rows(self):
        selected=self.tree.selection()
        if not selected:messagebox.showinfo("提示","請先用滑鼠點選列；可搭配 Ctrl 或 Shift 多選。"); return
        for key in selected:self.video_checked[key]=True
        self._populate_tree()
    def _uncheck_selected_rows(self):
        selected=self.tree.selection()
        if not selected:messagebox.showinfo("提示","請先用滑鼠點選列；可搭配 Ctrl 或 Shift 多選。"); return
        for key in selected:self.video_checked[key]=False
        self._populate_tree()
    def _sort_list(self, key, reverse=None):
        if reverse is None:
            reverse = self.sort_key == key and not self.sort_reverse
        self.sort_key = key; self.sort_reverse = reverse
        def sort_value(pair):
            video, category = pair
            if key == "duration": return video.get("duration", 0) or 0
            if key == "category": return category or ""
            if key == "member": return is_members_video(video)
            if key == "title": return (video.get("title", "") or "").lower()
            if key == "status": return self.item_status.get(self._row_key(video), "")
            return ""
        self.all_videos_with_cat.sort(key=sort_value, reverse=reverse)
        self._refresh_headings(); self._populate_tree()
    def _selected(self):return [(video,category) for video,category in self.all_videos_with_cat if self.video_checked.get(video.get("id") or video.get("url"),False)]
    def _update_buttons(self):
        state = "normal" if any(self.video_checked.values()) else "disabled"
        # hasattr 不足以判斷 Tk 元件是否仍存在：舊元件 destroy 後屬性仍在。
        for button_name in ("export_btn", "download_btn"):
            button = getattr(self, button_name, None)
            if button is not None:
                try:
                    if button.winfo_exists():
                        button.configure(state=state)
                except tk.TclError:
                    pass
    def _export(self):
        selected=self._selected()
        status_map={vid:r["status"] for vid,r in self.gap_plan.items()} if self.gap_plan else None
        if selected:self._thread(export_to_excel,selected,self.channel_or_playlist_name,self.log,status_map)
    def _download_selected(self):
        selected = self._selected()
        if not selected:
            return

        rate_limit = self.rate_limit_var.get().strip()
        if rate_limit and not re.fullmatch(r"\d+(?:\.\d+)?", rate_limit):
            messagebox.showwarning(
                "提示",
                "速度限制請只填數字，單位 M 已固定顯示在欄位右側。例：100 代表 100M，0.5 代表 0.5M。",
            )
            return

        self._sync_sleep(False)
        self._thread(self._download_batch, selected, self.want_chat_var.get(), rate_limit, self._current_quality(), False, self.gap_plan or None)

    def _current_quality(self):
        return QUALITY_KEY_MAP.get(self.quality_var.get(), "best")

    def _on_quality_change(self, event=None):
        self._apply_quality_ui(); self._save_settings()

    def _apply_quality_ui(self):
        """選「僅聊天室」時，聊天室勾選框自動勾選並鎖定。"""
        chat_only = self._current_quality() == "chat"
        for cb_name, var_name in (("want_chat_cb", "want_chat_var"), ("single_chat_cb", "single_chat_var")):
            cb, var = getattr(self, cb_name, None), getattr(self, var_name, None)
            if cb is None or var is None:
                continue
            try:
                if not cb.winfo_exists():
                    continue
                if chat_only:
                    var.set(True); cb.configure(state="disabled"); self._chat_forced = True
                else:
                    cb.configure(state="normal")
                    if self._chat_forced: var.set(False)
            except tk.TclError:
                pass
        if not chat_only:
            self._chat_forced = False
        if hasattr(self, "codec_mode_var"):
            self._refresh_preset_options(); self._apply_mode_ui(); self._update_codec_desc()

    # ───────── 影片容器 / 編碼組合 ─────────
    def _on_output_change(self, event=None):
        self._sync_output(); self._update_codec_desc()

    def _on_codec_mode_change(self):
        self._sync_output(); self._apply_mode_ui(); self._update_codec_desc()

    def _on_preset_change(self, event=None):
        self._preferred_preset = PRESET_LABEL_TO_KEY.get(self.preset_var.get(), "balanced")
        self._sync_output(); self._update_codec_desc()

    def _set_widget(self, widget, enabled, readonly=False):
        if widget is None:
            return
        try:
            if widget.winfo_exists():
                widget.configure(state=(("readonly" if readonly else "normal") if enabled else "disabled"))
        except tk.TclError:
            pass

    def _refresh_preset_options(self):
        """依畫質更新可選的簡易組合；使用者原本的選擇會保留，畫質改回後自動恢復。"""
        quality = self._current_quality()
        available = [(k, label) for k, label, _d in CODEC_PRESETS if preset_available(k, quality)]
        try:
            self.preset_combo.configure(values=[label for _k, label in available])
        except tk.TclError:
            return
        effective = self._preferred_preset if preset_available(self._preferred_preset, quality) else "balanced"
        self.preset_var.set(PRESET_KEY_TO_LABEL[effective])
        OUTPUT.codec_preset = effective

    def _apply_mode_ui(self):
        """依畫質選項灰掉用不到的設定並顯示提示。"""
        if not hasattr(self, "codec_mode_var"):
            return
        quality = self._current_quality(); mode = self.codec_mode_var.get()
        video_mode = quality not in ("audio", "chat")
        self._set_widget(self.video_fmt_combo, video_mode, True)
        self._set_widget(self.codec_rb_simple, video_mode)
        self._set_widget(self.codec_rb_expert, video_mode)
        self._set_widget(self.preset_combo, video_mode and mode == "simple", True)
        self._set_widget(self.scan_btn, video_mode and mode == "expert" and not self._scanning)
        self._set_widget(self.audio_fmt_combo, quality == "audio", True)
        self._set_widget(self.embed_check, quality != "chat")
        if quality == "audio":
            self.mode_hint_var.set("目前為「純音檔」模式：影片容器格式與編碼組合不適用，只會使用「純音檔輸出格式」。")
        elif quality == "chat":
            self.mode_hint_var.set("目前為「僅聊天室」模式：不下載影片，影片容器、編碼組合、純音檔格式與內嵌縮圖都不適用。")
        else:
            self.mode_hint_var.set("下載影片時，「純音檔輸出格式」不適用（影片內的音訊由編碼組合決定）。")

    def _container_note(self, vcodec="", acodec=""):
        """依「影片容器格式」產生說明；MP4 為嚴格 MP4，放不進時會詢問處理方式。"""
        fmt = OUTPUT.video_format
        if fmt == "mp4":
            note = ("容器：MP4（嚴格）— 只會在能放進 MP4 的編碼（H.264 或 AV1 影片＋AAC 音訊）中，自動挑出最高畫質的組合；"
                    "AV1 需要播放器支援。若該畫質在 MP4 下拿不到（例如 4K 只有 VP9），會告訴你取捨並詢問「改用 MKV／維持 MP4／取消」。")
            if (vcodec or acodec) and not mp4_compatible(vcodec, acodec):
                note += f"⚠ 目前所選（{codec_friendly(vcodec)}＋{codec_friendly(acodec)}）無法放進 MP4。"
            return note
        if fmt == "mkv":
            return "容器：MKV（可容納所有編碼）。"
        if fmt == "original":
            return "容器：原始格式（由 yt-dlp 依串流決定）。"
        return ""

    def _update_codec_desc(self):
        self._update_codec_desc_text()
        self._update_single_preview()

    def _update_codec_desc_text(self):
        if not hasattr(self, "codec_desc_var"):
            return
        quality = self._current_quality()
        if quality in ("audio", "chat"):
            self.codec_desc_var.set("")
            return
        if self.codec_mode_var.get() == "expert":
            rule = OUTPUT.expert_rule
            if not rule:
                text = "專家模式：尚未選擇格式，請按「掃描可用格式…」，從 yt-dlp 掃描結果自行選擇影片與音訊編碼。"
            else:
                text = (f"專家模式：影片 {rule.get('vlabel') or '自動最佳'}；音訊 {rule.get('alabel') or '自動最佳'}。"
                        "單一影片使用所選格式代碼；清單 / 批次下載套用「編碼＋解析度」規則。解析度以所選格式為準，畫質選項不影響。")
                note = self._container_note(rule.get("vcodec", ""), rule.get("acodec", ""))
                if note:
                    text += "　" + note
            self.codec_desc_var.set(text)
            return
        text = PRESET_KEY_TO_DESC.get(OUTPUT.codec_preset, "")
        if self._preferred_preset != OUTPUT.codec_preset:
            text += f"（2K / 4K 沒有 H.264，「{PRESET_KEY_TO_LABEL[self._preferred_preset]}」暫不可用，目前使用「平衡」。）"
        note = self._container_note()
        if note:
            text += "　" + note
        self.codec_desc_var.set(text)

    def _scan_formats(self):
        if self._scanning:
            return
        url = None
        if self._last_view == "single" and self._single_video_info:
            url = self._single_video_info["url"]
        elif self._last_view == "list" and self.all_videos_with_cat:
            chosen = None
            try:
                selection = self.tree.selection() if self.tree is not None else ()
            except tk.TclError:
                selection = ()
            if selection:
                for video, _category in self.all_videos_with_cat:
                    if str(video.get("id") or video.get("url")) == selection[0]:
                        chosen = video
                        break
            if chosen is None:
                chosen = self.all_videos_with_cat[0][0]
            url = chosen.get("url") or f"https://youtu.be/{chosen.get('id')}"
        if not url:
            messagebox.showinfo("提示", "專家模式需要一部影片作為掃描樣本。\n請先在上方輸入網址並按「分析」（清單模式可先點選一列作為樣本）。")
            return
        if not has_ytdlp():
            messagebox.showwarning("提示", "找不到 yt-dlp.exe，請先按「檢查/下載必要程式」。")
            return
        self._scanning = True
        self._apply_mode_ui()
        self.codec_desc_var.set("掃描可用格式中，請稍候...")
        self.log(f"[掃描] 讀取可用格式：{url}")
        threading.Thread(target=self._scan_formats_worker, args=(url,), daemon=True).start()

    def _scan_formats_worker(self, url):
        info = fetch_formats_info(url, False)
        if (not info or not (info["videos"] or info["audios"])) and COOKIES.is_available():
            self.log("[掃描] 不帶 cookies 取不到格式，改用 cookies 重試...")
            info = fetch_formats_info(url, True)
        self._run_on_ui_thread(self._after_scan, url, info)

    def _after_scan(self, url, info):
        self._scanning = False
        self._apply_mode_ui(); self._update_codec_desc()
        if not info or not (info["videos"] or info["audios"]):
            self.log("[掃描] 沒有取得可選擇的格式。")
            messagebox.showwarning("掃描失敗", "無法取得可分開選擇的影片 / 音訊格式。\n可能需要 cookies、影片正在直播，或網路暫時異常。")
            return
        self.log(f"[掃描] 找到影片格式 {len(info['videos'])} 種、音訊格式 {len(info['audios'])} 種。")
        self._open_format_dialog(url, info)

    def _open_format_dialog(self, url, info):
        videos, audios = info["videos"], info["audios"]
        dlg = tk.Toplevel(self); dlg.title("專家模式：選擇影片 / 音訊格式"); dlg.geometry("900x660"); dlg.transient(self)
        ttk.Label(dlg, text=f"掃描來源：{info['title'] or url}", wraplength=860).pack(anchor="w", padx=10, pady=(10, 2))
        ttk.Label(dlg, text="影片與音訊各選一個（可只選其中一種，另一種會自動取最佳）。單一影片會直接使用所選格式代碼；清單 / 批次下載會以所選的「編碼＋解析度」作為規則套用到每一部影片。\n"
                            "表格的「串流容器」是該串流自己的封裝，不是最終輸出檔的容器；最終容器由上方的「影片容器格式」決定，「MP4 相容」欄標示該編碼能否放進 MP4。",
                  foreground="gray", wraplength=860, justify="left").pack(anchor="w", padx=10, pady=(0, 6))

        def fmt_size(entry):
            if entry.get("size"):
                return f"{entry['size'] / (1024 * 1024):.0f} MB"
            return f"約 {entry['tbr']:.0f} kbps" if entry.get("tbr") else ""

        def mp4_mark(codec, is_video):
            return "✓" if (mp4_compatible(codec, None) if is_video else mp4_compatible(None, codec)) else "✗"

        vf = ttk.LabelFrame(dlg, text="影片格式（僅影像）"); vf.pack(fill="both", expand=True, padx=10, pady=4)
        vtree = ttk.Treeview(vf, columns=("id", "res", "fps", "codec", "ext", "mp4", "size"), show="headings", selectmode="browse", height=9)
        for col, label, width in [("id", "代碼", 60), ("res", "解析度", 105), ("fps", "幀率", 50), ("codec", "影片編碼", 90), ("ext", "串流容器", 80), ("mp4", "MP4 相容", 75), ("size", "大小 / 位元率", 120)]:
            vtree.heading(col, text=label); vtree.column(col, width=width, anchor="center")
        vsb = ttk.Scrollbar(vf, orient="vertical", command=vtree.yview); vtree.configure(yscrollcommand=vsb.set)
        vtree.pack(side="left", fill="both", expand=True); vsb.pack(side="right", fill="y")
        for n, e in enumerate(videos):
            res = f"{e['width']}×{e['height']}" if e.get("width") and e.get("height") else (e.get("note") or "")
            vtree.insert("", "end", iid=str(n), values=(e["id"], res, int(e["fps"]) if e.get("fps") else "", codec_friendly(e["vcodec"]), e["ext"], mp4_mark(e["vcodec"], True), fmt_size(e)))

        af = ttk.LabelFrame(dlg, text="音訊格式（僅聲音）"); af.pack(fill="both", expand=True, padx=10, pady=4)
        atree = ttk.Treeview(af, columns=("id", "codec", "abr", "ext", "mp4", "size"), show="headings", selectmode="browse", height=6)
        for col, label, width in [("id", "代碼", 60), ("codec", "音訊編碼", 100), ("abr", "音訊位元率", 105), ("ext", "串流容器", 80), ("mp4", "MP4 相容", 75), ("size", "大小", 120)]:
            atree.heading(col, text=label); atree.column(col, width=width, anchor="center")
        asb = ttk.Scrollbar(af, orient="vertical", command=atree.yview); atree.configure(yscrollcommand=asb.set)
        atree.pack(side="left", fill="both", expand=True); asb.pack(side="right", fill="y")
        for n, e in enumerate(audios):
            atree.insert("", "end", iid=str(n), values=(e["id"], codec_friendly(e["acodec"]), f"{e['abr']:.0f} kbps" if e.get("abr") else "", e["ext"], mp4_mark(e["acodec"], False), fmt_size(e)))

        preview_var = tk.StringVar(value="")
        ttk.Label(dlg, textvariable=preview_var, wraplength=860, justify="left").pack(anchor="w", padx=10, pady=(4, 0))

        def current_pick():
            vsel, asel = vtree.selection(), atree.selection()
            return (videos[int(vsel[0])] if vsel else None), (audios[int(asel[0])] if asel else None)

        def refresh_preview(event=None):
            v, a = current_pick()
            vc, ac = (v["vcodec"] if v else ""), (a["acodec"] if a else "")
            fmt = OUTPUT.video_format
            if not v and not a:
                preview_var.set("輸出容器預覽：尚未選擇。")
            elif fmt == "mp4":
                if mp4_compatible(vc, ac):
                    preview_var.set("輸出容器預覽：MP4（所選編碼皆可放入 MP4）。")
                else:
                    preview_var.set(f"⚠ 輸出容器預覽：所選編碼（{codec_friendly(vc) if v else '自動'}＋{codec_friendly(ac) if a else '自動'}）無法放進 MP4。按「確定」時會詢問：改用 MKV／改選格式／取消。")
            elif fmt == "mkv":
                preview_var.set("輸出容器預覽：MKV。")
            elif fmt == "original":
                preview_var.set("輸出容器預覽：原始格式（由 yt-dlp 依串流決定）。")
            else:
                modern = any(c.lower().startswith(("vp9", "vp09", "av01", "opus")) for c in (vc, ac) if c)
                preview_var.set("輸出容器預覽：自動 → " + ("MKV（含 VP9 / AV1 / Opus）。" if modern else "MP4。"))

        vtree.bind("<<TreeviewSelect>>", refresh_preview); atree.bind("<<TreeviewSelect>>", refresh_preview)

        rule = OUTPUT.expert_rule or {}
        for tree, entries, key in ((vtree, videos, "vid"), (atree, audios, "aid")):
            for n, e in enumerate(entries):
                if rule.get(key) and rule.get(key) == e["id"]:
                    tree.selection_set(str(n)); tree.see(str(n))
        refresh_preview()

        def on_ok():
            v, a = current_pick()
            if not v and not a:
                messagebox.showwarning("提示", "請至少選擇一個影片或音訊格式。", parent=dlg)
                return
            vc, ac = (v["vcodec"] if v else ""), (a["acodec"] if a else "")
            if OUTPUT.video_format == "mp4" and not mp4_compatible(vc, ac):
                msg = (f"所選組合：影片 {codec_friendly(vc) if v else '自動最佳'}、音訊 {codec_friendly(ac) if a else '自動最佳'}\n\n"
                       "這組編碼無法放進 MP4 容器。\n\n"
                       "是(Y)：改用 MKV（把「影片容器格式」改成 MKV 並套用這組選擇）\n"
                       "否(N)：改選格式（回到選擇畫面）\n"
                       "取消：放棄這次選擇並關閉視窗")
                answer = messagebox.askyesnocancel("所選編碼無法放入 MP4", msg, parent=dlg)
                if answer is None:
                    dlg.destroy()
                    return
                if not answer:
                    return
                self.video_fmt_var.set("MKV")
                self.log("[專家模式] 所選編碼無法放入 MP4，已將影片容器格式改為 MKV。")
            vlabel = ""
            if v:
                vlabel = f"{codec_friendly(v['vcodec'])} {_res_of(v) or ''}p" + (f"{int(v['fps'])}" if v.get("fps") and v["fps"] > 30 else "")   # 以短邊標示
            alabel = ""
            if a:
                alabel = codec_friendly(a["acodec"]) + (f" {a['abr']:.0f}kbps" if a.get("abr") else "")
            OUTPUT.expert_rule = {
                "scanned_from": url,
                "vid": v["id"] if v else "", "vcodec": codec_prefix(v["vcodec"]) if v else "",
                "height": v.get("height") if v else None, "width": v.get("width") if v else None,
                "short": (_res_of(v) or None) if v else None, "fps": v.get("fps") if v else None, "vlabel": vlabel,
                "aid": a["id"] if a else "", "acodec": codec_prefix(a["acodec"]) if a else "", "alabel": alabel,
            }
            self.codec_mode_var.set("expert")
            self._sync_output(); self._apply_mode_ui(); self._update_codec_desc()
            self.log(f"[專家模式] 已選擇：影片 {vlabel or '自動最佳'}｜音訊 {alabel or '自動最佳'}")
            dlg.destroy()

        def on_clear():
            vtree.selection_remove(*vtree.selection()); atree.selection_remove(*atree.selection()); refresh_preview()

        bar = ttk.Frame(dlg); bar.pack(fill="x", padx=10, pady=10)
        ttk.Button(bar, text="取消", command=dlg.destroy).pack(side="right")
        ttk.Button(bar, text="確定", command=on_ok).pack(side="right", padx=6)
        ttk.Button(bar, text="清除選擇", command=on_clear).pack(side="left")
        try:
            dlg.grab_set()
        except tk.TclError:
            pass

    def _log_final_container(self, guard, chose_mkv=False):
        """下載完成後記錄實際輸出容器；與設定不符時提醒原因。"""
        fp = guard.filepath
        if not fp:
            return
        ext = Path(fp).suffix.lower().lstrip(".")
        self.log(f"  [輸出] 實際容器：{ext.upper() or '未知'}（{Path(fp).name}）")
        if OUTPUT.video_format == "mp4" and ext and ext != "mp4" and not chose_mkv:
            self.log(f"  [提醒] 設定為 MP4，但實際輸出為 {ext.upper()}。通常是所選串流（如 VP9、Opus）無法放進 MP4。")

    def _sync_sleep(self, show_warning=True):
        try:
            a = int(self.sleep_min_var.get().strip() or "0"); b = int(self.sleep_max_var.get().strip() or "0")
            if a < 0 or b < 0 or a > b: raise ValueError
        except ValueError:
            if show_warning:
                messagebox.showwarning("提示", "批次下載間隔請填整數秒，且最小值不可大於最大值（兩個都填 0 代表不等待）。")
            return False
        self.batch_sleep_range = (a, b)
        return True

    def _ui_call(self, fn, *args):
        """在主執行緒執行 fn 並等待結果（用於背景作業中跳出詢問視窗）。"""
        done = threading.Event(); box = {}
        def runner():
            try: box["r"] = fn(*args)
            except Exception as exc:
                box["e"] = exc
                try: self.log(f"[UI 錯誤] {exc}")
                except Exception: pass
            finally: done.set()
        self._run_on_ui_thread(runner)
        done.wait()
        return box.get("r")

    def _interruptible_sleep(self, seconds):
        end = time.time() + seconds
        while time.time() < end and not self.cancel_event.is_set():
            time.sleep(0.25)

    def _set_item_status(self, video, text):
        key = str(video.get("id") or video.get("url") or "")
        self.item_status[key] = text
        try:
            if self.tree is not None and self.tree.winfo_exists() and self.tree.exists(key):
                self.tree.set(key, "status", text)
        except tk.TclError:
            pass

    def _set_last_failed(self, video_items, chat_items):
        self.last_failed = {"video": list(video_items), "chat": list(chat_items)}
        self._refresh_retry_button()

    def _refresh_retry_button(self):
        btn = getattr(self, "retry_btn", None)
        if btn is None:
            return
        try:
            if not btn.winfo_exists():
                return
            n = len(self.last_failed["video"]) + len(self.last_failed["chat"])
            btn.configure(text=f"重新下載失敗項目（{n}）", state="normal" if n else "disabled")
        except tk.TclError:
            pass

    def _retry_failed(self):
        video_items = list(self.last_failed["video"]); chat_items = list(self.last_failed["chat"])
        if not video_items and not chat_items:
            return
        rate_limit = self.rate_limit_var.get().strip()
        if rate_limit and not re.fullmatch(r"\d+(?:\.\d+)?", rate_limit):
            messagebox.showwarning("提示", "速度限制請只填數字，單位 M 已固定顯示在欄位右側。")
            return
        self._sync_sleep(False)
        self._thread(self._retry_failed_worker, video_items, chat_items, self.want_chat_var.get(), rate_limit, self._current_quality())

    def _retry_failed_worker(self, video_items, chat_items, want_chat, rate_limit, quality):
        self.last_failed = {"video": [], "chat": []}
        self._run_on_ui_thread(self._refresh_retry_button)
        if video_items:
            self.log(f"[重新下載] 影片失敗 / 畫質不足項目：{len(video_items)} 部（畫質：{quality_label(quality)}）")
            self._download_batch(video_items, want_chat, rate_limit, quality, accumulate=True, gap_plan=self.gap_plan or None)
        if chat_items and not self.cancel_event.is_set():
            self.log(f"[重新下載] 聊天室失敗項目：{len(chat_items)} 部（僅抓聊天室）")
            self._download_batch(chat_items, True, rate_limit, "chat", accumulate=True, gap_plan=self.gap_plan or None)

    # ───────── 停止後處理殘留檔案 ─────────
    _MEDIA_EXTS = (".mp4", ".mkv", ".webm", ".m4a", ".mp3", ".opus", ".aac", ".flac", ".wav", ".mov", ".avi", ".flv", ".ts")

    _TEMP_NAME_RE = re.compile(r"(\.f\d+(?:-[\w]+)?\.[A-Za-z0-9]+(\.|-Frag\d+|$))|(\.ytdl$)|(\.part(-Frag\d+)?$)|(-Frag\d+$)|(\.temp\.)|(\.webp$)|(\.jpe?g$)|(\.png$)", re.I)

    @staticmethod
    def _norm_name(text):
        return unicodedata.normalize("NFKC", text).casefold()

    def _collect_leftovers(self, guard):
        """找出殘留檔案：回傳 (protected, 碎片, 未完成成品, 縮圖)。
        同時用「yt-dlp 回報的路徑」「檔名前綴（含 Unicode 正規化）」「影片 ID」「開始時間」四種方式比對，避免路徑寫法差異造成漏抓。
        只會挑選看起來是暫存性質的檔案，不會動到先前已完成的影片。"""
        protected = [p for p in (guard.filepath, guard.merge_target) if p and Path(p).is_file()]
        frag_re = re.compile(r"\.f\d+(?:-[\w]+)?\.[A-Za-z0-9]+(?:\.|-Frag\d+|$)")
        reported_exact = set()
        folders, bases = set(), []
        for dest in list(guard.dest_paths) + list(guard.thumb_paths):
            d = Path(dest)
            folders.add(d.parent)
            reported_exact.add(self._norm_name(str(d)))
            base = frag_re.split(d.name)[0] if frag_re.search(d.name) else d.stem
            if base:
                bases.append(self._norm_name(base))
        frags, finals, thumbs = set(), set(), set()
        vid = guard.video_id
        for folder in folders:
            try:
                names = os.listdir(folder)
            except Exception:
                continue
            for name in names:
                full = Path(folder) / name
                try:
                    if not full.is_file():
                        continue
                    mtime = full.stat().st_mtime
                except Exception:
                    continue
                n_full, n_name = self._norm_name(str(full)), self._norm_name(name)
                temp_like = bool(self._TEMP_NAME_RE.search(name))
                exact = any(n_full == e or n_full.startswith(e + ".") or n_full.startswith(e + "-frag") for e in reported_exact)
                by_base = temp_like and any(n_name.startswith(b) for b in bases)
                by_id = temp_like and bool(vid) and vid in name
                by_time = temp_like and mtime >= guard.start_time - 5
                if not (exact or by_base or by_id or by_time):
                    continue
                if re.search(r"\.(webp|jpe?g|png)$", name, re.I) and not frag_re.search(name):
                    thumbs.add(str(full))
                elif (frag_re.search(name) or name.lower().endswith((".ytdl", ".part")) or ".part-" in name.lower()
                      or re.search(r"-frag\d+$", name.lower())):
                    frags.add(str(full))
                elif exact:
                    finals.add(str(full))
        return protected, frags, finals, thumbs

    def _delete_paths(self, paths):
        removed = 0
        for p in sorted(paths):
            for attempt in range(6):
                try:
                    Path(p).unlink(missing_ok=True); removed += 1
                    break
                except PermissionError:
                    time.sleep(1)      # 子程序可能還在釋放檔案
                except Exception:
                    break
            else:
                self.log(f"  [提示] 無法刪除（可能仍被占用）：{p}")
        return removed

    def _is_media_file(self, p):
        name = p.lower()
        return name.endswith(self._MEDIA_EXTS) and ".part" not in name and not name.endswith(".ytdl")

    def _classify_stream(self, p):
        """回傳 'video' 或 'audio'（用 ffprobe 判斷，沒有 ffprobe 時依副檔名）。"""
        if has_ffprobe():
            try:
                info = probe_media_info(p)
                return "video" if info["width"] else "audio"
            except Exception:
                pass
        return "audio" if p.lower().endswith((".m4a", ".opus", ".mp3", ".aac", ".flac", ".wav")) else "video"

    def _salvage_merge(self, media_frags):
        videos, audios = [], []
        for p in sorted(media_frags):
            if Path(p).stat().st_size <= 0:
                continue
            (videos if self._classify_stream(p) == "video" else audios).append(p)
        if not videos and not audios:
            return None
        first = Path((videos or audios)[0])
        stem = re.sub(r"\.f\d+(?:-[\w]+)?$", "", first.stem)
        ext = ".mkv" if any(x.lower().endswith((".webm", ".opus")) for x in videos + audios) else ".mp4"
        target = get_unique_output_path(first.parent, stem, ext)
        inputs = (videos[:1] + audios[:1])
        cmd = [FFMPEG_BIN, "-nostdin", "-hide_banner", "-y"]
        for p in inputs:
            cmd += ["-i", p]
        if videos and audios:
            cmd += ["-map", "0:v:0", "-map", "1:a:0"]
        cmd += ["-c", "copy", str(target)]
        self.log(f"  [合併] 嘗試把已錄下的片段合併成：{target.name}")
        rc, _ = run_stream(cmd, self.log, None)
        if rc == 0 and target.exists() and target.stat().st_size > 0:
            return target
        try: target.unlink(missing_ok=True)
        except Exception: pass
        return False

    def _final_sweep(self, guard, exclude=()):
        """刪除後再掃一次：處理程序結束前最後寫出的殘餘碎片（例如 -Frag數字 檔）。"""
        try:
            time.sleep(0.5)
            _p, frags, _f, thumbs = self._collect_leftovers(guard)
            extra = (frags | thumbs) - set(exclude)
            if extra:
                n = self._delete_paths(extra)
                self.log(f"  [清理] 再清除 {n} 個殘餘碎片。")
        except Exception as exc:
            self.log(f"  [提示] 殘餘碎片掃描失敗：{exc}")

    def _cleanup_after_stop(self, guard, live=False, keep_partial=None):
        """停止 / 失敗後處理未完成的檔案。
        一般下載：未開續傳時（--no-continue）未完成的檔案無法續傳，直接清除；開啟續傳時保留，下次接續。
        直播錄製：詢問使用者要合併保留已錄下的內容，或全部刪除。"""
        if keep_partial is None:
            keep_partial = OUTPUT.keeps_partial(live)
        if keep_partial:
            self.log("  [清理] 已開啟「允許續傳」：保留未完成的檔案，下次以相同設定下載這部影片時會接續。")
            return
        try:
            protected, frags, finals, thumbs = self._collect_leftovers(guard)
            self.log(f"  [清理] 直播錄製={live}；yt-dlp 回報 {len(guard.dest_paths)} 個輸出路徑；找到殘留檔案：碎片 {len(frags)}、未完成成品 {len(finals)}、縮圖 {len(thumbs)}")
            if protected:
                self.log("  [清理] 影片已完成合併，不需要清理。")
                return
            everything = frags | finals | thumbs
            if not everything:
                if guard.dest_paths:
                    self.log("  [清理] 找不到對應的殘留檔案。回報路徑：" + " | ".join(guard.dest_paths[:3]))
                return
            media_frags = [p for p in frags if self._is_media_file(p) and Path(p).is_file() and Path(p).stat().st_size > 0]
            playable_finals = []
            for p in finals:
                if self._is_media_file(p) and Path(p).is_file() and Path(p).stat().st_size > 0 and has_ffprobe():
                    try:
                        if probe_media_info(p)["duration"] > 1: playable_finals.append(p)
                    except Exception:
                        pass
            if live and (media_frags or playable_finals):
                total_mb = sum(Path(p).stat().st_size for p in media_frags + playable_finals) / (1024 * 1024)
                names = "\n".join(f" • {Path(p).name}" for p in (media_frags + playable_finals)[:6])
                msg = (f"已停止直播錄製，偵測到已錄下的內容（約 {total_mb:.0f} MB）：\n{names}\n\n"
                       "是：嘗試合併成可播放的影片並保留\n否：刪除所有殘留檔案")
                keep = self._ui_call(messagebox.askyesno, "停止錄製", msg)
                if keep:
                    if media_frags:
                        result = self._salvage_merge(media_frags)
                        if result:
                            self.log(f"  [完成] 已合併保留：{result}")
                            self._delete_paths(frags | thumbs | (finals - set(playable_finals)))
                            self._final_sweep(guard, exclude={str(result)} | set(playable_finals))
                            return
                        self.log("  [提示] 合併失敗，已保留原始片段檔案在下載資料夾，請自行處理。")
                        self._delete_paths(thumbs)
                        return
                    self.log(f"  [完成] 已保留錄到的影片：{playable_finals[0]}")
                    self._delete_paths(frags | thumbs | (finals - set(playable_finals)))
                    self._final_sweep(guard, exclude=set(playable_finals))
                    return
            removed = self._delete_paths(everything)
            self.log(f"  [清理] 已清除 {removed} 個未完成的檔案。")
            self._final_sweep(guard)
        except Exception as exc:
            self.log(f"  [提示] 清理殘留檔案時發生錯誤：{exc}")

    def _post_check_quality(self, guard, quality):
        """下載完成後用 ffprobe 再確認實際畫質；若不足則刪除該檔案並回傳 True。"""
        filepath = guard.filepath
        if not filepath or not Path(filepath).is_file() or not has_ffprobe():
            return False
        try:
            info = probe_media_info(filepath)
        except Exception:
            return False
        w, h = info["width"], info["height"]
        self.log(f"  [畫質確認] 實際檔案畫質 {w}×{h}")
        if guard.required and w and h and not guard.acceptable(w, h):
            try: Path(filepath).unlink()
            except Exception: pass
            guard.width, guard.height, guard.reason = w, h, "low_quality"
            self.log(f"  [畫質不足] 已刪除低畫質檔案：{Path(filepath).name}")
            return True
        return False

    def _progress_text(self, index, total, ok, fail, state="", extra=""):
        return f"進度 [{index}/{total}]　成功/失敗 [{ok}/{fail}]{extra}{state}"

    def _wait_while_paused(self, index, total, ok, fail, reason="使用者暫停", extra=""):
        """暫停中：在影片之間等待，直到使用者按「繼續」或「停止」。回傳 True 表示已被停止。"""
        if not self.pause_event.is_set():
            return self.cancel_event.is_set()
        self.log(f"[暫停] {reason}，已暫停後續下載。按「繼續」恢復，按「停止」結束。")
        self._run_on_ui_thread(self._set_pause_ui, True, True)
        self._run_on_ui_thread(self._set_progress, self._progress_text(index, total, ok, fail, "　⏸ 已暫停", extra))
        while self.pause_event.is_set() and not self.cancel_event.is_set():
            time.sleep(0.3)
        self._run_on_ui_thread(self._set_pause_ui, True, False)
        return self.cancel_event.is_set()

    def _pause_for_throttle(self, index, total, ok, fail, short_reason, title, message, extra=""):
        self.pause_event.set()
        self._run_on_ui_thread(messagebox.showwarning, title, message)
        return self._wait_while_paused(index, total, ok, fail, short_reason, extra)

    def _download_batch(self, items, want_chat=False, rate_limit="", quality="best", accumulate=False, gap_plan=None):
        """批次下載：畫質選擇與檢查、限流偵測暫停、儲存空間已滿暫停、暫停/繼續、失敗重試與聊天室獨立處理。
        gap_plan：漏抓排查結果 {影片ID: 判定}；有排查結果的影片依判定只補聊天室、只補影片或完整下載。"""
        root = OUTPUT.save_dir / sanitize_path_component(self.channel_or_playlist_name)
        total = len(items)
        chat_only = quality == "chat"
        success_count = 0
        nochat_count = 0
        skipped_count = 0    # 下載紀錄中已有、被略過的影片
        failures = []        # dict: video, category, kind(video/quality), reason
        chat_failures = []   # dict: video, category, reason
        max_attempts = 3
        processed = 0
        unavail_streak = 0
        container_override = {"v": None}   # 使用者選擇「改用 MKV」後，本批後續影片一律使用 MKV
        sleep_min, sleep_max = self.batch_sleep_range
        sleep_req = ["--sleep-requests", "1"] if sleep_max > 0 else []
        self.disk_full_event.clear()
        self._run_on_ui_thread(self._set_pause_ui, True, False)
        def current_quality_name():
            """每次都依「當下」的規則產生名稱：暫停中重新掃描專家格式後，訊息才不會顯示舊規則。"""
            if OUTPUT.codec_mode == "expert" and OUTPUT.expert_rule and quality not in ("audio", "chat"):
                return f"專家模式（{OUTPUT.expert_rule.get('vlabel') or '自動最佳'}）"
            return quality_label(quality)

        quality_name = current_quality_name()
        # 下載紀錄：只用在影片 / 純音檔下載（僅聊天室不記錄，避免之後影片被誤判為已下載）
        rec_dir = list_records_dir(self.channel_or_playlist_name, log=self.log)
        archive_file = archive_path_for(rec_dir, quality) if (OUTPUT.use_archive and not chat_only) else None
        if archive_file:
            self.log(f"[設定] 下載紀錄：{archive_file}（已記錄的影片會略過）")
        if OUTPUT.resume:
            self.log("[設定] 允許續傳：停止或失敗時保留未完成檔案（直播錄製除外）")
        self.log(f"[設定] 畫質：{quality_name}" + (f"｜每部間隔 {sleep_min}～{sleep_max} 秒" if sleep_max > 0 else "｜不等待"))

        def extra_text():
            parts = []
            if nochat_count: parts.append(f"無聊天室 {nochat_count}")
            if skipped_count: parts.append(f"已下載略過 {skipped_count}")
            low_n = sum(1 for f in failures if f["kind"] == "quality")
            if low_n: parts.append(f"畫質不足 {low_n}")
            return ("　" + "　".join(parts)) if parts else ""

        if gap_plan:
            self.log("[漏抓排查] 依排查結果補抓：缺聊天室只補聊天室、只有聊天室只補影片（存在已有檔案旁並沿用檔名）。")

        def make_video_cmd(use_cookies, template, video_url, live_now=False, extra=()):
            cmd = (build_base_cmd(use_cookies)
                   + ["-o", template] + OUTPUT.partial_args(live_now) + ["--fixup", "warn",
                      "--socket-timeout", "30", "--retries", "3", "--fragment-retries", "10"] + sleep_req
                   + YOUTUBE_EXTRACTOR_ARGS)
            if archive_file:
                cmd += ["--download-archive", str(archive_file)]
            if quality == "audio":
                cmd += ["-f", "ba/b", "-x"] + OUTPUT.audio_format_args()
            else:
                cmd += build_video_format_args(quality) + build_merge_args(quality, force=container_override["v"]) + GUARD_PRINT_ARGS
            cmd += OUTPUT.thumbnail_args() + OUTPUT.embed_args(audio=(quality == "audio")) + OUTPUT.fragment_args()
            if live_now:
                cmd += ["--live-from-start"]
            if rate_limit:
                cmd += ["--limit-rate", f"{rate_limit}M"]
            return cmd + list(extra) + [video_url]

        def make_chat_cmd(use_cookies, template, video_url):
            return (build_base_cmd(use_cookies)
                    + ["--skip-download", "--write-subs", "--sub-format", "json", "--sub-langs", "live_chat",
                       "-o", template, "--socket-timeout", "30"] + sleep_req + YOUTUBE_EXTRACTOR_ARGS + [video_url])

        try:
            for index, (video, category) in enumerate(items, 1):
                if self._wait_while_paused(index, total, success_count, len(failures), extra=extra_text()):
                    self.log("[中止] 使用者已停止下載。")
                    break
                if self.cancel_event.is_set():
                    self.log("[中止] 使用者已停止下載。")
                    break
                if processed and sleep_max > 0:
                    delay = random.uniform(sleep_min, sleep_max)
                    self.log(f"  [間隔] 等待 {delay:.0f} 秒再下載下一部（降低被限流的機率）...")
                    self._interruptible_sleep(delay)
                    if self.cancel_event.is_set():
                        self.log("[中止] 使用者已停止下載。")
                        break

                is_member = is_members_video(video) or category == "membership"
                subfolder = "members" if is_member else "public"
                output_dir = (root / category / subfolder) if self.use_category_subdir else (root / subfolder)
                ensure_dir(output_dir)

                date = video.get("upload_date", "")
                prefix = f"{date[:4]}-{date[4:6]}-{date[6:]}" if len(date) == 8 else ""
                template = str(output_dir / OUTPUT.build_filename_template(prefix))
                video_url = video.get("url") or f"https://youtu.be/{video.get('id')}"
                title = video.get("title", "(無標題)")
                use_cookies = is_member and COOKIES.is_available()
                is_live_video = (video.get("live_status") == "is_live")

                vid = video.get("id") or ""
                plan = gap_plan.get(vid) if gap_plan else None
                item_mode = plan["mode"] if plan else None
                # 有排查結果時，聊天室是否要抓依判定決定（勾選框只影響沒有排查結果的影片）
                item_want_chat = want_chat if plan is None else bool(plan.get("check_chat") and item_mode in ("both", "redo"))
                extra_args = []
                if item_mode in ("video", "redo"):
                    anchor_dir = Path(plan["anchor"]).parent
                    stem = plan["anchor_stem"] + ("_redownload" if item_mode == "redo" else "")
                    tmpl, trim = video_template_next_to(anchor_dir, stem)
                    if tmpl:
                        template = tmpl
                    else:
                        template = str(anchor_dir / OUTPUT.build_filename_template(prefix))
                        extra_args = ["--trim-filenames", str(trim)]
                        self.log(f"  [提示] 沿用的檔名太長，改用一般檔名並截短到 {trim} 字（與聊天室檔名不同，不會自動配對）。")
                if plan and item_mode and archive_file and archive_remove(archive_file, vid):
                    self.log("  [下載紀錄] 排查確認檔案不在，已先從下載紀錄移除這部影片，以便重新下載。")

                mode_text = {"chat": "（補聊天室）", "video": "（補影片）", "redo": "（疑似不完整，另存重抓）", "both": "（漏抓）"}.get(item_mode, "")
                options_text = mode_text + (" + 聊天室" if (item_want_chat and not chat_only) else "") + (f" / 限速 {rate_limit}M" if rate_limit else "")
                self.log(f"\n[{index}/{total}] [{'會員' if is_member else '公開'}] {title}{options_text}")
                self._run_on_ui_thread(self._set_progress, self._progress_text(index, total, success_count, len(failures), "", extra_text()))
                self._run_on_ui_thread(self._set_bar, 0)

                if item_mode == "chat":
                    # 只補聊天室：放在已有影片旁，檔名沿用影片（太長時自動改名，見 choose_chat_target）
                    self.log(f"  [補聊天室] 影片已在：{plan['anchor']}")
                    cst, cinfo = self._fetch_chat_next_to(use_cookies, video_url, anchor_dir_of(plan), plan["anchor_stem"], vid, sleep_req, rec_dir)
                    if cst == "stopped":
                        self.log("[中止] 使用者已停止下載。")
                        break
                    if cst == "ok":
                        success_count += 1
                        self._run_on_ui_thread(self._set_item_status, video, "✓ 已補聊天室")
                    elif cst == "nochat":
                        nochat_count += 1
                        self._run_on_ui_thread(self._set_item_status, video, "– 無聊天室")
                    else:
                        chat_failures.append({"video": video, "category": category, "reason": cinfo})
                        self._run_on_ui_thread(self._set_item_status, video, "✗ 聊天室失敗")
                    processed = index
                    self._run_on_ui_thread(self._set_progress, self._progress_text(index, total, success_count, len(failures) + len(chat_failures), "", extra_text()))
                    continue

                stopped = False
                outcome = "fail"      # ok / fail / quality / nochat
                reason_text = ""
                guard = DownloadGuard(None, self.log)
                rc, text = 1, ""
                while True:  # 暫停後重試同一部影片會回到這裡
                    rc, text = 1, ""
                    guard = make_guard(quality, self.log, bool(container_override["v"]))
                    for attempt in range(1, max_attempts + 1):
                        if attempt > 1:
                            wait_seconds = 10 * (attempt - 1)
                            self.log(f"  [重試 {attempt}/{max_attempts}] {wait_seconds} 秒後重新解析網址並下載...")
                            self._interruptible_sleep(wait_seconds)
                        if self.cancel_event.is_set():
                            break
                        guard = make_guard(quality, self.log, bool(container_override["v"]))
                        cmd = make_chat_cmd(use_cookies, template, video_url) if chat_only else make_video_cmd(use_cookies, template, video_url, is_live_video, extra_args)
                        rc, text = run_stream(cmd, self.log, self.cancel_event, line_hook=None if chat_only else guard)
                        if chat_only and is_rate_limited_text(text):
                            guard.reason = "rate_limited"
                        if self.disk_full_event.is_set() or guard.reason:
                            break
                        if rc != 0 and not use_cookies and COOKIES.is_available() and _is_auth_error(text):
                            reason_label = "Video unavailable" if is_unavailable_error(text) else "需要登入"
                            self.log(f"  [重試] 偵測到「{reason_label}」，這部影片自動改用 cookies 測試（後續影片仍先不帶 cookies）...")
                            use_cookies = True
                            guard = make_guard(quality, self.log, bool(container_override["v"]))
                            cmd = make_chat_cmd(True, template, video_url) if chat_only else make_video_cmd(True, template, video_url, is_live_video, extra_args)
                            rc, text = run_stream(cmd, self.log, self.cancel_event, line_hook=None if chat_only else guard)
                            if chat_only and is_rate_limited_text(text):
                                guard.reason = "rate_limited"
                            if self.disk_full_event.is_set() or guard.reason:
                                break
                        if rc == 0:
                            break
                        self.log(f"  [失敗] 第 {attempt} 次：{summarize_ytdlp_error(text, rc)}")
                        if is_login_required_error(text):
                            self.log("  [提示] 這是登入/權限類錯誤，重試也不會改變結果，略過剩餘重試。")
                            break
                        if is_unavailable_error(text) and (use_cookies or not COOKIES.is_available()):
                            self.log("  [提示] 影片顯示無法觀看（已測試 cookies 或未設定 cookies），略過剩餘重試。")
                            break

                    # 專家模式：找不到符合所選編碼的格式，視同畫質不足，交給使用者決定
                    if (rc != 0 and not guard.reason and not chat_only and quality not in ("audio", "chat")
                            and OUTPUT.codec_mode == "expert" and OUTPUT.expert_rule
                            and "requested format is not available" in text.lower()):
                        guard.reason = "low_quality"; guard.not_found = True

                    # 下載完成後再用 ffprobe 確認一次實際畫質（第二道檢查）
                    if rc == 0 and not guard.reason and not chat_only and guard.required and not is_archive_skip_text(text):
                        if self._post_check_quality(guard, quality) and archive_file:
                            # 檔案已因畫質不足刪除，從下載紀錄移除，之後才能重新下載
                            if archive_remove(archive_file, guard.video_id or video.get("id", "")):
                                self.log("  [下載紀錄] 已移除這部影片的紀錄（檔案因畫質不足已刪除）。")

                    cur_extra = extra_text()
                    if guard.reason == "rate_limited":
                        self.log("  [限流] YouTube 回報目前連線被限流，已中止這次下載。")
                        if self._pause_for_throttle(index, total, success_count, len(failures), "疑似被 YouTube 限流", "疑似被 YouTube 限流",
                                "YouTube 回報目前連線被限流（可能持續約一小時）。\n\n建議等待 30～60 分鐘、或更換網路 / cookies 後，再按「繼續」重新下載目前這部影片。", cur_extra):
                            stopped = True
                            break
                        self.log("  [繼續] 重新下載目前這部影片...")
                        continue
                    if guard.reason == "container_incompatible":
                        conflict = f"影片 {codec_friendly(guard.vcodec)}、音訊 {codec_friendly(guard.acodec)}"
                        self.log(f"  [容器] 所選組合（{conflict}）無法放進 MP4。")
                        msg = (f"影片：{title}\n所選組合：{conflict}\n\n這組編碼無法放進 MP4 容器。\n\n"
                               "是(Y)：改用 MKV 繼續（本批後續影片也一律使用 MKV）\n"
                               "否(N)：改選格式 —— 暫停，請在「編碼組合」改選其他格式（或把容器改成 MKV）後按「繼續」，重試這一部\n"
                               "取消：停止整批下載")
                        answer = self._ui_call(messagebox.askyesnocancel, "所選編碼無法放入 MP4", msg)
                        if answer is None:
                            stopped = True
                            break
                        if answer:
                            container_override["v"] = "mkv"
                            self.log("  [容器] 改用 MKV 重新下載這部影片（後續影片也使用 MKV）...")
                            continue
                        self.pause_event.set()
                        if self._wait_while_paused(index, total, success_count, len(failures), "所選編碼無法放入 MP4，等待使用者調整設定", cur_extra):
                            stopped = True
                            break
                        self.log("  [繼續] 以目前設定重新下載這部影片...")
                        continue
                    if guard.reason == "low_quality":
                        quality_name = current_quality_name()
                        msg = (f"影片：{title}\n目標畫質：{quality_name}\n實際取得：{guard.actual_label()}\n\n"
                               "YouTube 可能正在限流或限制畫質。\n\n"
                               "是(Y)：暫停，稍後按「繼續」重試這一部\n"
                               "否(N)：跳過這一部（記入畫質不足清單）並繼續下一部\n"
                               "取消：停止整批下載")
                        self.log(f"  [畫質不足] 目標 {quality_name}，實際 {guard.actual_label()}。")
                        answer = self._ui_call(messagebox.askyesnocancel, "畫質不足（可能被 YouTube 限流）", msg)
                        if answer is None:
                            stopped = True
                            break
                        if answer:
                            self.pause_event.set()
                            if self._wait_while_paused(index, total, success_count, len(failures), "畫質不足，等待使用者處理", cur_extra):
                                stopped = True
                                break
                            self.log("  [繼續] 重新下載目前這部影片...")
                            continue
                        outcome = "quality"
                        reason_text = f"畫質不足：目標 {quality_name}，實際 {guard.actual_label()}"
                        break
                    if rc != 0 and is_bot_check_error(text) and not self.cancel_event.is_set():
                        self.pause_event.set()
                        self._run_on_ui_thread(self._show_login_required_warning, COOKIES.is_available())
                        why = "cookies 失效" if COOKIES.is_available() else "尚未設定 cookies"
                        if self._wait_while_paused(index, total, success_count, len(failures), f"YouTube 要求登入驗證（{why}）", cur_extra):
                            stopped = True
                            break
                        use_cookies = is_member and COOKIES.is_available()
                        self.log("  [繼續] 重新下載目前這部影片...")
                        continue
                    if self.disk_full_event.is_set():
                        self.disk_full_event.clear()
                        self.pause_event.set()
                        if self._wait_while_paused(index, total, success_count, len(failures), "儲存空間已滿", cur_extra):
                            stopped = True
                            break
                        self.log("  [繼續] 重新下載目前這部影片...")
                        continue
                    if (rc != 0 and is_unavailable_error(text) and not self.cancel_event.is_set()
                            and (use_cookies or not COOKIES.is_available()) and unavail_streak + 1 >= 3):
                        unavail_streak = 0
                        if self._pause_for_throttle(index, total, success_count, len(failures), "連續多部 Video unavailable", "疑似被 YouTube 限流",
                                "已連續 3 部影片出現 Video unavailable（已測試 cookies 仍失敗），可能是 YouTube 限流或限制播放。\n\n"
                                "建議等待 30～60 分鐘、或更換網路 / cookies 後，再按「繼續」重新下載目前這部影片。", cur_extra):
                            stopped = True
                            break
                        self.log("  [繼續] 重新下載目前這部影片...")
                        continue
                    break

                if stopped or (self.cancel_event.is_set() and rc != 0 and outcome != "quality"):
                    self.log("[中止] 使用者已停止下載，正在處理未完成的檔案...")
                    if not chat_only:
                        self._cleanup_after_stop(guard, is_live_video)
                    break

                if outcome == "quality":
                    failures.append({"video": video, "category": category, "kind": "quality", "reason": reason_text})
                    self._run_on_ui_thread(self._set_item_status, video, "⚠ 畫質不足")
                    unavail_streak = 0
                elif rc != 0:
                    reason_text = summarize_ytdlp_error(text, rc)
                    if not chat_only and not is_live_video:
                        self._cleanup_after_stop(guard, False)   # 未開續傳時直接清除；開啟續傳時保留
                    failures.append({"video": video, "category": category, "kind": "video", "reason": reason_text})
                    self._run_on_ui_thread(self._set_item_status, video, "✗ 失敗")
                    unavail_streak = unavail_streak + 1 if is_unavailable_error(text) else 0
                elif archive_file and is_archive_skip_text(text):
                    unavail_streak = 0
                    skipped_count += 1
                    self.log("  [略過] 下載紀錄中已有這部影片。" + ("（聊天室也一併略過；需要補抓請改用「僅聊天室」）" if want_chat else ""))
                    self._run_on_ui_thread(self._set_item_status, video, "↷ 已下載過")
                else:
                    unavail_streak = 0
                    if chat_only:
                        low = text.lower()
                        if ("downloading live chat" in low) or ("writing video subtitles" in low):
                            success_count += 1
                            self._run_on_ui_thread(self._set_item_status, video, "✓ 聊天室")
                        else:
                            nochat_count += 1
                            self.log("  [提示] 這部影片沒有聊天室重播（已記入無聊天室紀錄）。")
                            append_ids(rec_dir / NOCHAT_ARCHIVE_NAME, [vid])
                            self._run_on_ui_thread(self._set_item_status, video, "– 無聊天室")
                    else:
                        success_count += 1
                        self._run_on_ui_thread(self._set_item_status, video, "✓ 成功")
                        self._log_final_container(guard, bool(container_override["v"]))
                        if item_want_chat and not self.cancel_event.is_set() and guard.filepath:
                            # 聊天室先下載到本機暫存資料夾，再以影片檔名搬到影片旁（NAS 長路徑時自動改名）
                            self.log("  [聊天室] 下載聊天室 JSON...")
                            fp = Path(guard.filepath)
                            cst, cinfo = self._fetch_chat_next_to(use_cookies, video_url, fp.parent, fp.stem, vid, sleep_req, rec_dir)
                            if cst == "fail":
                                chat_failures.append({"video": video, "category": category, "reason": cinfo})
                                self.log(f"  [聊天室失敗] {cinfo}（影片本身已成功下載）")
                        elif item_want_chat and not self.cancel_event.is_set():
                            self.log("  [聊天室] 下載聊天室 JSON...")
                            crc, ctext = run_stream(make_chat_cmd(use_cookies, template, video_url), self.log, self.cancel_event)
                            if self.disk_full_event.is_set():
                                self.disk_full_event.clear()
                                self.pause_event.set()
                                self.log("  [聊天室失敗] 儲存空間已滿（影片本身已成功下載）")
                                chat_failures.append({"video": video, "category": category, "reason": "儲存空間已滿"})
                            elif crc != 0:
                                reason = summarize_ytdlp_error(ctext, crc)
                                chat_failures.append({"video": video, "category": category, "reason": reason})
                                self.log(f"  [聊天室失敗] {reason}（影片本身已成功下載）")
                if chat_only and rc != 0 and outcome != "quality":
                    # 僅聊天室模式的失敗歸入聊天室失敗清單（重新下載時也只抓聊天室）
                    failures_last = failures.pop()
                    chat_failures.append({"video": video, "category": category, "reason": failures_last["reason"]})
                    self._run_on_ui_thread(self._set_item_status, video, "✗ 失敗")
                processed = index
                self._run_on_ui_thread(self._set_progress, self._progress_text(index, total, success_count, len(failures) + (len(chat_failures) if chat_only else 0), "", extra_text()))
        finally:
            self.pause_event.clear()
            self._run_on_ui_thread(self._set_pause_ui, False, False)

        fail_total = len(failures) + (len(chat_failures) if (chat_only or gap_plan) else 0)
        self._run_on_ui_thread(self._set_progress, f"完成 [{processed}/{total}]　成功/失敗 [{success_count}/{fail_total}]{extra_text()}")
        self.log("\n" + "=" * 60)
        self.log(f"[完成] 成功 {success_count} 部 / 失敗 {fail_total} 部" + (f" / 無聊天室 {nochat_count} 部" if chat_only else "")
                 + (f" / 已下載略過 {skipped_count} 部" if skipped_count else ""))
        self.log(f"[目錄] {root}")
        quality_fail = [f for f in failures if f["kind"] == "quality"]
        video_fail = [f for f in failures if f["kind"] == "video"]
        if video_fail:
            self.log("[影片失敗清單]")
            for n, f in enumerate(video_fail, 1):
                v = f["video"]
                self.log(f"  {n}. [{f['category']}] {v.get('title', '(無標題)')} | ID={v.get('id', '')} | 原因：{f['reason']}")
        if quality_fail:
            self.log(f"[畫質不足清單]（目標 {quality_name}）")
            for n, f in enumerate(quality_fail, 1):
                v = f["video"]
                self.log(f"  {n}. [{f['category']}] {v.get('title', '(無標題)')} | ID={v.get('id', '')} | {f['reason']}")
        if chat_failures:
            self.log("[聊天室失敗清單]")
            for n, f in enumerate(chat_failures, 1):
                v = f["video"]
                self.log(f"  {n}. {v.get('title', '(無標題)')} | ID={v.get('id', '')} | 原因：{f['reason']}")

        _fail_n = fail_total
        if self.cancel_event.is_set():
            self._report("stopped", f"■ 已停止：成功 {success_count}／失敗 {_fail_n}")
        elif _fail_n:
            self._report("warn", f"⚠ 完成：成功 {success_count}／失敗 {_fail_n}" + (f"／無聊天室 {nochat_count}" if chat_only and nochat_count else ""))
        else:
            self._report("ok", f"✓ 全部完成：成功 {success_count}" + (f"／無聊天室 {nochat_count}" if chat_only and nochat_count else "")
                         + (f"／略過 {skipped_count}" if skipped_count else ""))
        new_video_items = [(f["video"], f["category"]) for f in failures]
        new_chat_items = [(f["video"], f["category"]) for f in chat_failures]
        if accumulate:
            new_video_items = list(self.last_failed["video"]) + new_video_items
            new_chat_items = list(self.last_failed["chat"]) + new_chat_items
        self.last_failed = {"video": list(new_video_items), "chat": list(new_chat_items)}
        self._run_on_ui_thread(self._refresh_retry_button)
        if new_video_items or new_chat_items:
            try:
                list_path = rec_dir / FAILED_LIST_NAME
                lines = ["# 失敗項目連結（可用「選擇文字檔」匯入後重新下載）"]
                for v, _c in new_video_items + new_chat_items:
                    lines += [f"# {v.get('title', '')}", v.get("url") or f"https://youtu.be/{v.get('id')}"]
                list_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
                self.log(f"[失敗清單] 已另存：{list_path}")
            except Exception as exc:
                self.log(f"[提示] 無法寫入失敗清單檔案：{exc}")
            self.log("  提示：也可以按清單畫面的「重新下載失敗項目」按鈕，直接重試。")

    # ───────── 聊天室：先下載到本機暫存，再搬到影片旁 ─────────
    def _download_chat_to(self, use_cookies, video_url, final_dir, stem, video_id, sleep_req=()):
        """回傳 (狀態, 說明, yt-dlp 輸出)。狀態：ok / nochat / fail / stopped。
        在本機暫存資料夾下載，避免 NAS 長路徑讓 yt-dlp 寫檔失敗；完成後依 choose_chat_target 的規則命名並搬移。"""
        tmp = tempfile.mkdtemp(prefix="ytdlp_chat_")
        try:
            cmd = (build_base_cmd(use_cookies)
                   + ["--skip-download", "--write-subs", "--sub-format", "json", "--sub-langs", "live_chat",
                      "-o", str(Path(tmp) / "chat.%(ext)s"), "--socket-timeout", "30"]
                   + list(sleep_req) + YOUTUBE_EXTRACTOR_ARGS + [video_url])
            rc, text = run_stream(cmd, self.log, self.cancel_event)
            if self.cancel_event.is_set():
                return "stopped", "", text
            files = [p for p in Path(tmp).iterdir() if p.name.lower().endswith(".live_chat.json") and p.stat().st_size > 0]
            if not files:
                if rc != 0:
                    return "fail", summarize_ytdlp_error(text, rc), text
                return "nochat", "", text
            target, how = choose_chat_target(final_dir, stem, video_id)
            try:
                Path(final_dir).mkdir(parents=True, exist_ok=True)
                shutil.move(str(files[0]), str(target))
            except Exception as exc:
                return "fail", f"無法寫入聊天室檔案：{exc}", text
            note = {"live_chat": "", "json": "（原檔名太長，改存為 .json）",
                    "truncated": "（檔名太長，已縮短並保留影片 ID；不會被自動配對）"}[how]
            self.log(f"  [聊天室] 已存到：{target}{note}")
            return "ok", str(target), text
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def _fetch_chat_next_to(self, use_cookies, video_url, final_dir, stem, video_id, sleep_req, rec_dir):
        """下載聊天室到影片旁：需要登入時自動改帶 cookies 再試一次；沒有聊天室時記入無聊天室紀錄。"""
        st, info, text = self._download_chat_to(use_cookies, video_url, final_dir, stem, video_id, sleep_req)
        if st == "fail" and not use_cookies and COOKIES.is_available() and _is_auth_error(text):
            self.log("  [重試] 聊天室需要登入，改用 cookies 再試一次...")
            st, info, text = self._download_chat_to(True, video_url, final_dir, stem, video_id, sleep_req)
        if st == "nochat":
            append_ids(Path(rec_dir) / NOCHAT_ARCHIVE_NAME, [video_id])
            self.log("  [提示] 這部影片沒有聊天室重播（已記入無聊天室紀錄，之後排查不會再判定缺聊天室）。")
        elif st == "fail":
            self.log(f"  [聊天室失敗] {info}")
        return st, info

    # ───────── 清單紀錄（video_list.json） ─────────
    def _save_list_record(self):
        if not self.all_videos_with_cat or not self.channel_or_playlist_name:
            return
        try:
            rec = list_records_dir(self.channel_or_playlist_name, log=self.log)
            save_video_list(rec, self.channel_or_playlist_name, self.mode, self.use_category_subdir,
                            self.all_videos_with_cat, getattr(self, "_last_input", ""))
        except Exception as exc:
            self.log(f"[提示] 無法保存清單紀錄：{exc}")

    def _load_list_record(self, p=None):
        if self.worker_thread and self.worker_thread.is_alive():
            messagebox.showwarning("提示", "目前已有作業正在執行。")
            return
        initial = str(RECORDS_DIR) if RECORDS_DIR.is_dir() else str(BASE_DIR)
        if not p:
            p = filedialog.askopenfilename(title="選擇清單紀錄（records\\清單名稱\\video_list.json）", initialdir=initial,
                                           filetypes=[("清單紀錄", VIDEO_LIST_NAME), ("JSON", "*.json")])
        if not p:
            return
        try:
            data, items = load_video_list(p)
        except Exception as exc:
            messagebox.showerror("錯誤", f"無法讀取清單紀錄：{exc}")
            return
        self.all_videos_with_cat = items
        self.channel_or_playlist_name = data.get("name") or Path(p).parent.name
        self.use_category_subdir = bool(data.get("use_category_subdir"))
        self.mode = data.get("mode") or "playlist"
        self._last_input = data.get("source", "")
        self.log(f"[清單紀錄] 已載入「{self.channel_or_playlist_name}」共 {len(items)} 部（保存於 {data.get('saved_at', '未知')}）。"
                 "這是當時的清單，之後新增的影片不會出現；需要最新清單請重新分析。")
        self._show_list(save_record=False)

    # ───────── 漏抓排查 ─────────
    _GAP_CATEGORIES = [("streams", "直播存檔 streams"), ("videos", "一般影片 videos"), ("shorts", "Shorts"), ("membership", "會員專區 membership")]

    def _gap_settings_path(self):
        return list_records_dir(self.channel_or_playlist_name) / "gap_check_settings.json"

    def _open_gap_dialog(self):
        if not self.all_videos_with_cat:
            return
        if self.worker_thread and self.worker_thread.is_alive():
            messagebox.showwarning("提示", "目前已有作業正在執行。")
            return
        try:
            saved = json.loads(self._gap_settings_path().read_text(encoding="utf-8"))
        except Exception:
            saved = {}
        default_root = OUTPUT.save_dir / sanitize_path_component(self.channel_or_playlist_name)
        folders = [(str(d), bool(r)) for d, r in (saved.get("folders") or [[str(default_root), True]])]

        dlg = tk.Toplevel(self)
        dlg.title(f"漏抓排查：{self.channel_or_playlist_name}")
        dlg.transient(self)
        dlg.grab_set()
        ttk.Label(dlg, text="用影片 ID 比對下列資料夾中已有的影片與聊天室，只補抓缺少的部分。",
                  foreground="gray").pack(anchor="w", padx=12, pady=(10, 4))

        ff = ttk.LabelFrame(dlg, text="排查範圍（可加入多個資料夾；雙擊切換是否包含子資料夾）")
        ff.pack(fill="both", expand=True, padx=12, pady=4)
        tree = ttk.Treeview(ff, columns=("rec", "path"), show="headings", height=5, selectmode="extended")
        tree.heading("rec", text="含子資料夾"); tree.heading("path", text="資料夾")
        tree.column("rec", width=90, anchor="center"); tree.column("path", width=520, anchor="w")
        tree.pack(side="left", fill="both", expand=True, padx=(6, 0), pady=6)
        state = {"folders": folders}

        def refresh():
            tree.delete(*tree.get_children())
            for i, (d, r) in enumerate(state["folders"]):
                tree.insert("", "end", iid=str(i), values=("☑" if r else "☐", d))

        def add():
            p = filedialog.askdirectory(parent=dlg, initialdir=state["folders"][-1][0] if state["folders"] else str(OUTPUT.save_dir))
            if p and all(os.path.normcase(os.path.abspath(p)) != os.path.normcase(os.path.abspath(d)) for d, _ in state["folders"]):
                state["folders"].append((p, True)); refresh()

        def remove():
            sel = {int(x) for x in tree.selection()}
            state["folders"] = [f for i, f in enumerate(state["folders"]) if i not in sel]; refresh()

        def toggle(_event=None):
            sel = {int(x) for x in tree.selection()}
            state["folders"] = [(d, (not r) if i in sel else r) for i, (d, r) in enumerate(state["folders"])]; refresh()
            for i in sel: tree.selection_add(str(i))

        tree.bind("<Double-1>", toggle)
        bf = ttk.Frame(ff); bf.pack(side="left", fill="y", padx=6, pady=6)
        ttk.Button(bf, text="新增資料夾…", command=add).pack(fill="x", pady=2)
        ttk.Button(bf, text="移除所選", command=remove).pack(fill="x", pady=2)
        ttk.Button(bf, text="切換含子資料夾", command=toggle).pack(fill="x", pady=2)
        refresh()

        of = ttk.LabelFrame(dlg, text="排查選項"); of.pack(fill="x", padx=12, pady=4)
        row = ttk.Frame(of); row.pack(anchor="w", padx=6, pady=(6, 2))
        ttk.Label(row, text="檢查聊天室的分類：").pack(side="left")
        saved_cats = set(saved.get("chat_categories") or GAP_DEFAULT_CHAT_CATEGORIES)
        cat_vars = {}
        for key, label in self._GAP_CATEGORIES:
            cat_vars[key] = tk.BooleanVar(value=key in saved_cats)
            ttk.Checkbutton(row, text=label, variable=cat_vars[key]).pack(side="left", padx=4)
        audio_var = tk.BooleanVar(value=bool(saved.get("audio_counts", False)))
        verify_var = tk.BooleanVar(value=bool(saved.get("verify_duration", False)) and has_ffprobe())
        archive_var = tk.BooleanVar(value=bool(saved.get("write_archive", False)))
        ttk.Checkbutton(of, text="純音檔也算已下載（只收音檔的人勾選）", variable=audio_var).pack(anchor="w", padx=6)
        vcb = ttk.Checkbutton(of, text="用 ffprobe 檢查影片時長是否完整（找出中斷的半截檔；NAS 上較慢）", variable=verify_var)
        vcb.pack(anchor="w", padx=6)
        if not has_ffprobe():
            vcb.configure(state="disabled")
        ttk.Checkbutton(of, text="排查後把「✓ 完整」的影片寫入下載紀錄（之後一般下載會直接略過）", variable=archive_var).pack(anchor="w", padx=6, pady=(0, 6))
        ttk.Label(dlg, text="已記錄在無聊天室紀錄（nochat_archive.txt）的影片不會判定為缺聊天室。", foreground="gray").pack(anchor="w", padx=12)

        def start():
            if not state["folders"]:
                messagebox.showwarning("提示", "請至少加入一個資料夾。", parent=dlg)
                return
            missing = [d for d, _ in state["folders"] if not os.path.isdir(d)]
            if missing and not messagebox.askyesno("提示", "下列資料夾不存在，會略過：\n" + "\n".join(missing) + "\n\n仍要繼續嗎？", parent=dlg):
                return
            opts = {"folders": state["folders"], "chat_categories": [k for k, v in cat_vars.items() if v.get()],
                    "audio_counts": audio_var.get(), "verify_duration": verify_var.get(), "write_archive": archive_var.get()}
            try:
                _atomic_write_text(self._gap_settings_path(), json.dumps(opts, ensure_ascii=False, indent=1))
            except Exception:
                pass
            dlg.destroy()
            self._thread(self._gap_worker, opts)

        btn = ttk.Frame(dlg); btn.pack(fill="x", padx=12, pady=10)
        ttk.Button(btn, text="開始排查", command=start).pack(side="right")
        ttk.Button(btn, text="取消", command=dlg.destroy).pack(side="right", padx=6)

    def _gap_worker(self, opts):
        items = list(self.all_videos_with_cat)
        name = self.channel_or_playlist_name
        rec = list_records_dir(name, log=self.log)
        idset = {v.get("id") for v, _c in items if v.get("id")}
        self.log(f"\n[漏抓排查] 清單「{name}」共 {len(idset)} 部，掃描 {len(opts['folders'])} 個資料夾...")
        for d, r in opts["folders"]:
            self.log(f"   {'[含子資料夾]' if r else '[僅此層]'} {d}")
        found, scanned = scan_gap_folders(
            opts["folders"], idset, self.cancel_event,
            progress=lambda n: self._run_on_ui_thread(self._set_progress, f"漏抓排查：已掃描 {n} 個檔案"))
        if self.cancel_event.is_set():
            self.log("[中止] 已停止漏抓排查。")
            return
        self.log(f"[漏抓排查] 掃描 {scanned} 個檔案，找到 {len(found)} 部影片的相關檔案。")
        def probe_duration(path):
            if self.cancel_event.is_set():
                return None
            try:
                return probe_media_info(path).get("duration") or None
            except Exception:
                return None

        probe = None
        if opts.get("verify_duration") and has_ffprobe():
            self.log("[漏抓排查] 以 ffprobe 檢查影片時長...")
            probe = probe_duration
        archived = archive_ids(rec / ARCHIVE_VIDEO_NAME)
        if opts.get("audio_counts"):
            archived |= archive_ids(rec / ARCHIVE_AUDIO_NAME)
        results = evaluate_gap(items, found, set(opts["chat_categories"]), opts.get("audio_counts", False),
                               archive_ids(rec / NOCHAT_ARCHIVE_NAME), archived, probe)
        if self.cancel_event.is_set():
            self.log("[中止] 已停止漏抓排查。")
            return
        counts = Counter(r["status"].split("（")[0] for r in results.values())
        dup = sum(1 for r in results.values() if "重複" in r["status"])
        leftovers = sum(len(r["files"]["partial"]) for r in results.values())
        summary = "、".join(f"{k} {v}" for k, v in counts.most_common())
        self.log(f"[漏抓排查] 結果：{summary}" + (f"；重複 {dup} 部" if dup else "") + (f"；殘檔 {leftovers} 個" if leftovers else ""))
        report = rec / f"gap_check_{time.strftime('%Y%m%d-%H%M%S')}.txt"
        try:
            write_gap_report(report, name, opts["folders"], {k: opts[k] for k in ("chat_categories", "audio_counts", "verify_duration")},
                             items, results, scanned)
            self.log(f"[漏抓排查] 報告：{report}")
        except Exception as exc:
            self.log(f"[提示] 無法寫入排查報告：{exc}")
        if opts.get("write_archive"):
            done = [vid for vid, r in results.items() if r["mode"] is None]
            n = append_ids(rec / ARCHIVE_VIDEO_NAME, done)
            self.log(f"[下載紀錄] 已把 {n} 部確認完整的影片寫入 {ARCHIVE_VIDEO_NAME}。")
        self.gap_plan = results
        self._run_on_ui_thread(self._apply_gap_results)
        todo = sum(1 for r in results.values() if r["checked"])
        self._report("ok", f"✓ 排查完成：需補抓 {todo} 部")

    def _apply_gap_results(self):
        if not self.gap_plan:
            return
        for video, _cat in self.all_videos_with_cat:
            key = str(video.get("id") or video.get("url") or "")
            r = self.gap_plan.get(video.get("id") or "")
            if not r:
                continue
            self.item_status[key] = r["status"]
            self.video_checked[key] = r["checked"]
        counts = Counter(r["status"].split("（")[0] for r in self.gap_plan.values() if r["checked"])
        text = "、".join(f"{k} {v}" for k, v in counts.most_common()) or "沒有需要補抓的影片"
        self.gap_info_var.set(f"已套用漏抓排查（需補抓：{text}）。按「開始下載選取項目」依結果補抓。")
        if getattr(self, "gap_clear_btn", None) is not None:
            self.gap_clear_btn.pack(side="left", padx=6)
        try:
            self._populate_tree()
        except tk.TclError:
            pass

    def _clear_gap_results(self):
        self.gap_plan = {}
        self.item_status = {}
        for key in self.video_checked:
            self.video_checked[key] = True
        self._mark_archived_items()
        self.gap_info_var.set("")
        if getattr(self, "gap_clear_btn", None) is not None:
            self.gap_clear_btn.pack_forget()
        self._populate_tree()
        self.log("[漏抓排查] 已取消排查結果，恢復一般下載。")

    def _batch_analyze(self, path):
        """讀取文字檔內所有連結，分批一次讀取影片資訊後顯示於清單。"""
        urls = parse_urls_from_file(path)
        self.batch_urls = urls
        self.log(f"找到 {len(urls)} 個連結")
        if not urls:
            self.log("[提示] 文字檔內沒有可辨識的 YouTube 影片連結。")
            return
        use_cookies = COOKIES.is_available()
        self.log(f"[分析] 每次讀取 {BATCH_INFO_CHUNK} 個網址（減少啟動 yt-dlp 的次數），按「停止」可隨時中斷。")
        results = fetch_videos_info_batch(
            urls, use_cookies, self.log,
            on_progress=lambda done, total: self._run_on_ui_thread(self._set_bar, done * 100 / total))
        if self.cancel_event.is_set():
            self.log("[中止] 使用者已停止分析。")
            return
        items = []
        failed = 0
        for url in urls:
            video = results.get(url)
            if video is None:
                failed += 1
                video = {"id": extract_video_id(url) or url,
                         "title": "(無法取得資訊，可能為會員限定/私人/已刪除，請確認 cookies)",
                         "url": url, "upload_date": "", "duration_string": "",
                         "duration": 0, "availability": "", "live_status": ""}
            video["source_url"] = url      # 保留原始網址：/shorts/ 連結可直接判斷為 Shorts
            category = "streams" if video.get("was_live") else ("shorts" if is_short_video(video) else "videos")
            items.append((video, category))
        self.all_videos_with_cat = items
        self.channel_or_playlist_name = Path(path).stem
        self.use_category_subdir = False
        self.mode = "batch"
        self.log(f"文字檔分析完成：成功 {len(items) - failed} 部，失敗 {failed} 部。請在上方清單勾選後下載。")
        self._run_on_ui_thread(self._show_list)

def main():App().mainloop()
if __name__=="__main__":main()
