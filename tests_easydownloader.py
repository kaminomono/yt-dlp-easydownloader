#!/usr/bin/env python3
"""
yt-dlp 快速下載器：單元測試（不需要網路，也不會開啟視窗）

執行方式（放在主程式同一資料夾）：
    python tests_easydownloader.py
會優先載入同資料夾的 yt-dlp_easydownloader.py，找不到時改載入最新的 yt-dlp_easydownloader*.py；也可指定檔案：
    python tests_easydownloader.py yt-dlp_easydownloader-20261105v3.py
需要 Python 內建的 tkinter（主程式在載入時會 import）。
"""
import glob
import http.server
import importlib.util
import json
import os
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def _find_target():
    if len(sys.argv) > 1 and sys.argv[1].endswith(".py"):
        return Path(sys.argv.pop(1)).resolve()
    fixed = HERE / "yt-dlp_easydownloader.py"
    if fixed.exists():
        return fixed
    cands = sorted(glob.glob(str(HERE / "yt-dlp_easydownloader*.py")), key=os.path.getmtime, reverse=True)
    if not cands:
        sys.exit("找不到 yt-dlp_easydownloader*.py，請放在同一資料夾或直接指定檔案路徑。")
    return Path(cands[0])


TARGET = _find_target()
_spec = importlib.util.spec_from_file_location("easydl", TARGET)
m = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m)


class ShortsTest(unittest.TestCase):
    def test_shorts_rules(self):
        self.assertTrue(m.is_short_video({"url": "https://www.youtube.com/shorts/abcdefghijk", "duration": 170}))
        self.assertTrue(m.is_short_video({"duration": 150, "width": 1080, "height": 1920}))
        self.assertFalse(m.is_short_video({"duration": 150, "width": 1920, "height": 1080}))
        self.assertFalse(m.is_short_video({"duration": 200, "width": 1080, "height": 1920}))
        self.assertTrue(m.is_short_video({"duration": 59}))
        self.assertFalse(m.is_short_video({"duration": 61}))
        self.assertFalse(m.is_short_video({"duration": 0}))


class DateTest(unittest.TestCase):
    def test_live_start_timestamp(self):
        expected = time.strftime("%Y-%m-%d", time.localtime(1730000000))
        self.assertEqual(m.choose_date_prefix("is_live", {"live_start_time": "1730000000", "upload_date": "20241027"}), expected)

    def test_upload_date(self):
        self.assertEqual(m.choose_date_prefix("not_live", {"upload_date": "20241027"}), "2024-10-27")
        self.assertEqual(m.choose_date_prefix("not_live", {}), "")


class ArchiveTest(unittest.TestCase):
    def test_archive_roundtrip(self):
        d = Path(tempfile.mkdtemp())
        a = d / "download_archive.txt"
        a.write_text("youtube AAAAAAAAAAA\nyoutube BBBBBBBBBBB\n", encoding="utf-8")
        self.assertEqual(m.archive_ids(a), {"AAAAAAAAAAA", "BBBBBBBBBBB"})
        self.assertTrue(m.archive_remove(a, "AAAAAAAAAAA"))
        self.assertEqual(m.archive_ids(a), {"BBBBBBBBBBB"})
        self.assertFalse(m.archive_remove(a, "ZZZ"))
        self.assertEqual(m.archive_path_for(d, "audio").name, "download_archive_audio.txt")
        self.assertEqual(m.archive_path_for(d, "1080").name, "download_archive.txt")

    def test_skip_text(self):
        self.assertTrue(m.is_archive_skip_text("[download] abc: title at 50% of has already been recorded in the archive"))
        self.assertFalse(m.is_archive_skip_text("[download] 50% of 1MiB"))


class OutputArgsTest(unittest.TestCase):
    def setUp(self):
        self.o = m.OutputSettings()

    def test_defaults_off(self):
        self.assertEqual(self.o.partial_args(), ["--no-part", "--no-continue"])
        self.assertEqual(self.o.embed_args(), [])
        self.assertEqual(self.o.fragment_args(), [])

    def test_options_on(self):
        o = self.o
        o.resume = True
        o.embed_metadata = o.embed_chapters = o.embed_subs = True
        o.concurrent_fragments = 4
        self.assertEqual(o.partial_args(), ["--continue"])
        self.assertEqual(o.partial_args(live=True), ["--no-part", "--no-continue"])
        self.assertTrue(o.keeps_partial())
        self.assertFalse(o.keeps_partial(live=True))
        self.assertEqual(o.embed_args(), ["--embed-metadata", "--embed-chapters", "--embed-subs", "--sub-langs", "all,-live_chat"])
        self.assertEqual(o.embed_args(audio=True), ["--embed-metadata", "--embed-chapters"])
        self.assertEqual(o.fragment_args(), ["-N", "4"])


class ExpertModeTest(unittest.TestCase):
    def test_short_side(self):
        self.assertEqual(m.expert_rule_short_side({"short": 1080, "height": 1920}), 1080)
        self.assertEqual(m.expert_rule_short_side({"width": 1080, "height": 1920}), 1080)
        self.assertEqual(m.expert_rule_short_side({"height": 720}), 720)       # 舊設定檔相容
        self.assertIsNone(m.expert_rule_short_side(None))

    def test_format_args_use_res_sort(self):
        args = m._expert_format_args({"vcodec": "avc1", "acodec": "mp4a", "short": 1080}, exact=False)
        self.assertEqual(args, ["-f", "bv*[vcodec^=avc1]+ba[acodec^=mp4a]", "-S", "res:1080,fps,br"])
        self.assertNotIn("height<=", " ".join(args))

    def test_exact(self):
        self.assertEqual(m._expert_format_args({"vid": "270", "aid": "140"}, exact=True), ["-f", "270+140"])

    def test_vertical_guard(self):
        # 直式 1080×1920 對 1080p 規則要通過；480×854 要判定不足
        self.assertTrue(m.height_ok(1080, 1920, 1080))
        self.assertFalse(m.height_ok(480, 854, 1080))
        self.assertTrue(m.resolution_ok(1080, 1920, "1080"))


class TimeParseTest(unittest.TestCase):
    def test_parse(self):
        self.assertEqual(m.parse_time_ms("0:02:20.350"), 140350)
        self.assertEqual(m.parse_time_ms("2:20.35"), 140350)
        self.assertEqual(m.parse_time_ms("140.35"), 140350)
        self.assertIsNone(m.parse_time_ms("1:60"))
        self.assertEqual(m.parse_signed_time_ms("-2.5"), -2500)
        self.assertIsNone(m.parse_signed_time_ms(""))
        self.assertEqual(m.parse_signed_time_ms("abc"), "ERR")

    def test_audio_starts(self):
        self.assertEqual(m.compute_audio_starts([(None, 3000), (None, 5000)]), [0, 3000])
        self.assertEqual(m.compute_audio_starts([(-1000, 3000), (None, 5000)]), [-1000, 2000])


class ChecksumTest(unittest.TestCase):
    def test_parse_checksum(self):
        sums = "aa" * 32 + "  yt-dlp\n" + "bb" * 32 + "  yt-dlp.exe\n"
        self.assertEqual(m.parse_checksum(sums, "yt-dlp.exe"), "bb" * 32)
        deno = "\r\nAlgorithm : SHA256\r\nHash      : " + "CC" * 32 + "\r\nPath      : C:\\a\\deno.zip\r\n"
        self.assertEqual(m.parse_checksum(deno, "deno-x86_64-pc-windows-msvc.zip"), "cc" * 32)
        self.assertIsNone(m.parse_checksum("", "x"))

    def test_membership_url(self):
        self.assertEqual(m.membership_playlist_url("UCabcdefghijklmnopqrstuv"),
                         "https://www.youtube.com/playlist?list=UUMOabcdefghijklmnopqrstuv")
        self.assertEqual(m.membership_playlist_url(""), "")


class _Handler(http.server.BaseHTTPRequestHandler):
    routes = {}

    def do_GET(self):
        body = self.routes.get(self.path)
        if body is None:
            self.send_response(404); self.end_headers(); return
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


class VerifiedDownloadTest(unittest.TestCase):
    """用本機 HTTP 伺服器模擬：官方檔案損毀 → 改用鏡像且雜湊相符才採用。"""
    @classmethod
    def setUpClass(cls):
        cls.srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), _Handler)
        threading.Thread(target=cls.srv.serve_forever, daemon=True).start()
        cls.base = f"http://127.0.0.1:{cls.srv.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.srv.shutdown()
        cls.srv.server_close()

    def _setup(self, official, mirror, with_sums=True):
        import hashlib
        good = b"GOOD-BINARY" * 100
        url = f"{self.base}/dl/tool.exe"
        sums_url = f"{self.base}/dl/SUMS"
        _Handler.routes = {"/dl/tool.exe": official, "/mirror/" + url: mirror}
        if with_sums:
            _Handler.routes["/dl/SUMS"] = (hashlib.sha256(good).hexdigest() + "  tool.exe\n").encode()
        self._orig = m.GITHUB_MIRROR_PREFIXES
        m.GITHUB_MIRROR_PREFIXES = ["", f"{self.base}/mirror/"]
        return good, url, sums_url

    def tearDown(self):
        m.GITHUB_MIRROR_PREFIXES = self._orig

    def test_bad_official_falls_back_to_good_mirror(self):
        good, url, sums_url = self._setup(b"CORRUPTED", None)
        _Handler.routes["/mirror/" + url] = good
        dest = Path(tempfile.mkdtemp()) / "tool.exe"
        dest.write_bytes(b"OLD")
        logs = []
        self.assertTrue(m.download_file_with_mirrors(url, dest, logs.append, sums_url=sums_url, asset_name="tool.exe"))
        self.assertEqual(dest.read_bytes(), good)
        self.assertTrue(any("不符" in x for x in logs))

    def test_all_bad_keeps_old_file(self):
        good, url, sums_url = self._setup(b"BAD1", b"BAD2")
        dest = Path(tempfile.mkdtemp()) / "tool.exe"
        dest.write_bytes(b"OLD")
        self.assertFalse(m.download_file_with_mirrors(url, dest, lambda x: None, sums_url=sums_url, asset_name="tool.exe"))
        self.assertEqual(dest.read_bytes(), b"OLD")          # 舊檔不會被損毀的下載覆蓋
        self.assertFalse(dest.with_name("tool.exe.verify").exists())

    def test_no_sums_rejects_mirror(self):
        good, url, sums_url = self._setup(None, b"FROM-MIRROR", with_sums=False)
        dest = Path(tempfile.mkdtemp()) / "tool.exe"
        self.assertFalse(m.download_file_with_mirrors(url, dest, lambda x: None, sums_url=sums_url, asset_name="tool.exe"))
        self.assertFalse(dest.exists())


class ProcessTest(unittest.TestCase):
    def test_run_capture(self):
        py = sys.executable
        r = m.run_capture([py, "-c", "import sys;sys.stdout.buffer.write('テスト標題'.encode('utf-8'))"], timeout=20)
        self.assertTrue(r.ok)
        self.assertEqual(r.stdout, "テスト標題")
        t = time.time()
        r = m.run_capture([py, "-c", "import time;time.sleep(30)"], timeout=1)
        self.assertEqual(r.status, "timeout")
        self.assertLess(time.time() - t, 10)
        ev = threading.Event()
        threading.Timer(0.5, ev.set).start()
        r = m.run_capture([py, "-c", "import time;time.sleep(30)"], timeout=60, cancel_event=ev)
        self.assertEqual(r.status, "cancelled")

    def test_batch_info(self):
        """模擬 yt-dlp -j -i：一次處理多個網址，成功與失敗都要對應回原網址。"""
        fake = Path(tempfile.mkdtemp()) / "fake_ytdlp.py"
        fake.write_text(
            "import sys, json\n"
            "for a in sys.argv[1:]:\n"
            "    if not a.startswith('http'): continue\n"
            "    vid = a[-11:]\n"
            "    if vid.startswith('X'):\n"
            "        print(f'ERROR: [youtube] {vid}: Video unavailable', flush=True)\n"
            "    else:\n"
            "        print(json.dumps({'id': vid, 'title': 'タイトル' + vid, 'duration': 30, 'width': 1080, 'height': 1920}), flush=True)\n",
            encoding="utf-8")
        orig = m.build_base_cmd
        m.build_base_cmd = lambda use_cookies: [sys.executable, str(fake)]
        try:
            urls = ["https://youtu.be/AAAAAAAAAAA", "https://www.youtube.com/shorts/XXXXXXXXXXX", "https://youtu.be/BBBBBBBBBBB"]
            res = m.fetch_videos_info_batch(urls, False, lambda x: None, cancel_event=threading.Event())
        finally:
            m.build_base_cmd = orig
        self.assertEqual(res[urls[0]]["title"], "タイトルAAAAAAAAAAA")
        self.assertIsNone(res[urls[1]])
        self.assertEqual(res[urls[2]]["id"], "BBBBBBBBBBB")


class SettingsTest(unittest.TestCase):
    def test_atomic_write(self):
        p = Path(tempfile.mkdtemp()) / "gui_settings.json"
        m._atomic_write_text(p, json.dumps({"a": "日本語"}, ensure_ascii=False))
        self.assertEqual(json.loads(p.read_text(encoding="utf-8"))["a"], "日本語")
        self.assertFalse(p.with_name(p.name + ".tmp").exists())


class GapCheckTest(unittest.TestCase):
    """漏抓排查：檔名判斷、掃描、狀態判定、聊天室長檔名處理、紀錄檔資料夾。"""
    CHAT = b'{"replayChatItemAction": {"actions": []}}\n'

    def _mk(self, path, data=b"x" * 10):
        path = Path(path); path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(data); return path

    def test_classify(self):
        c = m.classify_media_name
        self.assertEqual(c("a-ID.mp4"), "video")
        self.assertEqual(c("a-ID.m4a"), "audio")
        self.assertEqual(c("a-ID.live_chat.json"), "chat")
        self.assertEqual(c("a-ID.json"), "chat?")
        self.assertIsNone(c("a-ID.info.json"))
        for name in ("a.mp4.part", "a.f137.mp4", "a.f251.webm.part", "a.mp4.ytdl", "a.live_chat.json.part", "a.f140.m4a-Frag3"):
            self.assertEqual(c(name), "partial", name)
        self.assertIsNone(c("a-ID.webp"))

    def test_find_ids_only_known(self):
        ids = {"dQw4w9WgXcQ"}
        self.assertEqual(m.find_ids_in_name("2026-01-01-performance-dQw4w9WgXcQ.mp4", ids), {"dQw4w9WgXcQ"})
        self.assertEqual(m.find_ids_in_name("performance.mp4", ids), set())
        self.assertEqual(m.find_ids_in_name("title [dQw4w9WgXcQ].mkv", ids), {"dQw4w9WgXcQ"})

    def test_scan_and_evaluate(self):
        d = Path(tempfile.mkdtemp())
        ids = {k: k * 11 for k in "ABCDEFGHIJ"}          # AAAAAAAAAAA ...
        I = lambda k: ids[k]
        self._mk(d / f"t-{I('A')}.mp4"); self._mk(d / f"t-{I('A')}.live_chat.json", self.CHAT)    # 完整
        self._mk(d / f"t-{I('B')}.mkv")                                                           # 缺聊天室
        self._mk(d / "sub" / f"t-{I('C')}.json", self.CHAT)                                       # 只有聊天室（長檔名 .json）
        self._mk(d / f"t-{I('D')}.f137.mp4.part")                                                 # 殘檔
        self._mk(d / f"t-{I('E')}.m4a")                                                           # 只有音檔
        self._mk(d / f"t-{I('F')}.mp4"); self._mk(d / "sub" / f"t2-{I('F')}.mp4")                 # 重複（shorts 不查聊天室）
        self._mk(d / f"t-{I('G')}.mp4")                                                           # nochat 紀錄 → 完整
        self._mk(d / f"t-{I('I')}.mp4", b"")                                                      # 0 位元組 → 殘檔
        self._mk(d / f"t-{I('J')}.mp4"); self._mk(d / f"t-{I('J')}.live_chat.json", self.CHAT)   # 時長不足
        items = [({"id": I(k), "duration": 3600}, "shorts" if k == "F" else "streams") for k in "ABCDEFGHIJ"]
        found, scanned = m.scan_gap_folders([(d, True)], set(ids.values()))
        self.assertGreaterEqual(scanned, 11)
        res = m.evaluate_gap(items, found, {"streams", "videos"}, nochat_ids={I("G")}, archived_ids={I("H")},
                             probe_duration=lambda p: 100 if I("J") in p else 3600)
        st = {k: res[I(k)]["status"] for k in "ABCDEFGHIJ"}
        self.assertEqual(st["A"], "✓ 完整")
        self.assertEqual(st["B"], "缺聊天室"); self.assertEqual(res[I("B")]["mode"], "chat")
        self.assertEqual(res[I("B")]["anchor_stem"], f"t-{I('B')}")
        self.assertEqual(st["C"], "只有聊天室"); self.assertEqual(res[I("C")]["anchor_stem"], f"t-{I('C')}")
        self.assertEqual(st["D"], "有殘檔")
        self.assertTrue(st["E"].startswith("未下載") and "純音檔" in st["E"])
        self.assertIn("重複 2 份", st["F"]); self.assertTrue(st["F"].startswith("✓ 完整"))
        self.assertEqual(st["G"], "✓ 完整")
        self.assertEqual(st["H"], "紀錄有、檔案不在"); self.assertFalse(res[I("H")]["checked"])
        self.assertEqual(st["I"], "有殘檔")
        self.assertEqual(st["J"], "疑似不完整"); self.assertEqual(res[I("J")]["mode"], "redo")
        # 純音檔算已下載
        res2 = m.evaluate_gap(items, found, {"streams"}, audio_counts=True)
        self.assertEqual(res2[I("E")]["status"], "缺聊天室")
        # 不含子資料夾：sub 裡的聊天室看不到
        found3, _ = m.scan_gap_folders([(d, False)], set(ids.values()))
        self.assertNotIn(I("C"), found3)

    def test_chat_target_names(self):
        vid = "dQw4w9WgXcQ"
        short_dir = Path(tempfile.mkdtemp())
        p, how = m.choose_chat_target(short_dir, f"title-{vid}", vid)
        self.assertEqual((p.name, how), (f"title-{vid}.live_chat.json", "live_chat"))
        # .live_chat.json 放不下、.json 放得下（以檔名位元組數造出臨界情況：日文一字 3 位元組）
        stem = "あ" * 79 + f"-{vid}"            # 79*3+12 = 249 位元組
        p, how = m.choose_chat_target(short_dir, stem, vid)
        self.assertEqual(how, "json"); self.assertTrue(p.name.endswith(".json") and not p.name.endswith(".live_chat.json"))
        # 都放不下 → 縮短並保留 ID
        stem = "あ" * 120 + f"-{vid}"
        p, how = m.choose_chat_target(short_dir, stem, vid)
        self.assertEqual(how, "truncated"); self.assertIn(vid, p.name); self.assertTrue(m.path_fits(p))
        # 長路徑（Windows 260 字元）
        deep = Path("Y:/" + "d" * 200)
        p, how = m.choose_chat_target(deep, "x" * 40 + f"-{vid}", vid)
        self.assertTrue(m.path_fits(p)); self.assertIn(vid, p.name)

    def test_video_template_next_to(self):
        t, trim = m.video_template_next_to(Path("Y:/short"), "title-dQw4w9WgXcQ")
        self.assertTrue(t.endswith("title-dQw4w9WgXcQ.%(ext)s")); self.assertIsNone(trim)
        t, trim = m.video_template_next_to(Path("Y:/" + "d" * 200), "x" * 60)
        self.assertIsNone(t); self.assertTrue(20 <= trim <= 80)

    def test_records_dir_and_migration(self):
        base = Path(tempfile.mkdtemp())
        orig = (m.RECORDS_DIR, m.SETTINGS_DIR, m.SETTINGS_FILE, m.LEGACY_SETTINGS_FILE)
        try:
            m.RECORDS_DIR = base / "data" / "records"
            m.SETTINGS_DIR = base / "data" / "settings"; m.SETTINGS_FILE = m.SETTINGS_DIR / "gui_settings.json"
            m.LEGACY_SETTINGS_FILE = base / "gui_settings.json"
            m.LEGACY_SETTINGS_FILE.write_text('{"a": 1}', encoding="utf-8")
            m.migrate_legacy_settings()
            self.assertTrue(m.SETTINGS_FILE.is_file()); self.assertFalse(m.LEGACY_SETTINGS_FILE.exists())
            save = base / "downloads"
            legacy = save / "清單"
            self._mk(legacy / "download_archive.txt", b"youtube AAAAAAAAAAA\n")
            self._mk(legacy / "清單_失敗清單.txt", b"# x\n")
            logs = []
            rec = m.list_records_dir("清單", save_dir=save, log=logs.append)
            self.assertEqual(rec, m.RECORDS_DIR / "清單")
            self.assertTrue((rec / "download_archive.txt").is_file()); self.assertTrue((rec / "failed_list.txt").is_file())
            self.assertFalse((legacy / "download_archive.txt").exists())
            self.assertEqual(m.append_ids(rec / "download_archive.txt", ["AAAAAAAAAAA", "BBBBBBBBBBB"]), 1)
            # 清單紀錄來回
            items = [({"id": "AAAAAAAAAAA", "title": "日本語"}, "streams")]
            m.save_video_list(rec, "清單", "channel", True, items, "https://www.youtube.com/@x")
            data, loaded = m.load_video_list(rec / "video_list.json")
            self.assertEqual(loaded, items); self.assertTrue(data["use_category_subdir"])
        finally:
            m.RECORDS_DIR, m.SETTINGS_DIR, m.SETTINGS_FILE, m.LEGACY_SETTINGS_FILE = orig



class SegmentTest(unittest.TestCase):
    """片段下載：網址時間參數、剪輯連結、--download-sections 參數、檔名時間標記。"""
    def test_time_param(self):
        f = m.parse_youtube_time_param
        self.assertEqual(f("123"), 123000)
        self.assertEqual(f("123s"), 123000)
        self.assertEqual(f("1h2m3s"), 3723000)
        self.assertEqual(f("2m30s"), 150000)
        self.assertEqual(f("1:02:03"), 3723000)
        self.assertIsNone(f(""))

    def test_parse_url(self):
        r = m.parse_segment_url("https://www.youtube.com/watch?v=dQw4w9WgXcQ&t=1h2m3s")
        self.assertEqual((r["start_ms"], r["is_clip"]), (3723000, False))
        self.assertEqual(m.parse_segment_url("https://youtu.be/dQw4w9WgXcQ?t=95")["start_ms"], 95000)
        self.assertTrue(m.parse_segment_url("https://www.youtube.com/clip/UgkxABC")["is_clip"])
        self.assertEqual(m.parse_segment_url("dQw4w9WgXcQ")["url"], "https://youtu.be/dQw4w9WgXcQ")
        self.assertIsNone(m.parse_segment_url("https://youtu.be/dQw4w9WgXcQ")["start_ms"])

    def test_section_arg_and_tag(self):
        self.assertEqual(m.build_section_arg(330500, 345000), "*330.5-345")
        self.assertEqual(m.build_section_arg(0, None), "*0-inf")
        self.assertEqual(m.segment_tag(5025000, 5110000), "01h23m45s-01h25m10s")
        self.assertEqual(m.segment_tag(5500, None), "00h00m05.5s-end")
        self.assertEqual(m.format_clock(5025000), "1:23:45")
        self.assertEqual(m.format_clock(5500), "0:00:05.5")
        self.assertEqual(m.format_clock(None), "（到結尾）")



class ClipCheckTest(unittest.TestCase):
    """片段成品檢查與本機裁切（post_live 整部下載再裁切）。"""
    def test_validate_clip(self):
        d = Path(tempfile.mkdtemp()); f = d / "a.mp4"; f.write_bytes(b"x" * 100)
        good = lambda p: {"video": True, "audio": True, "duration": 286.0}
        thumb_only = lambda p: {"video": False, "audio": False, "duration": 0.0}      # 只有內嵌縮圖的空殼
        short = lambda p: {"video": True, "audio": True, "duration": 30.0}
        self.assertEqual(m.validate_clip(f, 286, probe=good), (True, ""))
        self.assertIn("沒有影像", m.validate_clip(f, 286, probe=thumb_only)[1])
        self.assertIn("時長只有", m.validate_clip(f, 286, probe=short)[1])
        self.assertTrue(m.validate_clip(f, None, audio_only=True, probe=lambda p: {"video": False, "audio": True, "duration": 5})[0])
        self.assertEqual(m.validate_clip(d / "none.mp4", 10, probe=good), (False, "沒有產生檔案"))

    def test_cut_command(self):
        precise = m.build_cut_command("src.mp4", "out.mp4", 9143000, 9429000, True)
        self.assertEqual(precise[precise.index("-ss") + 1], "9143")
        self.assertEqual(precise[precise.index("-t") + 1], "286")
        self.assertLess(precise.index("-ss"), precise.index("-i"))        # -ss 在 -i 前：快速且精確定位
        self.assertIn("libx264", precise); self.assertIn("+faststart", precise)
        fast = m.build_cut_command("src.mkv", "out.mkv", 1000, None, False)
        self.assertIn("copy", fast); self.assertNotIn("-t", fast)
        self.assertEqual(m.clip_output_ext(".webm", True), ".mkv")
        self.assertEqual(m.clip_output_ext(".webm", False), ".webm")

    def test_local_stem(self):
        info = {"upload_date": "20261126", "title": "歌枠/テスト", "id": "FJqvJW5iT6s"}
        self.assertEqual(m.local_segment_stem("", info, ["date", "title", "id"], "02h32m23s-02h37m09s"),
                         "2026-11-26-歌枠_テスト-FJqvJW5iT6s [02h32m23s-02h37m09s]")
        self.assertEqual(m.local_segment_stem("月のしずく", info, ["date"], "x"), "月のしずく [x]")



class SegmentBatchTest(unittest.TestCase):
    """片段批次貼上：每行「開始~結束 檔名」。"""
    URL = "https://www.youtube.com/watch?v=dQw4w9WgXcQ&t=30"

    def parse(self, text, existing=()):
        return m.parse_segment_batch(text, self.URL, existing)

    def test_normal(self):
        r = self.parse("00:02:01.500~00:03:02.250 月のしずく")
        self.assertEqual(r["items"], [{"line": 1, "start_ms": 121500, "end_ms": 182250, "name": "月のしずく"}])
        self.assertEqual((r["errors"], r["duplicates"]), ([], []))

    def test_name_optional_and_spaces(self):
        r = self.parse("00:01:00~00:02:00\n00:03:00-00:04:00 まったまたね  (live ver.)  ")
        self.assertEqual([i["name"] for i in r["items"]], ["", "まったまたね  (live ver.)"])

    def test_millis_and_mmss(self):
        r = self.parse("2:01.5-3:02.25 a\n75:30~76:00 b")
        self.assertEqual([(i["start_ms"], i["end_ms"]) for i in r["items"]], [(121500, 182250), (4530000, 4560000)])

    def test_separators(self):
        r = self.parse("0:01~0:02\n0:03-0:04\n0:05～0:06\n0:07〜0:08\n0:09 - 0:10 x")
        self.assertEqual(len(r["items"]), 5); self.assertEqual(r["errors"], [])

    def test_blank_lines_skipped(self):
        r = self.parse("\n   \n0:01~0:02\n\n")
        self.assertEqual(len(r["items"]), 1); self.assertEqual(r["items"][0]["line"], 3); self.assertEqual(r["errors"], [])

    def test_bad_format(self):
        r = self.parse("這不是時間\n0:61~1:30\n0:10~abc\n120-150 純秒數\n1-2 第二首")
        self.assertEqual(r["items"], [])
        self.assertEqual([n for n, _ in r["errors"]], [1, 2, 3, 4, 5])
        self.assertIn("格式不符", r["errors"][0][1])
        self.assertIn("開始時間", r["errors"][1][1])
        self.assertIn("結束時間", r["errors"][2][1])

    def test_end_before_start(self):
        r = self.parse("0:30~0:10\n0:30~0:30")
        self.assertEqual([why for _, why in r["errors"]], ["結束時間必須晚於開始時間"] * 2)

    def test_duplicates(self):
        queued = [{"url": "https://youtu.be/dQw4w9WgXcQ", "start_ms": 60000, "end_ms": 120000}]   # 不同寫法、同一部影片
        r = self.parse("0:01:00~0:02:00 已在佇列\n0:03:00~0:04:00 a\n00:03:00.000-00:04:00 同批重複", queued)
        self.assertEqual(len(r["items"]), 1)
        self.assertEqual(r["duplicates"], [(1, "與佇列中的項目重複"), (3, "與第 2 行重複")])
        other = [{"url": "https://youtu.be/AAAAAAAAAAA", "start_ms": 60000, "end_ms": 120000}]     # 別的影片同時間不算重複
        self.assertEqual(len(self.parse("0:01:00~0:02:00", other)["items"]), 1)



if __name__ == "__main__":
    print(f"測試對象：{TARGET.name}")
    unittest.main(verbosity=2)
