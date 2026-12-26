# yt-dlp 快速下載器（yt-dlp EasyDownloader）

> **English summary:** A Windows GUI front-end for [yt-dlp](https://github.com/yt-dlp/yt-dlp), written in Python/Tkinter. It downloads YouTube videos, live streams, channels and playlists, can download only a time range, and includes post-processing tools (convert, lossless trim, compress to a target size, concatenate, mux audio). The interface and documentation are in Traditional Chinese. Required tools (yt-dlp, ffmpeg, ffprobe, deno) are downloaded automatically on first run and verified against official SHA-256 checksums. Licensed under MIT.

以 Python / Tkinter 撰寫的 yt-dlp 圖形介面，適用 Windows。

## 功能

- **下載**：YouTube 單一影片、直播、頻道、播放清單、文字檔批次清單
- **畫質與編碼**：簡易模式推薦組合，或專家模式自選影音格式；畫質檢查避免被降到低畫質
- **聊天室**：只下載聊天室，或隨影片一起下載成 JSON
- **直播錄製**
- **片段下載**：只下載指定時間範圍，可批次貼上多個片段
- **影片後製**：轉檔、無損剪輯、依目標容量壓縮影片與動圖、連接多支影片、影片與多段音訊合成
- **批次下載穩定性**：自動重試、失敗清單重新下載、下載間隔預防限流、漏抓排查
- **匯出 Excel**：影片清單匯出（需要 openpyxl）
- **拖曳檔案**：需要選用套件 tkinterdnd2
- **設定記憶**：Cookies 來源、輸出格式、儲存目錄等自動記住

完整說明請看 [docs/使用說明.txt](docs/使用說明.txt)。

## 截圖

（之後補上）

## 安裝

### exe 版（不需要安裝 Python）

到 [Releases](../../releases) 下載 `yt-dlp_easydownloader-vYYYYMMDD.exe`，並用同頁附的 `SHA256SUMS.txt` 核對檔案。放在任一資料夾後直接執行，檔名可以自行改成 `yt-dlp_快速下載器.exe`。

核對方式（PowerShell）：

```
Get-FileHash .\yt-dlp_easydownloader-v20261126.exe -Algorithm SHA256
```

PyInstaller 打包的 exe 偶爾會被防毒軟體誤判。若有疑慮，可核對 SHA256，或改用 Python 版、自行打包。

### Python 版

需要 Python 3.10 以上，並含 tkinter（安裝 Python 時勾選 "tcl/tk and IDLE"）。

```
pip install -r requirements.txt
python yt-dlp_easydownloader.py
```

`tkinterdnd2` 為選用套件，沒有安裝時只是不能拖曳檔案。

### 自行打包 exe

在 Windows 上雙擊 `build.bat`，選擇 [1] 即可用 PyInstaller 打包成單一 exe。

## 外部程式（自動下載）

本程式需要以下程式，放在主程式同一資料夾。缺少時程式會提示並自動下載，不需要手動準備：

| 程式 | 用途 | 來源 |
|---|---|---|
| yt-dlp.exe | 下載核心 | https://github.com/yt-dlp/yt-dlp/releases |
| ffmpeg.exe、ffprobe.exe | 合併、轉檔、剪輯、壓縮、讀取媒體資訊 | https://github.com/BtbN/FFmpeg-Builds/releases |
| deno.exe | 解決 YouTube JS 驗證 | https://github.com/denoland/deno/releases |

下載時優先連 GitHub 官方，失敗才改用加速鏡像，並以官方公布的 SHA-256 驗證。這些程式不包含在本 repo 中（ffmpeg 為 GPL 授權）。

## 測試

```
python tests_easydownloader.py
```

不需要網路，也不會開啟視窗，但需要 tkinter。

## 免責聲明

本工具僅供下載自己有權保存的內容（例如個人備份）。請遵守 YouTube 服務條款與各地著作權法規；使用者需自行承擔使用責任。本工具不破解任何 DRM。cookies 檔案含有帳號登入資訊，請勿分享給他人。

## 關於開發

本程式在開發過程中使用 AI（Perplexity AI、Claude）協助撰寫與修改程式碼。

## 授權

[MIT License](LICENSE) © 2026 神ノもの

本程式呼叫的外部程式各有其授權：yt-dlp（Unlicense）、FFmpeg（本程式下載的 BtbN 版本為 GPL）、Deno（MIT）。
