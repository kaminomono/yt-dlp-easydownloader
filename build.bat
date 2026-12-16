@echo off
setlocal EnableExtensions
cd /d "%~dp0"
title yt-dlp_easydownloader build

REM Usage:
REM   - Double-click: pick the source file from a menu (no editing needed).
REM   - Or drag a .py file onto this .bat to build it directly.
REM Builds yt-dlp_easydownloader*.py into a windowed (no console) single exe.
REM This file is saved in Big5 (ANSI, code page 950) so cmd.exe shows Chinese text
REM correctly on Traditional Chinese Windows. Do not run chcp 65001 and do not re-save as UTF-8.
REM If you edit it, save as ANSI/Big5 (Notepad: Save as > Encoding: ANSI).

set "SRC="
if not "%~1"=="" set "SRC=%~f1"
if defined SRC goto :check_src

:menu
set "AUTO="
REM Prefer the fixed-name main program; fall back to the newest yt-dlp_easydownloader*.py.
if exist "yt-dlp_easydownloader.py" set "AUTO=yt-dlp_easydownloader.py"
for /f "delims=" %%F in ('dir /b /a-d /o-d "yt-dlp_easydownloader*.py" 2^>nul') do call :chk "%%F"
echo.
echo 請選擇要打包的原始檔：
if defined AUTO echo   [1] 本資料夾內最新的主程式：%AUTO%
echo   [2] 開啟視窗選擇檔案
echo   [3] 從本資料夾的 .py 檔案清單中選擇
echo   [Q] 離開
choice /c 123Q /n /m "請輸入選項："
if errorlevel 4 exit /b 0
if errorlevel 3 goto :list
if errorlevel 2 goto :browse
if not defined AUTO goto :menu_none
set "SRC=%AUTO%"
goto :check_src

:menu_none
echo 本資料夾內找不到 yt-dlp_easydownloader*.py 主程式。
goto :menu

:chk
REM dir /o-d lists newest first; keep only the first match.
if defined AUTO exit /b 0
set "AUTO=%~1"
exit /b 0

:browse
set "PICK_DIR=%~dp0"
set "SRC="
for /f "usebackq delims=" %%F in (`powershell -NoProfile -STA -Command "Add-Type -AssemblyName System.Windows.Forms; $f = New-Object System.Windows.Forms.Form; $f.TopMost = $true; $d = New-Object System.Windows.Forms.OpenFileDialog; $d.InitialDirectory = $env:PICK_DIR; $d.Filter = 'Python 檔案 (*.py)|*.py'; $d.Title = '請選擇要打包的 .py 檔案'; if ($d.ShowDialog($f) -eq 'OK') { $d.FileName }"`) do set "SRC=%%F"
if defined SRC goto :check_src
echo 沒有選擇檔案。
goto :menu

:list
set "N=0"
for /f "delims=" %%F in ('dir /b /a-d /o-d "*.py" 2^>nul') do call :add "%%F"
if "%N%"=="0" goto :list_none
echo.
for /l %%K in (1,1,%N%) do call :show %%K
set "IDX="
set /p "IDX=請輸入編號，直接按 Enter 取消："
if not defined IDX goto :menu
echo %IDX%| findstr /r "^[1-9][0-9]*$" >nul || goto :menu
if %IDX% GTR %N% goto :menu
call set "SRC=%%ITEM%IDX%%%"
goto :check_src

:list_none
echo 本資料夾內沒有 .py 檔案。
goto :menu

:add
set /a N+=1
set "ITEM%N%=%~1"
exit /b 0

:show
call echo   [%~1] %%ITEM%~1%%
exit /b 0

:check_src
if not exist "%SRC%" goto :err_nofile
for %%A in ("%SRC%") do set "SRC=%%~fA"
for %%A in ("%SRC%") do set "SRC_NAME=%%~nxA"
for %%A in ("%SRC%") do set "SRC_EXT=%%~xA"
for %%A in ("%SRC%") do set "OUTDIR=%%~dpA"
if /i not "%SRC_EXT%"==".py" goto :err_ext

REM Same exe name for every version, so the shortcut and gui_settings.json next to it keep working.
set "EXE_NAME=yt-dlp_快速下載器"
REM --windowed: GUI program, no console window. openpyxl is imported inside try/except,
REM so PyInstaller may miss it; --hidden-import keeps "Export to Excel" working.
REM tkinterdnd2 provides drag-and-drop; --collect-all bundles its tkdnd library files.
set "PYI_FLAGS=--windowed --hidden-import openpyxl --collect-all tkinterdnd2"
set "DEPS=pyinstaller openpyxl tkinterdnd2"

:python
set "PY="
for %%C in (python py) do if not defined PY %%C --version >nul 2>nul && set "PY=%%C"
if not defined PY goto :err_python

set "VPY=.build_venv\Scripts\python.exe"
"%VPY%" --version >nul 2>nul
if errorlevel 1 call :make_venv
if errorlevel 1 goto :err_venv

REM The GUI needs tkinter; it must come with the installed Python (tcl/tk option).
"%VPY%" -c "import tkinter" >nul 2>nul
if errorlevel 1 goto :err_tk

echo.
echo 正在安裝打包所需的套件...
"%VPY%" -m pip install --upgrade %DEPS% && goto :build
echo [警告] 安裝失敗，改為不使用快取再試一次...
"%VPY%" -m pip install --no-cache-dir --upgrade %DEPS% || goto :err_pip

:build
echo.
echo 正在將 %SRC_NAME% 打包成 %EXE_NAME%.exe，第一次需要較長時間...
if exist ".build_tmp" rmdir /s /q ".build_tmp" >nul 2>&1
"%VPY%" -m PyInstaller --onefile %PYI_FLAGS% --name "%EXE_NAME%" --clean --noconfirm --distpath ".build_tmp\dist" --workpath ".build_tmp\work" --specpath ".build_tmp" "%SRC%"
if errorlevel 1 goto :err_build
if not exist ".build_tmp\dist\%EXE_NAME%.exe" goto :err_build
move /Y ".build_tmp\dist\%EXE_NAME%.exe" "%OUTDIR%%EXE_NAME%.exe" >nul
if errorlevel 1 goto :err_move
rmdir /s /q ".build_tmp" >nul 2>&1
if exist "%OUTDIR%__pycache__" rmdir /s /q "%OUTDIR%__pycache__" >nul 2>&1
echo.
echo 打包完成：%OUTDIR%%EXE_NAME%.exe
echo 執行時 exe 旁邊需要 yt-dlp.exe、ffmpeg.exe、ffprobe.exe、deno.exe，
echo 缺少時開啟程式即可依提示自動下載；使用者的電腦不需要安裝 Python。
goto :end

:make_venv
if exist ".build_venv" rmdir /s /q ".build_venv" >nul 2>&1
echo 正在建立打包用的虛擬環境，只有第一次需要...
%PY% -m venv ".build_venv"
if errorlevel 1 exit /b 1
"%VPY%" -m pip install --upgrade pip setuptools wheel >nul 2>&1
exit /b 0

:err_nofile
echo [錯誤] 找不到檔案：%SRC%
goto :fail
:err_ext
echo [錯誤] 這不是 .py 檔案：%SRC_NAME%
goto :fail
:err_python
echo [錯誤] 找不到 Python 3.10 以上的版本。
echo 請到 https://www.python.org/downloads/ 安裝，並勾選 "Add python.exe to PATH"。
goto :fail
:err_venv
echo [錯誤] 無法建立 .build_venv。請刪除該資料夾後再試一次。
goto :fail
:err_tk
echo [錯誤] 目前的 Python 沒有 tkinter，無法打包圖形介面程式。
echo 請重新執行 Python 安裝程式，選擇 Modify，勾選 "tcl/tk and IDLE" 後完成安裝，
echo 再刪除 .build_venv 資料夾並重新執行本檔案。
goto :fail
:err_pip
echo [錯誤] 套件安裝失敗，請檢查網路連線。
echo 如果錯誤訊息提到 Microsoft Visual C++，請安裝 "Desktop development with C++" 工作負載：
echo https://visualstudio.microsoft.com/visual-cpp-build-tools/
goto :fail
:err_build
echo [錯誤] PyInstaller 打包失敗，請往上捲動查看錯誤訊息。
goto :fail
:err_move
echo [錯誤] 無法寫入 %OUTDIR%%EXE_NAME%.exe。如果它正在執行，請先關閉再試一次。
goto :fail

:fail
echo.
echo 打包失敗。
pause
exit /b 1

:end
echo.
pause
