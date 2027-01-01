@echo off
setlocal
set "HERE=%~dp0"
if "%HERE:~-1%"=="\" set "HERE=%HERE:~0,-1%"
set "CORE_SRC=%HERE%\..\theia-core\src"
set "COMM_SRC=%HERE%\src"
if exist "%CORE_SRC%" (
    set "PYTHONPATH=%CORE_SRC%;%COMM_SRC%;%PYTHONPATH%"
) else (
    set "PYTHONPATH=%COMM_SRC%;%PYTHONPATH%"
)
echo Launching THEIA Studio with theia-communities Observatory...
python -B -O -X utf8 -m theia_dynamics studio %*
endlocal
