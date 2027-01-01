#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CORE_SRC="$HERE/../theia-core/src"
COMM_SRC="$HERE/src"
if [ -d "$CORE_SRC" ]; then
  export PYTHONPATH="${CORE_SRC}:${COMM_SRC}${PYTHONPATH:+:$PYTHONPATH}"
else
  export PYTHONPATH="${COMM_SRC}${PYTHONPATH:+:$PYTHONPATH}"
fi
echo "Launching THEIA Studio with theia-communities Observatory..."
exec python3 -B -O -X utf8 -m theia_dynamics studio "$@"
