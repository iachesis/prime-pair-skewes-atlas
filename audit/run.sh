#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p scratch evidence
python3 audit/reconcile.py levels >scratch/levels
gaps=({10..1000..2})
scratch/stream 10000000000 "${gaps[@]}" <scratch/levels >evidence/stream.csv 2>evidence/stream.log
python3 audit/window.py 10000000000 "${gaps[@]}" >evidence/window.csv 2>evidence/window.log
python3 audit/reconcile.py
