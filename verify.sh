#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 scripts/check_sources.py
python3 verify.py
python3 verify.py --self-test
python3 gate0/check.py

(
  cd lean
  lean --version
  lake exe cache get
  rm -rf .lake/build
  lake build Fold261 Third
  for module in Fold261 Third; do
    lake env leanchecker "$module"
    echo "PASS kernel replay $module"
  done
  python3 ../scripts/audit.py
)
sha256sum --quiet -c SHA256SUMS
echo "PASS v0.2.0"
