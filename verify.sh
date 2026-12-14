#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
bash formal/check.sh
cd evidence
bash restore.sh
sha256sum --quiet -c SHA256SUMS
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
bash check.sh > "$scratch/run"
diff -u rerun.txt "$scratch/run"
cat "$scratch/run"
sh independent.sh > "$scratch/check"
diff -u second.log "$scratch/check"
cat "$scratch/check"
python3 omission.py > "$scratch/omit"
diff -u omissions.log "$scratch/omit"
cat "$scratch/omit"
