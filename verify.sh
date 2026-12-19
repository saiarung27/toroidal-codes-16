#!/usr/bin/env bash
set -euo pipefail
# Scope: older formal/ lower bounds plus both C++ certificate checkers.
# This script does NOT check Toroidal.maxMin7 or Toroidal.maxMin8.
# For those use: lake build   (q=3..6,8)
#                bash tools/q7/run.sh --jobs 2   (q=7, long)
echo "verify.sh: C++ cross-check and formal/ lower bounds only; maxMin7/maxMin8 not checked here"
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
