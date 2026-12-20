#!/usr/bin/env bash
# One command for the full q = 7 build on a fresh machine.
#
#   bash tools/q7/run.sh --jobs N
#
# N is the number of Lean processes to run at once, for the build and
# for the kernel replay.  Size the machine from memory, not from the
# CPU count alone.  The largest module peaked at about 3.4 GiB, so
# two jobs want at least 8 GiB of RAM and more jobs want more.  The
# generated sources take 1.8 GB and the built files about 2.4 GB, so
# keep at least 10 GB of disk free.  Elan must be installed first;
# the script uses it to fetch Lean 4.19.0 exactly.
#
# Steps: Lean 4.19.0 via elan, restore the certificate, generate the
# q = 7 tree (skipped only if the tree on disk hashes to the sha256
# recorded in lean/timings.csv), build Toroidal.Main7 with
# tools/gen/build.py --jobs N, print maxMin7's statement and axioms,
# then replay every built module through the kernel in parallel, one
# process per module, importing that module's imports and replaying
# only its own declarations (tools/q7/replay.py).
#
# Safe to rerun after an interruption at any step: restore checks its
# sha256, generation stages and installs only a count-checked tree,
# the build skips fresh oleans, and replay markers record checker +
# olean sha256s, so a checker-policy change rechecks everything.
# The full q = 7 run is not in CI (38.5 CPU-hours; Main7 is outside
# the default Lake target by design); this script is the documented
# fresh-machine path, and CI runs the fast replay-checker tests.
# Everything is logged to lean/q7-run-<date>.log.
set -euo pipefail
cd "$(dirname "$0")/../.."

JOBS=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --jobs) JOBS="$2"; shift 2 ;;
    --jobs=*) JOBS="${1#--jobs=}"; shift ;;
    -h|--help) sed -n '2,24p' "$0"; exit 0 ;;
    [0-9]*) JOBS="$1"; shift ;;
    *) echo "unknown argument: $1 (usage: bash tools/q7/run.sh --jobs N)" >&2; exit 2 ;;
  esac
done
[[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || { echo "usage: bash tools/q7/run.sh --jobs N" >&2; exit 2; }

DATE="$(date +%F)"
LOG="lean/q7-run-$DATE.log"
BUILD_DIR="${Q7_BUILD_DIR:-.q7-build}"
exec > >(tee -a "$LOG") 2>&1
echo "=== q7 run $(date -Is) jobs=$JOBS build_dir=$BUILD_DIR host=$(hostname)"
df -h . | tail -1; free -h 2>/dev/null | head -2 || true

# Lean 4.19.0 exactly, via elan.
export PATH="$HOME/.elan/bin:$PATH"
command -v elan >/dev/null || { echo "elan not found; install it from https://github.com/leanprover/elan first" >&2; exit 1; }
export ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0"
if ! elan toolchain list | grep -q "leanprover/lean4:v4.19.0"; then
  elan toolchain install leanprover/lean4:v4.19.0
fi
test "$(cat lean-toolchain)" = leanprover/lean4:v4.19.0
lean --version | grep -F 'version 4.19.0,'
command -v python3 >/dev/null || { echo "python3 not found" >&2; exit 1; }
command -v zstd >/dev/null || { echo "zstd not found; install zstd first (evidence/restore.sh needs it)" >&2; exit 1; }

echo "=== restore certificate"
bash evidence/restore.sh

echo "=== generate q = 7 (skipped only on a matching recorded sha256)"
python3 - <<'PY'
import csv, subprocess, sys
from pathlib import Path
sys.path.insert(0, "tools/gen")
from generate import tree_digest
gen = Path("Toroidal/Gen")
recorded = next((r["sha256"] for r in csv.DictReader(open("lean/timings.csv"))
                 if r["stage"] == "q7-generated" and r["sha256"]), None)
def current():
    paths = sorted((gen / "Q7").rglob("*.lean")) + [gen / "Q7.lean"]
    return tree_digest(gen, paths)[0] if (gen / "Q7.lean").exists() else None
have = current()
if recorded and have == recorded:
    print(f"generated tree already matches recorded sha256 {recorded}")
else:
    subprocess.run([sys.executable, "tools/gen/generate.py", "7"], check=True)
    have = current()
    print(f"generated tree sha256 {have}")
    if recorded and have != recorded:
        sys.exit(f"generated sha256 {have} != recorded {recorded}; stopping")
PY

echo "=== build Toroidal.Main7, $JOBS job(s)"
python3 tools/gen/build.py --build-dir "$BUILD_DIR" --jobs "$JOBS" \
  --csv "lean/q7-build-$DATE.csv" Toroidal.Main7

echo "=== maxMin7 statement and axioms"
AXIOM_OUT="$(LEAN_PATH="$(cd "$BUILD_DIR" && pwd)" lean --root=. tools/q7/Axioms.lean)"
echo "$AXIOM_OUT"
grep -qxF "Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12" <<<"$AXIOM_OUT" \
  || { echo "unexpected maxMin7 statement; stopping" >&2; exit 1; }
grep -qxF "'Toroidal.maxMin7' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$AXIOM_OUT" \
  || { echo "unexpected maxMin7 axioms; stopping" >&2; exit 1; }
MODULES="$(find "$BUILD_DIR" -name '*.olean' | wc -l | tr -d ' ')"
echo "built modules: $MODULES (expected 19380)"
test "$MODULES" = 19380 \
  || { echo "module count $MODULES != 19380; stopping" >&2; exit 1; }

echo "=== kernel replay, every module, $JOBS job(s)"
python3 tools/q7/replay.py --build-dir "$BUILD_DIR" --jobs "$JOBS"

echo "=== q7 run complete $(date -Is)"
