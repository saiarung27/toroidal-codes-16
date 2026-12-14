#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.19.0,'
for f in Witness Rules; do
  lean -DwarningAsError=true "$f.lean"
done
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for row in '7 12 13' '8 19 20'; do
  read -r q d bad <<<"$row"
  sed "s/Attains c$q $d/Attains c$q $bad/" Witness.lean > "$t/Mutation.lean"
  if lean "$t/Mutation.lean" > "$t/out" 2>&1; then exit 1; fi
  grep -Eq 'decide|false' "$t/out"
  echo "PASS Lean rejected minimum $bad for c$q"
done
