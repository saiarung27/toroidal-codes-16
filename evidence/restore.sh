#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ! -e 7-4-13.proof ]]; then
  tmp=$(mktemp)
  trap 'rm -f "$tmp"' EXIT
  zstd -qdc 7-4-13.proof.zst > "$tmp"
  echo "df30ff3a599a056899f2e47f61e4c116b7f45f5158da0fab7267b1e57ceb5f7d  $tmp" | sha256sum -c -
  mv "$tmp" 7-4-13.proof
fi
