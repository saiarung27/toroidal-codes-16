#!/bin/sh
set -eu
cd "$(dirname "$0")"
bash restore.sh
g++ -O3 -std=c++17 verify.cpp -o verify
env -u PYTHONOPTIMIZE python3 witness.py
env -u PYTHONOPTIMIZE python3 cal.py
for t in "3 4 3" "4 4 5" "5 4 7" "6 4 13" "4 2 5" "5 2 6" "6 2 10" "7 2 11" "8 2 18" "7 4 13" "8 4 20"; do
 set -- $t
 ./verify "$1" "$2" "$3" "$1-$2-$3.proof"
done
env -u PYTHONOPTIMIZE python3 negative.py
