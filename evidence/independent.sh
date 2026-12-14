#!/bin/sh
set -eu
cd "$(dirname "$0")"
bash restore.sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror peel.cpp -o peel
for f in 3-4-3 4-4-5 5-4-7 6-4-13 4-2-5 5-2-6 6-2-10 7-2-11 8-2-18 7-4-13 8-4-20;do
 ./peel $(echo "$f"|tr '-' ' ') "$f.proof"
done
