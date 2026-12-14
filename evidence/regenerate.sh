#!/bin/bash
set -eu
cd "$(dirname "$0")"
bash restore.sh
mkdir generated
cp search.cpp simple.cpp pack.py cal.sh cal.py witness.py generated/
cd generated
g++ -std=c++17 -fopenmp -O3 -march=native search.cpp -o search
bash cal.sh
python3 cal.py
export OMP_NUM_THREADS=4
for args in "7 4 13" "8 4 20"; do
 set -- $args
 dir=$1-$2-$3
 mkdir "$dir"
 ./search "$@" "$dir" > "$dir.out" 2>"$dir.log"
done
python3 pack.py $(grep -l '^NO' *.out | sed 's/\.out$//')
for f in ../*.proof;do cmp "$f" "${f##*/}";done
echo 'All proofs regenerated identically'
