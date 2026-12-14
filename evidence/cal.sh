set -eo pipefail
export OMP_NUM_THREADS=4
for a in 342 444 546 64C 424 525 629 72A 82H; do
 q=${a:0:1}; l=${a:1:1}; d=$((36#${a:2})); for k in $d $((d+1)); do
 f=$q-$l-$k; mkdir -p $f; echo "$f"; ./search $q $l $k $f 2>$f.log |tee $f.out
 done
done
