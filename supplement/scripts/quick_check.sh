#!/bin/bash
# Quick reproduction (a few minutes): rebuild snev, rerun a sample of the
# computations and compare the counts with the stored logs.
set -e
cd "$(dirname "$0")/.."
gcc -O3 -march=native -o snev snev.c
fail=0
cmp_run () {  # group k  -> compare "checked" and "fails" with stored log (sum over parts)
  local g=$1 k=$2 log=$3
  local new=$(./snev $g $k | awk '/^part/{for(i=1;i<=NF;i++){if($i~/^checked=/){split($i,a,"=");c+=a[2]} if($i~/^fails=/){split($i,b,"=");f+=b[2]}}} END{print c, f}')
  local old=$(awk -v k=$k '/^n=/{split($2,a,"=");cur=a[2]} /^part/ && cur==k {for(i=1;i<=NF;i++){if($i~/^checked=/){split($i,x,"=");c+=x[2]} if($i~/^fails=/){split($i,y,"=");f+=y[2]}}} END{print c, f}' $log)
  if [ "$new" == "$old" ]; then echo "OK   $g k=$k checked,fails = $new"; else echo "DIFF $g k=$k new=$new old=$old"; fail=1; fi
}
for k in $(seq 1 21); do cmp_run G21.grp $k logs/G21.log; done
for k in 4 8 22 25; do cmp_run G27a.grp $k logs/G27a.log; done
for k in 5 7 23; do cmp_run G27b.grp $k logs/G27b.log; done
for f in logs/partial/SG_39_1.log; do cmp_run gapgrp/SG_39_1.grp 4 $f; cmp_run gapgrp/SG_39_1.grp 36 $f; done
python3 k3_lemma.py
gcc -O3 -o k4_quadrangle k4_quadrangle.c && ./k4_quadrangle | tail -1
gcc -O3 -o k4_unionfind k4_unionfind.c && ./k4_unionfind 4
cp tables.tex /tmp/tables.stored.tex && python3 make_tables.py > /dev/null && \
  (cmp -s tables.tex /tmp/tables.stored.tex && echo "OK   tables.tex regenerated identically from the logs" || { echo "DIFF tables.tex"; fail=1; })
for g in Z4 Z2xZ2 S3 Z6 Z8 D8 Q8 Z2xZ4 'Z2^3'; do python3 crosscheck.py "$g" | tail -1; done
[ $fail -eq 0 ] && echo "QUICK CHECK PASSED" || echo "QUICK CHECK FOUND DIFFERENCES"
