#!/bin/bash
# Exhaustive run over all k for one group, two parallel parts per k.
# Usage: ./run_full.sh GROUP   (writes logs/GROUP.log)
g=$1; n=$(head -1 $g.grp); out=logs/$g.log; : > $out
for k in $(seq 1 $n); do
  ./snev $g.grp $k 0 2 > logs/.$g.$k.p0 &
  ./snev $g.grp $k 1 2 > logs/.$g.$k.p1 &
  wait
  cat logs/.$g.$k.p0 >> $out; grep '^part' logs/.$g.$k.p1 >> $out; grep '^FAIL' logs/.$g.$k.p1 >> $out
  rm -f logs/.$g.$k.p0 logs/.$g.$k.p1
done
echo DONE >> $out
