#!/bin/bash
# All groups of order 2..24 (GAP SmallGroups), all k.  Logs: logs/small/SG_n_i.log
mkdir -p logs/small
for f in $(ls gapgrp/SG_*.grp | sort -t_ -k2,2n -k3,3n); do
  b=$(basename $f .grp); n=$(echo $b | cut -d_ -f2)
  [ $n -gt 24 ] && continue
  out=logs/small/$b.log; : > $out
  for k in $(seq 1 $n); do
    NODELIMIT=1000000 ./snev $f $k 0 2 > $out.p0 & NODELIMIT=1000000 ./snev $f $k 1 2 > $out.p1 & wait
    cat $out.p0 >> $out; grep -v '^n=' $out.p1 >> $out; rm -f $out.p0 $out.p1
  done
  echo DONE >> $out
done
