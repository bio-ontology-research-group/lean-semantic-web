#!/bin/bash
D=$DATA/semweb-audit-scratch/newdefects/new-dol-geo
W=$DATA/semweb-audit-scratch/retest/b11
export TMPDIR=$W/tmp
f=$1; shift
echo "=== $f"; timeout 60 $D/runhets.sh -v2 "$@" $f < /dev/null 2>&1 | grep -v -i "magic\|string/\|search/" | sed "s#$D#\$DATA#g;s#$W#\$W#g"; echo "exit=${PIPESTATUS[0]}"
