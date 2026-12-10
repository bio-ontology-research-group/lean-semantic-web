#!/bin/bash
export DATA=${DATA:?set DATA}; cd $DATA/owl2verify-semweb/semweb_ext/newdefects/shacl
export TMPDIR=$DATA/semweb-audit-scratch/newdefects/shacl/tmp
for t in "$@"; do ./run_all.sh $PWD/$t-shapes.ttl $PWD/$t-data.ttl > $t-out.txt 2>&1; done
echo done > bg-done-$$.txt
