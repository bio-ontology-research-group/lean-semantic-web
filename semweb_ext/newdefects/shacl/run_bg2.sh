#!/bin/bash
export DATA=$DATA; cd $DATA/owl2verify-semweb/semweb_ext/newdefects/shacl
export TMPDIR=$DATA/semweb-audit-scratch/newdefects/shacl/tmp
./run_shsh.sh loop-shapes.ttl control-bad-path.ttl msg-shapes.ttl > shsh-out.txt 2>&1
W=$DATA/semweb-audit-scratch/shacl/wild
for t in pre pre4; do echo "##### pySHACL $t" ; timeout 100 $W/py/v/bin/pyshacl -s $t-shapes.ttl -df turtle -sf turtle -f turtle $t-data.ttl 2>&1 | grep -v "^$" | head -60; done > pre-pyshacl-out.txt 2>&1
echo done > bg2-done.txt
