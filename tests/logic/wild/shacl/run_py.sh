#!/bin/bash
W=$DATA/semweb-audit-scratch/shacl/wild; C=$DATA/semweb-audit-scratch/shacl/wild/cases
while read n s d; do echo "=== $n"; timeout 120 $W/py/v/bin/pyshacl -s $C/$s -df turtle -sf turtle $C/$d 2>&1 | grep -v "^$" | head -25; done < $DATA/owl2verify-semweb/tests/logic/wild/shacl/tests.txt
