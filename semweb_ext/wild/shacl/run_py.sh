#!/bin/bash
W=/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild; C=/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases
while read n s d; do echo "=== $n"; timeout 120 $W/py/v/bin/pyshacl -s $C/$s -df turtle -sf turtle $C/$d 2>&1 | grep -v "^$" | head -25; done < /mnt/data2/leechuck/owl2verify-semweb/semweb_ext/wild/shacl/tests.txt
