#!/bin/bash
W=/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild; C=/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases
export JVM_ARGS="-Xmx2g -Xss4m"
while read n s d; do echo "=== $n"; timeout 120 $W/jars/jena/apache-jena-6.3.0/bin/shacl validate --shapes $C/$s --data $C/$d 2>&1 | grep -v "^$" | head -30; done < /mnt/data2/leechuck/owl2verify-semweb/semweb_ext/wild/shacl/tests.txt
