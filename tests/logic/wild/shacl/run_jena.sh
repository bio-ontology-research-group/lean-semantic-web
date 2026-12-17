#!/bin/bash
W=$DATA/semweb-audit-scratch/shacl/wild; C=$DATA/semweb-audit-scratch/shacl/wild/cases
export JVM_ARGS="-Xmx2g -Xss4m"
while read n s d; do echo "=== $n"; timeout 120 $W/jars/jena/apache-jena-6.3.0/bin/shacl validate --shapes $C/$s --data $C/$d 2>&1 | grep -v "^$" | head -30; done < $DATA/owl2verify-semweb/tests/logic/wild/shacl/tests.txt
