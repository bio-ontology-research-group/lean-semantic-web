#!/bin/bash
W=$DATA/semweb-audit-scratch/shacl/wild; C=$DATA/semweb-audit-scratch/shacl/wild/cases
export JAVA_TOOL_OPTIONS=
while read n s d; do echo "=== $n"
 echo "-- TopBraid"; timeout 120 java -Xmx2g -Xss4m -cp "$W/cls:$W/jars/tb/lib/*" TB $C/$s $C/$d 2>&1 | grep -v -E "^SLF4J|WARN" | cut -c1-300 | head -8
 echo "-- RDF4J"; timeout 120 java -Xmx2g -Xss4m -cp "$W/cls:$W/jars/r4/lib/*" R4 $C/$s $C/$d 2>&1 | grep -v -E "^SLF4J" | cut -c1-300 | head -8
done < $DATA/owl2verify-semweb/tests/logic/wild/shacl/tests.txt
