#!/bin/bash
W=$DATA/semweb-audit-scratch/shacl/wild; C=$W/cases; export JAVA_TOOL_OPTIONS=
while read n s d; do echo "=== $n"; timeout 120 java -Xmx2g -Xss4m -jar $W/jars/corese/corese-command-4.6.2-standalone.jar validate -i $C/$d -s $C/$s 2>&1 | grep -v -E "^Picked|^$|^SLF4J" | cut -c1-200 | head -${LINES_MAX:-14}; done < $DATA/owl2verify-semweb/tests/logic/wild/shacl/tests.txt
