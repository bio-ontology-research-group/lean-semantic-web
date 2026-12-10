#!/bin/bash
W=/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild; C=$W/cases; export JAVA_TOOL_OPTIONS=
while read n s d; do echo "=== $n"; timeout 120 java -Xmx2g -Xss4m -jar $W/jars/corese/corese-command-4.6.2-standalone.jar validate -i $C/$d -s $C/$s 2>&1 | grep -v -E "^Picked|^$|^SLF4J" | cut -c1-200 | head -${LINES_MAX:-14}; done < /mnt/data2/leechuck/owl2verify-semweb/semweb_ext/wild/shacl/tests.txt
