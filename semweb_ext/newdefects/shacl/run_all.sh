#!/bin/bash
# usage: run_all.sh shapes.ttl data.ttl   (engines: pySHACL, Jena, TopBraid, Corese)
W=$DATA/semweb-audit-scratch/shacl/wild; N=$DATA/semweb-audit-scratch/newdefects/shacl; X=$DATA/owl2verify-semweb/semweb_ext/newdefects/shacl
export JAVA_TOOL_OPTIONS= JVM_ARGS="-Xmx2g -Xss4m"
s=$1; d=$2
echo "##### pySHACL"; timeout 120 $W/py/v/bin/pyshacl -s $s -df turtle -sf turtle -f turtle $d 2>&1 | grep -v "^$" | head -${MAXL:-60}
echo "##### Jena"; timeout 120 $W/jars/jena/apache-jena-6.3.0/bin/shacl validate --shapes $s --data $d 2>&1 | grep -v "^$" | head -${MAXL:-60}
echo "##### TopBraid"; timeout 120 java -Xmx2g -Xss4m -cp "$N/cls:$W/jars/tb/lib/*" TB2 $s $d 2>&1 | grep -v -E "^SLF4J|WARN|^$" | head -${MAXL:-60}
echo "##### Corese"; timeout 120 java -Xmx2g -Xss4m -jar $W/jars/corese/corese-command-4.6.2-standalone.jar validate -i $d -s $s 2>&1 | grep -v -E "^Picked|^$|^SLF4J" | head -${MAXL:-60}
