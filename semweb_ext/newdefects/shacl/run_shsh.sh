#!/bin/bash
# SHACL-SHACL (Appendix C, extracted from the specification) applied to shapes graphs given as arguments
export DATA=${DATA:?set DATA}; X=$DATA/owl2verify-semweb/semweb_ext/newdefects/shacl; W=$DATA/semweb-audit-scratch/shacl/wild; N=$DATA/semweb-audit-scratch/newdefects/shacl
export JAVA_TOOL_OPTIONS= JVM_ARGS="-Xmx2g -Xss4m"
for f in "$@"; do echo "=============== data=$f"
echo "##### pySHACL"; timeout 100 $W/py/v/bin/pyshacl -s $X/shacl-shacl.ttl -df turtle -sf turtle $X/$f 2>&1 | grep -v "^$" | head -8 | cut -c1-200
echo "##### Jena"; timeout 100 $W/jars/jena/apache-jena-6.3.0/bin/shacl validate --shapes $X/shacl-shacl.ttl --data $X/$f 2>&1 | grep -v "^$" | grep -i "conforms\|focusNode\|Exception\|rror" | head -8
echo "##### TopBraid"; timeout 100 java -Xmx2g -Xss4m -cp "$N/cls:$W/jars/tb/lib/*" TB2 $X/shacl-shacl.ttl $X/$f 2>&1 | grep -i "conforms\|focusNode\|ERROR" | head -8
echo "##### rdf-validate-shacl 0.7.0"; (cd $W/js && timeout 100 node shsh_nd.mjs $X/shacl-shacl.ttl $X/$f 2>&1 | head -6)
done
