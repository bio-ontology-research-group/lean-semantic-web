#!/bin/bash
# usage: scan.sh version listfile  (QL profile summary for each ontology)
D=$DATA/semweb-audit-scratch/newdefects/owl-profiles
CP="$D/deps/$1/lib/*"
java -Xmx2g --add-opens java.base/java.lang=ALL-UNNAMED -cp "$CP:$D/cls/$1" PCS $(cat $2) 2>&1 | grep -v "^SLF4J\|WARN\|log4j"
