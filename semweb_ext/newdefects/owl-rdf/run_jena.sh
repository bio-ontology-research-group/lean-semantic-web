#!/bin/sh
# usage: run_jena.sh file reasoner "s p o"...   ($DATA = $DATA)
J=$DATA/semweb-audit-scratch/rdf-semantics/wild/jena/apache-jena-5.2.0/lib
exec java -Xmx2g -cp "$DATA/semweb-audit-scratch/newdefects/owl-rdf/java:$J/*" JenaProbe "$@" 2>&1 | grep -v -i "log4j\|SLF4J"
