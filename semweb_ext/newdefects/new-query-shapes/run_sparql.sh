#!/bin/bash
# usage: run_sparql.sh NQSX-n   (runs all four engines over cases/NQSX-n, writes outputs/NQSX-n.<tool>.txt)
DATA=<data>
W=$DATA/semweb-audit-scratch/newdefects/sparql-query
JENA=$DATA/semweb-audit-scratch/sparql-query/wild/jena/apache-jena-6.3.0
RDF4J=$W/rdf4j/eclipse-rdf4j-5.3.2
NODE22=$DATA/semweb-audit-scratch/sparql-query/wild/nodebin/node_modules/node/bin/node
R=$DATA/owl2verify-semweb/semweb_ext/newdefects/sparql-query/runners
here=$DATA/owl2verify-semweb/semweb_ext/newdefects/new-query-shapes
id=$1; C=$here/cases/$id; O=$here/outputs
cd $W/runners
java -Xmx1g -cp ".:$JENA/lib/*" RunJena $C > $O/$id.jena.txt 2>&1
java -Xmx1g -cp ".:$RDF4J/lib/*" RunRdf4j $C 2>&1 | grep -E '^[a-zA-Z0-9_.-]+\.r[qu]: ' > $O/$id.rdf4j.txt
$W/venv/bin/python -I $R/run_py.py rdflib $C > $O/$id.rdflib.txt 2>&1
$W/venv/bin/python -I $R/run_py.py oxigraph $C > $O/$id.oxigraph.txt 2>&1
cd $W/comunica && $NODE22 run.mjs $C > $O/$id.comunica.txt 2>&1
