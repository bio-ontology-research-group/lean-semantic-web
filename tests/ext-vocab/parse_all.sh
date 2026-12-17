#!/bin/bash
# usage: parse_all.sh file... ; runs Jena riot, rdflib, RDF4J Rio on each file
S=$DATA/semweb-audit-scratch
W=$S/newdefects/ext-vocab
export TMPDIR=$W JVM_ARGS="-Xmx1g"
JENA=$S/sparql-query/wild/jena/apache-jena-6.3.0/bin
CP="$W/rio:$S/newdefects/sparql-query/rdf4j/eclipse-rdf4j-5.3.2/lib/*"
for f in "$@"; do
  echo "=== $f"
  echo "--- Jena riot 6.3.0 --validate"
  $JENA/riot --validate "$f" 2>&1 | sed 's/^/   /' | head -8; echo "   exit=${PIPESTATUS[0]}"
  echo "--- rdflib"
  $W/venv/bin/python -I $(dirname $0)/rdflib_check.py "$f" 2>&1 | sed 's/^/   /' | head -8
  echo "--- RDF4J Rio 5.3.2 (default, then verify datatype values)"
  java -Xmx1g -cp "$CP" RioCheck noverify "$f" 2>&1 | grep -v "SLF4J\| DEBUG " | sed 's/^/   /'
  java -Xmx1g -cp "$CP" RioCheck verify "$f" 2>&1 | grep -v "SLF4J\| DEBUG " | sed 's/^/   /'
done
