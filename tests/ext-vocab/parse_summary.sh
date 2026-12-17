#!/bin/bash
# usage: parse_summary.sh file... ; one line per parser per file
S=$DATA/semweb-audit-scratch
W=$S/newdefects/ext-vocab
export TMPDIR=$W JVM_ARGS="-Xmx1g"
JENA=$S/sparql-query/wild/jena/apache-jena-6.3.0/bin
CP="$W/rio:$S/newdefects/sparql-query/rdf4j/eclipse-rdf4j-5.3.2/lib/*"
D=$(cd $(dirname $0); pwd)
for f in "$@"; do
  syn=turtle; [[ $f == *.trig ]] && syn=trig
  j=$($JENA/riot --syntax=$syn --validate "$f" 2>&1 | grep -E "ERROR|WARN" | head -2 | sed 's/^[0-9:]* //' | tr '\n' ' ')
  [ -z "$j" ] && j="OK"
  r=$($W/venv/bin/python -I $D/rdflib_check.py "$f" 2>&1 | head -1 | cut -c1-160)
  q=$(java -Xmx1g -cp "$CP" RioCheck noverify "$f" 2>&1 | grep -v "SLF4J\| DEBUG " | head -1 | cut -c1-200)
  echo "$(basename $f) | Jena: $j | $r | RDF4J: $q"
done
