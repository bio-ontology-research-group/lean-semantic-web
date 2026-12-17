#!/bin/bash
# usage: http_all.sh PORT   (local test server started by scripts/ctserver.py; no outside network)
S=$DATA/semweb-audit-scratch; W=$S/rdf-model/wild; WK=$S/retest/b6; P=$1
for k in nocharset charset; do for f in ascii.ttl nonascii.ttl; do
 u=http://127.0.0.1:$P/$k/$f
 echo "### /$k/$f"; curl -s -D - -o /dev/null $u | grep -i "^content-type" | sed 's/^/header: /'
 echo "-- rdflib"; $W/venv/bin/python -I $WK/scripts/http_rdflib.py $u 2>&1 | sed "s/:$P//"
 echo "-- Jena riot 6.3.0"; $W/jena/ex/apache-jena-6.3.0/bin/riot --output=ntriples $u 2>&1 | grep -v "SLF4J\|Picked"| head -3
 echo "-- Jena riot 5.2.0"; $W/jena/ex/apache-jena-5.2.0/bin/riot --output=ntriples $u 2>&1 | grep -v "SLF4J\|Picked"| head -3
 echo "-- rapper 2.0.16"; rapper -q -i turtle -o ntriples $u 2>&1
done; done
