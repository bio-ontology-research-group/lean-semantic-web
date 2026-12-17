#!/bin/bash
# usage: run_rdfxml.sh ID file...   (needs DATA; writes outputs/ID.<tool>.txt)
DATA=${DATA:-<scratch>}; D=$(cd "$(dirname "$0")/.." && pwd); W=$DATA/rdf-model/wild
id=$1; shift; cd $D/cases
for f in "$@"; do echo "== $f"; $W/venv/bin/python -I $D/scripts/oxi_xml.py $f; done > $D/outputs/$id.pyoxigraph.txt 2>&1
for f in "$@"; do echo "== $f"; $W/jena/ex/apache-jena-6.3.0/bin/riot --syntax=rdfxml --output=ntriples $f 2>&1 | grep -v SLF4J; echo "exit ${PIPESTATUS[0]}"; done > $D/outputs/$id.jena.txt 2>&1
for f in "$@"; do echo "== $f"; $DATA/newdefects/data-web/venv/bin/python -I $D/scripts/rdflib_xml.py $f; done > $D/outputs/$id.rdflib.txt 2>&1
for f in "$@"; do echo "== $f"; rapper -q -i rdfxml -o ntriples $f 2>&1 | sed "s#file://[^ ]*/##"; done > $D/outputs/$id.rapper.txt 2>&1
