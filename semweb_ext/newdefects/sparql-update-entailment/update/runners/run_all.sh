#!/bin/bash
# usage: run_all.sh <case-base> (cases/<base>.trig or "-" if absent, cases/<base>.ru)
D=$DATA/semweb-audit-scratch; N=$D/newdefects/sparql-update-entailment
J=$D/sparql-query/wild/jena/apache-jena-6.3.0; R4=$D/sparql-query/wild/rdf4j/eclipse-rdf4j-5.3.2
PY=$D/sparql-entailment/wild/venv/bin/python
C=$(dirname "$0")/../cases; b=$1; data=$C/$b.trig; [ -f $data ] || data=-; upd=$C/$b.ru
for m in map txnmem tdb2; do echo "== jena-$m"; java -Xmx1g -cp "$N/jenaout:$J/lib/*" RunJena $m $data $upd 2>&1 | grep -v -E "SLF4J|WARN|DEBUG"; done
echo "== rdf4j"; java -Xmx1g -cp "$N/rdf4jout:$R4/lib/*" RunRdf4j $data $upd 2>&1 | grep -v -E "SLF4J|WARN|DEBUG"
for t in rdflib oxigraph; do echo "== $t"; $PY -W ignore -I $(dirname "$0")/run_py.py $t $data $upd 2>&1; done
