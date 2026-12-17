#!/bin/bash
# usage: parse_all.sh nt|nq|ttl|trig file...   (parsers: rdflib, pyoxigraph, N3.js, RDF4J Rio, Jena riot 6.3.0 and 5.2.0, rapper)
S=$DATA/semweb-audit-scratch; W=$S/rdf-model/wild; WK=$S/retest/b6; D=$WK/scripts
export TMPDIR=$WK/tmp JAVA_TOOL_OPTIONS=-Xmx1g
fmt=$1; shift
case $fmt in nt) rl=nt; n3=N-Triples; jf=ntriples; rp=ntriples;; nq) rl=nquads; n3=N-Quads; jf=nquads; rp=nquads;; ttl) rl=turtle; n3=Turtle; jf=turtle; rp=turtle;; trig) rl=trig; n3=TriG; jf=trig; rp=trig;; esac
echo "## rdflib"; $W/venv/bin/python -I $D/p_rdflib.py $rl "$@"
echo "## pyoxigraph"; $W/venv/bin/python -I $D/p_oxi.py $fmt "$@"
echo "## N3.js 2.13.12 ($n3)"; (cd $W/js && node $D/p_n3.mjs $n3 "$@")
echo "## RDF4J Rio 5.1.4"; java -cp "$WK/work:$W/rdf4j/lib/*" Rio5 $fmt "$@" 2>&1 | grep -v SLF4J
for v in 6.3.0 5.2.0; do echo "## Jena riot $v"; for f in "$@"; do echo "$(basename $f)"; $W/jena/ex/apache-jena-$v/bin/riot --syntax=$jf --output=nquads $f 2>&1 | grep -v -i "^SLF4J\|Picked up" | sed 's/^/    /' | cut -c1-220; done; done
echo "## rapper 2.0.16 ($rp)"; for f in "$@"; do echo "$(basename $f)"; rapper -q -i $rp -o ntriples $f 2>&1 | sed 's/^/    /' | sed "s#file://[^ ]*/##" | cut -c1-220; done
