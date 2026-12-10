#!/bin/bash
# usage: run_all_parsers.sh nt|nq|ttl file...   (DATA = scratch root; set DATA before)
DATA=${DATA:-$DATA/semweb-audit-scratch}
D=$(cd "$(dirname "$0")/.." && pwd)
W=$DATA/rdf-model/wild; N=$DATA/newdefects/rdf-syntax
fmt=$1; shift
export TMPDIR=$N/work JAVA_TOOL_OPTIONS=-Xmx1g
case $fmt in nt) rl=nt; n3=N-Triples; jf=ntriples; rp=ntriples;; nq) rl=nquads; n3=N-Quads; jf=nquads; rp=nquads;; ttl) rl=turtle; n3=Turtle; jf=turtle; rp=turtle;; esac
echo "## rdflib $($W/venv/bin/python -c 'import rdflib;print(rdflib.__version__)') (format=$rl)"; $W/venv/bin/python -I $D/scripts/run_rdflib.py $rl "$@"
echo "## pyoxigraph 0.5.14"; $W/venv/bin/python -I $D/scripts/run_oxi.py $fmt "$@"
echo "## N3.js 2.13.12 ($n3)"; (cd $W/js && node _nd_run_n3.mjs $n3 "$@")
if [ $fmt != nq ]; then echo "## RDF4J Rio 5.1.4"; java -cp "$N/work:$W/rdf4j/lib/*" Rio4 $fmt "$@" 2>&1 | grep -v SLF4J; fi
for v in 6.3.0 5.2.0; do echo "## Jena riot $v"; for f in "$@"; do echo "$(basename $f)"; $W/jena/ex/apache-jena-$v/bin/riot --syntax=$jf --output=$([ $fmt = nq ] && echo nquads || echo ntriples) $f 2>&1 | grep -v -i "^SLF4J\|Picked up" | sed 's/^/    /' | cut -c1-200; done; done
echo "## rapper 2.0.16 ($rp)"; for f in "$@"; do echo "$(basename $f)"; rapper -q -i $rp -o ntriples $f 2>&1 | sed 's/^/    /' | sed "s#file://[^ ]*/##" | cut -c1-200; done
