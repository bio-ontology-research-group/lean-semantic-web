#!/bin/bash
# usage: DATA=<scratch root> run_all_xml.sh files...
DATA=${DATA:?set DATA}; W=$DATA/rdf-model/wild; N=$DATA/newdefects/rdf-more/work
D=$(cd "$(dirname "$0")" && pwd)
export TMPDIR=$N JAVA_TOOL_OPTIONS=-Xmx1g
echo "## rdflib $($W/venv/bin/python -c 'import rdflib;print(rdflib.__version__)')"; $W/venv/bin/python -I $D/run_rdflib_xml.py "$@"
echo "## pyoxigraph $($W/venv/bin/python -c 'import pyoxigraph;print(pyoxigraph.__version__)')"; $W/venv/bin/python -I $D/run_oxi_xml.py "$@"
echo "## RDF4J Rio (lib: rdf4j-rio-rdfxml $(ls $N/lib | grep -o 'rdf4j-rio-rdfxml-[0-9.]*[0-9]'))"; java -cp "$N:$N/lib/*:$W/rdf4j/lib/*" RioX "$@" 2>&1 | grep -v "SLF4J\|Picked up"
for v in 6.3.0 5.2.0; do echo "## Jena riot $v"; for f in "$@"; do echo "$(basename $f)"; $W/jena/ex/apache-jena-$v/bin/riot --base=http://base.example/doc --syntax=rdfxml --output=ntriples $f 2>&1 | grep -v -i "^SLF4J\|Picked up" | sed 's/^/    /' | cut -c1-220; done; done
echo "## rapper $(rapper --version)"; for f in "$@"; do echo "$(basename $f)"; rapper -q -i rdfxml -o ntriples $f http://base.example/doc 2>&1 | sed 's/^/    /' | cut -c1-220; done
