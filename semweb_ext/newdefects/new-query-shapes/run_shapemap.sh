#!/bin/bash
# usage: run_shapemap.sh NQSX-n [shapemap-file-name]   engines: shex.js, rudof, PyShEx
DATA=<data>
X=$DATA/semweb-audit-scratch/newdefects/shex
here=$DATA/owl2verify-semweb/semweb_ext/newdefects/new-query-shapes
id=$1; sm=${2:-shapemap.txt}; C=$here/cases/$id; O=$here/outputs; tag=${3:-$id}
export PATH=$DATA/semweb-audit-scratch/sparql-query/wild/nodebin/node_modules/node/bin:$PATH
cd $C
node $X/npm/node_modules/.bin/shex-validate -x schema.shex -d data.ttl -m "$(cat $sm)" --human > $O/$tag.shexjs.txt 2>&1
$X/bin/rudof shex-validate -s schema.shex -m $sm --shapemap-format compact data.ttl > $O/$tag.rudof.txt 2>&1
