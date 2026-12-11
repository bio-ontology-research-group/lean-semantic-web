#!/bin/bash
# Run jsonld.js, PyLD, Ruby json-ld and Titanium 1.7.0 on a framing manifest; one JSON result file per tool.
# Usage: DATA=<audit scratch dir> runall.sh <tests-dir> <manifest> <out-dir>
: "${DATA:?set DATA}"
O=$DATA/newdefects/jsonld; S=$DATA/newdefects/jsonld-framing; R=$(cd "$(dirname "$0")" && pwd)
export TMPDIR=$S/tmp GEM_HOME=$O/gems GEM_PATH=$O/gems JSONLD_JS=$O/node/node_modules/jsonld
mkdir -p "$3"
node $R/suite_jsonldjs.js "$1" "$2" > "$3/jsonld.js.json"
$O/py/bin/python -I $R/suite_pyld.py "$1" "$2" > "$3/pyld.json"
ruby $R/suite_ruby.rb "$1" "$2" > "$3/ruby-json-ld.json" 2> "$3/ruby-stderr.txt"
java -Xmx512m -cp "$(ls $O/java/*.jar | tr '\n' ':')$S/java" SuiteTitanium "$1" "$2" > "$3/titanium.json" 2> "$3/titanium-stderr.txt"
