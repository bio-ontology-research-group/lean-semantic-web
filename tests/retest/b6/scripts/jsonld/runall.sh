#!/bin/bash
# Run every installed processor on one or more case directories; outputs go to <case>/out/<tool>.txt
# Usage: runall.sh <case-dir>...   ($DATA = audit scratch directory)
: "${DATA:?set DATA to the audit scratch directory}"
S=$DATA/newdefects/jsonld
R=$(cd "$(dirname "$0")" && pwd)
export TMPDIR=$S/tmp GEM_HOME=$S/gems GEM_PATH=$S/gems JSONLD_JS=$S/node/node_modules/jsonld
CP=$(ls $S/java/*.jar | tr '\n' ':')$S/java
for d in "$@"; do
  d=$(cd "$d" && pwd)
  mkdir -p "$d/out"
  op=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["op"])' "$d/case.json")
  node "$R/run_jsonldjs.js" "$d" > "$d/out/jsonld.js.txt" 2>&1
  $S/py/bin/python -I "$R/run_py.py" pyld "$d" > "$d/out/pyld.txt" 2>&1
  ruby "$R/run_ruby.rb" "$d" > "$d/out/ruby-json-ld.txt" 2>&1
  java -Xmx512m -cp "$CP" RunTitanium "$d" > "$d/out/titanium.txt" 2>&1
  if [ "$op" = toRdf ] || [ "$op" = fromRdf ]; then
    $S/py/bin/python -I "$R/run_py.py" rdflib "$d" > "$d/out/rdflib.txt" 2>&1
  fi
  sed -i "s#$DATA#\$DATA#g; s#$HOME#\$HOME#g" "$d"/out/*.txt
done
