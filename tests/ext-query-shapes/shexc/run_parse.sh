#!/bin/bash
# Parse every *.shex here with four ShExC parsers; print the ShExJ (or error) to raw/<tool>_<case>.txt
# Usage: DATA=$DATA/semweb-audit-scratch/newdefects/shex ./run_parse.sh
set -u
: "${DATA:?set DATA}"
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"; mkdir -p raw
export TMPDIR=${TMPDIR:-$HERE/raw}
CP=$(cat $DATA/bin/shexs.cp)
for f in *.shex; do c=${f%.shex}
  timeout 120 $DATA/npm/node_modules/.bin/shex-to-json "$f" > raw/shexjs_$c.txt 2>&1; echo "rc=$?" >> raw/shexjs_$c.txt
  timeout 120 $DATA/venv/bin/python -c "
import sys
from pyshexc.parser_impl.generate_shexj import parse
s=parse(open(sys.argv[1]).read())
print(s._as_json_dumps() if s is not None else 'PARSE FAILED (None)')" "$f" > raw/pyshexc_$c.txt 2>&1; echo "rc=$?" >> raw/pyshexc_$c.txt
  timeout 120 $DATA/bin/rudof shex -s "$f" -r shexj > raw/rudof_$c.txt 2>&1; echo "rc=$?" >> raw/rudof_$c.txt
  timeout 180 java -Xmx1g -cp "$CP" es.weso.shexs.Main schema --schema "$f" --method json 2>&1 | grep -v 'SLF4J' > raw/shexs_$c.txt; echo "rc=${PIPESTATUS[0]}" >> raw/shexs_$c.txt
done
sed -i "s#$DATA#\$DATA#g; s#$HOME#\$HOME#g" raw/*.txt
