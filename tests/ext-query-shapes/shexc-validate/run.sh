#!/bin/bash
# Run every case directory (NN-*/schema.shex, data.ttl, cases.txt) through
# shex.js, PyShEx and rudof. Raw outputs go to NN-*/raw/, one line per
# (case, tool) to results.tsv.
# Usage: DATA=/path/to/semweb-audit-scratch/newdefects/shex ./run.sh
# $DATA holds the installed tools (npm/, venv/, bin/rudof).
set -u
: "${DATA:?set DATA}"
export TMPDIR=$DATA/tmp
HERE=$(cd "$(dirname "$0")" && pwd)
E='http://ex.example/#'
exp() { case "$1" in ex:*) echo "${E}${1#ex:}";; *) echo "$1";; esac; }
SHEXJS=$DATA/npm/node_modules/.bin/shex-validate
PYSHEX=$DATA/venv/bin/shexeval            # PyShEx 0.9.0 from PyPI
PYSHEXH=$DATA/venv-head/bin/shexeval      # PyShEx git head 1a28604 (unreleased)
RUDOF=$DATA/bin/rudof
SHEXS_CP=$(cat $DATA/bin/shexs.cp)   # classpath of es.weso:shexs_3:0.2.33 fetched with coursier
out=$HERE/results.tsv
printf 'case\tnode\tshape\tliteral\tintended\tshexjs\tpyshex\trudof\tshexs\tpyshex_head\n' > "$out"
for d in "$HERE"/[0-9]*/; do
  [ -f "$d/cases.txt" ] || continue
  c=$(basename "$d"); mkdir -p "$d/raw"; cd "$d"
  while read -r node shape lit intd; do
    [ -z "$node" ] && continue
    n=$(exp "$node"); s=$(exp "$shape"); tag="${node#ex:}_${shape#ex:}"
    timeout 120 "$SHEXJS" -x schema.shex -d data.ttl -n "$n" -s "$s" > raw/shexjs_$tag.txt 2>&1; rc=$?
    if [ $rc -eq 0 ] && grep -q '"type": "ShapeTest\|"type": "ShapeAndResults\|"type": "SolutionList\|"type": "ShapeOrResults\|"type": "NodeConstraintTest' raw/shexjs_$tag.txt; then j=pass
    elif grep -q '"type": "Failure\|"type": "ShapeAndFailure\|"type": "ShapeOrFailure\|"type": "ShapeNotFailure' raw/shexjs_$tag.txt; then j=fail
    else j="error(rc=$rc)"; fi
    timeout 120 "$PYSHEX" data.ttl schema.shex -fn "$n" -s "$s" > raw/pyshex_$tag.txt 2>&1; rc=$?
    if [ $rc -eq 0 ]; then p=pass; elif grep -q '^Errors:' raw/pyshex_$tag.txt && grep -q 'Focus:' raw/pyshex_$tag.txt; then p=fail; else p="error(rc=$rc)"; fi
    timeout 120 "$RUDOF" shex-validate -s schema.shex -n "<$n>" -l "<$s>" data.ttl > raw/rudof_$tag.txt 2>&1; rc=$?
    if grep -q "@.* OK\b\|│ OK " raw/rudof_$tag.txt; then r=pass; elif grep -q "│ FAIL\|@.* FAIL" raw/rudof_$tag.txt; then r=fail; else r="error(rc=$rc)"; fi
    timeout 120 "$PYSHEXH" data.ttl schema.shex -fn "$n" -s "$s" > raw/pyshexhead_$tag.txt 2>&1; rc=$?
    if [ $rc -eq 0 ]; then h=pass; elif grep -q '^Errors:' raw/pyshexhead_$tag.txt && grep -q 'Focus:' raw/pyshexhead_$tag.txt; then h=fail; else h="error(rc=$rc)"; fi
    echo "<$n>@<$s>" > raw/shapemap_$tag.txt
    timeout 180 java -Xmx1g -cp "$SHEXS_CP" es.weso.shexs.Main validate --schema schema.shex --data data.ttl --shapeMap raw/shapemap_$tag.txt 2>&1 | grep -v 'SLF4J\|DEBUG' > raw/shexs_$tag.txt; rc=${PIPESTATUS[0]}
    if grep -q "^${node}@!${shape}\b" raw/shexs_$tag.txt; then x=fail; elif grep -q "^${node}@${shape}\b" raw/shexs_$tag.txt; then x=pass; else x="error(rc=$rc)"; fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$c" "$node" "$shape" "$lit" "$intd" "$j" "$p" "$r" "$x" "$h" >> "$out"
  done < cases.txt
  sed -i "s#$DATA#\$DATA#g; s#$HOME#\$HOME#g" raw/*.txt
done
column -t -s $'\t' "$out"
