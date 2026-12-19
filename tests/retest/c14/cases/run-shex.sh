#!/bin/bash
# usage: run-shex.sh <id> <schema> <data> <shape-iri> <node-iri> ; writes ../outputs/<id>.<tool>.txt (appends)
W=.
SH=<work>/newdefects/shex
export HOME=$W/home TMPDIR=$W/tmp
id=$1; schema=$2; data=$3; shape=$4; node=$5
{ echo "== $data node=<$node> shape=<$shape>"; $SH/npm/node_modules/.bin/shex-validate -x $schema -d $data -s "$shape" -n "$node" -Q 2>&1 | cut -c1-300 | head -12; echo "(exit ${PIPESTATUS[0]})"; } >> $W/outputs/$id.shexjs.txt
{ echo "== $data node=<$node> shape=<$shape>"; $SH/venv/bin/python -W ignore $W/cases/pyshex-run.py $schema $data "$shape" "$node" 2>&1 | head -12; } >> $W/outputs/$id.pyshex.txt
{ echo "== $data node=<$node> shape=<$shape>"; $SH/bin/rudof shex-validate -s $schema -m "<$node>@<$shape>" $data 2>&1 | head -14; } >> $W/outputs/$id.rudof.txt
