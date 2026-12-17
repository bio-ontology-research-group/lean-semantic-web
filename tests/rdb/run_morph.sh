#!/bin/bash
# usage: run_morph.sh <mapping.ttl>  (DB: $DATA/semweb-audit-scratch/newdefects/rdb/work/t.sqlite)
S=${DATA:-$DATA}/semweb-audit-scratch/newdefects/rdb
M=$1; N=$(basename $M .ttl)
cat > $S/work/morph_$N.ini <<EOF
[CONFIGURATION]
output_format=N-QUADS
output_file=$PWD/out_morph_$N.nq
logging_level=ERROR
number_of_processes=1
[DataSource1]
mappings=$PWD/$M
db_url=sqlite:///$S/work/t.sqlite
EOF
$S/venv/bin/python -m morph_kgc $S/work/morph_$N.ini 2>&1
