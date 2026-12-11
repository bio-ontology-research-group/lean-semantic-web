#!/bin/bash
# Usage: run_csvw.sh <case-dir>; W = install dir (rdf-tabular gems, Swirrl csv2rdf, csvw venv)
W=${W:-$DATA/semweb-audit-scratch/newdefects/data-web}
export GEM_HOME=$W/gems GEM_PATH=$W/gems TMPDIR=$W/tmp
S0=$(cd $(dirname $0); pwd); d=$1; cd "$d" || exit 1
for csv in *.csv; do
  md="$csv-metadata.json"; b=${csv%.csv}
  if [ -f "$md" ]; then IN="$md"; SW="-t $csv -u $md"; else IN="$csv"; SW="-t $csv"; fi
  { echo "### rdf-tabular 3.3.0 minimal RDF: rdf serialize --input-format tabular --output-format ntriples --minimal $IN"
    timeout 120 $W/gems/bin/rdf serialize --input-format tabular --output-format ntriples --minimal --validate $IN 2>&1
    echo "### rdf-tabular 3.3.0 tabular-json: rdf tabular-json --input-format tabular --minimal $IN"
    timeout 120 $W/gems/bin/rdf tabular-json --input-format tabular --minimal $IN 2>&1
    echo "### rdf-tabular 3.3.0 validate: rdf validate --input-format tabular $IN"
    timeout 120 $W/gems/bin/rdf validate --input-format tabular $IN 2>&1
    echo "### Swirrl csv2rdf 0.7.1 minimal: csv2rdf $SW -m minimal"
    timeout 120 $W/csv2rdf/csv2rdf $SW -m minimal 2>&1
    echo "### csvw (Python) 4.2.0 via API: python -I csvw_py.py $IN (CSVW(...).to_json())"
    timeout 120 $W/venv/bin/python -I $S0/csvw_py.py $IN 2>&1
    echo "### csvw (Python) 4.2.0 csvwvalidate -v $IN"
    timeout 120 $W/venv/bin/csvwvalidate -v $IN 2>&1
  } | sed -e "s#file:$PWD#file:\$CASE#g" -e "s#$W#\$W#g" -e "s#$PWD#\$CASE#g" > out_$b.txt
done
