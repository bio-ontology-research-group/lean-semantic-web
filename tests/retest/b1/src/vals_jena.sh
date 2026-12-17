#!/bin/bash
# usage: vals_jena.sh casefile  -> runs SPARQL casts through arq 6.3.0
J=$DATA/semweb-audit-scratch/rdf-model/wild/jena/ex/apache-jena-6.3.0/bin/arq
export JAVA_TOOL_OPTIONS=-Xmx2g
q=$(mktemp -p "$TMPDIR" q.XXXX.rq)
echo "# Jena arq 6.3.0"
while IFS= read -r l; do case "$l" in ''|'#'*|xp\|*) continue;; esac
 t=${l%%|*}; lex=${l#*|}
 printf 'PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\nSELECT ?cast ?lit WHERE { BIND(STR(xsd:%s("%s")) AS ?cast) BIND("%s"^^xsd:%s AS ?lit) }\n' "$t" "$lex" "$lex" "$t" > $q
 r=$($J --query=$q --results=tsv 2>&1 | grep -v "Picked up\|SLF4J" | tail -n +2 | head -1 | tr '\t' ' ')
 echo "$l => cast,literal: [${r}]"
done < "$1"
