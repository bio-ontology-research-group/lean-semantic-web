#!/bin/bash
# Extra probes (curl). Servers on 127.0.0.1: fuseki 38431, oxigraph 38432, rdf4j 38434.
F=http://127.0.0.1:38431; O=http://127.0.0.1:38432; R=http://127.0.0.1:38434/rdf4j-server/repositories/test
p(){ echo "--- $1"; shift; curl -s -o >(head -c 300; echo) -w "status=%{http_code} ctype=%{content_type} location=%{redirect_url}\n" "$@"; sleep 0.3; }
seed='INSERT DATA { <http://ex/d> <http://ex/p> "default" . GRAPH <http://ex/g1> { <http://ex/x1> <http://ex/p> "g1" } GRAPH <http://ex/g2> { <http://ex/x2> <http://ex/p> "g2" } }'
reset(){ curl -s -o /dev/null --data-urlencode 'update=DROP SILENT ALL' "$1"; curl -s -o /dev/null --data-urlencode "update=$seed" "$1"; }
reset $F/ds/update
echo "== X1 (obs1) Fuseki combined dataset endpoint /ds, both query= and update="
p "fuseki /ds both" -X POST $F/ds -H 'Accept: application/sparql-results+json' --data-urlencode 'query=ASK { <http://ex/new> ?p ?o }' --data-urlencode 'update=INSERT DATA { <http://ex/new> <http://ex/p> "inserted" }'
p "fuseki /ds check new exists" -G $F/ds/sparql -H 'Accept: application/sparql-results+json' --data-urlencode 'query=ASK { <http://ex/new> ?p ?o }'
echo "== X2 (obs5) W3C test bad_update_dataset_conflict, direct POST, exact request"
BODY='PREFIX foaf:  <http://xmlns.com/foaf/0.1/>
WITH <http://example/addresses>
DELETE { ?person foaf:givenName '"'"'Bill'"'"' }
INSERT { ?person foaf:givenName '"'"'William'"'"' }
WHERE {
    ?person foaf:givenName '"'"'Bill'"'"'
}'
p "fuseki" -X POST "$F/ds/update?using-named-graph-uri=http%3A%2F%2Fexample%2Fpeople" -H 'Content-Type: application/sparql-update' --data-binary "$BODY"
p "oxigraph" -X POST "$O/update?using-named-graph-uri=http%3A%2F%2Fexample%2Fpeople" -H 'Content-Type: application/sparql-update' --data-binary "$BODY"
p "rdf4j" -X POST "$R/statements?using-named-graph-uri=http%3A%2F%2Fexample%2Fpeople" -H 'Content-Type: application/sparql-update' --data-binary "$BODY"
echo "== X3 (obs7) W3C test bad_update_non_utf8: CLEAR NAMED in UTF-16"
printf 'CLEAR NAMED' | iconv -f UTF-8 -t UTF-16 > $TMPDIR/u16.bin
p "fuseki" -X POST "$F/ds/update" -H 'Content-Type: application/sparql-update; charset=UTF-16' --data-binary @$TMPDIR/u16.bin
p "oxigraph" -X POST "$O/update" -H 'Content-Type: application/sparql-update; charset=UTF-16' --data-binary @$TMPDIR/u16.bin
p "rdf4j" -X POST "$R/statements" -H 'Content-Type: application/sparql-update; charset=UTF-16' --data-binary @$TMPDIR/u16.bin
echo "== X4 (obs14) unsupported verbs on graph IRI: PROPFIND/BREW (unknown), PROPFIND with relative graph (malformed)"
p "fuseki BREW ?default" -X BREW "$F/ds/data?default"
p "oxigraph BREW ?default" -X BREW "$O/store?default"
p "rdf4j BREW ?default" -X BREW "$R/rdf-graphs/service?default"
p "fuseki PROPFIND ?graph=rel" -X PROPFIND "$F/ds/data?graph=rel"
p "oxigraph PROPFIND ?graph=rel" -X PROPFIND "$O/store?graph=rel"
p "rdf4j PROPFIND ?graph=rel" -X PROPFIND "$R/rdf-graphs/service?graph=rel"
p "fuseki OPTIONS ?default" -X OPTIONS -D - "$F/ds/data?default"
echo "== X5 (obs16) Oxigraph empty POST to store: is the Location a graph?"
loc=$(curl -s -o /dev/null -w "%{redirect_url}" -X POST $O/store -H 'Content-Type: text/turtle' --data-binary '')
echo "location=$loc"
p "oxigraph GET location" -H 'Accept: application/n-triples' "$loc"
p "oxigraph GET ?graph=location" -G $O/store -H 'Accept: application/n-triples' --data-urlencode "graph=$loc"
