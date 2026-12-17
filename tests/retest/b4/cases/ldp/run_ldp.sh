#!/bin/bash
# usage: run_ldp.sh BASE TOOL   (BASE like http://localhost:8686 , no trailing slash)
B=$1; T=$2; O=outputs
PFX='@prefix ldp: <http://www.w3.org/ns/ldp#> . @prefix ex: <http://example.org/> . @prefix foaf: <http://xmlns.com/foaf/0.1/> .'
mk() { # name type body
  curl -s -i -X POST "$B/" -H "Slug: $1" -H 'Content-Type: text/turtle' -H "Link: <http://www.w3.org/ns/ldp#$2>; rel=\"type\"" --data-binary "$3" | sed -n '1,/^\r\?$/p' | grep -iE '^HTTP|^Location'
}
p() { # url body label
  echo "--- POST $1 :: $3"; curl -s -i -X POST "$1" -H 'Content-Type: text/turtle' --data-binary "$2"; echo
}
g() { echo "--- GET $1"; curl -s -H 'Accept: text/turtle' "$1"; echo; }
gi() { echo "--- GET (headers) $1"; curl -s -i -H 'Accept: text/turtle' "$1" | sed -n '1,/^\r\?$/p'; }
