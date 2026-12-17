#!/bin/bash
# NDW-7: Indirect Container POST with no / one / two triples having the insertedContentRelation predicate
B=$1; IP=${2-/};  TD=${TD-"a ldp:DirectContainer ;"}; TI=${TI-"a ldp:IndirectContainer ;"}
H='@prefix ldp: <http://www.w3.org/ns/ldp#> . @prefix ex: <http://example.org/> . @prefix foaf: <http://xmlns.com/foaf/0.1/> .'
R=$RANDOM
post() { curl -s $CURLAUTH -i -X POST "$1" -H 'Content-Type: text/turtle' ${2:+-H "Slug: $2"} ${3:+-H "Link: <http://www.w3.org/ns/ldp#$3>; rel=\"type\""} --data-binary @- <<<"$4"; echo; }
echo "=== create membership resource"
post "$B$IP" m$R "" "$H <> ex:label \"membership resource\" ." | grep -iE '^HTTP|^Location'
echo "=== create IndirectContainer (membership: hasMemberRelation ex:member, insertedContentRelation foaf:primaryTopic)"
post "$B$IP" ic$R IndirectContainer "$H <> $TI ldp:membershipResource <$B${IP}m$R> ; ldp:hasMemberRelation ex:member ; ldp:insertedContentRelation foaf:primaryTopic ." | grep -iE '^HTTP|^Location'
echo "=== POST A: body has NO foaf:primaryTopic triple"
post "$B${IP}ic$R" a "" "$H <> a foaf:Person ; foaf:name \"A\" ."  | sed -n '1,/^\r\?$/p'
echo "=== POST B: body has TWO foaf:primaryTopic triples"
post "$B${IP}ic$R" b "" "$H <> foaf:primaryTopic <http://example.org/t1> , <http://example.org/t2> ."  | sed -n '1,/^\r\?$/p'
echo "=== POST C (control): exactly ONE foaf:primaryTopic triple"
post "$B${IP}ic$R" c "" "$H <> foaf:primaryTopic <http://example.org/t3> ."  | sed -n '1,/^\r\?$/p'
echo "=== GET membership resource"
curl -s $CURLAUTH -H 'Accept: text/turtle' "$B${IP}m$R"
echo "=== GET indirect container"
curl -s $CURLAUTH -L -H "Accept: text/turtle" "$B${IP}ic$R/"
