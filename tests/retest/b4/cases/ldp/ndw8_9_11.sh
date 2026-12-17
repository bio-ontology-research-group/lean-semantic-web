#!/bin/bash
# NDW-8: change of ldp:hasMemberRelation after members exist; NDW-9: Link headers of POST response to IC/DC;
# NDW-11: DELETE of a member with ldp:isMemberOfRelation.   usage: ndw8_9_11.sh BASE ROOTPATH   (e.g. http://localhost:8686 /)
B=$1; TD=${TD-"a ldp:DirectContainer ;"}; TI=${TI-"a ldp:IndirectContainer ;"}; ROOT=${2:-/}
H='@prefix ldp: <http://www.w3.org/ns/ldp#> . @prefix ex: <http://example.org/> . @prefix foaf: <http://xmlns.com/foaf/0.1/> .'
R=$RANDOM
AUTH=${CURLAUTH:-}
c() { curl -s $AUTH "$@"; }
post() { c -i -X POST $POSTHDR "$1" -H 'Content-Type: text/turtle' ${2:+-H "Slug: $2"} ${3:+-H "Link: <http://www.w3.org/ns/ldp#$3>; rel=\"type\""} --data-binary @- <<<"$4"; echo; }
hdr() { sed -n '1,/^\r\?$/p'; }
get() { c -L -H 'Accept: text/turtle' "$1"; }
echo "######## NDW-8"
post "$B$ROOT" m$R "" "$H <> ex:label \"mem\" ." | hdr | grep -iE '^HTTP|^Location'
LOC=$(post "$B$ROOT" dc$R DirectContainer "$H <> $TD ldp:membershipResource <$B${ROOT}m$R> ; ldp:hasMemberRelation ex:p1 ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
echo "container: $LOC"
echo "== POST member a"; post "$LOC" a "" "$H <> ex:label \"a\" ." | hdr | grep -iE '^HTTP|^Location'
echo "== GET membership resource (before configuration change)"; get "$B${ROOT}m$R"
echo "== change hasMemberRelation ex:p1 -> ex:p2 on the container (GET etag, then PUT)"
ET=$(c -I -H 'Accept: text/turtle' "$LOC" | grep -i '^etag' | cut -d' ' -f2- | tr -d '\r')
echo "etag: $ET"
c -i -X PUT "$LOC" $PUTHDR -H 'Content-Type: text/turtle' -H 'Link: <http://www.w3.org/ns/ldp#DirectContainer>; rel="type"' --data-binary @- <<<"$H <> $TD ldp:membershipResource <$B${ROOT}m$R> ; ldp:hasMemberRelation ex:p2 ." | hdr | grep -iE '^HTTP'
echo "== GET membership resource (right after change)"; get "$B${ROOT}m$R"
echo "== POST member b"; post "$LOC" b "" "$H <> ex:label \"b\" ." | hdr | grep -iE '^HTTP|^Location'
echo "== GET membership resource (after adding b)"; get "$B${ROOT}m$R"

echo; echo "######## NDW-9"
echo "== POST to DirectContainer (full response headers)"; post "$LOC" d1 "" "$H <> ex:label \"d1\" ." | hdr
IC=$(post "$B$ROOT" ic$R IndirectContainer "$H <> $TI ldp:membershipResource <$B${ROOT}m$R> ; ldp:hasMemberRelation ex:member ; ldp:insertedContentRelation foaf:primaryTopic ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
echo "== POST to IndirectContainer $IC (full response headers)"; post "$IC" george "" "$H <> foaf:primaryTopic <http://example.org/george> ." | hdr
echo "== GET of the IndirectContainer itself (headers)"; c -I -H 'Accept: text/turtle' "$IC" | hdr
echo "== OPTIONS on IndirectContainer"; c -i -X OPTIONS "$IC" | hdr | grep -iE '^HTTP|^Link|^Allow'

echo; echo "######## NDW-11"
MO=$(post "$B$ROOT" mdc$R DirectContainer "$H <> $TD ldp:membershipResource <$B${ROOT}m$R> ; ldp:isMemberOfRelation ex:memberOf ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
echo "container (isMemberOfRelation pattern): $MO"
CH=$(post "$MO" kid "" "$H <> ex:label \"kid\" ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
echo "child: $CH"
echo "== GET child (membership triple has the child as subject)"; get "$CH"
echo "== GET membership resource"; get "$B${ROOT}m$R"
echo "== DELETE child"; c -i -X DELETE "$CH" | hdr | grep -iE '^HTTP'
echo "== GET child after delete"; c -i -H 'Accept: text/turtle' "$CH" | hdr | grep -iE '^HTTP'
echo "== GET membership resource after delete"; get "$B${ROOT}m$R"
echo "== GET container after delete"; get "$MO"
echo
echo "######## NDW-11 control: hasMemberRelation pattern, DELETE of member"
DC=$(post "$B$ROOT" dcc$R DirectContainer "$H <> $TD ldp:membershipResource <$B${ROOT}m$R> ; ldp:hasMemberRelation ex:p3 ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
CC=$(post "$DC" kid2 "" "$H <> ex:label \"kid2\" ." | grep -i '^Location' | tr -d '\r' | awk '{print $2}')
echo "== membership resource with member (p3 triple expected)"; get "$B${ROOT}m$R" | grep -E 'p3'
c -i -X DELETE "$CC" | hdr | grep -iE '^HTTP'
echo "== membership resource after DELETE (p3 triple expected gone)"; get "$B${ROOT}m$R" | grep -E 'p3' || echo "(no p3 triple)"
