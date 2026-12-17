# Prez: object ex:c1 offers two profiles: the alternates profile (token alt) and the object profile prez:OGCItemProfile (default)
B=${1:-http://127.0.0.1:18907}
U="$B/object?uri=http://example.org/c1"
t(){ printf '%-70s -> ' "Accept-Profile: $1"; curl -s -m 60 -D - -o /dev/null -H 'Accept: text/turtle' -H "Accept-Profile: $1" "$U" | tr -d '\r' | awk 'BEGIN{IGNORECASE=1} /^HTTP/{s=$2} /^link:/{l=$0} END{ if (match(l,/<[^>]*>; rel="profile"/)) p=substr(l,RSTART,RLENGTH); else p="(none)"; print "HTTP " s " selected " p}'; }
t ""
t "alt"
t "prez:OGCItemProfile"
t "alt, prez:OGCItemProfile"
t "prez:OGCItemProfile, alt"
t "alt;q=0.2, prez:OGCItemProfile;q=0.9"
t "prez:OGCItemProfile;q=0.2, alt;q=0.9"
t "ex:unknownprofile, alt"
t "ex:unknownprofile, prez:OGCItemProfile"
t "ex:unknownprofile"
