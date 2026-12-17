# usage: o6.sh <base> <curl-extra> <outfile>
B=$1; X=$2; O=$3; : > $O
for n in r s t; do
  curl $X -s -m 60 -o /dev/null -w "" -X PUT -H 'Content-Type: text/turtle' --data-binary '<> <http://example.org/p> "1" .' $B/$n.ttl
  curl $X -s -m 60 -o /dev/null -w "PUT acl $n: HTTP %{http_code}\n" -X PUT -H 'Content-Type: text/turtle' --data-binary @cases/WAC-O6.$n.acl.ttl $B/$n.ttl.acl >> $O
done
for n in r s t; do
 for o in none https://trusted.example https://evil.example; do
  if [ $o = none ]; then H=""; else H="-H Origin:$o"; fi
  echo -n "GET /$n.ttl Origin=$o -> " >> $O
  curl $X -s -m 60 -o /dev/null -w "HTTP %{http_code}\n" $H $B/$n.ttl >> $O
 done
done
