B=$1; X=$2; O=$3; : > $O
for c in where-var where-bnode where-bnode-nomatch; do
  echo "### patch $c" >> $O; cat cases/SOLID-WAC-O8.$c.n3 | sed -n 4,6p >> $O
  curl $X -s -o /dev/null -X PUT -H 'Content-Type: text/turtle' --data-binary @cases/WAC-O8.data.ttl $B/o8-$c.ttl
  curl $X -s -m 60 -o tmp/b.txt -w "PATCH -> HTTP %{http_code}\n" -X PATCH -H 'Content-Type: text/n3' --data-binary @cases/SOLID-WAC-O8.$c.n3 $B/o8-$c.ttl >> $O
  head -c 250 tmp/b.txt >> $O; echo >> $O
  echo "resource afterwards:" >> $O
  curl $X -s -m 60 -H 'Accept: text/turtle' $B/o8-$c.ttl | grep -v "^@prefix\|^$" >> $O
done
