#!/bin/bash
# usage: run.sh <id> <name> <acr-file> <who...>   who = anon | <webid>
B=http://localhost:3124; ADM='Authorization: WebID https://admin.example/#me'
id=$1; name=$2; acr=$3; shift 3
curl -s -o /dev/null -X PUT -H "$ADM" -H 'Content-Type: text/plain' --data "resource $name" $B/$name
code=$(curl -s -o /dev/null -w '%{http_code}' -X PUT -H "$ADM" -H 'Content-Type: text/turtle' --data-binary @$acr $B/$name.acr)
echo "[$id] PUT $name.acr -> HTTP $code"
for w in "$@"; do
  if [ "$w" = anon ]; then c=$(curl -s -o /dev/null -w '%{http_code}' $B/$name); echo "[$id] GET /$name as anonymous -> HTTP $c"
  else c=$(curl -s -o /dev/null -w '%{http_code}' -H "Authorization: WebID $w" $B/$name); echo "[$id] GET /$name as $w -> HTTP $c"; fi
done
