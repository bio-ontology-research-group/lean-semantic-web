B=http://localhost:3155
ADM='Authorization: WebID http://example.org/admin#me'
put() { # path ctype file [authhdr]
  curl -s -o /dev/null -w "PUT $1 -> %{http_code}\n" -X PUT -H "$ADM" -H "Content-Type: $2" --data-binary @"$3" "$B$1"; }
req() { # label method path auth [extra curl args]
  l=$1; m=$2; p=$3; a=$4; shift 4
  if [ -n "$a" ]; then H="Authorization: WebID http://example.org/$a#me"; else H="X-None: 1"; fi
  echo "$l: $m $p as ${a:-anonymous} -> $(curl -s -o /dev/null -w '%{http_code}' -X $m -H "$H" "$@" "$B$p")"; }
