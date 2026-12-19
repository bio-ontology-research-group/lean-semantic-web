B=https://localhost:8443
put() { curl -sk -o /dev/null -w "PUT $1 -> %{http_code}\n" -X PUT -H "Content-Type: $2" --data-binary @"$3" "$B$1"; }
req() { l=$1; m=$2; p=$3; shift 3; echo "$l: $m $p as $WHO -> $(curl -sk -o /dev/null -w '%{http_code}' -X $m "$@" "$B$p")"; }
