#!/bin/bash
# usage: xp_saxon.sh exprs.txt
export HOME=./home TMPDIR=./tmp
S=<work>/retest/b3/saxon/libs
while IFS= read -r line; do
  [ -z "$line" ] && continue
  out=$(java -Xmx512m $JOPTS -Djava.io.tmpdir=$TMPDIR -cp "$S/*" net.sf.saxon.Query -qs:"string-join(for \$v in ($line) return string(\$v), ' ')" '!method=text' 2>&1 | head -3 | tr '\n' ' ')
  echo "$line  =>  $out"
done < "$1"
