#!/bin/bash
# usage: xp_saxon.sh exprs.txt  (one XPath 3.1 expression per line; prints expression => string value of the result)
S=<scratch>/retest/b3/saxon/libs
while IFS= read -r line; do
  [ -z "$line" ] && continue
  out=$(java -Xmx512m -cp "$S/*" net.sf.saxon.Query -qs:"string-join(for \$v in ($line) return string(\$v), ' ')" '!method=text' 2>&1 | head -3 | tr '\n' ' ')
  echo "$line  =>  $out"
done < "$1"
