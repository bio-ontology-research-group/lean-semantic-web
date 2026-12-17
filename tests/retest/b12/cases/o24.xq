xquery version "3.1";
for $v in ("localhost:8080","http://localhost:8080","example.com:8080","http://example.com:8080","*.example.org:8080")
let $m := analyze-string($v, '^(([^:/\?\.]+):)?(//)?([^:/\?#@]+)(:([0-9]+))?$')//*:match
return $v || " -> " || (if ($m) then "scheme=" || string($m//*:group[@nr=2]) || " host=" || string($m//*:group[@nr=4]) || " port=" || string($m//*:group[@nr=6]) else "NO FULL MATCH")
