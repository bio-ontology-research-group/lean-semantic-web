xquery version "3.1";
let $rx := for $l in unparsed-text-lines("pw.tsv") return array{tokenize($l,"&#9;")}
for $u in unparsed-text-lines("pw.urls")[. != ""]
return string-join(($u, for $r in $rx return $r?1 || "=" || (if (matches($u, $r?2)) then "match" else "no")), "&#9;")
