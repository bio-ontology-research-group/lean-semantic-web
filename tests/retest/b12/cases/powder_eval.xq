xquery version "3.1";
declare namespace p = "http://www.w3.org/2007/05/powder#";
declare variable $doc := doc("../outputs/POWDER.powder2base.saxon.xml");
declare function local:member($u as xs:string, $set as element()) as xs:string {
  try { string(every $r in $set/*[self::p:includeregex or self::p:excluderegex] satisfies
     (if ($r/self::p:includeregex) then matches($u, string($r)) else not(matches($u, string($r))))) }
  catch * { "ERROR " || $err:code || " " || substring($err:description,1,80) }
};
let $cands := map {
 "lh": ("http://localhost:8080/", "http://localhost/", "http://localhost:9090/", "http://localhost.evil.net:8080/", "http://evil.net/localhost:8080"),
 "hostsex": ("http://example.com/", "http://www.example.com/", "http://badexample.com/", "http://example.com.evil.net/", "http://evil.net/?x=://example.com/"),
 "patex": ("http://example.com/", "http://www.example.com/", "http://badexample.com/", "http://example.com.evil.net/", "http://example.com:8080/") }
for $s in $doc//p:iriset
let $id := string($s/@id)
where map:contains($cands, $id)
for $u in $cands($id)
return string-join(($id, $u, local:member($u, $s)), "&#9;")
