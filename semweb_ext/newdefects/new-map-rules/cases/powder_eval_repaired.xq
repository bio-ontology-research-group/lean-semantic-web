xquery version "3.1";
declare namespace p = "http://www.w3.org/2007/05/powder#";
declare variable $doc := doc("../outputs/NMRX-P.powder2base.saxon.xml");
(: repair: drop the backslash before the non-metacharacters : / # @ & :)
declare function local:fix($s as xs:string) as xs:string { replace($s, "\\([:/#@&amp;])", "$1") };
declare function local:member($u as xs:string, $set as element()) as xs:string {
  (: IRI set semantics of FORMAL 4.3: all includeregex must match, no excluderegex may match; matches() is the F&O fn:matches :)
  try { string(every $r in $set/*[self::p:includeregex or self::p:excluderegex] satisfies
     (if ($r/self::p:includeregex) then matches($u, local:fix(string($r))) else not(matches($u, local:fix(string($r)))))) }
  catch * { "ERROR " || $err:code || " " || substring($err:description,1,80) }
};
let $cands := map {
 "hosts": ("http://example.com/", "http://www.example.com/x", "http://evil.example.net/?r=://example.com/", "http://evil.example.net/x"),
 "ports": ("http://www.example.com/", "http://www.example.com:80/", "http://www.example.com:8080/"),
 "exq":   ("http://x.org/p?a=1", "http://x.org/p?b=2", "http://x.org/p?a=1&amp;b=2", "http://x.org/p?c=3"),
 "inq":   ("http://x.org/p?a=1", "http://x.org/p?a=1&amp;b=2") }
for $s in $doc//p:iriset
for $u in $cands(string($s/@id))
return string-join((string($s/@id), $u, local:member($u, $s)), "&#9;")
