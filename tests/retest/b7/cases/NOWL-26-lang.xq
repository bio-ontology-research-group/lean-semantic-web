xquery version "3.1";
(: plfn:lang-from-PlainLiteral exactly as declared in 5.1.3 (return type xs:language), working on the lexical form "s@l" :)
declare function local:lang-from-PlainLiteral($arg as xs:string) as xs:language {
  if (contains($arg, "@")) then xs:language(replace($arg, "^.*@", "")) else ""
};
local:lang-from-PlainLiteral("Padre@es")
