xquery version "3.1";
declare function local:lang-from-PlainLiteral($arg as xs:string) as xs:language {
  if (contains($arg, "@")) then xs:language(replace($arg, "^.*@", "")) else ""
};
local:lang-from-PlainLiteral("Padre")
