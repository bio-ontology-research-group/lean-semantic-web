xquery version "3.1";
declare function local:lang-from-PlainLiteral($arg as xs:string) as xs:string {
  if (contains($arg, "@")) then replace($arg, "^.*@", "") else ""
};
local:lang-from-PlainLiteral("Padre")
