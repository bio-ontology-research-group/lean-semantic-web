import Owl2Verify.SemWeb.Full.Shex.ShExCChecks

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCChecks2

  Continuation of `ShExCChecks.lean`: productions [34]-[60] and the printed grammar of [49]-[51] against the examples (Observation 39).  (Split because the kernel evaluation of the
  checks needs several gigabytes of memory per file.)
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- [34] inlineShapeDefinition takes neither annotations nor semantic actions: a value
    expression `{ } %<A>%` leaves the action to the triple constraint. -/
theorem p34_inline : agree
    r##"<http://a/S> { <http://a/p> { } %<http://a/A>% }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"TripleConstraint","predicate":"http://a/p","semActs":[{"type":"SemAct","name":"http://a/A"}]}}"##) = true := by
  decide +kernel

/-- [36]-[38] oneOfTripleExpr / multiElementOneOf: OneOf with the alternatives in order. -/
theorem p38_oneof : agree
    r##"<http://a/S> { <http://a/p> . | <http://a/q> . | <http://a/r> . }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"OneOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p"},{"type":"TripleConstraint","predicate":"http://a/q"},{"type":"TripleConstraint","predicate":"http://a/r"}]}}"##) = true := by
  decide +kernel

/-- [40]-[42] groupTripleExpr: EachOf; `;` separates and may end the group; EachOf binds
    tighter than `|`. -/
theorem p42_eachof : agree
    r##"<http://a/S> { <http://a/p> . ; <http://a/q> . ; | <http://a/r> . }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"OneOf","expressions":[{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p"},{"type":"TripleConstraint","predicate":"http://a/q"}]},{"type":"TripleConstraint","predicate":"http://a/r"}]}}"##) = true := by
  decide +kernel

/-- [43] unaryTripleExpr: `$label` gives the triple expression an id; `&label` is an
    include ([57]), a tripleExprRef. -/
theorem p43_labels : agree
    r##"<http://a/S> { $<http://a/x> <http://a/p> . ; $ex:y ( <http://a/q> . ; <http://a/r> . ) ; &<http://a/x> ; &ex:y ; $_:z <http://a/s> . }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","id":"http://a/x","predicate":"http://a/p"},{"type":"EachOf","id":"http://schema.example/#y","expressions":[{"type":"TripleConstraint","predicate":"http://a/q"},{"type":"TripleConstraint","predicate":"http://a/r"}]},"http://a/x","http://schema.example/#y",{"type":"TripleConstraint","id":"_:z","predicate":"http://a/s"}]}}"##) = true := by
  decide +kernel

/-- [44] bracketedTripleExpr: cardinality, annotations and semantic actions after the
    bracket attach to the bracketed expression. -/
theorem p44_bracketed : agree
    r##"<http://a/S> { ( <http://a/p> . ; <http://a/q> . )+ // <http://a/c> <http://a/d> %<http://a/A>% }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p"},{"type":"TripleConstraint","predicate":"http://a/q"}],"min":1,"max":-1,"semActs":[{"type":"SemAct","name":"http://a/A"}],"annotations":[{"type":"Annotation","predicate":"http://a/c","object":"http://a/d"}]}}"##) = true := by
  decide +kernel

/-- [44]: when the bracketed expression already has a cardinality the new one cannot be
    merged and the expression is wrapped in a one-element EachOf (Observation 38); the result
    violates the `{2,}` arity of Appendix A, which `Schema.wf` reports. -/
theorem p44_nested_wrap :
    (match parseShExC "<http://a/S> { ( <http://a/p> .* ){2} }" with
     | some s => (some (ShExJ.Schema.toShExJ s), s.wf)
     | none => (none, true)) =
    (some "{\"type\":\"Schema\",\"@context\":\"http://www.w3.org/ns/shex.jsonld\",\"shapes\":[{\"type\":\"Shape\",\"id\":\"http://a/S\",\"expression\":{\"type\":\"EachOf\",\"expressions\":[{\"type\":\"TripleConstraint\",\"predicate\":\"http://a/p\",\"min\":0,\"max\":-1}],\"min\":2,\"max\":2}}]}", false) := by
  decide +kernel

/-- [45] tripleConstraint with [47] senseFlags: `^` makes `inverse` true; an empty value
    expression (`.` or `{ }`) leaves `valueExpr` unassigned. -/
theorem p45_tc : agree
    r##"<http://a/S> { ^<http://a/p> . ; <http://a/q> { } ; <http://a/r> CLOSED { } }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","inverse":true,"predicate":"http://a/p"},{"type":"TripleConstraint","predicate":"http://a/q"},{"type":"TripleConstraint","predicate":"http://a/r","valueExpr":{"type":"Shape","closed":true}}]}}"##) = true := by
  decide +kernel

/-- [46] cardinality: `*`, `+`, `?`, `{m}`, `{m,}`, `{m,*}`, `{m,n}` (Observation 41). -/
theorem p46_cardinality : agree
    r##"<http://a/S> { <http://a/a> .* ; <http://a/b> .+ ; <http://a/c> .? ; <http://a/d> .{2} ; <http://a/e> .{2,} ; <http://a/f> .{2,*} ; <http://a/g> .{2,5} }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/a","min":0,"max":-1},{"type":"TripleConstraint","predicate":"http://a/b","min":1,"max":-1},{"type":"TripleConstraint","predicate":"http://a/c","min":0},{"type":"TripleConstraint","predicate":"http://a/d","min":2,"max":2},{"type":"TripleConstraint","predicate":"http://a/e","min":2,"max":-1},{"type":"TripleConstraint","predicate":"http://a/f","min":2,"max":-1},{"type":"TripleConstraint","predicate":"http://a/g","min":2,"max":5}]}}"##) = true := by
  decide +kernel

/-- [48], [49] valueSet / valueSetValue with explicit values: IRIs, plain, language-tagged
    and datatyped literals, numbers and booleans ([13t], [65], [16t], [134s]).  The
    decimal and the double carry xsd:decimal and xsd:double (Observation 40). -/
theorem p48_values : agree
    r##"<http://a/S> [ ex:a "x" "y"@en-US "z"^^xsd:string 1 1.5 1.5e0 true false ] "##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":["http://schema.example/#a",{"value":"x"},{"value":"y","language":"en-US"},{"value":"z","type":"http://www.w3.org/2001/XMLSchema#string"},{"value":"1","type":"http://www.w3.org/2001/XMLSchema#integer"},{"value":"1.5","type":"http://www.w3.org/2001/XMLSchema#decimal"},{"value":"1.5e0","type":"http://www.w3.org/2001/XMLSchema#double"},{"value":"true","type":"http://www.w3.org/2001/XMLSchema#boolean"},{"value":"false","type":"http://www.w3.org/2001/XMLSchema#boolean"}]}"##) = true := by
  decide +kernel

/-- [48]: the empty value set is a present, empty `values` list. -/
theorem p48_empty : agree r##"<http://a/S> []"## (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[]}"##) = true := by
  decide +kernel

/-- [51] iriRange, [52] iriExclusion: a stem, a stem range with exclusions that are IRIs or
    stems ("exclusions:[IRIREF|IriStem +]"). -/
theorem p51_iri : agree
    r##"<http://a/S> [ <http://a/>~ <http://b/>~ - <http://b/x> - <http://b/y>~ ]"##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"type":"IriStem","stem":"http://a/"},{"type":"IriStemRange","stem":"http://b/","exclusions":["http://b/x",{"type":"IriStem","stem":"http://b/y"}]}]}"##) = true := by
  decide +kernel

/-- [53] literalRange, [54] literalExclusion. -/
theorem p53_literal : agree
    r##"<http://a/S> [ "ab"~ "cd"~ - "cde" - "cdf"~ ]"##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"type":"LiteralStem","stem":"ab"},{"type":"LiteralStemRange","stem":"cd","exclusions":["cde",{"type":"LiteralStem","stem":"cdf"}]}]}"##) = true := by
  decide +kernel

/-- [55] languageRange, [56] languageExclusion: Language, LanguageStem, LanguageStemRange. -/
theorem p55_language : agree
    r##"<http://a/S> [ @en @fr~ @de~ - @de-at - @de-ch~ ]"##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"type":"Language","languageTag":"en"},{"type":"LanguageStem","stem":"fr"},{"type":"LanguageStemRange","stem":"de","exclusions":["de-at",{"type":"LanguageStem","stem":"de-ch"}]}]}"##) = true := by
  decide +kernel

/-- [55]: `'@' '~' languageExclusion*` is a LanguageStemRange with the empty stem, with no
    `exclusions` member when there is no exclusion (as the document prints
    `LanguageStemRange { stem: "" }`); Appendix A requires `exclusions:[... +]`, so the
    ShExJ reader rejects that object (Observation 43). -/
theorem p55_at_tilde :
    (parseShExC "<http://a/S> [ @~ @~ - @en ]").map ShExJ.Schema.toShExJ =
    some "{\"type\":\"Schema\",\"@context\":\"http://www.w3.org/ns/shex.jsonld\",\"shapes\":[{\"type\":\"NodeConstraint\",\"id\":\"http://a/S\",\"values\":[{\"type\":\"LanguageStemRange\",\"stem\":\"\"},{\"type\":\"LanguageStemRange\",\"stem\":\"\",\"exclusions\":[\"en\"]}]}]}" ∧
    parseShExJ "{\"type\":\"Schema\",\"shapes\":[{\"type\":\"NodeConstraint\",\"id\":\"http://a/S\",\"values\":[{\"type\":\"LanguageStemRange\",\"stem\":\"\"}]}]}" = none := by
  decide +kernel

/-- [49], [50]: the wildcard range `'.' exclusion+` of one kind: IRIs, literals or
    languages, with a Wildcard stem. -/
theorem p49_wildcard : agree
    r##"<http://a/S> [ . - <http://a/x> - <http://a/y>~ . - "x"~ . - @en ]"##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"type":"IriStemRange","stem":{"type":"Wildcard"},"exclusions":["http://a/x",{"type":"IriStem","stem":"http://a/y"}]},{"type":"LiteralStemRange","stem":{"type":"Wildcard"},"exclusions":[{"type":"LiteralStem","stem":"x"}]},{"type":"LanguageStemRange","stem":{"type":"Wildcard"},"exclusions":["en"]}]}"##) = true := by
  decide +kernel

/-- [49]: "all matched items must be consistently iri, literal, or language". -/
theorem p49_mixed : parseShExC "<http://a/S> [ . - <http://a/x> - \"y\" ]" = none := by decide +kernel

/-- [58] annotation: the object is an IRI or a literal. -/
theorem p58_annotation : agree
    r##"<http://a/S> { <http://a/p> . // <http://a/c> <http://a/d> // <http://a/e> "x"@en // a 2 }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"TripleConstraint","predicate":"http://a/p","annotations":[{"type":"Annotation","predicate":"http://a/c","object":"http://a/d"},{"type":"Annotation","predicate":"http://a/e","object":{"value":"x","language":"en"}},{"type":"Annotation","predicate":"http://www.w3.org/1999/02/22-rdf-syntax-ns#type","object":{"value":"2","type":"http://www.w3.org/2001/XMLSchema#integer"}}]}}"##) = true := by
  decide +kernel

/-- [60] codeDecl: with CODE (escapes `\%` and `\\` and UCHAR unescaped) or the bare `%`. -/
theorem p60_code : agree
    r##"%<http://a/A>{ a\%b\\cA %} %ex:% <http://a/S> { }"##
    r##"{"type":"Schema","startActs":[{"type":"SemAct","name":"http://a/A","code":" a%b\\cA "},{"type":"SemAct","name":"http://schema.example/#"}],"shapes":[{"type":"Shape","id":"http://a/S"}]}"## = true := by
  decide +kernel

/-- [57] include with each label form. -/
theorem p57_include : agree
    r##"<http://a/S> { &<http://a/t> ; &ex:u ; &_:v }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":["http://a/t","http://schema.example/#u","_:v"]}}"##) = true := by
  decide +kernel

/-! ## The printed grammar of [49]-[51] against the examples (Observation 39) -/

/-- Values Constraint example 3 (document line 1738) uses `'.' ('-' x '~'?)+`, not the
    printed `exclusion ::= '.' '-' ...`: read exactly as printed, the example is not
    ShExC. -/
theorem p49_printed_rejects_example3 :
    parseShExCWith none exPre "ex:E { foaf:mbox [ . - <mailto:engineering->~ - <mailto:sales->~ ] }" ≠ none ∧
    (match lex "ex:E { foaf:mbox [ . - <mailto:engineering->~ - <mailto:sales->~ ] }" with
     | some toks => parseTokens { toks := toks, prefixes := exPre, printed := true }
     | none => none).isNone := by
  decide +kernel

/-- Values Constraint example 2 (document line 1690): `iri '~' exclusion*` read as printed
    (`exclusion` starts with `.`) rejects `<mailto:sales->~ - <mailto:sales-contacts>~`. -/
theorem p51_printed_rejects_example2 :
    (match lex "ex:E { foaf:mbox [ <mailto:sales->~ - <mailto:sales-contacts>~ ] }" with
     | some toks => parseTokens { toks := toks, prefixes := exPre, printed := true }
     | none => none).isNone := by
  decide +kernel

/-- Read as printed, `iri ~ . - x ~` is a stem range with the exclusion `. - x~`. -/
theorem p51_printed_accepts_dot_form :
    (match lex "<http://a/S> [ <http://a/>~ . - <http://a/b>~ ]" with
     | some toks => (parseTokens { toks := toks, printed := true }).map ShExJ.Schema.toShExJ
     | none => none) =
    some "{\"type\":\"Schema\",\"@context\":\"http://www.w3.org/ns/shex.jsonld\",\"shapes\":[{\"type\":\"NodeConstraint\",\"id\":\"http://a/S\",\"values\":[{\"type\":\"IriStemRange\",\"stem\":\"http://a/\",\"exclusions\":[{\"type\":\"IriStem\",\"stem\":\"http://a/b\"}]}]}]}" := by
  decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
