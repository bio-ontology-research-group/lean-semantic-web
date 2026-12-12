import Owl2Verify.SemWeb.Full.ShaclAf.Js
import Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.ExamplesJs

  The examples of SHACL-JS (Sec. 6.1, 7.1, 8.1, 9.1) run with a toy JavaScript engine: each
  example's JavaScript function is transcribed by hand into Lean over `JsVal` (it is not a
  JavaScript interpreter).  The namespace strings the example code hard-wires are kept as
  parameters, so that the code can be run both as written and with the namespace of the data
  (Observations 15 and 16).  Expected values come from the document's reports and inferred
  triples and from the textual definitions.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf.Examples

open Owl2Verify.SemWeb.Full.ShaclAf

/-! ## A toy JavaScript engine for the example functions -/

/-- `x.lex` / `x.uri`: a TypeError on undefined or null. -/
def jsGet (x : JsVal) (k : String) : Except String JsVal :=
  match x with
  | .term t => .ok (jsAttr t k)
  | .undef => .error ("TypeError: cannot read '" ++ k ++ "' of undefined")
  | .null => .error ("TypeError: cannot read '" ++ k ++ "' of null")
  | v => .ok (v.field k)

/-- JavaScript ToNumber of a string holding an integer (enough for the examples). -/
def jsIntOf : JsVal → Except String Int
  | .str s => match parseIntLex s with | some i => .ok i | none => .error "NaN"
  | .num d => if d.exp = 0 then .ok d.mant else .error "not an integer"
  | _ => .error "NaN"

/-- validateGermanLabel($this) of 6.1, with the property IRI `p` it hard-wires. -/
def jsValidateGermanLabel (p : String) (ctx : JsCtx) : List JsVal → Except String JsVal
  | [this] => match this with
    | .term t =>
      .ok (.arr ((jsFind ctx.data (some t) (some (.iri p)) none).filterMap (fun tr =>
        match tr.o with
        | .lit l => if (lowerAscii l.lang).startsWith "de" then none else some (.obj [("value", .term tr.o)])
        | o => some (.obj [("value", .term o)]))))
    | _ => .error "TypeError"
  | _ => .error "arity"

/-- hasMaxLength($value, $maxLength) of 7.1. -/
def jsHasMaxLength : List JsVal → Except String JsVal
  | [value, maxLength] => do
    let m ← jsGet maxLength "lex"
    let mi ← jsIntOf m
    match value with
    | .term (.lit l) => .ok (.bool (decide ((l.lex.length : Int) ≤ mi)))
    | .term (.iri u) => .ok (.bool (decide ((u.length : Int) ≤ mi)))
    | _ => .ok (.bool false)
  | _ => .error "arity"

/-- square($number) of 8.1: `$number.lex * $number.lex`. -/
def jsSquare : List JsVal → Except String JsVal
  | [n] => do
    let l ← jsGet n "lex"
    let i ← jsIntOf l
    .ok (.num (Dec.ofInt (i * i)))
  | _ => .error "arity"

/-- getProperty($this, name) of 9.1: `$data.find($this, NS + name, null).next().object`. -/
def jsGetProperty (ns : String) (ctx : JsCtx) (this : Term) (name : String) : Except String Term :=
  match (jsIter ctx.data (some this) (some (.iri (ns ++ name))) none).next with
  | .ok (some t, _) => .ok t.o
  | .ok (none, _) => .error "TypeError: cannot read 'object' of null"
  | .error e => .error e

/-- computeArea($this) of 9.1, with the namespace NS it hard-wires. -/
def jsComputeArea (ns : String) (ctx : JsCtx) : List JsVal → Except String JsVal
  | [.term this] => do
    let w ← jsGetProperty ns ctx this "width"
    let h ← jsGetProperty ns ctx this "height"
    let wi ← jsIntOf (jsAttr w "lex")
    let hi ← jsIntOf (jsAttr h "lex")
    let area ← tfLiteral (toString (wi * hi)) (jsAttr w "datatype")
    .ok (.arr [.arr [.term this, .term (tfNamedNode (ns ++ "area")), .term area]])
  | _ => .error "TypeError"

/-- allPersons() and bornIn($country): toy functions for 10.1 / 10.2 (the document has no
    example code for JavaScript targets). -/
def jsAllPersons (ctx : JsCtx) : JsVal := .arr ((bornIn ctx.data (ex "USA") ++ bornIn ctx.data (ex "Germany")).map .term)
def jsBornIn (ctx : JsCtx) : List JsVal → Except String JsVal
  | [.term c] => .ok (.arr ((bornIn ctx.data c).map .term))
  | _ => .ok (.arr [])

/-- Library code: each URL resolves to a file name; a function is defined iff its file was
    loaded. -/
def toyResolve (url : String) : Option String :=
  if url = "http://example.org/js/germanLabel.js" then some "germanLabel.js"
  else if url = "http://example.org/ns/hasMaxLength.js" then some "hasMaxLength.js"
  else if url = "http://example.org/js/square.js" then some "square.js"
  else if url = "http://example.org/js/rectangle.js" then some "rectangle.js"
  else if url = "http://example.org/js/targets.js" then some "targets.js"
  else none

def toyParamNames (code : List String) (fn : String) : Option (List String) :=
  if fn = "validateGermanLabel" && decide ("germanLabel.js" ∈ code) then some ["$this"]
  else if fn = "hasMaxLength" && decide ("hasMaxLength.js" ∈ code) then some ["$value", "$maxLength"]
  else if fn = "square" && decide ("square.js" ∈ code) then some ["$number"]
  else if fn = "computeArea" && decide ("rectangle.js" ∈ code) then some ["$this"]
  else if fn = "allPersons" && decide ("targets.js" ∈ code) then some []
  else if fn = "bornIn" && decide ("targets.js" ∈ code) then some ["$country"]
  else none

/-- The toy engine; `germanNS` and `rectNS` are the namespaces the example code hard-wires. -/
def toyJs (germanNS rectNS : String) : JsEngine where
  resolve := toyResolve
  paramNames := toyParamNames
  call := fun code fn args ctx _ =>
    match toyParamNames code fn with
    | none => .error ("ReferenceError: " ++ fn)
    | some _ =>
      if fn = "validateGermanLabel" then jsValidateGermanLabel (germanNS ++ "germanLabel") ctx args
      else if fn = "hasMaxLength" then jsHasMaxLength args
      else if fn = "square" then jsSquare args
      else if fn = "computeArea" then jsComputeArea rectNS ctx args
      else if fn = "allPersons" then .ok (jsAllPersons ctx)
      else if fn = "bornIn" then jsBornIn ctx args
      else .error "ReferenceError"
  wellFormed := fun l => if isIntegerType l.dt then (intValue l).isSome
                         else if l.dt = xsd "decimal" then (parseDecimalLex l.lex).isSome else false
  numberLex := decLex

/-- The engine with the namespaces exactly as the document's code has them. -/
def jsAsWritten : JsEngine := toyJs "http://example.org/ns#" "http://datashapes.org/js/tests/rules/rectangle.test#"
/-- The engine with the namespace of the data (ex: = http://example.com/ns#). -/
def jsRepaired : JsEngine := toyJs exNS exNS

/-! ## 3 The JavaScript API -/

/-- 3.1.3 "language is a lowercase BCP-47 string", "language-tagged strings have
    rdf:langString as their datatype"; 3.1 "the result of querying the uri of a blank node is
    undefined" (no Repr-free equality on JsVal, so checked through a classifier). -/
def jsValStr : JsVal → Option String | .str s => some s | _ => none
def jsValTerm : JsVal → Option Term | .term t => some t | _ => none
def jsValIsUndef : JsVal → Bool | .undef => true | _ => false

theorem ex_term_api :
    jsValStr (jsAttr (langLit "Spanien" "DE-at") "language") = some "de-at" ∧
    jsValTerm (jsAttr (langLit "Spanien" "de") "datatype") = some (rdf "langString") ∧
    jsValStr (jsAttr (intLit 42) "lex") = some "42" ∧
    jsValIsUndef (jsAttr (b "x") "uri") = true := by decide +kernel

/-- 3.1.4 TermFactory.literal: a non-empty language, or a datatype other than rdf:langString. -/
theorem ex_term_factory :
    (tfLiteral "Spanien" (.str "de")).toOption = some (langLit "Spanien" "de") ∧
    (tfLiteral "x" (.str "")).toBool = false ∧
    (tfLiteral "x" (.term (rdf "langString"))).toBool = false ∧
    (tfLiteral "042" (.term (.iri (xsd "integer")))).toOption = some (typedLit "042" (xsd "integer")) := by
  decide +kernel

/-- 3.3 "Once close() has been called, further calls to next() cause an exception." -/
theorem ex_iterator_closed :
    ((jsIter [tr (ex "a") (ex "p") (ex "b")] none none none).close.next).toBool = false ∧
    (jsIter [tr (ex "a") (ex "p") (ex "b")] none none none).mustClose = true := by decide +kernel

/-! ## 6.1 JavaScript-based constraint -/

def sgGerman : Graph :=
  [ a (ex "LanguageExampleShape") (sh "NodeShape"), tr (ex "LanguageExampleShape") (sh "targetClass") (ex "Country"),
    tr (ex "LanguageExampleShape") (sh "js") (b "b1"), a (b "b1") (sh "JSConstraint"),
    tr (b "b1") (sh "message") (strLit "Values are literals with German language tag."),
    tr (b "b1") (sh "jsLibrary") (b "lib"), tr (b "lib") (sh "jsLibraryURL") (strLit "http://example.org/js/germanLabel.js"),
    tr (b "b1") (sh "jsFunctionName") (strLit "validateGermanLabel") ]

def dgCountries : Graph :=
  [ a (ex "ValidCountry") (ex "Country"), tr (ex "ValidCountry") (ex "germanLabel") (langLit "Spanien" "de"),
    a (ex "InvalidCountry") (ex "Country"), tr (ex "InvalidCountry") (ex "germanLabel") (langLit "Spain" "en") ]

def germanFocus : List (Term × List Term) :=
  [ (ex "ValidCountry", [ex "ValidCountry"]), (ex "InvalidCountry", [ex "InvalidCountry"]) ]

/-- Observation 15: as written, the code reads http://example.org/ns#germanLabel, but the data
    uses ex: = http://example.com/ns#, so no result is produced, unlike the report shown. -/
theorem ex_german_as_written :
    (jsConstraintResults jsAsWritten toyCore sgGerman dgCountries (ex "LanguageExampleShape") (b "b1") germanFocus).toOption =
      some [] := by decide +kernel

/-- 6.1 the validation report, with the data's namespace in the code: one result for
    ex:InvalidCountry, value "Spain"@en, the constraint's message, sh:sourceConstraint _:b1,
    sh:JSConstraintComponent.  The report's sh:resultPath ex:germanLabel cannot arise by 6.3
    (the function returns no path; Observation 20). -/
theorem ex_german_report :
    (jsConstraintResults jsRepaired toyCore sgGerman dgCountries (ex "LanguageExampleShape") (b "b1") germanFocus).toOption =
      some [{ focusNode := ex "InvalidCountry", value := some (langLit "Spain" "en"),
              sourceShape := ex "LanguageExampleShape", sourceConstraint := some (b "b1"),
              sourceConstraintComponent := sh "JSConstraintComponent",
              messages := [strLit "Values are literals with German language tag."] }] := by decide +kernel

/-- SHACL-JS Appendix A on the 6.1 shapes graph: the library has no rdf:type sh:JSLibrary
    (jsLibrary-class) and its URL is a plain string, not xsd:anyURI (jsLibraryURL-datatype).
    Observation 14. -/
theorem ex_german_syntax :
    ((jsSyntaxViolations sgGerman).filter (fun r => !r.2.isEmpty)).map (·.1) =
      ["jsLibrary-class", "jsLibraryURL-datatype"] := by decide +kernel

/-- 6.2 "There are no validation results if the JavaScript-based constraint has true as a
    value for the property sh:deactivated." -/
theorem ex_german_deactivated :
    (jsConstraintResults jsRepaired toyCore (sgGerman ++ [tr (b "b1") (sh "deactivated") trueT]) dgCountries
      (ex "LanguageExampleShape") (b "b1") germanFocus).toOption = some [] := by decide +kernel

/-! ## 7.1 JavaScript-based constraint component -/

def sgMaxLen : Graph :=
  [ a (sh "MaxLengthConstraintComponent") (sh "ConstraintComponent"),
    tr (sh "MaxLengthConstraintComponent") (sh "parameter") (b "pm"),
    tr (b "pm") (sh "path") (sh "maxLength"), tr (b "pm") (sh "datatype") (.iri (xsd "integer")),
    tr (sh "MaxLengthConstraintComponent") (sh "validator") (ex "hasMaxLength"),
    a (ex "hasMaxLength") (sh "JSValidator"),
    tr (ex "hasMaxLength") (sh "message") (strLit "Value has more than {$maxLength} characters"),
    tr (ex "hasMaxLength") (sh "jsLibrary") (b "lib"),
    tr (b "lib") (sh "jsLibraryURL") (typedLit "http://example.org/ns/hasMaxLength.js" (xsd "anyURI")),
    tr (ex "hasMaxLength") (sh "jsFunctionName") (strLit "hasMaxLength"),
    a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "maxLength") (intLit 3) ]

def maxLenFocus : List (Term × List Term) := [ (strLit "ab", [strLit "ab"]), (strLit "abcd", [strLit "abcd"]) ]

/-- Observation 19: 7.3 maps only { "this", "value" }, so the example's $maxLength is undefined
    and reading `$maxLength.lex` throws: the validation is a failure. -/
theorem ex_maxlen_as_specified :
    (jsComponentResults jsRepaired toyCore false sgMaxLen [] (ex "S") (sh "MaxLengthConstraintComponent") maxLenFocus).toBool =
      false := by decide +kernel

/-- With the parameter values added to the mapping, the example behaves as described: "abcd"
    (4 characters) violates sh:maxLength 3, with the validator's message filled in. -/
theorem ex_maxlen_with_params :
    ((jsComponentResults jsRepaired toyCore true sgMaxLen [] (ex "S") (sh "MaxLengthConstraintComponent") maxLenFocus).toOption).map
      (List.map (fun r => (r.focusNode, r.value, r.messages))) =
      some [(strLit "abcd", some (strLit "abcd"), [strLit "Value has more than 3 characters"])] := by decide +kernel

/-! ## 8.1 JavaScript-based function -/

def sgSquareFn : Graph :=
  [ a (ex "square") (sh "JSFunction"), tr (ex "square") (sh "parameter") (b "pn"),
    tr (b "pn") (sh "path") (ex "number"), tr (b "pn") (sh "datatype") (.iri (xsd "integer")),
    tr (ex "square") (sh "returnType") (.iri (xsd "integer")),
    tr (ex "square") (sh "jsLibrary") (b "lib"),
    tr (b "lib") (sh "jsLibraryURL") (typedLit "http://example.org/js/square.js" (xsd "anyURI")),
    tr (ex "square") (sh "jsFunctionName") (strLit "square") ]

/-- 8.1 `BIND (ex:square(4) AS ?s)`: a Number result with sh:returnType xsd:integer becomes
    "16"^^xsd:integer (8.2). -/
theorem ex_square_fn :
    callJsFunction jsRepaired toyCore sgSquareFn [] (ex "square") [some (intLit 4)] = some (intLit 16) := by decide +kernel

/-- SHACL-JS functions inside SHACL-AF node expressions: `[ ex:square ( 4 ) ]`. -/
def jsParams : Params := { toyParams with ext := jsExt jsRepaired toyCore }

theorem ex_square_node_expr :
    evalNode jsParams (sgSquareFn ++ [tr (b "e") (ex "square") (b "l")] ++ list1 "l" (intLit 4)) [] (ex "x") (b "e") =
      [intLit 16] := by decide +kernel

/-- 8.2 result conversion: String → xsd:string; Boolean → xsd:boolean; a non-integer Number
    with return type xsd:integer falls back to xsd:decimal; undefined → no result. -/
theorem ex_js_result_conversion :
    jsFunctionResult jsRepaired none (.str "x") = some (strLit "x") ∧
    jsFunctionResult jsRepaired none (.bool true) = some trueT ∧
    jsFunctionResult jsRepaired (some (.iri (xsd "integer"))) (.num { mant := 25, exp := 1 }) =
      some (typedLit "2.5" (xsd "decimal")) ∧
    jsFunctionResult jsRepaired none .undef = none := by decide +kernel

/-! ## 9.1 JavaScript rule -/

def sgJsRule (typed : Bool) : Graph :=
  [ a (ex "RectangleShape") (sh "NodeShape"), tr (ex "RectangleShape") (sh "targetClass") (ex "Rectangle"),
    tr (ex "RectangleShape") (sh "rule") (b "r"),
    tr (b "r") (sh "jsFunctionName") (strLit "computeArea"), tr (b "r") (sh "jsLibrary") (b "lib"),
    tr (b "lib") (sh "jsLibraryURL") (typedLit "http://example.org/js/rectangle.js" (xsd "anyURI")) ] ++
  (if typed then [a (b "r") (sh "JSRule")] else [])

def dgJsRect : Graph :=
  [ a (ex "ExampleRectangle") (ex "Rectangle"),
    tr (ex "ExampleRectangle") (ex "width") (intLit 7), tr (ex "ExampleRectangle") (ex "height") (intLit 8) ]

def jsParamsWith (E : JsEngine) : Params := { toyParams with ext := jsExt E toyCore }

/-- 9.1 "Inferred triples: ex:ExampleRectangle ex:area 56 ." (code namespace = data
    namespace). -/
theorem ex_js_rule : (inferredTriples (jsParamsWith jsRepaired) (sgJsRule true) dgJsRect).toOption =
    some [tr (ex "ExampleRectangle") (ex "area") (intLit 56)] := by decide +kernel

/-- Observation 16: with the namespace the example code hard-wires, `it.next()` returns null
    and the rule fails. -/
theorem ex_js_rule_as_written : (inferredTriples (jsParamsWith jsAsWritten) (sgJsRule true) dgJsRect).toBool = false := by
  decide +kernel

/-- Observation 13: the example marks `a sh:JSRule` as "This triple is optional"; without it
    the rule has no rule type (SHACL-AF 8.2 rule-type) and execution reports a failure. -/
theorem ex_js_rule_untyped : (inferredTriples (jsParamsWith jsRepaired) (sgJsRule false) dgJsRect).toBool = false := by
  decide +kernel

/-! ## 5 libraries, 10 targets -/

/-- 5 "A failure MUST be reported if the SHACL processor encounters a cyclic dependency between
    libraries"; "the same JavaScript library MUST NOT be executed more than once". -/
theorem ex_libraries :
    (execLibraries jsRepaired [tr (b "l1") (sh "jsLibrary") (b "l2"), tr (b "l2") (sh "jsLibrary") (b "l1")] 10 [] [b "l1"] {}).toBool = false ∧
    ((execLibraries jsRepaired [tr (b "l1") (sh "jsLibraryURL") (strLit "http://example.org/js/square.js"),
        tr (b "l2") (sh "jsLibrary") (b "l1")] 10 [] [b "l1", b "l2", b "l1"] {}).toOption.map (·.code)) =
      some ["square.js"] := by decide +kernel

def dgPeopleJs : Graph :=
  [ a (ex "Alice") (ex "Person"), tr (ex "Alice") (ex "bornIn") (ex "USA"),
    a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "bornIn") (ex "Germany"),
    tr (ex "Carol") (ex "bornIn") (ex "USA") ]

def sgJsTargets : Graph :=
  [ a (ex "AllShape") (sh "NodeShape"), tr (ex "AllShape") (sh "target") (b "t"), a (b "t") (sh "JSTarget"),
    tr (b "t") (sh "jsFunctionName") (strLit "allPersons"), tr (b "t") (sh "jsLibrary") (b "lib"),
    tr (b "lib") (sh "jsLibraryURL") (typedLit "http://example.org/js/targets.js" (xsd "anyURI")),
    a (ex "BornInTarget") (sh "JSTargetType"), tr (ex "BornInTarget") (sh "parameter") (b "p"),
    tr (b "p") (sh "path") (ex "country"),
    tr (ex "BornInTarget") (sh "jsFunctionName") (strLit "bornIn"), tr (ex "BornInTarget") (sh "jsLibrary") (b "lib"),
    a (ex "GermanShape") (sh "NodeShape"), tr (ex "GermanShape") (sh "target") (b "g"),
    a (b "g") (ex "BornInTarget"), tr (b "g") (ex "country") (ex "Germany") ]

/-- 10.1 "The target nodes of T are the nodes in the Array returned by its execution against
    the data graph"; 10.2 "ex:country is passed into the function as values of $country". -/
theorem ex_js_targets :
    targetOf (jsParamsWith jsRepaired) sgJsTargets dgPeopleJs (ex "AllShape") = ([ex "Alice", ex "Bob"], []) ∧
    targetOf (jsParamsWith jsRepaired) sgJsTargets dgPeopleJs (ex "GermanShape") = ([ex "Bob"], []) := by decide +kernel

end Owl2Verify.SemWeb.Full.ShaclAf.Examples
