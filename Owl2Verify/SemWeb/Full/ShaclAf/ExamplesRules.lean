import Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.ExamplesRules

  The worked examples of Sec. 8 (SHACL rules) of SHACL Advanced Features, run with the
  example parameters.  Expected values come from the document: the inferred triples it lists
  ("ex:SquareRectangle rdf:type ex:Square .", "ex:ExampleRectangle ex:area 56 ."), and the
  meaning it states for the uncle/cousin rules of 8.2.2 and the policies of 8.3 / 8.4.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf.Examples

open Owl2Verify.SemWeb.Full.ShaclAf

/-! ## 8.1 triple rule: squares -/

/-- Property shape [ sh:path p ; sh:datatype xsd:integer ; sh:maxCount 1 ; sh:minCount 1 ]. -/
def intProp (node : String) (p : String) : Graph :=
  [ tr (b node) (sh "path") (ex p), tr (b node) (sh "datatype") (.iri (xsd "integer")),
    tr (b node) (sh "maxCount") (intLit 1), tr (b node) (sh "minCount") (intLit 1) ]

def sgSquare : Graph :=
  [ a (ex "Rectangle") (rdfs "Class"), a (ex "Rectangle") (sh "NodeShape"),
    tr (ex "Rectangle") (rdfs "label") (strLit "Rectangle"),
    tr (ex "Rectangle") (sh "property") (b "ph"), tr (ex "Rectangle") (sh "property") (b "pw") ] ++
  intProp "ph" "height" ++ intProp "pw" "width" ++
  [ tr (ex "Rectangle") (sh "rule") (b "r"), a (b "r") (sh "TripleRule"),
    tr (b "r") (sh "subject") (sh "this"), tr (b "r") (sh "predicate") (rdf "type"),
    tr (b "r") (sh "object") (ex "Square"),
    tr (b "r") (sh "condition") (ex "Rectangle"), tr (b "r") (sh "condition") (b "c"),
    tr (b "c") (sh "property") (b "cp"), tr (b "cp") (sh "path") (ex "width"),
    tr (b "cp") (sh "equals") (ex "height") ]

def dgSquare : Graph :=
  [ a (ex "InvalidRectangle") (ex "Rectangle"),
    a (ex "NonSquareRectangle") (ex "Rectangle"),
    tr (ex "NonSquareRectangle") (ex "height") (intLit 2), tr (ex "NonSquareRectangle") (ex "width") (intLit 3),
    a (ex "SquareRectangle") (ex "Rectangle"),
    tr (ex "SquareRectangle") (ex "height") (intLit 4), tr (ex "SquareRectangle") (ex "width") (intLit 4) ]

/-- 8.1 "For the data graph above, a SHACL rules engine will produce the following inferred
    triples: ex:SquareRectangle rdf:type ex:Square ." -/
theorem ex_square : (inferredTriples toyParams sgSquare dgSquare).toOption = some [a (ex "SquareRectangle") (ex "Square")] := by
  decide +kernel

theorem ex_square_wellformed : wellFormedAf toyParams sgSquare = true := by decide +kernel

/-! ## 8.1 SPARQL rule and triple rule: areas -/

def sgRectShape : Graph :=
  [ a (ex "RectangleShape") (sh "NodeShape"), tr (ex "RectangleShape") (sh "targetClass") (ex "Rectangle"),
    tr (ex "RectangleShape") (sh "property") (b "pw"), tr (ex "RectangleShape") (sh "property") (b "ph") ] ++
  intProp "pw" "width" ++ intProp "ph" "height"

def sgAreaSparql : Graph :=
  prefixDeclTriples ++ sgRectShape ++
  [ a (ex "RectangleRulesShape") (sh "NodeShape"), tr (ex "RectangleRulesShape") (sh "targetClass") (ex "Rectangle"),
    tr (ex "RectangleRulesShape") (sh "rule") (b "r"), a (b "r") (sh "SPARQLRule"),
    tr (b "r") (sh "prefixes") (ex ""), tr (b "r") (sh "construct") (strLit qArea),
    tr (b "r") (sh "condition") (ex "RectangleShape") ]

def dgArea : Graph :=
  [ a (ex "ExampleRectangle") (ex "Rectangle"),
    tr (ex "ExampleRectangle") (ex "width") (intLit 7), tr (ex "ExampleRectangle") (ex "height") (intLit 8),
    a (ex "InvalidRectangle") (ex "Rectangle"), tr (ex "InvalidRectangle") (ex "width") (intLit 7) ]

/-- 8.1 "Inferred triples: ex:ExampleRectangle ex:area 56 ." (SPARQL rule). -/
theorem ex_area_sparql : (inferredTriples toyParams sgAreaSparql dgArea).toOption =
    some [tr (ex "ExampleRectangle") (ex "area") (intLit 56)] := by decide +kernel

/-- The triple-rule variant: sh:object [ ex:multiply ( [ sh:path ex:width ] [ sh:path
    ex:height ] ) ], with ex:multiply the SPARQL-based function of 5.1. -/
def sgAreaTriple : Graph :=
  sgRectShape ++
  [ a (ex "multiply") (sh "SPARQLFunction"),
    tr (ex "multiply") (sh "parameter") (b "op1"), tr (b "op1") (sh "path") (ex "op1"),
    tr (ex "multiply") (sh "parameter") (b "op2"), tr (b "op2") (sh "path") (ex "op2"),
    tr (ex "multiply") (sh "returnType") (.iri (xsd "integer")),
    tr (ex "multiply") (sh "select") (strLit qMul),
    a (ex "RectangleRulesShape") (sh "NodeShape"), tr (ex "RectangleRulesShape") (sh "targetClass") (ex "Rectangle"),
    tr (ex "RectangleRulesShape") (sh "rule") (b "r"), a (b "r") (sh "TripleRule"),
    tr (b "r") (sh "subject") (sh "this"), tr (b "r") (sh "predicate") (ex "area"),
    tr (b "r") (sh "object") (b "o"), tr (b "o") (ex "multiply") (b "l1") ] ++
  list2 "l1" "l2" (b "w") (b "h") ++
  [ tr (b "w") (sh "path") (ex "width"), tr (b "h") (sh "path") (ex "height"),
    tr (b "r") (sh "condition") (ex "RectangleShape") ]

/-- 8.1 "The following variation produces the same results as the SPARQL rule, but uses a
    Triple rule." -/
theorem ex_area_triple : (inferredTriples toyParams sgAreaTriple dgArea).toOption =
    some [tr (ex "ExampleRectangle") (ex "area") (intLit 56)] := by decide +kernel

theorem ex_area_wellformed : wellFormedAf toyParams sgAreaSparql = true ∧ wellFormedAf toyParams sgAreaTriple = true := by
  decide +kernel

/-! ## 8.2.2 execution order: uncles and cousins -/

def sgFamily (o1 o2 : Int) : Graph :=
  prefixDeclTriples ++
  [ a (ex "RuleOrderExampleShape") (sh "NodeShape"), tr (ex "RuleOrderExampleShape") (sh "targetClass") (ex "Person"),
    tr (ex "RuleOrderExampleShape") (sh "rule") (b "ru"), a (b "ru") (sh "SPARQLRule"),
    tr (b "ru") (sh "prefixes") (ex ""), tr (b "ru") (sh "order") (intLit o1), tr (b "ru") (sh "construct") (strLit qUncle),
    tr (ex "RuleOrderExampleShape") (sh "rule") (b "rc"), a (b "rc") (sh "SPARQLRule"),
    tr (b "rc") (sh "prefixes") (ex ""), tr (b "rc") (sh "order") (intLit o2), tr (b "rc") (sh "construct") (strLit qCousin) ]

def dgFamily : Graph :=
  [ a (ex "Bob") (ex "Person"), a (ex "Carl") (ex "Person"), a (ex "Dave") (ex "Person"), a (ex "Eve") (ex "Person"),
    tr (ex "Bob") (ex "parent") (ex "Carl"), tr (ex "Carl") (ex "sibling") (ex "Dave"),
    tr (ex "Dave") (ex "gender") (ex "male"), tr (ex "Eve") (ex "parent") (ex "Dave") ]

/-- 8.2.2 "sh:order 1 ; # Will be evaluated before 2": the cousin rule sees the inferred
    uncle (ex:Dave), so ex:Bob's cousin ex:Eve (child of the uncle) is inferred. -/
theorem ex_order_12 : (inferredTriples toyParams (sgFamily 1 2) dgFamily).toOption =
    some [tr (ex "Bob") (ex "uncle") (ex "Dave"), tr (ex "Bob") (ex "cousin") (ex "Eve")] := by decide +kernel

/-- 8.4 "If two rules have the same execution order then their newly inferred triples are not
    visible to each other": with equal orders no cousin is inferred. -/
theorem ex_order_equal : (inferredTriples toyParams (sgFamily 1 1) dgFamily).toOption =
    some [tr (ex "Bob") (ex "uncle") (ex "Dave")] := by decide +kernel

/-- 8.2.2 "rules with larger values will be executed after those with smaller values":
    reversing the orders loses the cousin. -/
theorem ex_order_21 : (inferredTriples toyParams (sgFamily 2 1) dgFamily).toOption =
    some [tr (ex "Bob") (ex "uncle") (ex "Dave")] := by decide +kernel

/-! ## 8.2.3 deactivation, 8.3 entailment, 8.4 failures -/

/-- 8.2.3 "Deactivated rules are ignored by the rules engine." -/
theorem ex_deactivated :
    (inferredTriples toyParams (sgSquare ++ [tr (b "r") (sh "deactivated") trueT]) dgSquare).toOption = some [] := by decide +kernel

/-- 8.4 "If a rules engine is not able to execute a given rule because it does not support any
    of the rule types of the rule, then it reports a failure." -/
theorem ex_unsupported :
    (inferredTriples toyParams [ tr (ex "S") (sh "targetNode") (ex "x"), tr (ex "S") (sh "rule") (b "r"),
      a (b "r") (ex "MyRuleType") ] []).toBool = false := by decide +kernel

/-- 8.3 "validation engines that do not support the SHACL rules entailment regime MUST signal a
    failure if this triple is present"; engines that support it run the rules first. -/
def sgEnt : Graph := sgSquare ++ [ tr (.iri "http://example.org/my-shapes") (sh "entailment") (sh "Rules") ]

theorem ex_entailment :
    (validateWithEntailment toyParams false (fun _ DG => DG.length) sgEnt dgSquare).toBool = false ∧
    (validateWithEntailment toyParams true (fun _ DG => DG.length) sgEnt dgSquare).toOption = some (dgSquare.length + 1) := by
  decide +kernel

/-- Appendix A: a triple rule without sh:object violates TripleRule-object. -/
theorem ex_syntax_violation :
    ((syntaxViolations toyParams (sgSquare.filter (fun t => t.p ≠ sh "object"))).filter
      (fun r => !r.2.isEmpty)).map (·.1) = ["TripleRule-object"] := by decide +kernel

end Owl2Verify.SemWeb.Full.ShaclAf.Examples
