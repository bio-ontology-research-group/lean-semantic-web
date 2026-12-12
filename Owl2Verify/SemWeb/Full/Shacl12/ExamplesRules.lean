import Owl2Verify.SemWeb.Full.Shacl12.Report

/-!
  Owl2Verify.SemWeb.Full.Shacl12.ExamplesRules

  Examples of SHACL 1.2 Inference Rules (WD 9 December 2026), SHACL-SPARQL pre-binding and the
  Core well-formedness checker.  Expected values are quoted from the documents.  Where an
  example needs SPARQL, the SPARQL engine parameter is instantiated by a stub that answers that
  one query (the stub is the parameter, not part of the translation).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12.ExamplesRules
open Owl2Verify.SemWeb.Full.Shacl12

def b (s : String) : Term := .bnode s
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (s o : Term) : Triple := ⟨s, rdf "type", o⟩
def xs (l : String) : Term := .iri (xsd l)

def PL : Params := { lib := true }

/-- Example 8 "The rule set ex:RuleSet1 contains ex:Rule1 and ex:Rule2 (via ex:RuleSet2), while
    ex:RuleSet2 contains only ex:Rule2." -/
def ex8SG : Graph := [a (ex "Rule1") (sh "SPARQLRule"), tr (ex "Rule1") (sh "construct") (strLit "..."),
  a (ex "Rule2") (sh "SPARQLRule"), tr (ex "Rule2") (sh "construct") (strLit "..."),
  a (ex "RuleSet1") (sh "RuleSet"), tr (ex "RuleSet1") (sh "includesRuleSet") (ex "RuleSet2"),
  tr (ex "RuleSet1") (sh "hasRule") (ex "Rule1"), a (ex "RuleSet2") (sh "RuleSet"),
  tr (ex "RuleSet2") (sh "hasRule") (ex "Rule2")]
example : setEq (ruleSetRules ex8SG (ex "RuleSet1")) [ex "Rule1", ex "Rule2"] = true := by decide +kernel
example : ruleSetRules ex8SG (ex "RuleSet2") = [ex "Rule2"] := by decide +kernel
/-- 4 "The default rule set of a graph is the set of all rules in the graph" (with the
    vocabulary axiom sh:SPARQLRule ⊑ sh:Rule). -/
example : setEq (rulesOf (withVocab true ex8SG)) [ex "Rule1", ex "Rule2"] = true := by decide +kernel

/-- Example 12 "any instance of ex:Rectangle where the width equals the height will receive an
    extra rdf:type ex:Square triple"; inferred: "ex:SquareRectangle rdf:type ex:Square". -/
def ex12SG : Graph := [a (ex "Rectangle") (sh "ShapeClass"),
  tr (ex "Rectangle") (sh "property") (b "h"), tr (b "h") (sh "path") (ex "height"), tr (b "h") (sh "datatype") (xs "integer"),
  tr (b "h") (sh "maxCount") (intLit 1), tr (b "h") (sh "minCount") (intLit 1),
  tr (ex "Rectangle") (sh "property") (b "w"), tr (b "w") (sh "path") (ex "width"), tr (b "w") (sh "datatype") (xs "integer"),
  tr (b "w") (sh "maxCount") (intLit 1), tr (b "w") (sh "minCount") (intLit 1),
  tr (ex "Rectangle") (sh "rule") (b "r"), a (b "r") (sh "TripleRule"),
  tr (b "r") (sh "predicate") (rdf "type"), tr (b "r") (sh "object") (ex "Square"),
  tr (b "r") (sh "condition") (ex "Rectangle"), tr (b "r") (sh "condition") (b "c"),
  tr (b "c") (sh "property") (b "cp"), tr (b "cp") (sh "path") (ex "width"), tr (b "cp") (sh "equals") (ex "height"),
  tr (ex "SG") (sh "entailment") (sh "RulesEntailment")]
def ex12DG : Graph := [a (ex "InvalidRectangle") (ex "Rectangle"),
  a (ex "NonSquareRectangle") (ex "Rectangle"), tr (ex "NonSquareRectangle") (ex "height") (intLit 2),
  tr (ex "NonSquareRectangle") (ex "width") (intLit 3),
  a (ex "SquareRectangle") (ex "Rectangle"), tr (ex "SquareRectangle") (ex "height") (intLit 4),
  tr (ex "SquareRectangle") (ex "width") (intLit 4)]
example : okIs (evaluationGraph PL {} ex12SG ex12DG) (ex12DG ++ [a (ex "SquareRectangle") (ex "Square")]) = true := by decide +kernel

/-- Example 13 "a SHACL rules engine will infer a ex:childCount triple for any instance of
    ex:Person"; inferred: "ex:Dad ex:childCount 2". -/
def ex13SG : Graph := [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
  tr (ex "PersonShape") (sh "rule") (ex "R"), a (ex "R") (sh "TripleRule"), tr (ex "R") (sh "runOnce") trueT,
  tr (ex "R") (sh "predicate") (ex "childCount"), tr (ex "R") (sh "object") (b "o"),
  tr (b "o") (shnex "count") (b "p"), tr (b "p") (shnex "pathValues") (ex "child"),
  tr (ex "SG") (sh "entailment") (sh "RulesEntailment")]
def ex13DG : Graph := [a (ex "Dad") (ex "Person"), tr (ex "Dad") (ex "child") (ex "SomeDaughter"),
  tr (ex "Dad") (ex "child") (ex "SomeSon")]
example : okIs (evaluationGraph PL {} ex13SG ex13DG) (ex13DG ++ [tr (ex "Dad") (ex "childCount") (intLit 2)]) = true := by decide +kernel

/-- Example 7 (expected derived triples): "Derived triples, visible only while rules execute:
    ex:IncompleteRectangle ex:area 1 . ex:SmallRectangle ex:area 20 . ex:LargeRectangle ex:area
    110 . # Inferred triples: ex:IncompleteRectangle ex:isSmall true . ex:SmallRectangle
    ex:isSmall true ."  Parameters: sparql:multiply on integers; a CONSTRUCT stub for the rule's
    query `CONSTRUCT { $this ex:isSmall true . } WHERE { $this ex:area ?area . FILTER (?area <
    100) . }`. -/
def ex7SG : Graph := [a (ex "RectangleShape") (sh "NodeShape"), tr (ex "RectangleShape") (sh "targetClass") (ex "Rectangle"),
  tr (ex "RectangleShape") (sh "property") (ex "RA"), tr (ex "RectangleShape") (sh "rule") (ex "CS"),
  a (ex "RA") (sh "PropertyShape"), tr (ex "RA") (sh "path") (ex "area"), tr (ex "RA") (sh "defaultValue") (intLit 1),
  tr (ex "RA") (sh "values") (b "m"), tr (b "m") (sparqlFn "multiply") (b "l0"),
  tr (b "l0") (rdf "first") (b "pw"), tr (b "l0") (rdf "rest") (b "l1"),
  tr (b "l1") (rdf "first") (b "ph"), tr (b "l1") (rdf "rest") (rdf "nil"),
  tr (b "pw") (shnex "pathValues") (ex "width"), tr (b "ph") (shnex "pathValues") (ex "height"),
  a (ex "CS") (sh "SPARQLRule"), tr (ex "CS") (sh "expectedPredicate") (ex "area"),
  tr (ex "CS") (sh "construct") (strLit "CONSTRUCT { $this ex:isSmall true . } WHERE { $this ex:area ?area . FILTER (?area < 100) . }"),
  tr (ex "SG") (sh "entailment") (sh "RulesEntailment")]
def ex7DG : Graph := [a (ex "IncompleteRectangle") (ex "Rectangle"),
  a (ex "SmallRectangle") (ex "Rectangle"), tr (ex "SmallRectangle") (ex "width") (intLit 4), tr (ex "SmallRectangle") (ex "height") (intLit 5),
  a (ex "LargeRectangle") (ex "Rectangle"), tr (ex "LargeRectangle") (ex "width") (intLit 11), tr (ex "LargeRectangle") (ex "height") (intLit 10)]
def mult (f : Term) (args : List SArg) : Option Term :=
  if f ≠ sparqlFn "multiply" then none else
  match args with
  | [.val x, .val y] => match intVal x, intVal y with | some i, some j => some (intLit (i * j)) | _, _ => none
  | _ => none
def smallStub (_q : String) (evalG _base : Graph) (μ : Solution) : Option Graph :=
  match μ.get "this" with
  | some t => some ((values evalG t (ex "area")).filterMap (fun ar => match intVal ar with
      | some i => if i < 100 then some (tr t (ex "isSmall") trueT) else none
      | none => none))
  | none => some []
def P7 : Params := { lib := true, sparqlCall := mult }
example : okIs (evaluationGraph P7 { construct := smallStub } ex7SG ex7DG)
  (ex7DG ++ [tr (ex "IncompleteRectangle") (ex "isSmall") trueT, tr (ex "SmallRectangle") (ex "isSmall") trueT]) = true := by decide +kernel

/-- 6 "validation engines that do not support a given entailment regime MUST signal a failure
    if the shapes graph uses it as a value of sh:entailment." -/
example : isFail (evaluationGraph PL {} [tr (ex "SG") (sh "entailment") (ex "SomeRegime")] []) = true := by decide +kernel

/-! ### SHACL-SPARQL Appendix A -/

/-- "Replace(X, μ) to replace each occurrence Y of a Basic Graph Pattern, Property Path
    Expression, Graph(Var, pattern) in X with join(Y, Table(μ))": one Table(μ) per leaf. -/
def alg1 : Alg := .union (.join (.bgp 1) (.path 2)) (.filter 0 (.graphVar "g" (.bgp 3)))
example : (replaceAlg [("this", ex "A")] alg1).tables [("this", ex "A")] = alg1.leaves := by decide
/-- "SPARQL queries MUST not contain a MINUS clause"; VALUES only restricted when it mentions a
    potentially pre-bound variable (changed in 1.2). -/
example : prebindingOK true (potentiallyPrebound false ["minCount"] [])
  { hasMinus := false, valuesVars := ["x"], asVars := [], hasService := false } = true := by decide
example : prebindingOK true (potentiallyPrebound false [] [])
  { hasMinus := false, valuesVars := ["this"], asVars := [], hasService := false } = false := by decide
example : prebindingOK true (potentiallyPrebound true [] [])
  { hasMinus := false, valuesVars := [], asVars := ["value"], hasService := false } = false := by decide

/-! ### Syntax rules (Core 6.12) -/

/-- Example 14's shapes graph is free of syntax-rule violations. -/
def ex14SG : Graph := [
  a (ex "AdultPerson") (sh "NodeShape"), tr (ex "AdultPerson") (sh "targetWhere") (b "w"),
  tr (b "w") (sh "class") (ex "Person"), tr (b "w") (sh "property") (b "wp"),
  tr (b "wp") (sh "path") (ex "age"), tr (b "wp") (sh "minCount") (intLit 1),
  tr (b "wp") (sh "minInclusive") (intLit 18)]
example : violations {} {} false ex14SG = [] := by decide +kernel
/-- "minCount-scope: sh:minCount ... node shapes cannot have" and "nodeKind-in" (sh:TripleTerm
    is a node kind in 1.2; sh:Foo is not). -/
def badSG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "minCount") (intLit 1),
  tr (ex "S") (sh "nodeKind") (sh "Foo")]
example : setEq ((violations {} {} false badSG).map (·.1)) ["minCount-scope", "nodeKind-in"] = true := by decide +kernel
def okKindSG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "nodeKind") (sh "TripleTerm")]
example : violations {} {} false okKindSG = [] := by decide +kernel

end Owl2Verify.SemWeb.Full.Shacl12.ExamplesRules
