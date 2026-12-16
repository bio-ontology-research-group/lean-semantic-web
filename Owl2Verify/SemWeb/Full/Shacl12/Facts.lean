import Owl2Verify.SemWeb.Full.Shacl12.Report

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Facts

  General theorems about the translation, and the checks behind the Observations of the
  coverage file (audit/semweb/coverage/shacl12.md).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12.Facts
open Owl2Verify.SemWeb.Full.Shacl12

def b (s : String) : Term := .bnode s
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (s o : Term) : Triple := ⟨s, rdf "type", o⟩
def xs (l : String) : Term := .iri (xsd l)

/-! ## General theorems -/

/-- 6.9.2.8 rule 1: a severity on a reifier of a constraint triple wins. -/
theorem severity_reifier_first (SG : Graph) (s : Term) (c : Constraint) (v : Term) (vs : List Term)
    (h : reifierValues SG s c (sh "severity") = v :: vs) : resultSeverity SG s c = v := by
  simp [resultSeverity, h]

/-- 6.9.2.8 rules 2 and 3: without reifier severities, the shape's severity, else sh:Violation. -/
theorem severity_shape_then_default (SG : Graph) (s : Term) (c : Constraint)
    (h : reifierValues SG s c (sh "severity") = []) :
    resultSeverity SG s c = (shapeSeverity SG s).getD (sh "Violation") := by
  simp [resultSeverity, h]

/-- 3.1.5 "Messages declared using reification have precedence over those declared at the
    surrounding shape." -/
theorem messages_reifier_first (SG : Graph) (s : Term) (c : Constraint) (m : Term) (ms : List Term)
    (h : reifierValues SG s c (sh "message") = m :: ms) : resultMessages SG s c = m :: ms := by
  simp [resultMessages, h]

/-- 6.8: with an empty disallowed set, every validation without failure conforms. -/
theorem conforms_empty_disallowed (P : Params) (rs : List Result) (h : P.disallowed = []) :
    conformsOf P (.ok rs) = .ok true := by
  simp [conformsOf, h, Except.map]

/-- 6.8 "and no failure has been reported by it": a failure is never conformance. -/
theorem failure_not_conforms (P : Params) (e : String) : conformsOf P (.error e) = .error e := rfl

/-- 6.9.1.2 "Presence of any sh:ValidationResult with a severity level in the set of disallowed
    severity levels MUST result in a sh:conforms value of false". -/
theorem disallowed_result_nonconforming (P : Params) (out : List (Term × Term) × List Result) (r : Result)
    (hr : r ∈ out.2) (hs : r.severity ∈ P.disallowed) : (mkReport P out).conforms = false := by
  simp only [mkReport, Bool.not_eq_false', List.any_eq_true]
  exact ⟨r, hr, by simp [hs]⟩

/-- Appendix A: Replace(X, μ) adds exactly one Table(μ) per BGP, path and Graph(Var, pattern)
    leaf, for algebra expressions that contain no Table(μ) yet. -/
theorem replace_tables (μ : Solution) (X : Alg) (h : X.tables μ = 0) :
    (replaceAlg μ X).tables μ = X.leaves := by
  induction X with
  | bgp i => simp [replaceAlg, Alg.tables, Alg.leaves, tableOf]
  | path i => simp [replaceAlg, Alg.tables, Alg.leaves, tableOf]
  | graphVar v p ih => simp_all [replaceAlg, Alg.tables, Alg.leaves, tableOf]
  | graphIri g p ih => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | join x y ihx ihy => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | leftJoin x y ihx ihy => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | union x y ihx ihy => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | filter e x ih => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | extend x v e ih => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | minus x y ihx ihy => simp_all [replaceAlg, Alg.tables, Alg.leaves]
  | table r => simp_all [replaceAlg, Alg.tables, Alg.leaves]

/-- 6.10.1.3: a triple term matches only sh:TripleTerm. -/
theorem tripleTerm_kind (s p o k : Term) : nodeKindMatches (.triple s p o) k = true ↔ k = sh "TripleTerm" := by
  simp [nodeKindMatches]

/-! ## Report examples (6.9) -/

/-- Example 29: a Warning result with "sh:conformanceDisallows sh:Violation" gives
    "sh:conforms true", and the non-default set is listed. -/
def warnResult : Result where
  focus := ex "Bob"
  path := some (ex "age")
  value := some (langLit "twenty two" "en")
  source := ex "PersonShape-age"
  comp := sh "DatatypeConstraintComponent"
  severity := sh "Warning"
  messages := []
example : (mkReport { disallowed := [sh "Violation"] } ([], [warnResult])).conforms = true := by decide +kernel
example : (mkReport { disallowed := [sh "Violation"] } ([], [warnResult])).conformanceDisallows = [sh "Violation"] := by decide +kernel
/-- With the default set (6.9.1.2 "The default set consists of sh:Violation, sh:Warning, and
    sh:Info") the same result makes the report non-conforming, and the set is not listed. -/
example : (mkReport {} ([], [warnResult])).conforms = false := by decide +kernel
example : (mkReport {} ([], [warnResult])).conformanceDisallows = [] := by decide +kernel
/-- Example 31: "sh:nodeAssignmentCount 1" for one shape assignment. -/
example : (mkReport {} ([(ex "PersonShape-age", ex "Bob")], [])).nodeAssignmentCount = 1 := by decide +kernel

/-! ## Datatypes (6.10.1.2) -/

/-- Examples 37/38 style check: "42"^^xsd:integer is well-typed, "4.0"^^xsd:integer and
    "abc"^^xsd:integer are ill-typed (XSD lexical space). -/
example : illTypedBuiltin { lex := "42", dt := xsd "integer" } = false := by decide
example : illTypedBuiltin { lex := "4.0", dt := xsd "integer" } = true := by decide
example : illTypedBuiltin { lex := "abc", dt := xsd "integer" } = true := by decide

/-! ## Observation checks -/

/-- Observation 3 (earlier finding SHACL-1, restated on the 1.2 definitions): the liar graph of
    audit/semweb/shacl.md.  No shape is recursive by 6.7.3, yet ex:P depends on its own
    negation through the sibling shapes of sh:qualifiedValueShapesDisjoint; this translation's
    unfolding never terminates and reports a failure (depth exhausted). -/
def liarSG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (ex "x"),
  tr (ex "S") (sh "property") (ex "P"), tr (ex "S") (sh "property") (ex "R"),
  a (ex "P") (sh "PropertyShape"), tr (ex "P") (sh "path") (ex "p"), tr (ex "P") (sh "qualifiedValueShape") (ex "Q"),
  tr (ex "P") (sh "qualifiedValueShapesDisjoint") trueT, tr (ex "P") (sh "qualifiedMinCount") (intLit 1),
  a (ex "R") (sh "PropertyShape"), tr (ex "R") (sh "path") (ex "r"), tr (ex "R") (sh "qualifiedValueShape") (ex "P"),
  tr (ex "R") (sh "qualifiedMinCount") (intLit 0), a (ex "Q") (sh "NodeShape")]
def liarDG : Graph := [tr (ex "x") (ex "p") (ex "x")]
example : [ex "S", ex "P", ex "R", ex "Q"].all (fun s => !isRecursiveShape liarSG s) = true := by decide +kernel
example : siblingShapes liarSG (ex "P") = [ex "P"] := by decide +kernel
example : isFail (validateFocus {} liarSG liarDG (ex "S") (ex "x")) = true := by decide +kernel

/-- Observation 1: sh:ShapeClass instances are shapes only with the vocabulary's subclass
    axiom sh:ShapeClass ⊑ sh:NodeShape (checked in ExamplesCore, Example 11). -/
example : isShaclInstance [a (ex "C") (sh "ShapeClass")] (ex "C") (sh "NodeShape") = false := by decide
example : isShaclInstance (withVocab true [a (ex "C") (sh "ShapeClass")]) (ex "C") (sh "NodeShape") = true := by decide +kernel

/-- Observation 2: the 3.1 shape definition lists the subjects of targets and the objects of
    shape-expecting parameters, not the values of sh:targetWhere; a where-target shape that is
    only used there and has no constraints is not a shape. -/
def whereOnly : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetWhere") (b "w")]
example : isShape whereOnly (paramsInUse {} whereOnly) (b "w") = false := by decide +kernel

/-- Observation 11 (Dynamic SHACL and the empty list): statically, "sh:in ()" allows no value;
    in Dynamic SHACL the value rdf:nil is an IRI expression whose output is ( rdf:nil ), so the
    value node rdf:nil is allowed. -/
def inNilSG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (rdf "nil"),
  tr (ex "S") (sh "in") (rdf "nil")]
def PD : Params := { lib := true, dynamic := true }
example : okIs ((validateGraph {} inNilSG []).map (·.2.length)) 1 = true := by decide +kernel
example : okIs ((validateGraph PD inNilSG []).map (·.2.length)) 0 = true := by decide +kernel

/-- Example 34 of Node Expressions (Dynamic SHACL at sh:in): "when the value of ex:country is
    ex:USA, it will look up the state codes that are linked to ex:USA". -/
def ex34SG : Graph := [a (ex "Address") (sh "ShapeClass"), tr (ex "Address") (sh "property") (ex "AS"),
  a (ex "AS") (sh "PropertyShape"), tr (ex "AS") (sh "path") (ex "state"), tr (ex "AS") (sh "in") (b "e"),
  tr (b "e") (shnex "pathValues") (b "l0"), tr (b "l0") (rdf "first") (ex "country"), tr (b "l0") (rdf "rest") (b "l1"),
  tr (b "l1") (rdf "first") (ex "stateCode"), tr (b "l1") (rdf "rest") (rdf "nil")]
def ex34DG : Graph := [a (ex "ArizonaAddress1") (ex "Address"), tr (ex "ArizonaAddress1") (ex "country") (ex "USA"),
  tr (ex "ArizonaAddress1") (ex "state") (strLit "AZ"),
  a (ex "QueenslandAddress1") (ex "Address"), tr (ex "QueenslandAddress1") (ex "country") (ex "Australia"),
  tr (ex "QueenslandAddress1") (ex "state") (strLit "QLD"),
  a (ex "BadAddress") (ex "Address"), tr (ex "BadAddress") (ex "country") (ex "USA"),
  tr (ex "BadAddress") (ex "state") (strLit "QLD")] ++
  (["ACT", "NSW", "NT", "QLD", "SA", "TAS", "VIC", "WA"].map (fun c => tr (ex "Australia") (ex "stateCode") (strLit c))) ++
  (["AL", "AK", "AZ", "AR"].map (fun c => tr (ex "USA") (ex "stateCode") (strLit c)))
/-- Both addresses of Example 32 conform; an address in the USA with state "QLD" does not
    (textual definition of sh:in, 6.10.9.3). -/
example : okIs ((validateGraph PD ex34SG ex34DG).map (·.2.map (·.focus))) [ex "BadAddress"] = true := by decide +kernel

/-- SPARQL 3.3.2: `{?lang}` and `{$lang}` in a message are replaced by the bound value (the
    message of the document's ex:LanguageConstraintComponentUsingSELECT); unbound names stay. -/
example : substMessage [("lang", strLit "de")]
    (strLit "Values are literals with language \"{?lang}\" / {$lang} / {?other}")
    = strLit "Values are literals with language \"de\" / de / {?other}" := by decide +kernel

end Owl2Verify.SemWeb.Full.Shacl12.Facts
