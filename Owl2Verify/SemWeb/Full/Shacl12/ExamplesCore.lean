import Owl2Verify.SemWeb.Full.Shacl12.Report

/-!
  Owl2Verify.SemWeb.Full.Shacl12.ExamplesCore

  Examples of SHACL 1.2 Core (WD 4 December 2026), translated from the Turtle in the document.
  Expected values come from the prose next to each example (quoted), or, where the document
  states no outcome, from the textual definition of the component (said so in the comment).
  `{| ... |}` annotations are expanded into a reifier `r rdf:reifies <<( s p o )>>` plus the
  asserted triple, as in RDF 1.2 Turtle.
-/

namespace Owl2Verify.SemWeb.Full.Shacl12.ExamplesCore
open Owl2Verify.SemWeb.Full.Shacl12

def b (s : String) : Term := .bnode s
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (s o : Term) : Triple := ⟨s, rdf "type", o⟩
def xs (l : String) : Term := .iri (xsd l)
/-- `( m1 ... mk )` with list nodes `n0 .. n(k-1)`; returns the head and the triples. -/
def lst (n : String) (ms : List Term) : Term × Graph :=
  let rec go (i : Nat) : List Term → Term × Graph
    | [] => (rdf "nil", [])
    | m :: rest =>
      let node := b (n ++ toString i)
      let r := go (i + 1) rest
      (node, [tr node (rdf "first") m, tr node (rdf "rest") r.1] ++ r.2)
  go 0 ms
/-- `s p o {| q v ... |}` with reifier `r`. -/
def annot (r : Term) (s p o : Term) (pvs : List (Term × Term)) : Graph :=
  tr s p o :: tr r (rdf "reifies") (.triple s p o) :: pvs.map (fun pv => tr r pv.1 pv.2)

/-- Integer comparison as SPARQL `<=` / `<` on xsd:integer (parameter instance). -/
def ileT (x y : Term) : Option Bool := match intVal x, intVal y with
  | some i, some j => some (decide (i ≤ j)) | _, _ => none
def iltT (x y : Term) : Option Bool := match intVal x, intVal y with
  | some i, some j => some (decide (i < j)) | _, _ => none
def P0 : Params := { le := ileT, lt := iltT }

/-- (focus node, sh:value) pairs of a validation. -/
def fv (P : Params) (SG DG : Graph) : Outcome (List (Term × Option Term)) :=
  (validateGraph P SG DG).map (fun r => r.2.map (fun x => (x.focus, x.value)))
def setIs (r : Outcome (List (Term × Option Term))) (e : List (Term × Option Term)) : Bool :=
  match r with | .ok l => setEq l e | .error _ => false
def foci (r : Outcome (List (Term × Option Term))) : List Term :=
  match r with | .ok l => dedup (l.map (·.1)) | .error _ => [sh "FAILURE"]

/-! ### 3.1.3 targets -/

/-- Example 10 "ex:Alice is a focus node, because it is a SHACL instance of ex:Person which is
    both a class and a shape in the shapes graph." -/
def ex10SG : Graph := [a (ex "Person") (rdfs "Class"), a (ex "Person") (sh "NodeShape")]
def ex10DG : Graph := [a (ex "Alice") (ex "Person"), a (ex "NewYork") (ex "Place")]
example : okIs (targetOf P0 ex10SG ex10DG (ex "Person")) [ex "Alice"] = true := by decide +kernel
/-- Example 11 "ex:Person is declared as an instance of sh:ShapeClass, with the same
    interpretation" (with the vocabulary axioms; without them ex:Person is not a shape:
    Observation 1). -/
def ex11SG : Graph := [a (ex "Person") (sh "ShapeClass")]
example : okIs (targetOf P0 ex11SG ex10DG (ex "Person")) [ex "Alice"] = true := by decide +kernel
example : isShape (withVocab true ex11SG) (paramsInUse P0 (withVocab true ex11SG)) (ex "Person") = true := by decide +kernel
example : isShape ex11SG (paramsInUse P0 ex11SG) (ex "Person") = false := by decide +kernel
/-- Example 12 "only ex:Alice is validated against the given shape". -/
def ex12SG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetSubjectsOf") (ex "knows")]
def ex12DG : Graph := [tr (ex "Alice") (ex "knows") (ex "Bob"), tr (ex "Bob") (ex "livesIn") (ex "NewYork")]
example : okIs (targetOf P0 ex12SG ex12DG (ex "S")) [ex "Alice"] = true := by decide +kernel
/-- Example 13 "only ex:Bob is validated against the given shape". -/
def ex13SG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetObjectsOf") (ex "knows")]
example : okIs (targetOf P0 ex13SG ex12DG (ex "S")) [ex "Bob"] = true := by decide +kernel

/-- Example 14 "only ex:Bob is a focus node of ex:AdultPerson ... ex:Bob does not conform to
    ex:AdultPerson." -/
def ex14SG : Graph := [
  a (ex "AdultPerson") (sh "NodeShape"),
  tr (ex "AdultPerson") (sh "targetWhere") (b "w"),
  tr (b "w") (sh "class") (ex "Person"),
  tr (b "w") (sh "property") (b "wp"),
  tr (b "wp") (sh "path") (ex "age"),
  tr (b "wp") (sh "minCount") (intLit 1),
  tr (b "wp") (sh "minInclusive") (intLit 18),
  tr (ex "AdultPerson") (sh "property") (b "vp"),
  tr (b "vp") (sh "path") (ex "votedFor"),
  tr (b "vp") (sh "class") (ex "Person"),
  tr (b "vp") (sh "minCount") (intLit 1),
  tr (b "vp") (sh "maxCount") (intLit 1)]
def ex14DG : Graph := [a (ex "Alice") (ex "Person"), a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "age") (intLit 21)]
example : okIs (targetOf P0 ex14SG ex14DG (ex "AdultPerson")) [ex "Bob"] = true := by decide +kernel
example : okIs (conformsTo P0 ex14SG ex14DG (ex "Bob") (ex "AdultPerson")) false = true := by decide +kernel

/-- Example 15 "With the example data below, only ex:Alice is the target of the provided shape". -/
def ex15SG : Graph := [a (ex "PersonShape") (sh "NodeShape")]
def ex15DG : Graph := [a (ex "Alice") (ex "Person"), tr (ex "Alice") (sh "shape") (ex "PersonShape"), a (ex "Bob") (ex "Person")]
example : okIs (targetOf P0 ex15SG ex15DG (ex "PersonShape")) [ex "Alice"] = true := by decide +kernel

/-! ### 3.1.4 / 3.1.5 severities and messages -/

def tooLong : Term := typedLit "http://toomanycharacters" (xsd "anyURI")
def ex16Base (p1 : Graph) (p2 : Graph) : Graph :=
  [a (ex "MyShape") (sh "NodeShape"), tr (ex "MyShape") (sh "targetNode") (ex "MyInstance"),
   tr (ex "MyShape") (sh "property") (ex "P1"), tr (ex "MyShape") (sh "property") (ex "P2"),
   a (ex "P1") (sh "PropertyShape"), tr (ex "P1") (sh "path") (ex "myProperty"),
   a (ex "P2") (sh "PropertyShape"), tr (ex "P2") (sh "path") (ex "myProperty")] ++ p1 ++ p2
def msgs2 : List Term := [langLit "Too many characters" "en", langLit "Zu viele Zeichen" "de"]
/-- Example 16 (shape-level severity and messages). -/
def ex16SG : Graph := ex16Base
  [tr (ex "P1") (sh "minCount") (intLit 1), tr (ex "P1") (sh "datatype") (xs "string"),
   tr (ex "P1") (sh "severity") (sh "Warning")]
  ([tr (ex "P2") (sh "maxLength") (intLit 10)] ++ msgs2.map (tr (ex "P2") (sh "message")))
def ex16DG : Graph := [tr (ex "MyInstance") (ex "myProperty") tooLong]
def sevs (r : Outcome (List (Term × Term) × List Result)) : List (Term × Term × List Term) :=
  match r with | .ok x => x.2.map (fun y => (y.comp, y.severity, y.messages)) | .error _ => []
/-- Example 16's report: the datatype violation as sh:Warning ("Violations of sh:minCount and
    sh:datatype are produced as warnings"), and the maxLength violation as sh:Violation with the
    two messages ("The default severity here is sh:Violation"). -/
example : sevs (validateGraph P0 ex16SG ex16DG) =
  [(sh "DatatypeConstraintComponent", sh "Warning", []),
   (sh "MaxLengthConstraintComponent", sh "Violation", msgs2)] := by decide +kernel
/-- Example 17: the same with severities on reifiers (sh:minCount 1 {| sh:severity sh:Info |};
    sh:datatype xsd:string {| sh:severity sh:Warning |}). -/
def ex17SG : Graph := ex16Base
  (annot (b "r1") (ex "P1") (sh "minCount") (intLit 1) [(sh "severity", sh "Info")] ++
   annot (b "r2") (ex "P1") (sh "datatype") (xs "string") [(sh "severity", sh "Warning")])
  ([tr (ex "P2") (sh "maxLength") (intLit 10)] ++ msgs2.map (tr (ex "P2") (sh "message")))
example : sevs (validateGraph P0 ex17SG ex16DG) =
  [(sh "DatatypeConstraintComponent", sh "Warning", []),
   (sh "MaxLengthConstraintComponent", sh "Violation", msgs2)] := by decide +kernel
/-- Example 18: messages on a reifier of the sh:maxLength triple. -/
def ex18SG : Graph :=
  [a (ex "MyShape") (sh "NodeShape"), tr (ex "MyShape") (sh "targetNode") (ex "MyInstance"),
   tr (ex "MyShape") (sh "property") (ex "P"), a (ex "P") (sh "PropertyShape"),
   tr (ex "P") (sh "path") (ex "myProperty")] ++
  annot (b "r") (ex "P") (sh "maxLength") (intLit 10) (msgs2.map (fun m => (sh "message", m)))
example : sevs (validateGraph P0 ex18SG ex16DG) =
  [(sh "MaxLengthConstraintComponent", sh "Violation", msgs2)] := by decide +kernel

/-! ### 3.1.6 deactivation -/

def ex19Base : Graph := [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
  tr (ex "PersonShape") (sh "property") (ex "PN"), a (ex "PN") (sh "PropertyShape"), tr (ex "PN") (sh "path") (ex "name")]
def ex19DG : Graph := [a (ex "JohnDoe") (ex "Person")]
/-- Example 19 "With the following data, no constraint violation will be reported even though the
    instance does not have any value for ex:name." -/
def ex19SG : Graph := ex19Base ++ [tr (ex "PN") (sh "minCount") (intLit 1), tr (ex "PN") (sh "deactivated") trueT]
example : setIs (fv P0 ex19SG ex19DG) [] = true := by decide +kernel
/-- Example 20 "uses reification to deactivate just the sh:minCount constraint". -/
def ex20SG : Graph := ex19Base ++ annot (b "r") (ex "PN") (sh "minCount") (intLit 1) [(sh "deactivated", trueT)] ++
  [tr (ex "PN") (sh "maxCount") (intLit 1)]
example : setIs (fv P0 ex20SG ex19DG) [] = true := by decide +kernel
/-- Without the deactivation, ex:JohnDoe violates sh:minCount (textual definition 6.10.2.1). -/
def ex20SG' : Graph := ex19Base ++ [tr (ex "PN") (sh "minCount") (intLit 1), tr (ex "PN") (sh "maxCount") (intLit 1)]
example : setIs (fv P0 ex20SG' ex19DG) [(ex "JohnDoe", none)] = true := by decide +kernel

/-! ### 3.1.7 conditions -/

/-- Example 21 "The postal code is only required for addresses in the US."; ex:OtherAddress
    "Does not meet the condition, so the postal code is not required". -/
def ex21SG : Graph := [a (ex "USAddressShape") (sh "NodeShape"), tr (ex "USAddressShape") (sh "targetClass") (ex "Address"),
  tr (ex "USAddressShape") (sh "condition") (b "c"), tr (b "c") (sh "property") (b "cp"),
  tr (b "cp") (sh "path") (ex "country"), tr (b "cp") (sh "hasValue") (strLit "US"),
  tr (ex "USAddressShape") (sh "property") (b "pp"), tr (b "pp") (sh "path") (ex "postalCode"),
  tr (b "pp") (sh "minCount") (intLit 1)]
def ex21DG : Graph := [a (ex "ValidUSAddress") (ex "Address"), tr (ex "ValidUSAddress") (ex "country") (strLit "US"),
  tr (ex "ValidUSAddress") (ex "postalCode") (strLit "12345"),
  a (ex "InvalidUSAddress") (ex "Address"), tr (ex "InvalidUSAddress") (ex "country") (strLit "US"),
  a (ex "OtherAddress") (ex "Address"), tr (ex "OtherAddress") (ex "country") (strLit "DE")]
example : setIs (fv P0 ex21SG ex21DG) [(ex "InvalidUSAddress", none)] = true := by decide +kernel

/-- Example 22: condition on a nested property shape; ex:InvalidBusiness has a US address
    without postal code (the names say which business is valid). -/
def ex22SG : Graph := [a (ex "LB") (sh "NodeShape"), tr (ex "LB") (sh "targetClass") (ex "LocalBusiness"),
  tr (ex "LB") (sh "property") (b "a"), tr (b "a") (sh "path") (ex "address"), tr (b "a") (sh "minCount") (intLit 1),
  tr (b "a") (sh "node") (b "n"), a (b "n") (sh "NodeShape"), tr (b "n") (sh "property") (b "pc"),
  tr (b "pc") (sh "condition") (b "c"), tr (b "c") (sh "property") (b "cp"),
  tr (b "cp") (sh "path") (ex "country"), tr (b "cp") (sh "hasValue") (strLit "US"),
  tr (b "pc") (sh "path") (ex "postalCode"), tr (b "pc") (sh "minCount") (intLit 1)]
def ex22DG : Graph := [a (ex "ValidBusiness") (ex "LocalBusiness"),
  tr (ex "ValidBusiness") (ex "address") (b "d1"), tr (b "d1") (ex "country") (strLit "DE"),
  tr (ex "ValidBusiness") (ex "address") (b "d2"), tr (b "d2") (ex "country") (strLit "US"),
  tr (b "d2") (ex "postalCode") (strLit "12345"),
  a (ex "InvalidBusiness") (ex "LocalBusiness"), tr (ex "InvalidBusiness") (ex "address") (b "d3"),
  tr (b "d3") (ex "country") (strLit "US")]
example : setIs (fv P0 ex22SG ex22DG) [(ex "InvalidBusiness", some (b "d3"))] = true := by decide +kernel

/-! ### 6.9.3.1 incomplete data -/

/-- Example 32 "Both ex:Bob and ex:Carla violate the sh:minCount constraint, but a tool may
    elect to hide the violation for ex:Bob" (ex:Bob is declared incomplete). -/
def ex32SG : Graph := [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
  tr (ex "PersonShape") (sh "property") (b "e"), tr (b "e") (sh "path") (ex "email"), tr (b "e") (sh "minCount") (intLit 1)]
def ex32DG : Graph := [a (ex "Alice") (ex "Person"), tr (ex "Alice") (ex "email") (strLit "alice@example.org"),
  a (ex "Bob") (ex "Person"), tr (ex "Bob") (sh "incomplete") trueT, a (ex "Carla") (ex "Person")]
example : setIs (fv P0 ex32SG ex32DG) [(ex "Bob", none), (ex "Carla", none)] = true := by decide +kernel
example : okIs (isIncomplete P0 ex32SG ex32DG (ex "Bob")) true = true := by decide +kernel
example : okIs (isIncomplete P0 ex32SG ex32DG (ex "Carla")) false = true := by decide +kernel

/-- Example 33 "The violation for ex:Alice may therefore be hidden. The violation for ex:Bob is
    displayed normally, because his employer has been declared as complete using sh:incomplete
    false. ex:Carla conforms". -/
def comp (l : String) : Term := .iri ("http://example.org/companies/" ++ l)
def ex33SG : Graph := [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
  tr (ex "PersonShape") (sh "property") (b "w"), tr (b "w") (sh "path") (ex "worksFor"), tr (b "w") (sh "class") (ex "Company")]
def ex33DG : Graph := [tr (comp "") (sh "incompleteURIStart") trueT,
  a (ex "Alice") (ex "Person"), tr (ex "Alice") (ex "worksFor") (comp "ACME"),
  a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "worksFor") (comp "Globex"),
  tr (comp "Globex") (sh "incomplete") falseT,
  a (ex "Carla") (ex "Person"), tr (ex "Carla") (ex "worksFor") (comp "Initech"), a (comp "Initech") (ex "Company")]
example : setIs (fv P0 ex33SG ex33DG) [(ex "Alice", some (comp "ACME")), (ex "Bob", some (comp "Globex"))] = true := by decide +kernel
example : okIs (isIncomplete P0 ex33SG ex33DG (comp "ACME")) true = true := by decide +kernel
example : okIs (isIncomplete P0 ex33SG ex33DG (comp "Globex")) false = true := by decide +kernel
/-- "The subject of sh:incompleteURIStart itself is not included in the set of incomplete IRIs." -/
example : okIs (isIncomplete P0 ex33SG ex33DG (comp "")) false = true := by decide +kernel

/-- Example 34 "sh:values produces the value node true for each focus node of
    ex:WorkInProgressShape ... Both ex:Dave and ex:Erin violate the sh:minCount constraint, but a
    tool may elect to hide the violation for ex:Dave." -/
def ex34SG : Graph := ex32SG ++ [a (ex "WIP") (sh "NodeShape"), tr (ex "WIP") (sh "targetWhere") (b "tw"),
  tr (b "tw") (sh "path") (ex "status"), tr (b "tw") (sh "hasValue") (ex "WorkInProgress"),
  tr (ex "WIP") (sh "property") (b "ip"), tr (b "ip") (sh "path") (sh "incomplete"), tr (b "ip") (sh "values") trueT]
def ex34DG : Graph := [a (ex "Dave") (ex "Person"), tr (ex "Dave") (ex "status") (ex "WorkInProgress"),
  a (ex "Erin") (ex "Person"), tr (ex "Erin") (ex "status") (ex "Published")]
example : okIs (isIncomplete P0 ex34SG ex34DG (ex "Dave")) true = true := by decide +kernel
example : okIs (isIncomplete P0 ex34SG ex34DG (ex "Erin")) false = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Shacl12.ExamplesCore
