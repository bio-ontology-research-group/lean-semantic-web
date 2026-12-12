import Owl2Verify.SemWeb.Full.Shacl12.Report

/-!
  Owl2Verify.SemWeb.Full.Shacl12.ExamplesExpr

  Examples of SHACL 1.2 Node Expressions (WD 16 November 2026).  Expected values are the
  "Evaluation trace" results and the prose of the document (quoted).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12.ExamplesExpr
open Owl2Verify.SemWeb.Full.Shacl12

def b (s : String) : Term := .bnode s
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (s o : Term) : Triple := ⟨s, rdf "type", o⟩
def lst (n : String) (ms : List Term) : Term × Graph :=
  let rec go (i : Nat) : List Term → Term × Graph
    | [] => (rdf "nil", [])
    | m :: rest =>
      let node := b (n ++ toString i)
      let r := go (i + 1) rest
      (node, [tr node (rdf "first") m, tr node (rdf "rest") r.1] ++ r.2)
  go 0 ms

def PL : Params := { lib := true }
/-- Evaluate a node expression with the operations of a full validator (conformance oracle). -/
def ev (SG DG : Graph) (f : Option Term) (e : Term) : Outcome (List Term) :=
  evalExprD (mkEnv PL SG (opsD PL SG)) DG f [] e

/-- Example 11: "Compute the intersection (nodes appearing in both lists): [ex:Person2,
    ex:Person4]". -/
def ex11SG : Graph :=
  let l := lst "l" [b "i1", b "i2"]
  [tr (b "e") (shnex "intersection") l.1, tr (b "i1") (shnex "instancesOf") (ex "Australian"),
   tr (b "i2") (shnex "instancesOf") (ex "German")] ++ l.2
def ex11DG : Graph := ([1, 2, 3, 4].map (fun i => a (ex ("Person" ++ toString i)) (ex "Australian"))) ++
  ([2, 4, 5].map (fun i => a (ex ("Person" ++ toString i)) (ex "German")))
example : (match ev ex11SG ex11DG none (b "e") with
  | .ok l => setEq l [ex "Person2", ex "Person4"] | .error _ => false) = true := by decide +kernel

/-- Example 12: "Concatenate the results in order: [ex:Parent1, ex:Parent2, ex:Sibling1,
    ex:Sibling2, ex:Sibling3]" (path values have implementation-dependent order; compared as
    the concatenation of the two sets). -/
def ex12SG : Graph :=
  let l := lst "l" [b "p", b "s"]
  [tr (b "e") (shnex "concat") l.1, tr (b "p") (shnex "pathValues") (ex "parent"),
   tr (b "s") (shnex "pathValues") (ex "sibling")] ++ l.2
def ex12DG : Graph := [tr (ex "Person1") (ex "parent") (ex "Parent1"), tr (ex "Person1") (ex "parent") (ex "Parent2"),
  tr (ex "Person1") (ex "sibling") (ex "Sibling1"), tr (ex "Person1") (ex "sibling") (ex "Sibling2"),
  tr (ex "Person1") (ex "sibling") (ex "Sibling3")]
example : okIs (ev ex12SG ex12DG (some (ex "Person1")) (b "e"))
  [ex "Parent1", ex "Parent2", ex "Sibling1", ex "Sibling2", ex "Sibling3"] = true := by decide +kernel

/-- Example 13: "Remove ex:Author1 from the nodes list, preserving order: ( ex:Author2
    ex:Author3 )". -/
def ex13SG : Graph := [tr (b "e") (shnex "nodes") (b "n"), tr (b "n") (shnex "pathValues") (ex "author"),
  tr (b "e") (shnex "remove") (b "r"), tr (b "r") (shnex "pathValues") (ex "authorOnLeave")]
def ex13DG : Graph := [tr (ex "PublisherA") (ex "author") (ex "Author1"), tr (ex "PublisherA") (ex "author") (ex "Author2"),
  tr (ex "PublisherA") (ex "author") (ex "Author3"), tr (ex "PublisherA") (ex "authorOnLeave") (ex "Author1")]
example : okIs (ev ex13SG ex13DG (some (ex "PublisherA")) (b "e")) [ex "Author2", ex "Author3"] = true := by decide +kernel
/-- 4.2.4 "removing ( 1 ) from ( 1 1 1 2 2 ) results in ( 2 2 )" (list expressions). -/
def rmSG : Graph :=
  let n := lst "n" [intLit 1, intLit 1, intLit 1, intLit 2, intLit 2]
  let r := lst "r" [intLit 1]
  [tr (b "e") (shnex "nodes") n.1, tr (b "e") (shnex "remove") r.1] ++ n.2 ++ r.2
example : okIs (ev rmSG [] none (b "e")) [intLit 2, intLit 2] = true := by decide +kernel

/-- Example 17: "Combine all results in order: ["Java", "Python", "SQL", "Python",
    "JavaScript", "Java", "DevOps"]" (each employee's skills in implementation-dependent order:
    compared per employee as sets via the total count and the distinct values). -/
def ex17SG : Graph := [tr (b "e") (shnex "nodes") (b "n"), tr (b "n") (shnex "pathValues") (ex "employee"),
  tr (b "e") (shnex "flatMap") (b "f"), tr (b "f") (shnex "pathValues") (ex "skill")]
def sk (s : String) : Term := langLit s "en"
def ex17DG : Graph := [tr (ex "CompanyA") (ex "employee") (ex "Employee1"), tr (ex "CompanyA") (ex "employee") (ex "Employee2"),
  tr (ex "CompanyA") (ex "employee") (ex "Employee3"),
  tr (ex "Employee1") (ex "skill") (sk "Java"), tr (ex "Employee1") (ex "skill") (sk "Python"), tr (ex "Employee1") (ex "skill") (sk "SQL"),
  tr (ex "Employee2") (ex "skill") (sk "Python"), tr (ex "Employee2") (ex "skill") (sk "JavaScript"),
  tr (ex "Employee3") (ex "skill") (sk "Java"), tr (ex "Employee3") (ex "skill") (sk "DevOps")]
example : okIs (ev ex17SG ex17DG (some (ex "CompanyA")) (b "e"))
  [sk "Java", sk "Python", sk "SQL", sk "Python", sk "JavaScript", sk "Java", sk "DevOps"] = true := by decide +kernel

/-- Example 20 shnex:count: "the list consisting of exactly one xsd:integer literal that is
    computed as the length of N, which is 0 if N is empty". -/
def ex20SG : Graph := [tr (b "e") (shnex "count") (b "p"), tr (b "p") (shnex "pathValues") (ex "hasTopConcept")]
def ex20DG : Graph := [tr (ex "S") (ex "hasTopConcept") (ex "C1"), tr (ex "S") (ex "hasTopConcept") (ex "C2")]
example : okIs (ev ex20SG ex20DG (some (ex "S")) (b "e")) [intLit 2] = true := by decide +kernel
example : okIs (ev ex20SG ex20DG (some (ex "T")) (b "e")) [intLit 0] = true := by decide +kernel

/-- Example 24: "the value of ex:hasDirector is false because ex:MyCompany lacks a value for
    ex:director." -/
def ex24SG : Graph :=
  let l := lst "l" [b "v", ex "HasDirectorShape"]
  [a (ex "HasDirectorShape") (sh "NodeShape"), tr (ex "HasDirectorShape") (sh "property") (b "dp"),
   tr (b "dp") (sh "path") (ex "director"), tr (b "dp") (sh "minCount") (intLit 1),
   a (ex "CompanyShape") (sh "NodeShape"), tr (ex "CompanyShape") (sh "targetClass") (ex "Company"),
   tr (ex "CompanyShape") (sh "property") (ex "HD"), a (ex "HD") (sh "PropertyShape"),
   tr (ex "HD") (sh "path") (ex "hasDirector"), tr (ex "HD") (sh "values") (b "e"),
   tr (b "e") (shnex "conformsToShape") l.1, tr (b "v") (shnex "var") (strLit "focusNode")] ++ l.2
def ex24DG : Graph := [a (ex "MyCompany") (ex "Company")]
example : okIs (ev ex24SG ex24DG (some (ex "MyCompany")) (b "e")) [falseT] = true := by decide +kernel
/-- The same through sh:values (6.9.4.2): the value node of ex:hasDirector is false. -/
example : okIs (valueNodesWith (mkEnv PL ex24SG (opsD PL ex24SG)) ex24SG ex24DG (ex "HD") (ex "MyCompany")) [falseT] = true := by decide +kernel

/-- Example 5: "the default value of the ex:loves relationship is the current instance of
    ex:Person, creating a self-reference." -/
def ex5SG : Graph := [a (ex "Person") (sh "ShapeClass"), tr (ex "Person") (sh "property") (ex "PL"),
  a (ex "PL") (sh "PropertyShape"), tr (ex "PL") (sh "path") (ex "loves"),
  tr (ex "PL") (sh "defaultValue") (b "v"), tr (b "v") (shnex "var") (strLit "focusNode")]
example : okIs (valueNodesWith (mkEnv PL ex5SG (opsD PL ex5SG)) ex5SG [] (ex "PL") (ex "Alice")) [ex "Alice"] = true := by decide +kernel
example : okIs (valueNodesWith (mkEnv PL ex5SG (opsD PL ex5SG)) ex5SG [tr (ex "Alice") (ex "loves") (ex "Bob")] (ex "PL") (ex "Alice")) [ex "Bob"] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Shacl12.ExamplesExpr
