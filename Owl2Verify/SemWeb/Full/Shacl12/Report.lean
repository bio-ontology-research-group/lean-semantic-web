import Owl2Verify.SemWeb.Full.Shacl12.WellFormed

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Report

  SHACL 1.2 Core 6.5 / 6.6 graph links, 6.9 validation report (conformance-disallow set, node
  assignment count, assignments), 6.9.3.1 incomplete data, and the top-level validation with
  optional rule entailment (Inference Rules 6).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-- 6.9 validation report.  `conformanceDisallows` lists the disallowed set only when it is not
    the default (6.9.1.2 "If the validation process has used a set other than the default set,
    then the values of sh:conformanceDisallows MUST be exactly the members of that set");
    `nodeAssignmentCount` / `assignments` are the optional 6.9.1.5 / 6.9.1.6 data. -/
structure Report where
  conforms : Bool
  results : List Result
  conformanceDisallows : List Term
  nodeAssignmentCount : Nat
  assignments : List (Term × Term)
  shapesGraphWellFormed : Option Bool := none
deriving Repr

def defaultDisallowed : List Term := [sh "Violation", sh "Warning", sh "Info"]

/-- 6.9.1.2 "Presence of any sh:ValidationResult with a severity level in the set of
    disallowed severity levels MUST result in a sh:conforms value of false"; 6.8 a failure
    makes the validation fail (no report). -/
def mkReport (P : Params) (out : List (Term × Term) × List Result) : Report :=
  { conforms := !out.2.any (fun r => decide (r.severity ∈ P.disallowed)),
    results := out.2,
    conformanceDisallows := if setEq P.disallowed defaultDisallowed then [] else P.disallowed,
    nodeAssignmentCount := (dedup out.1).length,
    assignments := dedup out.1 }

/-- 6.7 validation of a data graph against a shapes graph, as a report. -/
def validationReport (P : Params) (SG DG : Graph) : Outcome Report :=
  (validateGraph P SG DG).map (mkReport P)

/-- The same, with the syntax check recorded (6.9.1.4 sh:shapesGraphWellFormed). -/
def validationReportChecked (P : Params) (SS : SparqlSyntax) (SG DG : Graph) : Outcome Report :=
  (validationReport P SG DG).map (fun r =>
    { r with shapesGraphWellFormed := some (violations P SS false SG).isEmpty })

/-- 6.5 "Every value of sh:shapesGraph is an IRI representing a graph that SHOULD be included
    into the shapes graph used to validate the data graph. The value of sh:shapesGraph may be a
    value of owl:versionIRI" (Example 27: "the union of ex:graph-shapes1 and ex:graph-shapes2
    graphs (and their owl:imports)"). -/
def linkedShapesGraph (st : Store) (DG : Graph) : Graph :=
  (allValuesOf DG (sh "shapesGraph")).flatMap (importedGraph st)

/-- 6.6 "A SHACL processor MAY use these values to determine the data graph when none is
    provided explicitly. Unlike for sh:shapesGraph, owl:imports statements in the graphs
    referenced by sh:dataGraph are not followed". -/
def linkedDataGraph (st : Store) (SG : Graph) : Graph :=
  (allValuesOf SG (sh "dataGraph")).flatMap (fun g => st.get g)

/-! ## 6.9.3.1 Incomplete data -/

/-- "The incompleteness values of a node n are the values of sh:incomplete for n in the data
    graph, together with the value nodes for n as focus node of each property shape p in the
    shapes graph that has sh:incomplete as its value for sh:path, where n is in the target of
    the shape p or in the target of the shape of a shape that has p as a value for
    sh:property." -/
def incompletenessValues (P : Params) (SG DG : Graph) (n : Term) : Outcome (List Term) := do
  let SGv := withVocab P.vocab SG
  let o := opsD P SGv
  let env := mkEnv P SGv (opsAt P SGv SGv.length)
  let ps := subjectsOf SGv (sh "path") (sh "incomplete")
  let vs ← mapM' (fun p => do
      let t1 ← o.targets DG p
      let t2 ← mapM' (fun s => o.targets DG s) (subjectsOf SGv (sh "property") p)
      if decide (n ∈ t1) || t2.any (fun l => decide (n ∈ l)) then valueNodesWith env SGv DG p n
      else pure []) ps
  pure (dedup (values DG n (sh "incomplete") ++ vs.flatten))

/-- "A node n is incomplete if false is not among the incompleteness values of n and at least
    one of the following conditions is met: 1. true is among the incompleteness values of n.
    2. n is an IRI that starts with, but is not equal to, the IRI of any subject that has true
    as its only value of sh:incompleteURIStart in the data graph. ... Literals are never
    incomplete." -/
def isIncomplete (P : Params) (SG DG : Graph) (n : Term) : Outcome Bool := do
  if n.isLiteral then pure false else
  let iv ← incompletenessValues P SG DG n
  let byStart := match n with
    | .iri u => (allSubjectsOf DG (sh "incompleteURIStart")).any (fun s =>
        values DG s (sh "incompleteURIStart") = [trueT] &&
        (match s with | .iri su => strPrefix su u && su ≠ u | _ => false))
    | _ => false
  pure (!decide (falseT ∈ iv) && (decide (trueT ∈ iv) || byStart))

/-! ## Top level -/

/-- Validation with rule entailment (Inference Rules 6): the data graph that gets validated is
    the evaluation graph. -/
def validateWithRules (P : Params) (RP : RuleParams) (SG DG : Graph) : Outcome Report := do
  let EG ← evaluationGraph P RP SG DG
  validationReport P SG EG

end Owl2Verify.SemWeb.Full.Shacl12
