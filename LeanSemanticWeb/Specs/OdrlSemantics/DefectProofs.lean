import LeanSemanticWeb.Specs.OdrlSemantics.Examples
/-!
  LeanSemanticWeb.Specs.OdrlSemantics.DefectProofs

  Statements of specification defects of the ODRL Formal Semantics draft (batch d12):
  ODRL-SEMANTICS-O4, O12, O13.  (O16 concerns JSON-LD and is in the JsonLdRdf defect proofs.)
-/

namespace LeanSemanticWeb.Specs.OdrlSemantics.DefectProofs

open LeanSemanticWeb.Specs.OdrlSemantics
open LeanSemanticWeb.Specs.OdrlSemantics.Examples

/-- The text's reading of ActionReport (helper defined here): "typeReport ... targetReport ...
partyReport: the result of the evaluation of the party, it can be true or false", i.e. all
three reports carry a Boolean. -/
def allBoolean (r : ActionReport) : Bool :=
  r.typeReport.isSome && r.targetReport.isSome && r.partyReport.isSome

/-- ODRL-SEMANTICS-O4 (Evaluation Report; table A1): the document's own table A1 writes the
party report of A1-1 and A1-2 as "-" (here `none`), so the action reports of its example
violate "it can be true or false" (the helper `allBoolean`), while type and target reports are
Boolean. -/
theorem odrl_semantics_o4_party_report_not_boolean :
    let r1 := permissionReport ex permA1 reqA11 (empty "s")
    let r2 := permissionReport ex permA1 reqA12 (empty "s")
    allBoolean r1.actionReport = false ∧ allBoolean r2.actionReport = false ∧
    r1.actionReport.partyReport = none ∧ r1.actionReport.typeReport.isSome = true ∧
    r1.actionReport.targetReport.isSome = true := by
  decide +kernel

/-- The text's reading of the Evaluation Request (helper defined here): "it contains the
following properties: evaluatedAction ... evaluatedParty ... evaluatedTarget", all three
present. -/
def hasAllThree (r : EvaluationRequest) : Bool :=
  r.evaluatedParty.isSome && r.evaluatedTarget.isSome

/-- ODRL-SEMANTICS-O12 (Evaluation Request): the test-suite requests B11 and B12 have no
evaluatedParty, so they do not contain all three properties (helper `hasAllThree`), yet the
document's evaluator accepts them and the table B1 gives results (permitted / not-permitted).
The same requests as in the module's `b1_table`. -/
theorem odrl_semantics_o12_request_without_party :
    hasAllThree reqB11 = false ∧ hasAllThree reqB12 = false ∧
    reqB11.evaluatedParty = none ∧ reqB11.evaluatedTarget.isSome = true ∧
    permissionControl ex permB1 reqB11 (empty "s") = .permitted ∧
    permissionControl ex permB1 reqB12 (empty "s") = .notPermitted := by
  decide +kernel

/-- ODRL-SEMANTICS-O13 (Prefix table): the prefix `odrl-fs` is bound to the empty string
("to be defined"), and it is the only prefix of the table so bound, so a name `odrl-fs:x` has
no namespace to expand to (`expand` returns it unchanged in that case); and the namespace of
the test suite's state-of-the-world IRI (`Examples.currentTime`,
`https://w3id.org/force/sotw#...`) is the namespace of no prefix of the table either. -/
theorem odrl_semantics_o13_odrl_fs_undefined :
    prefixes.lookup "odrl-fs" = some "" ∧
    (prefixes.filter (·.2 == "")).map (·.1) = ["odrl-fs"] ∧
    (prefixes.all fun p => !(p.2 != "" && currentTime.startsWith p.2)) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.OdrlSemantics.DefectProofs
