import Owl2Verify.SemWeb.Full.OdrlSemantics.Properties

/-!
# ODRL Formal Semantics: the document's examples and the example test suite

The examples A1, B1, C1, C2 (permissions), A2 (prohibition) and E42 (obligation) of
https://w3c.github.io/odrl/formal-semantics/, with the inputs of the example test suite
(`formal-semantics/examples/` in the w3c/odrl repository, commit a8080595 of 2 December 2026).
Expected values are copied from the document's tables (and, where marked, from the test suite's
compliance reports), never from what the code returns.

A concrete `Oracle` is needed to run them.  Its choices (all of them modelling choices, not
statements of the document):

* instants are numbers `yyyymmddhhmmss`; an `xsd:date` right operand is the instant at the start
  of that day (the document compares the `xsd:date` "2018-01-01" with a date-time);
* decimals are scaled by 100 ("5.00" is 500);
* `odrl:dateTime` of the evaluated action is the request parameter describing
  `sotw:CurrentXSDDateTime`; `odrl:resolution` is the parameter describing dbpedia
  `Dots_per_inch`; `ex:dayOfWeek` is computed from the date with Zeller's congruence;
* for a performed action a2, a left operand is looked up among its features, and a constraint
  with a unit also requires the feature `odrl:unit` to equal it;
* an action belongs to the class of a rule action iff the IRIs are equal (no `includedIn`
  hierarchy is needed by the examples); no collections; non-normative policy types are not
  considered.
-/

namespace Owl2Verify.SemWeb.Full.OdrlSemantics.Examples

open Owl2Verify.SemWeb.Full.OdrlSemantics

/-! ## A concrete oracle -/

/-- An ODRL vocabulary IRI. -/
def odrl (s : String) : Iri := "http://www.w3.org/ns/odrl/2/" ++ s
/-- An example IRI (`http://example.com/...`). -/
def exc (s : String) : Iri := "http://example.com/" ++ s

/-- The request feature for the current time used by the test suite. -/
def currentTime : Iri := "https://w3id.org/force/sotw#CurrentXSDDateTime"
/-- The request feature for print resolution used by the test suite. -/
def dpi : Iri := "http://dbpedia.org/resource/Dots_per_inch"
/-- The euro, as used in the examples. -/
def euro : Iri := "https://dbpedia.org/resource/Euro"
/-- The left operand `ex:dayOfWeek` of example C2 (`ex` is `http://example.com/ns#`). -/
def dayOfWeek : Iri := "http://example.com/ns#dayOfWeek"

/-- Day of the week of an instant `yyyymmddhhmmss` by Zeller's congruence (Gregorian). -/
def weekday (n : Int) : String :=
  let q := (n / 1000000) % 100
  let m0 := (n / 100000000) % 100
  let y0 := n / 10000000000
  let m := if m0 < 3 then m0 + 12 else m0
  let y := if m0 < 3 then y0 - 1 else y0
  let k := y % 100
  let j := y / 100
  let h := (q + (13 * (m + 1)) / 5 + k + k / 4 + j / 4 + 5 * j) % 7
  match h with
  | 0 => "Saturday" | 1 => "Sunday" | 2 => "Monday" | 3 => "Tuesday"
  | 4 => "Wednesday" | 5 => "Thursday" | _ => "Friday"

/-- The value of a left operand for the evaluated action a. -/
def leftValueReq (lo : Iri) (req : EvaluationRequest) : Option Value :=
  if lo == odrl "dateTime" then req.param currentTime
  else if lo == odrl "resolution" then req.param dpi
  else if lo == dayOfWeek then
    match req.param currentTime with
    | some (.num n) => some (.str (weekday n))
    | _ => none
  else none

/-- Operator semantics on values (numbers ordered, strings and IRIs only compared for
equality). -/
def compare : Operator → Value → Value → Bool
  | .eq, v, r => v == r
  | .neq, v, r => v != r
  | .lt, .num a, .num b => decide (a < b)
  | .lteq, .num a, .num b => decide (a ≤ b)
  | .gt, .num a, .num b => decide (a > b)
  | .gteq, .num a, .num b => decide (a ≥ b)
  | _, _, _ => false

/-- Satisfaction of a constraint by the evaluated action. -/
def satReq (c : Constraint) (req : EvaluationRequest) : Bool :=
  match leftValueReq c.leftOperand req with
  | some v => compare c.operator v c.rightOperand
  | none => false

/-- Satisfaction of a refinement by a performed action. -/
def satPerformed (c : Constraint) (a2 : PerformedAction) : Bool :=
  match a2.feature.lookup c.leftOperand with
  | some v =>
    compare c.operator v c.rightOperand
    && (match c.unit with
        | none => true
        | some u => a2.feature.lookup (odrl "unit") == some (.iri u))
  | none => false

/-- The concrete oracle used by the examples. -/
def ex : Oracle where
  belongsTo a r := a == r
  inCollection _ _ := false
  constraintSat c req _ := satReq c req
  refinementSat c req _ := satReq c req
  refinementSatBy c a2 _ := satPerformed c a2
  entityRefinementSat _ _ _ := true
  requestTime req _ :=
    match req.param currentTime with
    | some (.num n) => some n
    | _ => none
  considerNonNormative _ := false

/-- The document's statements about the days used in example C2: "2025-07-29T00:00:00 (it is
Tuesday)", "2025-08-03T00:00:00 (it is Sunday)". -/
theorem c2_days : weekday 20250729000000 = "Tuesday" ∧ weekday 20250803000000 = "Sunday" := by
  decide

/-- An empty state of the world ("empty" in the tables). -/
def empty (id : Iri) : SotW := { id := id }

/-- A request at an instant. -/
def reqAt (id act party target : Iri) (t : Int) : EvaluationRequest :=
  { id := id, evaluatedAction := act, evaluatedParty := some party,
    evaluatedTarget := some target, requestParameter := [⟨currentTime, .num t⟩] }

/-! ## A1: a constrained permission ("Evaluation of Constraints") -/

/-- Example A1 policy. -/
def policyA1 : Policy :=
  { uid := exc "policy/A1", type := .set,
    permission := [{
      id := exc "rule/A1", target := { uid := exc "document/1234" },
      assigner := some (exc "party/16"), action := { value := odrl "distribute" },
      constraint := [{ id := exc "constraint/A1", leftOperand := odrl "dateTime",
                       operator := .lt, rightOperand := .num 20180101000000 }] }] }

/-- A1 permission. -/
def permA1 : Permission := policyA1.permission.head!

/-- A1-1 request: "party:1 distributes document:1234 on 2017-12-19T15:00:00". -/
def reqA11 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/A11") (odrl "distribute") (exc "party/1")
    (exc "document/1234") 20171219150000
/-- A1-2 request: "... on 2019-12-19T15:00:00". -/
def reqA12 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/A12") (odrl "distribute") (exc "party/1")
    (exc "document/1234") 20191219150000

/-- Table A1: A1-1 "true, true, - | satisfied | active | permitted"; A1-2 "true, true, - |
not-satisfied | inactive | not-permitted". -/
theorem a1_table :
    let r1 := permissionReport ex permA1 reqA11 (empty "s")
    let r2 := permissionReport ex permA1 reqA12 (empty "s")
    (r1.actionReport.typeReport, r1.actionReport.targetReport, r1.actionReport.partyReport)
        = (some true, some true, none)
    ∧ r1.constraintReport.map (·.satisfactionState) = [.satisfied]
    ∧ r1.activationState = .active
    ∧ permissionControl ex permA1 reqA11 (empty "s") = .permitted
    ∧ (r2.actionReport.typeReport, r2.actionReport.targetReport, r2.actionReport.partyReport)
        = (some true, some true, none)
    ∧ r2.constraintReport.map (·.satisfactionState) = [.notSatisfied]
    ∧ r2.activationState = .inactive
    ∧ permissionControl ex permA1 reqA12 (empty "s") = .notPermitted := by
  decide +kernel

/-- Test suite A11/A12 compliance reports: one PermissionReport with constraint report
satisfied / not-satisfied, activation active / inactive, control permitted / not-permitted,
`report:partyReport "report:not-checked"` (here `none`). -/
theorem a1_suite :
    (evaluate ex policyA1 (empty "s") reqA11 none "2024-12-19T15:00:00.999Z").ruleReport
      = [{ rule := exc "rule/A1",
           constraintReport := [⟨exc "constraint/A1", some (odrl "distribute"), .satisfied⟩],
           activationState := .active,
           actionReport := { ruleAction := odrl "distribute",
                             evaluatedAction := some (odrl "distribute"),
                             typeReport := some true, targetReport := some true,
                             partyReport := none, refinementReport := [] },
           kind := .permission [] .permitted }]
    ∧ (evaluate ex policyA1 (empty "s") reqA12 none "c").ruleReport.map (·.activationState)
      = [.inactive] := by
  decide +kernel

/-- "Behaviour" applied to A1-2: nothing permits and nothing prohibits the action, so the closed
default gives prohibited and open gives permitted; A1-1 is permitted in both. -/
theorem a1_behaviour :
    (evaluate ex policyA1 (empty "s") reqA12 none "c").result = .prohibited
    ∧ (evaluate ex policyA1 (empty "s") reqA12 (some .open) "c").result = .permitted
    ∧ (evaluate ex policyA1 (empty "s") reqA11 none "c").result = .permitted := by
  decide +kernel

/-! ## B1: a permission whose action has a refinement ("Evaluation of Refinements") -/

/-- Example B1 policy. -/
def policyB1 : Policy :=
  { uid := exc "policy/B1", type := .set,
    permission := [{
      id := exc "rule/B1", target := { uid := exc "document/1234" },
      assigner := some (exc "party/616"),
      action := { value := odrl "print",
                  refinement := [{ id := exc "refinement/B1", leftOperand := odrl "resolution",
                                   operator := .lteq, rightOperand := .num 1200,
                                   unit := some dpi }] } }] }

/-- B1 permission. -/
def permB1 : Permission := policyB1.permission.head!

/-- B1-1 request: "print of document:1234 with resolution less than 1200 dpi" (the test suite
uses 1000; it has no evaluated party). -/
def reqB11 : EvaluationRequest :=
  { id := exc "policy/evaluationrequest/B11", evaluatedAction := odrl "print",
    evaluatedTarget := some (exc "document/1234"), requestParameter := [⟨dpi, .num 1000⟩] }
/-- B1-2 request: "... with resolution more than 1200 dpi" (test suite: 1300). -/
def reqB12 : EvaluationRequest :=
  { id := exc "policy/evaluationrequest/B12", evaluatedAction := odrl "print",
    evaluatedTarget := some (exc "document/1234"), requestParameter := [⟨dpi, .num 1300⟩] }

/-- Table B1: B1-1 "true, true, - | satisfied | active | permitted"; B1-2 "true, true, - |
not-satisfied | active | not-permitted"; "the Permission is always active". -/
theorem b1_table :
    let r1 := permissionReport ex permB1 reqB11 (empty "s")
    let r2 := permissionReport ex permB1 reqB12 (empty "s")
    (r1.actionReport.typeReport, r1.actionReport.targetReport, r1.actionReport.partyReport)
        = (some true, some true, none)
    ∧ r1.actionReport.refinementReport.map (·.satisfactionState) = [.satisfied]
    ∧ r1.activationState = .active
    ∧ permissionControl ex permB1 reqB11 (empty "s") = .permitted
    ∧ (r2.actionReport.typeReport, r2.actionReport.targetReport, r2.actionReport.partyReport)
        = (some true, some true, none)
    ∧ r2.actionReport.refinementReport.map (·.satisfactionState) = [.notSatisfied]
    ∧ r2.activationState = .active
    ∧ permissionControl ex permB1 reqB12 (empty "s") = .notPermitted := by
  decide +kernel

/-- B1 explanation, from the general lemma: "the Permission is always active because it has
neither Constraints nor Conditions (Duties)". -/
theorem b1_always_active (req : EvaluationRequest) (S : SotW) :
    permissionActive ex permB1 req S = true :=
  permission_unconstrained_active ex permB1 rfl rfl req S

/-! ## C1: a conditioned permission ("Evaluation of Conditions (Duties)") -/

/-- The Condition of C1 (and, without its constraint, of C2). -/
def condition1 (cs : List Constraint) : Duty :=
  { id := exc "condition/1",
    action := { id := some (exc "action/1"), value := odrl "compensate",
                refinement := [{ id := exc "refinement/1", leftOperand := odrl "payAmount",
                                 operator := .eq, rightOperand := .num 500,
                                 unit := some euro }] },
    constraint := cs }

/-- The permission of C1 (`cs = []`) or C2 (`cs` = the Sunday constraint). -/
def permC (rule : String) (cs : List Constraint) : Permission :=
  { id := exc rule, assigner := some (exc "party/sony"),
    assignee := some { uid := exc "party/billie" },
    target := { uid := exc "music/1999.mp3" }, action := { value := odrl "play" },
    duty := [condition1 cs] }

/-- Example C1 policy (an Agreement). -/
def policyC1 : Policy :=
  { uid := exc "policy/C1", type := .agreement, permission := [permC "rule/C1" []] }

/-- C1-2 state: "pay 5 euro to sony on 2025-07-23T00:00:00" (test suite `stateC12`: payer
billie, payee sony, 5.00 EUR). -/
def stateC12 : SotW :=
  { id := "https://ex.org/C12",
    context := [.payment { id := "https://ex.org/C12Context-A", payer := exc "party/billie",
                           payee := exc "party/sony", netAmount := 500, currency := euro,
                           paymentDate := 20250723000000,
                           conditionId := some (exc "condition/1") }] }

/-- C1 requests: "party:billie plays music:1999.mp3 on 2025-07-25T00:00:00". -/
def reqC1 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/C12") (odrl "play") (exc "party/billie")
    (exc "music/1999.mp3") 20250725000000

/-- Table C1.  C1-1 (empty state): condition active; a2 "false, - , -"; refinement
not-satisfied; condition not-set; permission inactive; a "true, true, true"; not-permitted.
C1-2 (payment): condition active; refinement satisfied; fulfilled; permission active; a "true,
true, true"; permitted.  (For a2 in C1-2 the table says "true, true, true"; the Condition
specifies neither target nor assignee, so this model reports "true, -, -": see the coverage
file, Observations.) -/
theorem c1_table :
    let p := permC "rule/C1" []
    let d := (condition1 []).toDutyBody
    let r1 := permissionReport ex p reqC1 (empty "s")
    let c1 := conditionReport ex d reqC1 (empty "s")
    let r2 := permissionReport ex p reqC1 stateC12
    let c2 := conditionReport ex d reqC1 stateC12
    c1.activationState = .active
    ∧ (c1.actionReport.typeReport, c1.actionReport.targetReport, c1.actionReport.partyReport)
        = (some false, none, none)
    ∧ c1.actionReport.refinementReport.map (·.satisfactionState) = [.notSatisfied]
    ∧ c1.deonticState = .notSet
    ∧ r1.activationState = .inactive
    ∧ (r1.actionReport.typeReport, r1.actionReport.targetReport, r1.actionReport.partyReport)
        = (some true, some true, some true)
    ∧ permissionControl ex p reqC1 (empty "s") = .notPermitted
    ∧ c2.activationState = .active
    ∧ c2.actionReport.typeReport = some true
    ∧ c2.actionReport.refinementReport.map (·.satisfactionState) = [.satisfied]
    ∧ c2.deonticState = .fulfilled
    ∧ c2.fulfillingAction = some "https://ex.org/C12Context-A"
    ∧ r2.activationState = .active
    ∧ (r2.actionReport.typeReport, r2.actionReport.targetReport, r2.actionReport.partyReport)
        = (some true, some true, some true)
    ∧ permissionControl ex p reqC1 stateC12 = .permitted := by
  decide +kernel

/-- A state with one payment of 5.00 EUR to sony by `payer` at instant `t`. -/
def payState (id payer : Iri) (t : Int) : SotW :=
  { id := id,
    context := [.payment { id := "pay", payer := payer, payee := exc "party/sony",
                           netAmount := 500, currency := euro, paymentDate := t }] }

/-- C1 description: "the compensate action ... must be performed before the play action": a
payment made after the requested play does not fulfil the Condition. -/
theorem c1_payment_after_play :
    permissionControl ex (permC "rule/C1" []) reqC1
      (payState "late" (exc "party/billie") 20250726000000) = .notPermitted := by
  decide +kernel

/-- C1 explanation: "It is not required that the agent who performs the compensate action is
party:billie because, for example, a company can pay for its employees". -/
theorem c1_other_payer :
    permissionControl ex (permC "rule/C1" []) reqC1
      (payState "s" (exc "party/acme") 20250723000000) = .permitted := by
  decide +kernel

/-! ## C2: a conditioned permission whose Condition has Constraints -/

/-- The constraint of condition:1 in C2: `ex:dayOfWeek eq "Sunday"`. -/
def sundayC : Constraint :=
  { id := exc "constraint/1", leftOperand := dayOfWeek, operator := .eq,
    rightOperand := .str "Sunday" }

/-- C2 permission. -/
def permC2 : Permission := permC "rule/C2" [sundayC]

/-- Example C2 policy (an Agreement). -/
def policyC2 : Policy :=
  { uid := exc "policy/C2", type := .agreement, permission := [permC2] }

/-- C2-1 request: "billie plays music:1999.mp3 on 2025-07-29T00:00:00 (it is Tuesday)". -/
def reqC21 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/C21") (odrl "play") (exc "party/billie")
    (exc "music/1999.mp3") 20250729000000
/-- C2-2 and C2-3 request: "... on 2025-08-03T00:00:00 (it is Sunday)". -/
def reqC22 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/C22") (odrl "play") (exc "party/billie")
    (exc "music/1999.mp3") 20250803000000

/-- Table C2.  C2-1: constraint:1 not-satisfied; condition inactive; a2 "-, -, -"; refinement
"-"; not-set; permission active; a "true, true, true"; permitted.  C2-2: satisfied; active; a2
"false, - , -"; not-set; permission inactive; not-permitted.  C2-3 (payment): satisfied; active;
refinement satisfied; fulfilled; permission active; permitted.  (C2-2's refinement cell is "-"
in the table but "not-satisfied" in the same situation in C1-1; this model reports
not-satisfied.  C2-3's a2 cell "true, true, true" is "true, -, -" here, as in C1-2.) -/
theorem c2_table :
    let d := (condition1 [sundayC]).toDutyBody
    let c1 := conditionReport ex d reqC21 (empty "s")
    let c2 := conditionReport ex d reqC22 (empty "s")
    let c3 := conditionReport ex d reqC22 stateC12
    c1.constraintReport.map (·.satisfactionState) = [.notSatisfied]
    ∧ c1.activationState = .inactive
    ∧ (c1.actionReport.typeReport, c1.actionReport.targetReport, c1.actionReport.partyReport)
        = (none, none, none)
    ∧ c1.actionReport.refinementReport = []
    ∧ c1.deonticState = .notSet
    ∧ (permissionReport ex permC2 reqC21 (empty "s")).activationState = .active
    ∧ permissionControl ex permC2 reqC21 (empty "s") = .permitted
    ∧ c2.constraintReport.map (·.satisfactionState) = [.satisfied]
    ∧ c2.activationState = .active
    ∧ (c2.actionReport.typeReport, c2.actionReport.targetReport, c2.actionReport.partyReport)
        = (some false, none, none)
    ∧ c2.deonticState = .notSet
    ∧ (permissionReport ex permC2 reqC22 (empty "s")).activationState = .inactive
    ∧ permissionControl ex permC2 reqC22 (empty "s") = .notPermitted
    ∧ c3.constraintReport.map (·.satisfactionState) = [.satisfied]
    ∧ c3.activationState = .active
    ∧ c3.actionReport.typeReport = some true
    ∧ c3.actionReport.refinementReport.map (·.satisfactionState) = [.satisfied]
    ∧ c3.deonticState = .fulfilled
    ∧ (permissionReport ex permC2 reqC22 stateC12).activationState = .active
    ∧ permissionControl ex permC2 reqC22 stateC12 = .permitted := by
  decide +kernel

/-- Test suite C21/C22/C23 compliance reports: permission activation active / inactive / active
and control permitted / not-permitted / permitted, through the full evaluator. -/
theorem c2_suite :
    ((evaluate ex policyC2 (empty "s") reqC21 none "c").ruleReport.map (·.activationState),
     (evaluate ex policyC2 (empty "s") reqC22 none "c").ruleReport.map (·.activationState),
     (evaluate ex policyC2 stateC12 reqC22 none "c").ruleReport.map (·.activationState))
      = ([.active], [.inactive], [.active])
    ∧ ((evaluate ex policyC2 (empty "s") reqC21 none "c").result,
       (evaluate ex policyC2 (empty "s") reqC22 none "c").result,
       (evaluate ex policyC2 stateC12 reqC22 none "c").result)
      = (.permitted, .prohibited, .permitted) := by
  decide +kernel

/-! ## A2: a constrained prohibition -/

/-- Example A2 prohibition. -/
def prohA2 : Prohibition :=
  { id := exc "prohibition/A2", target := { uid := exc "photoAlbum:55" },
    action := { value := odrl "archive" }, assigner := some (exc "MyPix:55"),
    assignee := some { uid := exc "assignee:55" },
    constraint := [{ id := exc "constraint/A2", leftOperand := odrl "dateTime",
                     operator := .lt, rightOperand := .num 20250101000000 }] }

/-- Example A2 policy (an Agreement). -/
def policyA2 : Policy :=
  { uid := exc "policy/A2", type := .agreement, prohibition := [prohA2] }

/-- A2-1 request: "assignee:55 archives photoAlbum:55 on 2024-12-28T15:00:00". -/
def reqA21 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/A21") (odrl "archive") (exc "assignee:55")
    (exc "photoAlbum:55") 20241228150000
/-- A2-2 request: "... on 2025-01-05T15:00:00". -/
def reqA22 : EvaluationRequest :=
  reqAt (exc "policy/evaluationrequest/A22") (odrl "archive") (exc "assignee:55")
    (exc "photoAlbum:55") 20250105150000

/-- Table A2: A2-1 "true, true, true | satisfied | active | prohibited"; A2-2 "true, true, true |
not-satisfied | inactive | not-prohibited". -/
theorem a2_table :
    let r1 := prohibitionReport ex prohA2 reqA21 (empty "s")
    let r2 := prohibitionReport ex prohA2 reqA22 (empty "s")
    (r1.actionReport.typeReport, r1.actionReport.targetReport, r1.actionReport.partyReport)
        = (some true, some true, some true)
    ∧ r1.constraintReport.map (·.satisfactionState) = [.satisfied]
    ∧ r1.activationState = .active
    ∧ prohibitionControl ex prohA2 reqA21 (empty "s") = .prohibited
    ∧ (r2.actionReport.typeReport, r2.actionReport.targetReport, r2.actionReport.partyReport)
        = (some true, some true, some true)
    ∧ r2.constraintReport.map (·.satisfactionState) = [.notSatisfied]
    ∧ r2.activationState = .inactive
    ∧ prohibitionControl ex prohA2 reqA22 (empty "s") = .notProhibited := by
  decide +kernel

/-- A2 through the evaluator: prohibited before 2025; after it nothing permits or prohibits, so
the closed default prohibits and open permits. -/
theorem a2_policy :
    (evaluate ex policyA2 (empty "s") reqA21 (some .open) "c").result = .prohibited
    ∧ (evaluate ex policyA2 (empty "s") reqA22 (some .open) "c").result = .permitted
    ∧ (evaluate ex policyA2 (empty "s") reqA22 none "c").result = .prohibited := by
  decide +kernel

/-- A world in which assignee:55 archived photoAlbum:55 on 2024-12-01. -/
def archivedState : SotW :=
  { id := "w",
    context := [.performed { id := "a", type := odrl "archive", party := [exc "assignee:55"],
                             target := [exc "photoAlbum:55"], time := 20241201000000 }] }

/-- Text "TO BE DELETED": "violated when the regulated action with all refinements satisfied
has been performed; not-set when ... has not been performed", for the active A2 prohibition;
inactive after 2025 (no deontic state). -/
theorem a2_legacy :
    let archived : SotW := archivedState
    prohibitionDeonticLegacy ex prohA2 reqA21 archived = some .violated
    ∧ prohibitionDeonticLegacy ex prohA2 reqA21 (empty "s") = some .notSet
    ∧ prohibitionDeonticLegacy ex prohA2 reqA22 archived = none := by
  decide +kernel

/-! ## E42: an obligation without constraints -/

/-- Example E42 obligation ("compensate the assigner for a payment amount of EU500.00"); its
refinement has no `@id` in the document. -/
def obligation1 : Duty :=
  { id := exc "obligation/1", assigner := some (exc "party/43"),
    assignee := some { uid := exc "party/44" },
    action := { value := odrl "compensate",
                refinement := [{ id := "_:r", leftOperand := odrl "payAmount", operator := .eq,
                                 rightOperand := .num 50000,
                                 unit := some "http://dbpedia.org/resource/Euro" }] } }

/-- Example E42 policy (an Agreement). -/
def policy42 : Policy :=
  { uid := exc "policy/42", type := .agreement, obligation := [obligation1] }

/-- E42-1 world: "compensate of 500 euro by party:44 to party:43 is performed". -/
def stateE421 : SotW :=
  { id := "E42-1",
    context := [.payment { id := "pay42", payer := exc "party/44", payee := exc "party/43",
                           netAmount := 50000, currency := "http://dbpedia.org/resource/Euro",
                           paymentDate := 20250101000000 }] }

/-- A request at some instant (obligations do not use the evaluated action). -/
def reqE42 : EvaluationRequest :=
  reqAt "req42" (odrl "use") (exc "party/44") (exc "x") 20250201000000

/-- Table E42: E42-1 "active | fulfilled by the performed action"; E42-2 "active | not-set". -/
theorem e42_table :
    let d := obligation1.toDutyBody
    obligationActive ex d reqE42 stateE421 = true
    ∧ obligationDeontic ex d reqE42 stateE421 = some .fulfilled
    ∧ obligationActive ex d reqE42 (empty "s") = true
    ∧ obligationDeontic ex d reqE42 (empty "s") = some .notSet
    ∧ ((evaluate ex policy42 stateE421 reqE42 none "c").ruleReport.map (·.kind)).length = 1 := by
  decide +kernel

/-- Text "TO BE DELETED" for obligations: with no performance, violated once the action "can no
longer be performed", not-set while it can. -/
theorem e42_legacy :
    obligationDeonticLegacy ex obligation1.toDutyBody reqE42 (empty "s") false = some .violated
    ∧ obligationDeonticLegacy ex obligation1.toDutyBody reqE42 (empty "s") true = some .notSet
    ∧ obligationDeonticLegacy ex obligation1.toDutyBody reqE42 stateE421 false
        = some .fulfilled := by
  decide +kernel

/-! ## Semantics of Policies: an Offer is not considered -/

/-- "An odrl:Offer policy must not be considered by an ODRL Evaluator": the A1 permission inside
an Offer produces no rule reports, whatever the behaviour. -/
theorem offer_a1 :
    (evaluate ex { policyA1 with type := .offer } (empty "s") reqA11 none "c").ruleReport = []
    ∧ (evaluate ex { policyA1 with type := .offer } (empty "s") reqA11 none "c").result
        = .notApplicable
    ∧ (evaluate ex { policyA1 with type := .policy } (empty "s") reqA11 none "c").result
        = .permitted := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OdrlSemantics.Examples
