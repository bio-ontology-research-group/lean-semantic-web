import Owl2Verify.SemWeb.Full.Odrl.Examples

/-!
# ODRL Information Model 2.2: the numbered examples 18 to 35, expansions and evaluation

Examples 18 to 35 as `Policy` values; the compact examples are expanded by the executable
normalisation and compared with the expanded examples of the document (Examples 26 to 27, 28
to 29, 31 and 32 to 33); validity statements; and evaluation statements over small worlds.
-/

namespace Owl2Verify.SemWeb.Full.Odrl.Examples

open Owl2Verify.SemWeb.Full.Odrl

/-- IM 2.6.1 Example 18. -/
def ex18 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:9090",
    profile := ["http://example.com/odrl:profile:07"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/game:9090"]
      [asr "http://example.com/org:xyz"]
      [cst "odrl:dateTime" "odrl:lteq" (typed "2017-12-31" "xsd:date")]] }

/-- IM 2.6.2 Example 19. -/
def ex19 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:5555",
    profile := ["http://example.com/odrl:profile:08"], conflict := ["odrl:perm"],
    permission := [perm [act "odrl:display"] [tgt "http://example.com/photoAlbum:55"]
      [asr "http://example.com/MyPix:55", ase "http://example.com/assignee:55"]],
    prohibition := [proh [act "odrl:archive"] [tgt "http://example.com/photoAlbum:55"]
      [asr "http://example.com/MyPix:55", ase "http://example.com/assignee:55"]] }

/-- The `compensate` action with a `payAmount` refinement (Examples 20 to 22). -/
def compensate (amount : String) : ActionExpr :=
  actR "odrl:compensate" [cst "odrl:payAmount" "odrl:eq" (typed amount "xsd:decimal")
    (some "http://dbpedia.org/resource/Euro")]

/-- IM 2.6.4 Example 20: an Agreement with only an obligation. -/
def ex20 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:42",
    profile := ["http://example.com/odrl:profile:09"],
    obligation := [duty [compensate "500.00"] []
      [asr "http://example.com/org:43", ase "http://example.com/person:44"]] }

/-- IM 2.6.4 Example 21: policy-level assigner and assignee; obligation with a consequence. -/
def ex21 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:42B",
    profile := ["http://example.com/odrl:profile:09"],
    functions := [asr "http://example.com/org:43", ase "http://example.com/person:44"],
    obligation := [duty [act "odrl:delete"] [tgt "http://example.com/document:XZY"] [] []
      [("odrl:consequence",
        duty [compensate "10.00"] [] [("odrl:compensatedParty", Entity.ofUid "http://wwf.org")])]] }

/-- IM 2.6.5 Example 22: a permission with a duty carrying a constraint
`event lt policyUsage`. -/
def ex22 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:88",
    profile := ["http://example.com/odrl:profile:09"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"]
      [asr "http://example.com/assigner:sony"] []
      [("odrl:duty", duty [compensate "5.00"] [] []
        [cst "odrl:event" "odrl:lt" (.iri "odrl:policyUsage")])]] }

/-- IM 2.6.6 Example 23: duty with a consequence. -/
def ex23 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:66",
    profile := ["http://example.com/odrl:profile:09"],
    permission := [perm [act "odrl:distribute"] [tgt "http://example.com/data:77"]
      [asr "http://example.com/org:99", ase "http://example.com/person:88"] []
      [("odrl:duty", duty [act "odrl:attribute"] []
          [("odrl:attributedParty", Entity.ofUid "http://australia.gov.au/")] []
          [("odrl:consequence", duty [act "odrl:acceptTracking"] []
              [("odrl:trackingParty", Entity.ofUid "http://example.com/dept:100")])])]] }

/-- IM 2.6.7 Example 24: prohibition with a remedy. -/
def ex24 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:33CC",
    profile := ["http://example.com/odrl:profile:09"],
    prohibition := [proh [act "odrl:index"] [tgt "http://example.com/data:77"]
      [asr "http://example.com/person:88", ase "http://example.com/org:99"] []
      [("odrl:remedy", duty [act "odrl:anonymize"] [tgt "http://example.com/data:77"])]] }

/-- IM 2.7 Example 25: an atomic rule. -/
def ex25 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:7777",
    profile := ["http://example.com/odrl:profile:20"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"]
      [asr "http://example.com/org/sony-music"]] }

/-- IM 2.7 Example 26: two targets and two actions. -/
def ex26 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:20"],
    permission := [perm [act "odrl:play", act "odrl:stream"]
      [tgt "http://example.com/music/1999.mp3", tgt "http://example.com/music/PurpleRain.mp3"]
      [asr "http://example.com/org/sony-music"]] }

/-- IM 2.7 Example 27: the four atomic rules. -/
def ex27 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:20"],
    permission :=
      [perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"] [asr "http://example.com/org/sony-music"],
       perm [act "odrl:stream"] [tgt "http://example.com/music/1999.mp3"] [asr "http://example.com/org/sony-music"],
       perm [act "odrl:play"] [tgt "http://example.com/music/PurpleRain.mp3"] [asr "http://example.com/org/sony-music"],
       perm [act "odrl:stream"] [tgt "http://example.com/music/PurpleRain.mp3"] [asr "http://example.com/org/sony-music"]] }

/-- IM 2.7.1 Example 28: shared target, assigner and action. -/
def ex28 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:21"],
    relations := [tgt "http://example.com/music/1999.mp3"],
    functions := [asr "http://example.com/org/sony-music"],
    actions := [act "odrl:play"],
    permission := [perm [] [] [ase "http://example.com/people/billie"],
                   perm [] [] [ase "http://example.com/people/murphy"]] }

/-- IM 2.7.1 Example 29: the expansion. -/
def ex29 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:21"],
    permission :=
      [perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"]
        [ase "http://example.com/people/billie", asr "http://example.com/org/sony-music"],
       perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"]
        [ase "http://example.com/people/murphy", asr "http://example.com/org/sony-music"]] }

/-- IM 2.8 Example 30: metadata.  `dc:creator`, `dc:description`, `dc:issued`, `dc:coverage`
and `dc:replaces` are the metadata fields; the single permission is the empty object `{ }`. -/
def ex30 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:22"],
    metadata := { creator := ["Billie Enterprises LLC"], description := ["This policy covers..."],
                  issued := some "2017-01-01T12:00",
                  coverage := ["https://www.iso.org/obp/ui/#iso:code:3166:AU-QLD"],
                  replaces := some "http://example.com/policy:8887" },
    permission := [.leaf { kind := .permission }] }

/-- IM 2.9 Example 31: the parent policy. -/
def ex31 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:default",
    profile := ["http://example.com/odrl:profile:30"],
    functions := [asr "http://example.com/org-01"],
    obligation := [duty [act "odrl:reviewPolicy"] [tgt "http://example.com/asset:terms-and-conditions"]] }

/-- IM 2.9 Example 32: the child policy. -/
def ex32 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:4444",
    profile := ["http://example.com/odrl:profile:30"],
    inheritFrom := ["http://example.com/policy:default"],
    functions := [ase "http://example.com/user:0001"],
    permission := [perm [act "odrl:display"] [tgt "http://example.com/asset:5555"]] }

/-- IM 2.9 Example 33: the child after inheritance and atomisation. -/
def ex33 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:4444",
    profile := ["http://example.com/odrl:profile:30"],
    inheritFrom := ["http://example.com/policy:default"],
    permission := [perm [act "odrl:display"] [tgt "http://example.com/asset:5555"]
      [asr "http://example.com/org-01", ase "http://example.com/user:0001"]],
    obligation := [duty [act "odrl:reviewPolicy"] [tgt "http://example.com/asset:terms-and-conditions"]
      [asr "http://example.com/org-01", ase "http://example.com/user:0001"]] }

/-- IM 2.10 Example 34. -/
def ex34 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:0001",
    profile := ["http://example.com/odrl:profile:40"], conflict := ["odrl:perm"],
    permission := [perm [act "odrl:use"] [tgt "http://example.com/asset:1212"]
      [asr "http://example.com/owner:181"]] }

/-- IM 2.10 Example 35. -/
def ex35 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:0002",
    profile := ["http://example.com/odrl:profile:40"], conflict := ["odrl:perm"],
    permission := [perm [act "odrl:display"] [tgt "http://example.com/asset:1212"]
      [asr "http://example.com/owner:182"]],
    prohibition := [proh [act "odrl:print"] [tgt "http://example.com/asset:1212"]] }

/-! ## Validity -/

/-- Examples 18, 19, 22 to 29, 31, 34 and 35 are valid, and so is Example 33 once its
`inheritFrom` is dropped (with it, the parent's duty would be merged a second time, which gives
a second obligation without assignee, see Observations). -/
theorem examples_18_to_35_valid :
    ex18.validB exCfg [] = true ∧ ex19.validB exCfg [] = true
    ∧ ex22.validB exCfg [] = true ∧ ex23.validB exCfg [] = true ∧ ex24.validB exCfg [] = true
    ∧ ex25.validB exCfg [] = true ∧ ex26.validB exCfg [] = true ∧ ex27.validB exCfg [] = true
    ∧ ex28.validB exCfg [] = true ∧ ex29.validB exCfg [] = true ∧ ex31.validB exCfg [] = true
    ∧ { ex33 with inheritFrom := [] }.validB exCfg [] = true ∧ ex34.validB exCfg [] = true ∧ ex35.validB exCfg [] = true := by
  decide +kernel

/-- Example 33 as printed keeps `inheritFrom`; used again as input with its parent available,
the parent's obligation is merged a second time (two obligations), and the copy has no assignee,
so the Agreement requirement of IM 2.1.3 fails (see Observation 15). -/
theorem ex33_reinherited :
    (ex33.expand [ex31]).obligation.length = 2
    ∧ ex33.mustViolations exCfg [ex31] = [Req.agreementAssignee] := by decide +kernel

/-- Example 32 is valid once its parent is available (inheritance supplies the assigner an
Agreement needs), and invalid without it. -/
theorem ex32_needs_parent :
    ex32.validB exCfg [ex31] = true ∧ ex32.validB exCfg [] = false := by decide +kernel

/-- Examples 20 and 21 (Agreements with only an obligation) satisfy the Information Model but not
the note of VOC 3.2.1 "An Agreement Policy MUST contain at least one Permission or Prohibition
rule" (see Observations); that is the only requirement they violate. -/
theorem ex20_21_vs_vocabulary_note :
    ex20.mustViolations exCfg [] = [Req.typeNeedsPermOrProh]
    ∧ ex21.mustViolations exCfg [] = [Req.typeNeedsPermOrProh] := by decide +kernel

/-- Example 30 is not valid: its permission `{ }` has neither action nor target (IM 2.6 "A Rule
MUST have one action", IM 2.6.1 "A Permission MUST have one target"). -/
theorem ex30_invalid :
    ex30.mustViolations exCfg [] = [Req.typeNeedsTarget, Req.ruleAction, Req.ruleTarget] := by decide +kernel

/-- Example 30's metadata satisfy the IM 2.8 shape: one `dc:replaces`, no `dc:isReplacedBy`, so
it is not void. -/
theorem ex30_not_void : ex30.isVoidByReplacement = false := by decide +kernel

/-! ## Composition, compact policies, inheritance -/

/-- IM 2.7: Example 26 expands to the four atomic rules of Example 27 (same order). -/
theorem ex26_expands_to_ex27 : rulesEquiv (ex26.expand []).permission ex27.permission = true := by decide +kernel

/-- IM 2.7.1: Example 28 expands to Example 29. -/
theorem ex28_expands_to_ex29 : Policy.equiv (ex28.expand []) ex29 = true := by decide +kernel

/-- IM 2.9: Example 32 with parent Example 31 expands to Example 33 (up to the order of
values). -/
theorem ex32_expands_to_ex33 : Policy.equiv (ex32.expand [ex31]) ex33 = true := by decide +kernel

/-- IM 2.7: expansion yields atomic policies. -/
theorem expansions_atomic :
    (ex26.expand []).isAtomic = true ∧ (ex28.expand []).isAtomic = true
    ∧ (ex32.expand [ex31]).isAtomic = true ∧ ex26.isAtomic = false ∧ ex28.isAtomic = false := by
  decide +kernel

/-- IM 2.7.1: expansion is idempotent on these examples. -/
theorem expansion_idempotent :
    Policy.equiv ((ex28.expand []).expand []) (ex28.expand []) = true
    ∧ Policy.equiv ((ex26.expand []).expand []) (ex26.expand []) = true := by
  decide +kernel

/-- IM 2.6.5: the duty of Example 22 inherits the permission's assigner. -/
theorem ex22_duty_inherits_assigner :
    ((ex22.expand []).permission.map (fun r => (r.linked "odrl:duty").map (fun d => d.core.functions)))
      = [[[asr "http://example.com/assigner:sony"]]] := by decide +kernel

/-- IM 2.7.1 and 2.9: the policy-level assigner of the parent (Example 31) and the assignee of the
child (Example 32) reach every rule of the expanded child. -/
theorem ex33_roles_everywhere :
    ((ex32.expand [ex31]).rules.all (fun r =>
      r.core.functions.any (fun f => f.1 == "odrl:assigner")
      && r.core.functions.any (fun f => f.1 == "odrl:assignee"))) = true := by decide +kernel

/-- IM 2.9: circular inheritance is detected. -/
theorem circular_detected :
    ({ ex32 with uid := some "a", inheritFrom := ["b"] } : Policy).circular
        [{ ex31 with uid := some "b", inheritFrom := ["a"] }] = true
    ∧ ex32.circular [ex31] = false := by decide +kernel

/-- IM 2.9: status information of the parent is nulled. -/
theorem status_nulled :
    let c : Constraint := .atom { leftOperand := some "odrl:count", operator := some "odrl:lt",
                                  rightOperand := some (.one (.lit "10" none)), status := some "5" }
    let parent : Policy := { uid := some "p", permission := [perm [act "odrl:play"] [tgt "t"] [] [.inline c]] }
    let child : Policy := { uid := some "c", inheritFrom := ["p"] }
    ((child.expand [parent]).permission.map (fun r => r.core.constraints))
      = [[.inline (.atom { leftOperand := some "odrl:count", operator := some "odrl:lt",
                           rightOperand := some (.one (.lit "10" none)), status := none })]] := by
  decide +kernel

/-- IM 2.2.3 Example 7: the movie of Example 7 becomes a second target of the permission of
Example 1. -/
theorem ex7_second_target :
    ((ex1.applyExternal ex7).expand []).permission.map (fun r => r.targets.map (·.uid))
      = [[some "http://example.com/asset:9898.movie"], [some "http://example.com/asset:9999.movie"]] := by
  decide +kernel

/-- IM 2.3.3 Example 11: billie becomes the assignee of the permission of Example 2. -/
theorem ex11_assignee :
    ((ex2.applyExternal ex11).expand []).permission.map (fun r =>
      (r.core.functions.filter (·.1 == "odrl:assignee")).map (·.2.uid))
      = [[some "http://example.com/person/billie"]] := by decide +kernel

/-- IM 2.8: `dc:isReplacedBy` voids the first policy and the identified one is processed. -/
theorem replacement_followed :
    let old : Policy := { ex1 with metadata := { isReplacedBy := some "http://example.com/policy:1011" } }
    old.isVoidByReplacement = true
    ∧ (old.followReplacement [ex2, old] 3).map (·.uid) = some (some "http://example.com/policy:1011")
    ∧ (old.followReplacement [old] 3).isNone = true := by decide +kernel

/-! ## Evaluation worlds -/

/-- Values ordered by their lexical form (ISO dates of equal length order as the dates do);
the value theory is a parameter (`Domain`). -/
def Domain.lex : Domain where
  veq := fun a b => a == b
  lt := fun a b => match a, b with
    | .lit x _, .lit y _ => decide (x < y)
    | _, _ => false
  instanceOf := fun _ _ => false
  contains := fun _ _ => false

/-- A world with no events and no left operand values. -/
def w0 : World where
  vocab := fullVocabulary
  domain := Domain.lex
  events := []
  leftValue := fun _ _ => none
  deref := fun _ => none
  rightInst := fun _ => none
  statusValue := fun s => .lit s none
  partOf := []
  holdsFrom := fun _ => none
  customOperand := fun _ _ => false
  customOperator := fun _ _ _ => false
  relaxed := fun _ => false

/-- The subject kinds a left operand value is given for. -/
inductive Kind where
  | rule | asset | party | action
  deriving DecidableEq

/-- The kind of a subject. -/
def kindOf : Subject → Kind
  | .rule => .rule | .asset _ => .asset | .party _ => .party | .action _ => .action

/-- A left-operand table: the value `vs` of operand `op` for subjects of kind `k`. -/
def lv (k : Kind) (op : IRI) (vs : List Value) : Subject → AtomConstraint → Option (List Value) :=
  fun s a => if kindOf s == k && a.leftOperand == some op then some vs else none

/-- The first permission of an expanded example. -/
def firstPerm (p : Policy) : Rule := (p.expand []).permission.headD (perm [] [])

/-- A literal without datatype. -/
def lit (s : String) : Value := .lit s none

/-- Example 13: the date of use. -/
def wDate (d : String) : World :=
  { w0 with leftValue := lv .rule "odrl:dateTime" [.lit d (some "xsd:date")] }

/-- IM 2.5.3 and 2.6.1, Example 13: the permission applies only before 2018-01-01. -/
theorem ex13_active_before_deadline :
    (wDate "2017-06-01").permits [] (firstPerm ex13)
        { action := "odrl:distribute", target := some "http://example.com/document:1234" } = true
    ∧ (wDate "2018-06-01").permits [] (firstPerm ex13)
        { action := "odrl:distribute", target := some "http://example.com/document:1234" } = false := by
  decide +kernel

/-- Example 14: the print resolution. -/
def wDpi (r : String) : World :=
  { w0 with domain := Domain.nat, leftValue := lv .action "odrl:resolution" [.lit r (some "xsd:integer")] }

/-- IM 2.5.4, Example 14: the permission to print holds for 600 dpi, not for 2400 dpi
(refinement `resolution lteq 1200`). -/
theorem ex14_refinement :
    (wDpi "600").permits [] (firstPerm ex14)
        { action := "odrl:print", target := some "http://example.com/document:1234" } = true
    ∧ (wDpi "2400").permits [] (firstPerm ex14)
        { action := "odrl:print", target := some "http://example.com/document:1234" } = false := by
  decide +kernel

/-- Example 15: the medium. -/
def wMedia (m : String) : World :=
  { w0 with leftValue := lv .action "odrl:media" [.lit m (some "xsd:string")] }

/-- IM 2.5.2, Example 15: `xone` is satisfied when exactly one of the two media constraints
holds. -/
theorem ex15_xone :
    (wMedia "online").permits ex15.constraintStore (firstPerm ex15)
        { action := "odrl:reproduce", target := some "http://example.com/book/1999" } = true
    ∧ (wMedia "print").permits ex15.constraintStore (firstPerm ex15)
        { action := "odrl:reproduce", target := some "http://example.com/book/1999" } = true
    ∧ (wMedia "dvd").permits ex15.constraintStore (firstPerm ex15)
        { action := "odrl:reproduce", target := some "http://example.com/book/1999" } = false := by
  decide +kernel

/-- Two constraints over `count`, both satisfied by the value 5. -/
def cA : Constraint :=
  .atom { uid := some "a", leftOperand := some "odrl:count", operator := some "odrl:lt",
          rightOperand := some (.one (lit "10")) }
/-- Second constraint over `count`. -/
def cB : Constraint :=
  .atom { uid := some "b", leftOperand := some "odrl:count", operator := some "odrl:lt",
          rightOperand := some (.one (lit "20")) }
/-- The world in which `count` is 5. -/
def wCount : World := { w0 with domain := Domain.nat, leftValue := lv .rule "odrl:count" [lit "5"] }

/-- IM 2.5.2: `xone` fails when both constraints hold; `or` and `and` succeed. -/
theorem xone_both_fails :
    wCount.sat [cA, cB] .rule 3 (.logical { operand := some "odrl:xone", values := ["a", "b"] }) = false
    ∧ wCount.sat [cA, cB] .rule 3 (.logical { operand := some "odrl:or", values := ["a", "b"] }) = true
    ∧ wCount.sat [cA, cB] .rule 3 (.logical { operand := some "odrl:and", values := ["a", "b"] }) = true := by
  decide +kernel

/-- Example 16: members of the catalogue and their running time. -/
def wRun (m : String) : World :=
  { w0 with
    domain := Domain.nat
    partOf := [("http://example.com/video1", "http://example.com/media-catalogue")]
    leftValue := lv .asset "ex:runningTime" [lit m] }

/-- IM 2.5.5, Example 16: members of the collection that run under 60 minutes are the targets. -/
theorem ex16_collection_refinement :
    (wRun "45").permits [] (firstPerm ex16) { action := "odrl:play", target := some "http://example.com/video1" } = true
    ∧ (wRun "90").permits [] (firstPerm ex16) { action := "odrl:play", target := some "http://example.com/video1" } = false := by
  decide +kernel

/-- Event: anna views the party photos. -/
def evView : Event :=
  { action := "ex:view", actor := some "http://example.com/anna",
    target := some "http://example.com/myPhotos:BdayParty" }
/-- Event: murphy uses the e-book. -/
def evMurphy : Event :=
  { action := "odrl:use", actor := some "http://example.com/person/murphy",
    target := some "http://example.com/looking-glass.ebook" }
/-- Event: jones uses the e-book. -/
def evJones : Event :=
  { action := "odrl:use", actor := some "http://example.com/person/jones",
    target := some "http://example.com/looking-glass.ebook" }

/-- Example 17: members of the friends collection and their age. -/
def wAge (age : String) : World :=
  { w0 with
    domain := Domain.nat
    partOf := [("http://example.com/anna", "http://example.com/user44/friends")]
    leftValue := lv .party "foaf:age" [lit age] }

/-- IM 2.5.6, Example 17: friends over 17 are assigned the permission. -/
theorem ex17_party_refinement :
    (wAge "18").permits [] (firstPerm ex17) evView = true
    ∧ (wAge "16").permits [] (firstPerm ex17) evView = false := by
  decide +kernel

/-- Example 6: the document is part of the archive. -/
def wArch : World := { w0 with partOf := [("http://example.com/asset:111.doc", "http://example.com/archive1011")] }
/-- Example 10: murphy is part of team A. -/
def wTeam : World := { w0 with partOf := [("http://example.com/person/murphy", "http://example.com/team/A")] }

/-- IM 2.2.2, Example 6: a member of the collection is a target of Example 5's permission. -/
theorem ex6_membership :
    wArch.permits []
        (firstPerm ex5) { action := "odrl:index", target := some "http://example.com/asset:111.doc" } = true
    ∧ ({ w0 with partOf := [("http://example.com/asset:111.doc", "http://example.com/archive1011")] }).permits []
        (firstPerm ex5) { action := "odrl:index", target := some "http://example.com/other" } = false := by
  decide +kernel

/-- IM 2.3.2, Example 10: murphy is a member of team A, the assignee of Example 9. -/
theorem ex10_membership :
    wTeam.permits []
      (firstPerm ex9) evMurphy = true
    ∧ ({ w0 with partOf := [("http://example.com/person/murphy", "http://example.com/team/A")] }).permits []
      (firstPerm ex9) evJones = false := by
  decide +kernel

/-- IM 2.4: a permission of `use` also allows the included action `play`. -/
theorem includedIn_inherits_permission :
    w0.permits [] (firstPerm ex1) { action := "odrl:play", target := some "http://example.com/asset:9898.movie" } = true := by
  decide +kernel

/-- Example 22: the amount paid. -/
def wPay (evs : List Event) : World :=
  { w0 with
    domain := Domain.nat
    events := evs
    leftValue := fun s a => (lv .action "odrl:payAmount" [typed "5.00" "xsd:decimal"] s a).orElse
      (fun _ => lv .rule "odrl:event" [lit "10"] s a)
    rightInst := fun i => if i == "odrl:policyUsage" then some (lit "20") else none }

/-- IM 2.6.5, Example 22: the permission to play needs the compensation duty fulfilled. -/
theorem ex22_duty :
    (wPay [{ action := "odrl:compensate" }]).permits [] (firstPerm ex22)
        { action := "odrl:play", target := some "http://example.com/music/1999.mp3" } = true
    ∧ (wPay []).permits [] (firstPerm ex22)
        { action := "odrl:play", target := some "http://example.com/music/1999.mp3" } = false := by
  decide +kernel

/-- The duty of Example 23. -/
def ex23Duty : Rule := ((firstPerm ex23).linked "odrl:duty").headD (duty [] [])
/-- A world with the given events in which duty constraints are relaxed after a consequence. -/
def wEv (evs : List Event) : World := { w0 with events := evs, relaxed := fun _ => true }

/-- IM 2.6.3 / 2.6.6, Example 23: a consequence is an additional duty and never replaces the
original one (IM 2.6.3 "That is, consequences are additional Duties that must also be
fulfilled"; Example 23's use case "they will also be tracked").  When only the consequence
(`acceptTracking`) was carried out, the duty to attribute is not fulfilled; when the attribution
was made it is; when nothing was done it is not. -/
theorem ex23_consequence_does_not_replace_duty :
    (wEv [{ action := "odrl:acceptTracking" }]).dutyFulfilled [] ex23Duty = false
    ∧ (wEv [{ action := "odrl:acceptTracking" }, { action := "odrl:attribute" }]).dutyFulfilled [] ex23Duty = true
    ∧ (wEv []).dutyFulfilled [] ex23Duty = false := by
  decide +kernel

/-- The prohibition of Example 24. -/
def ex24Prohibition : Rule := (ex24.expand []).prohibition.headD (proh [] [])
/-- Indexing the data. -/
def idxEv : Event := { action := "odrl:index", target := some "http://example.com/data:77",
                       actor := some "http://example.com/org:99" }
/-- Anonymising the data. -/
def anonEv : Event := { action := "odrl:anonymize", target := some "http://example.com/data:77" }

/-- IM 2.6.2 / 2.6.7, Example 24: indexing infringes the prohibition; the remedy `anonymize` sets
it back to not infringed. -/
theorem ex24_remedy :
    (wEv []).pstate [] ex24Prohibition = .notInfringed
    ∧ (wEv [idxEv]).pstate [] ex24Prohibition = .infringed
    ∧ (wEv [idxEv, anonEv]).pstate [] ex24Prohibition = .notInfringed := by
  decide +kernel

/-- IM 2.4 `includedIn`: a prohibition of `use` is inherited by `play`. -/
theorem prohibition_inherited :
    w0.prohibits [] (proh [act "odrl:use"] [tgt "t"]) { action := "odrl:play", target := some "t" } = true
    ∧ w0.prohibits [] (proh [act "odrl:use"] [tgt "t"]) { action := "odrl:transfer", target := some "t" } = false := by
  decide +kernel

/-! ## Conflicts (IM 2.4, 2.10, Examples 19, 34, 35) -/

/-- Whether an outcome is the void policy. -/
def outcomeIsVoid : Outcome → Bool
  | .void => true
  | _ => false

/-- The numbers of permissions and prohibitions that remain in force, if effective. -/
def outcomeCounts : Outcome → Option (Nat × Nat)
  | .effective ps qs _ => some (ps.length, qs.length)
  | _ => none

/-- Example 19: `display` and `archive` are unrelated actions, so there is no conflict although a
permission and a prohibition share the target. -/
theorem ex19_no_conflict : w0.hasConflict (ex19.expand []) = false := by decide +kernel

/-- Example 35 alone: `display` permitted, `print` prohibited, no conflict. -/
theorem ex35_alone_no_conflict : w0.hasConflict (ex35.expand []) = false := by decide +kernel

/-- Merge of Examples 34 and 35 with the given conflict values, expanded. -/
def merged (c1 c2 : List IRI) : Policy :=
  ({ ex34 with conflict := c1 }.union { ex35 with conflict := c2 }).expand []

/-- Examples 34 and 35 together: the `use` permission conflicts with the `print` prohibition
(print is included in use); with strategy `perm` the prohibition is overridden: "the use
Permission will override the print Prohibition". -/
theorem ex34_35_perm :
    w0.hasConflict (merged ["odrl:perm"] ["odrl:perm"]) = true
    ∧ outcomeCounts (w0.resolve (merged ["odrl:perm"] ["odrl:perm"])) = some (2, 0) := by
  decide +kernel

/-- IM 2.10: with different conflict values (`perm` and `prohibit`) the merged Policy is void. -/
theorem ex34_35_void_when_prohibit :
    outcomeIsVoid (w0.resolve (merged ["odrl:perm"] ["odrl:prohibit"])) = true := by
  decide +kernel

/-- IM 2.10: with the single value `prohibit` the permission that conflicts is overridden. -/
theorem prohibit_strategy :
    outcomeCounts (w0.resolve (merged ["odrl:prohibit"] ["odrl:prohibit"])) = some (1, 1) := by
  decide +kernel

/-- IM 2.10: no conflict value, or `invalid`, voids a conflicting policy (the default). -/
theorem invalid_strategy :
    outcomeIsVoid (w0.resolve (merged [] [])) = true
    ∧ outcomeIsVoid (w0.resolve (merged ["odrl:invalid"] [])) = true := by
  decide +kernel

/-- A vocabulary in which `share` implies `distribute`. -/
def vShare : Vocabulary :=
  { fullVocabulary with
    actions := ("ex:share", ["odrl:use"]) :: fullVocabulary.actions,
    implies := [("ex:share", "odrl:distribute")] }

/-- The world with `vShare`. -/
def wShare : World := { w0 with vocab := vShare }

/-- IM 2.4 `implies`: if `share` implies `distribute`, a permission to share conflicts with a
prohibition to distribute; the converse does not. -/
theorem implies_conflict :
    wShare.rulesConflict (perm [act "ex:share"] [tgt "t"]) (proh [act "odrl:distribute"] [tgt "t"]) = true
    ∧ ({ w0 with vocab := vShare }).rulesConflict (perm [act "odrl:distribute"] [tgt "t"]) (proh [act "ex:share"] [tgt "t"]) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl.Examples
