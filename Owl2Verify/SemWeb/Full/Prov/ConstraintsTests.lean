import Owl2Verify.SemWeb.Full.Prov.Normalise
/-!
  Owl2Verify.SemWeb.Full.Prov.ConstraintsTests

  Completion pass (December 2026): a sample of 37 of the 168 cases of the official PROV
  test suite for PROV-CONSTRAINTS (https://github.com/w3c/prov, `testcases/constraints/`,
  files `*.provn`, downloaded 2026-12-11), transcribed by hand from the PROV-N files into
  compact statements (the transcription was formatted by a small script from a hand-written
  list; nothing was parsed automatically).  The expected verdict is the one in the file name
  (`PASS` = valid, `FAIL` = invalid).  Prefixes `ex:` are dropped; `ex:gen1-other` is `gen1other`;
  time literals are `t1` = 2012-11-16T16:05:00, `t2` = 2012-11-16T17:05:00,
  `t3` = 2111-11-11T11:11:11, `t4` = 2011-11-16T16:05:00.  Every case is checked with the
  normaliser and validity checker of `Normalise` (fuel: 10 rounds, 60 merges).
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints.Tests

set_option maxRecDepth 100000
open Owl2Verify.SemWeb.Full.Prov.Constraints

/-- Constants of the test cases. -/
inductive T where
  | a | a1 | a2 | a3 | a4 | ag | ag1 | ag2 | attr | del | del1 | der1 | der2 | e | e1 | e1other
  | e2 | e3 | e5 | end1 | gen | gen1 | gen1other | gen2 | inf1 | infl1 | inv1 | inv2
  | start1 | t1 | t2 | t3 | t4 | test1 | test2 | use | use1 | x1 | x2
  | provType | revision | emptyCollection
deriving DecidableEq, Repr

def K : ProvConsts T := ⟨.provType, .revision, .emptyCollection⟩
def R : Rules T := provRules K

@[reducible] def c (x : T) : Term T := .const x
@[reducible] def l (x : T) : Term T := .lit x

def val (I : List (SurfaceStmt T)) : Validity T := validate R 10 60 I

/-- Test case `ordering-activity1-PASS-c30.provn` (expected: PASS). -/
def ordering_activity1_PASS_c30 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasStartedBy, some (c .start1), [c .a1, .ph, .ph, .ph], none⟩,
   ⟨.wasEndedBy, some (c .end1), [c .a1, .ph, .ph, .ph], none⟩]
theorem ordering_activity1_PASS_c30_verdict : (val ordering_activity1_PASS_c30).isValid = true := by decide +kernel

/-- Test case `ordering-entity1-PASS-c36-c37-c38.provn` (expected: PASS). -/
def ordering_entity1_PASS_c36_c37_c38 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a3, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.used, some (c .use1), [c .a2, c .e1, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .inv1), [c .e1, c .a3, .ph], none⟩]
theorem ordering_entity1_PASS_c36_c37_c38_verdict : (val ordering_entity1_PASS_c36_c37_c38).isValid = true := by decide +kernel

/-- Test case `ordering-entity3-PASS-c39.provn` (expected: PASS). -/
def ordering_entity3_PASS_c39 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e1, c .a2, .ph], none⟩]
theorem ordering_entity3_PASS_c39_verdict : (val ordering_entity3_PASS_c39).isValid = true := by decide +kernel

/-- Test case `ordering-entity4-PASS-c40.provn` (expected: PASS). -/
def ordering_entity4_PASS_c40 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .inv1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .inv2), [c .e1, c .a2, .ph], none⟩]
theorem ordering_entity4_PASS_c40_verdict : (val ordering_entity4_PASS_c40).isValid = true := by decide +kernel

/-- Test case `ordering-derivation2-FAIL-c42.provn` (expected: FAIL). -/
def ordering_derivation2_FAIL_c42 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e2, .ph, .ph], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1], none⟩,
   ⟨.wasDerivedFrom, some (c .der2), [c .e1, c .e2], none⟩]
theorem ordering_derivation2_FAIL_c42_verdict : (val ordering_derivation2_FAIL_c42).isInvalid = true := by decide +kernel

/-- Test case `ordering-derivation3-PASS-c41-c42.provn` (expected: PASS). -/
def ordering_derivation3_PASS_c41_c42 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e2, .ph, .ph], none⟩,
   ⟨.used, some (c .use1), [c .a1, c .e1, .ph], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1, c .a1, c .gen2, c .use1], none⟩]
theorem ordering_derivation3_PASS_c41_c42_verdict : (val ordering_derivation3_PASS_c41_c42).isValid = true := by decide +kernel

/-- Test case `ordering-specialization1-PASS-c45.provn` (expected: PASS). -/
def ordering_specialization1_PASS_c45 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.specializationOf, none, [c .e2, c .e1], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e2, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, .ph, .ph], none⟩]
theorem ordering_specialization1_PASS_c45_verdict : (val ordering_specialization1_PASS_c45).isValid = true := by decide +kernel

/-- Test case `ordering-specialization4-FAIL-c42-c45.provn` (expected: FAIL). -/
def ordering_specialization4_FAIL_c42_c45 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.specializationOf, none, [c .e2, c .e1], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e2, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, .ph, .ph], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e1, c .e2], none⟩]
theorem ordering_specialization4_FAIL_c42_c45_verdict : (val ordering_specialization4_FAIL_c42_c45).isInvalid = true := by decide +kernel

/-- Test case `ordering-communication-PASS-c35.provn` (expected: PASS). -/
def ordering_communication_PASS_c35 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.wasInformedBy, some (c .inf1), [c .a1, c .a2], none⟩]
theorem ordering_communication_PASS_c35_verdict : (val ordering_communication_PASS_c35).isValid = true := by decide +kernel

/-- Test case `ordering-attribution1-PASS-c48.provn` (expected: PASS). -/
def ordering_attribution1_PASS_c48 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.entity, none, [c .ag], none⟩,
   ⟨.agent, none, [c .ag], none⟩,
   ⟨.entity, none, [c .e], none⟩,
   ⟨.wasAttributedTo, some (c .attr), [c .e, c .ag], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .ag, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen2), [c .e, c .a2, .ph], none⟩]
theorem ordering_attribution1_PASS_c48_verdict : (val ordering_attribution1_PASS_c48).isValid = true := by decide +kernel

/-- Test case `ordering-delegation1-PASS-c49.provn` (expected: PASS). -/
def ordering_delegation1_PASS_c49 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .ag1], none⟩,
   ⟨.agent, none, [c .ag1], none⟩,
   ⟨.entity, none, [c .ag2], none⟩,
   ⟨.agent, none, [c .ag2], none⟩,
   ⟨.actedOnBehalfOf, some (c .del), [c .ag2, c .ag1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .ag1, .ph, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .inv2), [c .ag2, .ph, .ph], none⟩]
theorem ordering_delegation1_PASS_c49_verdict : (val ordering_delegation1_PASS_c49).isValid = true := by decide +kernel

/-- Test case `type-f1-FAIL-c50-c55.provn` (expected: FAIL). -/
def type_f1_FAIL_c50_c55 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], some [(.provType, .test1)]⟩,
   ⟨.activity, none, [c .e1, .ph, .ph], some [(.provType, .test2)]⟩]
theorem type_f1_FAIL_c50_c55_verdict : (val type_f1_FAIL_c50_c55).isInvalid = true := by decide +kernel

/-- Test case `type-f2-FAIL-c50-c55.provn` (expected: FAIL). -/
def type_f2_FAIL_c50_c55 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], some [(.provType, .test1)]⟩,
   ⟨.entity, none, [c .e2], some [(.provType, .test2)]⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .e2, .ph], none⟩]
theorem type_f2_FAIL_c50_c55_verdict : (val type_f2_FAIL_c50_c55).isInvalid = true := by decide +kernel

/-- Test case `type-f3-FAIL-c54.provn` (expected: FAIL). -/
def type_f3_FAIL_c54 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], some [(.provType, .test1)]⟩,
   ⟨.entity, none, [c .e2], some [(.provType, .test2)]⟩,
   ⟨.wasGeneratedBy, some (c .e1), [c .e3, c .a4, .ph], none⟩]
theorem type_f3_FAIL_c54_verdict : (val type_f3_FAIL_c54).isInvalid = true := by decide +kernel

/-- Test case `type-f4-FAIL-c53.provn` (expected: FAIL). -/
def type_f4_FAIL_c53 : List (SurfaceStmt T) :=
  [⟨.wasGeneratedBy, some (c .gen), [c .e3, c .a4, .ph], none⟩,
   ⟨.used, some (c .gen), [c .a4, c .e5, .ph], none⟩]
theorem type_f4_FAIL_c53_verdict : (val type_f4_FAIL_c53).isInvalid = true := by decide +kernel

/-- Test case `type-s1-PASS-c50-c55.provn` (expected: PASS). -/
def type_s1_PASS_c50_c55 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], some [(.provType, .test1)]⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], some [(.provType, .test2)]⟩]
theorem type_s1_PASS_c50_c55_verdict : (val type_s1_PASS_c50_c55).isValid = true := by decide +kernel

/-- Test case `type-collection-FAIL-c56.provn` (expected: FAIL). -/
def type_collection_FAIL_c56 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], some [(.provType, .emptyCollection)]⟩,
   ⟨.hadMember, none, [c .e2, c .e1], none⟩]
theorem type_collection_FAIL_c56_verdict : (val type_collection_FAIL_c56).isInvalid = true := by decide +kernel

/-- Test case `unification-activity-s1-PASS-c22.provn` (expected: PASS). -/
def unification_activity_s1_PASS_c22 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩]
theorem unification_activity_s1_PASS_c22_verdict : (val unification_activity_s1_PASS_c22).isValid = true := by decide +kernel

/-- Test case `unification-activity-start-f1-FAIL-c28.provn` (expected: FAIL). -/
def unification_activity_start_f1_FAIL_c28 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, l .t1, .ph], none⟩,
   ⟨.activity, none, [c .a1, .ph, l .t2], none⟩,
   ⟨.wasStartedBy, some (c .start1), [c .a1, .ph, .ph, l .t3], none⟩]
theorem unification_activity_start_f1_FAIL_c28_verdict : (val unification_activity_start_f1_FAIL_c28).isInvalid = true := by decide +kernel

/-- Test case `unification-activity-start-s1-PASS-c28.provn` (expected: PASS). -/
def unification_activity_start_s1_PASS_c28 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, l .t1, .ph], none⟩,
   ⟨.activity, none, [c .a1, .ph, l .t2], none⟩,
   ⟨.wasStartedBy, some (c .start1), [c .a1, .ph, .ph, l .t1], none⟩]
theorem unification_activity_start_s1_PASS_c28_verdict : (val unification_activity_start_s1_PASS_c28).isValid = true := by decide +kernel

/-- Test case `unification-activity-end-f1-FAIL-c29.provn` (expected: FAIL). -/
def unification_activity_end_f1_FAIL_c29 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, l .t1, .ph], none⟩,
   ⟨.activity, none, [c .a1, .ph, l .t2], none⟩,
   ⟨.wasEndedBy, some (c .end1), [c .a1, .ph, .ph, l .t3], none⟩]
theorem unification_activity_end_f1_FAIL_c29_verdict : (val unification_activity_end_f1_FAIL_c29).isInvalid = true := by decide +kernel

/-- Test case `unification-attributes-entity-s1-PASS-c22.provn` (expected: PASS). -/
def unification_attributes_entity_s1_PASS_c22 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], some [(.provType, .test1)]⟩,
   ⟨.entity, none, [c .e1], some [(.provType, .test2)]⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩]
theorem unification_attributes_entity_s1_PASS_c22_verdict : (val unification_attributes_entity_s1_PASS_c22).isValid = true := by decide +kernel

/-- Test case `unification-generation-f1-FAIL-c24.provn` (expected: FAIL). -/
def unification_generation_f1_FAIL_c24 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1other), [c .e1, c .a1, .ph], none⟩]
theorem unification_generation_f1_FAIL_c24_verdict : (val unification_generation_f1_FAIL_c24).isInvalid = true := by decide +kernel

/-- Test case `unification-generation-f2-FAIL-c23.provn` (expected: FAIL). -/
def unification_generation_f2_FAIL_c23 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1other, c .a1, .ph], none⟩]
theorem unification_generation_f2_FAIL_c23_verdict : (val unification_generation_f2_FAIL_c23).isInvalid = true := by decide +kernel

/-- Test case `unification-generation-s1-PASS-c23.provn` (expected: PASS). -/
def unification_generation_s1_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩]
theorem unification_generation_s1_PASS_c23_verdict : (val unification_generation_s1_PASS_c23).isValid = true := by decide +kernel

/-- Test case `unification-generation-s3-PASS-c24.provn` (expected: PASS). -/
def unification_generation_s3_PASS_c24 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasGeneratedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasGeneratedBy, none, [c .e1, c .a1, .ph], none⟩]
theorem unification_generation_s3_PASS_c24_verdict : (val unification_generation_s3_PASS_c24).isValid = true := by decide +kernel

/-- Test case `unification-invalidation-f1-FAIL-c25.provn` (expected: FAIL). -/
def unification_invalidation_f1_FAIL_c25 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .gen1other), [c .e1, c .a1, .ph], none⟩]
theorem unification_invalidation_f1_FAIL_c25_verdict : (val unification_invalidation_f1_FAIL_c25).isInvalid = true := by decide +kernel

/-- Test case `unification-invalidation-s3-PASS-c25.provn` (expected: PASS). -/
def unification_invalidation_s3_PASS_c25 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.wasInvalidatedBy, some (c .gen1), [c .e1, c .a1, .ph], none⟩,
   ⟨.wasInvalidatedBy, none, [c .e1, c .a1, .ph], none⟩]
theorem unification_invalidation_s3_PASS_c25_verdict : (val unification_invalidation_s3_PASS_c25).isValid = true := by decide +kernel

/-- Test case `unification-derivation-f1-FAIL-c23.provn` (expected: FAIL). -/
def unification_derivation_f1_FAIL_c23 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1, c .a, c .gen, c .use], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1], none⟩]
theorem unification_derivation_f1_FAIL_c23_verdict : (val unification_derivation_f1_FAIL_c23).isInvalid = true := by decide +kernel

/-- Test case `unification-derivation-s1-PASS-c23.provn` (expected: PASS). -/
def unification_derivation_s1_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1], none⟩,
   ⟨.wasDerivedFrom, some (c .der1), [c .e2, c .e1], none⟩]
theorem unification_derivation_s1_PASS_c23_verdict : (val unification_derivation_s1_PASS_c23).isValid = true := by decide +kernel

/-- Test case `unification-specialization-f3-FAIL-c52.provn` (expected: FAIL). -/
def unification_specialization_f3_FAIL_c52 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.specializationOf, none, [c .e1, c .e1], none⟩]
theorem unification_specialization_f3_FAIL_c52_verdict : (val unification_specialization_f3_FAIL_c52).isInvalid = true := by decide +kernel

/-- Test case `unification-specialization-f4-FAIL-c52.provn` (expected: FAIL). -/
def unification_specialization_f4_FAIL_c52 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.entity, none, [c .e2], none⟩,
   ⟨.specializationOf, none, [c .e2, c .e1], none⟩,
   ⟨.specializationOf, none, [c .e1, c .e2], none⟩]
theorem unification_specialization_f4_FAIL_c52_verdict : (val unification_specialization_f4_FAIL_c52).isInvalid = true := by decide +kernel

/-- Test case `unification-influence-s1-PASS-c23.provn` (expected: PASS). -/
def unification_influence_s1_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.wasInfluencedBy, some (c .infl1), [c .x1, c .x2], none⟩,
   ⟨.wasInfluencedBy, some (c .infl1), [c .x1, c .x2], none⟩]
theorem unification_influence_s1_PASS_c23_verdict : (val unification_influence_s1_PASS_c23).isValid = true := by decide +kernel

/-- Test case `unification-usage-f2-FAIL-c23.provn` (expected: FAIL). -/
def unification_usage_f2_FAIL_c23 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .e1, .ph, .ph], none⟩,
   ⟨.entity, none, [c .a1], none⟩,
   ⟨.used, some (c .use1), [c .e1, c .a1, .ph], none⟩,
   ⟨.used, some (c .use1), [c .e1other, c .a1, .ph], none⟩]
theorem unification_usage_f2_FAIL_c23_verdict : (val unification_usage_f2_FAIL_c23).isInvalid = true := by decide +kernel

/-- Test case `unification-usage-f5-PASS-c23.provn` (expected: PASS). -/
def unification_usage_f5_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .e1, .ph, .ph], none⟩,
   ⟨.entity, none, [c .a1], none⟩,
   ⟨.used, none, [c .e1, c .a1, l .t1], none⟩,
   ⟨.used, some (c .use1), [c .e1, c .a1, l .t4], none⟩]
theorem unification_usage_f5_PASS_c23_verdict : (val unification_usage_f5_PASS_c23).isValid = true := by decide +kernel

/-- Test case `unification-communication-s1-PASS-c23.provn` (expected: PASS). -/
def unification_communication_s1_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.activity, none, [c .a1, .ph, .ph], none⟩,
   ⟨.activity, none, [c .a2, .ph, .ph], none⟩,
   ⟨.wasInformedBy, some (c .inf1), [c .a1, c .a2], none⟩,
   ⟨.wasInformedBy, some (c .inf1), [c .a1, c .a2], none⟩]
theorem unification_communication_s1_PASS_c23_verdict : (val unification_communication_s1_PASS_c23).isValid = true := by decide +kernel

/-- Test case `unification-attribution-s1-PASS-c23.provn` (expected: PASS). -/
def unification_attribution_s1_PASS_c23 : List (SurfaceStmt T) :=
  [⟨.entity, none, [c .e1], none⟩,
   ⟨.agent, none, [c .ag2], none⟩,
   ⟨.wasAttributedTo, some (c .del1), [c .e1, c .ag2], none⟩,
   ⟨.wasAttributedTo, some (c .del1), [c .e1, c .ag2], none⟩]
theorem unification_attribution_s1_PASS_c23_verdict : (val unification_attribution_s1_PASS_c23).isValid = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Prov.Constraints.Tests
