import Owl2Verify.SemWeb.Full.Bfo.OwlSummary

/-!
# BFO 2020: reverse versus inverse of the `-at-all-times` relations

`owl/profiles/temporal extensions/temporalized relations/documentation/reverse-vs-inverse.txt`
explains that `has-participant-at-all-times` is the *reverse*, not the inverse, of
`participates-in-at-all-times`: "the temporal scope of an at-all-times relation is the existence
of the subject", so swapping the arguments changes whose existence is quantified over. The
`-at-some-time` versions, by contrast, are inverses (`owl_5` and the other inverse theorems).

`reverse_not_inverse` checks the claim on a four-element interpretation: `p` exists only at
`t1`, `q` at `t1` and `t2`, and `p` participates in `q` at `t1` only. Then
`participates-in-at-all-times p q` holds but `has-participant-at-all-times q p` does not.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

/-- Four individuals for the reverse/inverse example. -/
inductive RI where
  | p | q | t1 | t2
  deriving DecidableEq

/-- The example interpretation (every predicate not mentioned is empty). -/
def riModel : Interp RI :=
  { u := fun _ => .t1
    universal := fun _ => False
    particular := fun _ => False
    instanceOf := fun _ _ _ => False
    temporalPartOf := fun _ _ => False
    entity := fun _ => False
    existsAt := fun x t => (x = .p ∧ t = .t1) ∨ (x = .q ∧ (t = .t1 ∨ t = .t2))
    continuantPartOf := fun _ _ _ => False
    hasContinuantPart := fun _ _ _ => False
    properContinuantPartOf := fun _ _ _ => False
    hasProperContinuantPart := fun _ _ _ => False
    occupiesSpatialRegion := fun _ _ _ => False
    occurrentPartOf := fun _ _ => False
    hasOccurrentPart := fun _ _ => False
    properOccurrentPartOf := fun _ _ => False
    hasProperOccurrentPart := fun _ _ => False
    properTemporalPartOf := fun _ _ => False
    occupiesTemporalRegion := fun _ _ => False
    hasFirstInstant := fun _ _ => False
    hasLastInstant := fun _ _ => False
    temporallyProjectsOnto := fun _ _ => False
    spatiallyProjectsOnto := fun _ _ _ => False
    lastInstantOf := fun _ _ => False
    firstInstantOf := fun _ _ => False
    hasTemporalPart := fun _ _ => False
    hasProperTemporalPart := fun _ _ => False
    precedes := fun _ _ => False
    precededBy := fun _ _ => False
    occursIn := fun _ _ => False
    environs := fun _ _ => False
    locatedIn := fun _ _ _ => False
    locationOf := fun _ _ _ => False
    occupiesSpatiotemporalRegion := fun _ _ => False
    memberPartOf := fun _ _ _ => False
    hasMemberPart := fun _ _ _ => False
    specificallyDependsOn := fun _ _ => False
    genericallyDependsOn := fun _ _ _ => False
    inheresIn := fun _ _ => False
    bearerOf := fun _ _ => False
    realizes := fun _ _ => False
    hasRealization := fun _ _ => False
    hasMaterialBasis := fun _ _ _ => False
    materialBasisOf := fun _ _ _ => False
    specificallyDependedOnBy := fun _ _ => False
    participatesIn := fun a b t => a = .p ∧ b = .q ∧ t = .t1
    concretizes := fun _ _ _ => False
    isConcretizedBy := fun _ _ _ => False
    isCarrierOf := fun _ _ _ => False
    hasParticipant := fun a b t => a = .q ∧ b = .p ∧ t = .t1
    historyOf := fun _ _ => False
    hasHistory := fun _ _ => False }

/-- [xjr-1] holds in the example, so `hasParticipant` is the time-indexed inverse. -/
theorem riModel_xjr_1 : ax_xjr_1 riModel := by
  intro t a b
  show (a = .p ∧ b = .q ∧ t = .t1) ↔ (b = .q ∧ a = .p ∧ t = .t1)
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

/-- The `-at-all-times` relations of the profile are reverses, not inverses: in the
    definitional extension of the example, `participates-in-at-all-times p q` holds but
    `has-participant-at-all-times q p` fails. -/
theorem reverse_not_inverse :
    (canonicalT riModel).participatesInAtAllTimes .p .q ∧
    ¬ (canonicalT riModel).hasParticipantAtAllTimes .q .p := by
  refine ⟨⟨⟨.t1, ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩, ?_⟩
  · intro t ht
    rcases ht with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases h
  · intro ⟨_, hall⟩
    have := hall .t2 (Or.inr ⟨rfl, Or.inr rfl⟩)
    cases this.2.2

/-- The `-at-some-time` versions in the same example are inverses (as everywhere, by
    [xjr-1]). -/
theorem riModel_someTime_inverse :
    (canonicalT riModel).participatesInAtSomeTime .p .q ∧
    (canonicalT riModel).hasParticipantAtSomeTime .q .p :=
  ⟨⟨.t1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩, rfl, rfl, rfl⟩,
   ⟨.t1, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩

end Owl2Verify.SemWeb.Full.Bfo
