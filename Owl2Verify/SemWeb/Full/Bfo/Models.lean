import Owl2Verify.SemWeb.Full.Bfo.Theory

/-!
# BFO 2020: the definitional extension and a degenerate model

* `canonicalT M` extends any interpretation of the core signature with the 37 predicates of the
  temporalized-relations profile, each defined by the right-hand side of its axiom; it satisfies
  the profile (`canonicalT_temporalized`), so the profile is a definitional, hence conservative,
  extension of the core theory.
* `emptyModel` has the 35 universals as its only elements, nothing instantiated and every
  relation empty. It satisfies twelve of the thirteen core modules and the profile, but not
  `existence-instantiation.cl`, whose axiom [mbf-1] requires every universal to have an instance.
  So each module except existence-instantiation is consistent on its own, and the real
  consistency question rests on [mbf-1] (`emptyModel_not_mbf_1`).
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- "R at some time": `∃ t, exists-at p t ∧ exists-at q t ∧ R p q t` (shape of [asd-1] etc.). -/
def someTime (M : Interp D) (R : D → D → D → Prop) (p q : D) : Prop :=
  ∃ t : D, M.existsAt p t ∧ M.existsAt q t ∧ R p q t

/-- "R at all times" (shape of [vdo-1] etc.): `(∃ t, R p q t ∧ exists-at p t) ∧
    ∀ t, exists-at p t → R p q t`; the temporal scope is the existence of the subject `p`. -/
def allTimes (M : Interp D) (R : D → D → D → Prop) (p q : D) : Prop :=
  (∃ t : D, R p q t ∧ M.existsAt p t) ∧ ∀ t : D, M.existsAt p t → R p q t

/-- The reading of `rdf-type` in [fyy-1]: `i` is an instance of `c` whenever it exists, and it
    exists at some time. -/
def rdfTypeOf (M : Interp D) (c i : D) : Prop :=
  (∀ t : D, M.existsAt i t → M.instanceOf i c t) ∧ ∃ t : D, M.existsAt i t

/-- The definitional extension of `M` by the temporalized-relations predicates. -/
def canonicalT (M : Interp D) : TInterp D :=
  { M with
    locatedInAtSomeTime := someTime M M.locatedIn,
    concretizesAtSomeTime := someTime M M.concretizes,
    locationOfAtSomeTime := someTime M M.locationOf,
    isCarrierOfAtSomeTime := someTime M M.isCarrierOf,
    memberPartOfAtSomeTime := someTime M M.memberPartOf,
    hasMemberPartAtSomeTime := someTime M M.hasMemberPart,
    hasParticipantAtSomeTime := someTime M M.hasParticipant,
    participatesInAtSomeTime := someTime M M.participatesIn,
    rdfType := rdfTypeOf M,
    isConcretizedByAtSomeTime := someTime M M.isConcretizedBy,
    materialBasisOfAtSomeTime := someTime M M.materialBasisOf,
    continuantPartOfAtSomeTime := someTime M M.continuantPartOf,
    hasMaterialBasisAtSomeTime := someTime M M.hasMaterialBasis,
    hasContinuantPartAtSomeTime := someTime M M.hasContinuantPart,
    genericallyDependsOnAtSomeTime := someTime M M.genericallyDependsOn,
    occupiesSpatialRegionAtSomeTime := someTime M M.occupiesSpatialRegion,
    spatiallyProjectsOntoAtSomeTime := someTime M M.spatiallyProjectsOnto,
    properContinuantPartOfAtSomeTime := someTime M M.properContinuantPartOf,
    hasProperContinuantPartAtSomeTime := someTime M M.hasProperContinuantPart,
    locatedInAtAllTimes := allTimes M M.locatedIn,
    concretizesAtAllTimes := allTimes M M.concretizes,
    locationOfAtAllTimes := allTimes M M.locationOf,
    isCarrierOfAtAllTimes := allTimes M M.isCarrierOf,
    memberPartOfAtAllTimes := allTimes M M.memberPartOf,
    hasMemberPartAtAllTimes := allTimes M M.hasMemberPart,
    hasParticipantAtAllTimes := allTimes M M.hasParticipant,
    participatesInAtAllTimes := allTimes M M.participatesIn,
    isConcretizedByAtAllTimes := allTimes M M.isConcretizedBy,
    materialBasisOfAtAllTimes := allTimes M M.materialBasisOf,
    continuantPartOfAtAllTimes := allTimes M M.continuantPartOf,
    hasMaterialBasisAtAllTimes := allTimes M M.hasMaterialBasis,
    hasContinuantPartAtAllTimes := allTimes M M.hasContinuantPart,
    genericallyDependsOnAtAllTimes := allTimes M M.genericallyDependsOn,
    occupiesSpatialRegionAtAllTimes := allTimes M M.occupiesSpatialRegion,
    spatiallyProjectsOntoAtAllTimes := allTimes M M.spatiallyProjectsOnto,
    properContinuantPartOfAtAllTimes := allTimes M M.properContinuantPartOf,
    hasProperContinuantPartAtAllTimes := allTimes M M.hasProperContinuantPart }

/-- The profile holds in the definitional extension of any interpretation. -/
theorem canonicalT_temporalized (M : Interp D) : Temporalized (canonicalT M) := by
  constructor <;> (intro _ _; exact Iff.rfl)

/-- The degenerate interpretation: universe = the 35 universals, `u = id`, `universal` true
    everywhere, every other predicate empty. -/
def emptyModel : Interp Universal :=
  { u := id
  , universal := fun _ => True
    , particular := fun _ => False
    , instanceOf := fun _ _ _ => False
    , temporalPartOf := fun _ _ => False
    , entity := fun _ => False
    , existsAt := fun _ _ => False
    , continuantPartOf := fun _ _ _ => False
    , hasContinuantPart := fun _ _ _ => False
    , properContinuantPartOf := fun _ _ _ => False
    , hasProperContinuantPart := fun _ _ _ => False
    , occupiesSpatialRegion := fun _ _ _ => False
    , occurrentPartOf := fun _ _ => False
    , hasOccurrentPart := fun _ _ => False
    , properOccurrentPartOf := fun _ _ => False
    , hasProperOccurrentPart := fun _ _ => False
    , properTemporalPartOf := fun _ _ => False
    , occupiesTemporalRegion := fun _ _ => False
    , hasFirstInstant := fun _ _ => False
    , hasLastInstant := fun _ _ => False
    , temporallyProjectsOnto := fun _ _ => False
    , spatiallyProjectsOnto := fun _ _ _ => False
    , lastInstantOf := fun _ _ => False
    , firstInstantOf := fun _ _ => False
    , hasTemporalPart := fun _ _ => False
    , hasProperTemporalPart := fun _ _ => False
    , precedes := fun _ _ => False
    , precededBy := fun _ _ => False
    , occursIn := fun _ _ => False
    , environs := fun _ _ => False
    , locatedIn := fun _ _ _ => False
    , locationOf := fun _ _ _ => False
    , occupiesSpatiotemporalRegion := fun _ _ => False
    , memberPartOf := fun _ _ _ => False
    , hasMemberPart := fun _ _ _ => False
    , specificallyDependsOn := fun _ _ => False
    , genericallyDependsOn := fun _ _ _ => False
    , inheresIn := fun _ _ => False
    , bearerOf := fun _ _ => False
    , realizes := fun _ _ => False
    , hasRealization := fun _ _ => False
    , hasMaterialBasis := fun _ _ _ => False
    , materialBasisOf := fun _ _ _ => False
    , specificallyDependedOnBy := fun _ _ => False
    , participatesIn := fun _ _ _ => False
    , concretizes := fun _ _ _ => False
    , isConcretizedBy := fun _ _ _ => False
    , isCarrierOf := fun _ _ _ => False
    , hasParticipant := fun _ _ _ => False
    , historyOf := fun _ _ => False
    , hasHistory := fun _ _ => False }

/-- `UniversalDeclaration` holds in the degenerate model. -/
theorem emptyModel_UniversalDeclaration : UniversalDeclaration emptyModel := by
  constructor <;> first
    | exact True.intro
    | (intro p hp; revert p; decide +kernel)
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `ContinuantMereology` holds in the degenerate model. -/
theorem emptyModel_ContinuantMereology : ContinuantMereology emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `OccurrentMereology` holds in the degenerate model. -/
theorem emptyModel_OccurrentMereology : OccurrentMereology emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `TemporalRegion` holds in the degenerate model. -/
theorem emptyModel_TemporalRegion : TemporalRegion emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `Order` holds in the degenerate model. -/
theorem emptyModel_Order : Order emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `Spatial` holds in the degenerate model. -/
theorem emptyModel_Spatial : Spatial emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `Spatiotemporal` holds in the degenerate model. -/
theorem emptyModel_Spatiotemporal : Spatiotemporal emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `MaterialEntity` holds in the degenerate model. -/
theorem emptyModel_MaterialEntity : MaterialEntity emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `SpecificDependency` holds in the degenerate model. -/
theorem emptyModel_SpecificDependency : SpecificDependency emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `GenericDependence` holds in the degenerate model. -/
theorem emptyModel_GenericDependence : GenericDependence emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `Participation` holds in the degenerate model. -/
theorem emptyModel_Participation : Participation emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- `History` holds in the degenerate model. -/
theorem emptyModel_History : History emptyModel := by
  constructor <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- [mbf-1] fails in the degenerate model: the universal `role` has no instance. -/
theorem emptyModel_not_mbf_1 : ¬ ax_mbf_1 emptyModel := by
  intro h
  obtain ⟨p, t, hp⟩ := h Universal.role True.intro
  exact hp

/-- The other eight axioms of `existence-instantiation.cl` hold in the degenerate model. -/
theorem emptyModel_ei_rest :
    ax_nmq_1 emptyModel ∧ ax_uns_1 emptyModel ∧ ax_qaf_1 emptyModel ∧ ax_oap_1 emptyModel ∧
    ax_lqn_1 emptyModel ∧ ax_nis_1 emptyModel ∧ ax_zuw_1 emptyModel ∧ ax_bee_1 emptyModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | ((repeat (first | intro _ | apply And.intro)) <;> simp_all [emptyModel])
    | simp [emptyModel]

/-- The degenerate model with the definitional extension satisfies the profile. -/
theorem emptyModel_temporalized : Temporalized (canonicalT emptyModel) :=
  canonicalT_temporalized emptyModel

end Owl2Verify.SemWeb.Full.Bfo
