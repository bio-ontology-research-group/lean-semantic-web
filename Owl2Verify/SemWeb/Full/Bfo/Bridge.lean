import Owl2Verify.SemWeb.Full.Bfo.Models

/-!
# BFO 2020: from the first-order theory to the OWL version

The repository states the relation between the two versions in prose:

* `21838-2/README.md`: "the OWL implementation of BFO is an _approximation_ to the
  implementations of BFO in both CLIF and Prover9, which are logically stronger ... ISO/IEC
  21838-2:2020 states that axioms in BFO OWL are valid just in case they are provable from one of
  the stronger BFO implementations";
* the same README: "bfo-core.owl differs from the 21838-2 released bfo-2020.owl in that the
  -at-some-times relations have been renamed without that suffix, and the -at-all-times relations
  have been removed";
* `temporalized-relations.cl` [fyy-1]: "rdf:type is interpreted as meaning an instance is a given
  type whenever it exists, and that the instance exists at some point", and the
  `-at-some-time` definitions [asd-1] ... [ule-1].

`owlOf M` turns a model of the core theory plus the profile into an OWL interpretation along
exactly these lines: a class named by a universal denotes the `rdf-type` extension of that
universal; a time-indexed relation of the core theory is read as its `-at-some-time` version;
a binary relation of the core theory is taken as it is. The class `entity` has no universal
in the CLIF files (`entity` is a unary predicate there, [vgn-1]); it denotes that predicate.

`Entailed a` says that axiom `a` holds in `owlOf M` for every model `M` of `BFO2020T`. The
theorems in `OwlEntailProps` and `OwlEntailClasses` prove this for 191 of the 192 axioms of
`bfo-core.ofn` (all except position 30, `ObjectPropertyDomain(exists at, entity)`, which is not
claimed either way); `OwlSummary.bfo_core_owl_entailed` collects them.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- The universal named by an OWL class (same name), `none` for `entity`. -/
def OClass.univ : OClass → Option Universal
  | .entity => none
  | .continuant => some .continuant
  | .occurrent => some .occurrent
  | .independentContinuant => some .independentContinuant
  | .spatialRegion => some .spatialRegion
  | .temporalRegion => some .temporalRegion
  | .twoDimensionalSpatialRegion => some .twoDimensionalSpatialRegion
  | .spatiotemporalRegion => some .spatiotemporalRegion
  | .process => some .process
  | .disposition => some .disposition
  | .realizableEntity => some .realizableEntity
  | .zeroDimensionalSpatialRegion => some .zeroDimensionalSpatialRegion
  | .quality => some .quality
  | .specificallyDependentContinuant => some .specificallyDependentContinuant
  | .role => some .role
  | .fiatObjectPart => some .fiatObjectPart
  | .oneDimensionalSpatialRegion => some .oneDimensionalSpatialRegion
  | .objectAggregate => some .objectAggregate
  | .threeDimensionalSpatialRegion => some .threeDimensionalSpatialRegion
  | .site => some .site
  | .object => some .object
  | .genericallyDependentContinuant => some .genericallyDependentContinuant
  | .function => some .function
  | .processBoundary => some .processBoundary
  | .oneDimensionalTemporalRegion => some .oneDimensionalTemporalRegion
  | .materialEntity => some .materialEntity
  | .continuantFiatBoundary => some .continuantFiatBoundary
  | .immaterialEntity => some .immaterialEntity
  | .fiatLine => some .fiatLine
  | .relationalQuality => some .relationalQuality
  | .fiatSurface => some .fiatSurface
  | .fiatPoint => some .fiatPoint
  | .zeroDimensionalTemporalRegion => some .zeroDimensionalTemporalRegion
  | .history => some .history
  | .temporalInterval => some .temporalInterval
  | .temporalInstant => some .temporalInstant

/-- Every universal is named by exactly one OWL class, and only `entity` names none. -/
theorem OClass.univ_none (c : OClass) : c.univ = none ↔ c = .entity := by
  cases c <;> decide

/-- The OWL class extension induced by a first-order model (via [fyy-1]). -/
def owlCls (M : TInterp D) (c : OClass) (x : D) : Prop :=
  match c.univ with
  | none => M.entity x
  | some u => M.rdfType (M.u u) x

/-- The OWL property extension induced by a first-order model: `-at-some-time` versions for
    the time-indexed relations, the binary relations unchanged. -/
def owlProp (M : TInterp D) : OProp → D → D → Prop
  | .hasRealization => M.hasRealization
  | .realizes => M.realizes
  | .participatesIn => M.participatesInAtSomeTime
  | .hasParticipant => M.hasParticipantAtSomeTime
  | .isConcretizedBy => M.isConcretizedByAtSomeTime
  | .concretizes => M.concretizesAtSomeTime
  | .precededBy => M.precededBy
  | .precedes => M.precedes
  | .occursIn => M.occursIn
  | .genericallyDependsOn => M.genericallyDependsOnAtSomeTime
  | .isCarrierOf => M.isCarrierOfAtSomeTime
  | .existsAt => M.existsAt
  | .hasMemberPart => M.hasMemberPartAtSomeTime
  | .hasOccurrentPart => M.hasOccurrentPart
  | .hasTemporalPart => M.hasTemporalPart
  | .locationOf => M.locationOfAtSomeTime
  | .materialBasisOf => M.materialBasisOfAtSomeTime
  | .memberPartOf => M.memberPartOfAtSomeTime
  | .occurrentPartOf => M.occurrentPartOf
  | .temporalPartOf => M.temporalPartOf
  | .temporallyProjectsOnto => M.temporallyProjectsOnto
  | .locatedIn => M.locatedInAtSomeTime
  | .continuantPartOf => M.continuantPartOfAtSomeTime
  | .hasContinuantPart => M.hasContinuantPartAtSomeTime
  | .environs => M.environs
  | .historyOf => M.historyOf
  | .hasHistory => M.hasHistory
  | .specificallyDependedOnBy => M.specificallyDependedOnBy
  | .specificallyDependsOn => M.specificallyDependsOn
  | .bearerOf => M.bearerOf
  | .inheresIn => M.inheresIn
  | .occupiesTemporalRegion => M.occupiesTemporalRegion
  | .occupiesSpatiotemporalRegion => M.occupiesSpatiotemporalRegion
  | .occupiesSpatialRegion => M.occupiesSpatialRegionAtSomeTime
  | .spatiallyProjectsOnto => M.spatiallyProjectsOntoAtSomeTime
  | .hasMaterialBasis => M.hasMaterialBasisAtSomeTime
  | .firstInstantOf => M.firstInstantOf
  | .hasFirstInstant => M.hasFirstInstant
  | .lastInstantOf => M.lastInstantOf
  | .hasLastInstant => M.hasLastInstant

/-- The OWL interpretation induced by a first-order model. -/
def owlOf (M : TInterp D) : OInterp D := ⟨owlCls M, owlProp M⟩

/-- The axiom at position `i` (from 0, file order) of `bfoCoreAxioms`. -/
def owlAx (i : Nat) : OAxiom := (bfoCoreAxioms.getD i ("", .transitive .precedes)).2

/-- An OWL axiom is entailed by the first-order theory (with the profile) under `owlOf`. -/
def Entailed (a : OAxiom) : Prop :=
  ∀ (D : Type) (M : TInterp D), BFO2020T M → a.sat (owlOf M)

/-! ## General lemmas -/

section lemmas

variable {M : TInterp D} (h : BFO2020T M)
include h

/-- [fyy-1] unfolded. -/
theorem rdfType_iff (c i : D) :
    M.rdfType c i ↔ (∀ t, M.existsAt i t → M.instanceOf i c t) ∧ ∃ t, M.existsAt i t :=
  h.temporalized.fyy_1 c i

/-- An instance of a universal at `t` exists at `t` ([lqn-1], [oap-1], [bee-1]). -/
theorem existsAt_of_inst {x c t : D} (hx : M.instanceOf x c t) : M.existsAt x t := by
  obtain ⟨hp, hu, ht⟩ := h.core.ei.lqn_1 x c t hx
  exact ((h.core.ei.bee_1 x t).1 ⟨c, hu, hx, ht⟩).2.2

/-- Rigidity: an instance of an occurrent universal is an instance of it whenever it exists
    ([ayr-2] with [bee-1], [oap-1]). -/
theorem occ_rigid {o a t0 t1 t : D} (ho : M.instanceOf o (M.u .occurrent) t0)
    (ha : M.instanceOf o a t1) (he : M.existsAt o t) : M.instanceOf o a t := by
  obtain ⟨hp, _, ht⟩ := h.core.ei.oap_1 o t he
  obtain ⟨u, _, hu, _⟩ := (h.core.ei.bee_1 o t).2 ⟨hp, ht, he⟩
  have hot : M.instanceOf o (M.u .occurrent) t := (h.core.ud.ayr_2 o u t0 t ⟨ho, hu⟩).1
  exact (h.core.ud.ayr_2 o a t t1 ⟨hot, ha⟩).2

/-- `rdf-type` from one instantiation, for a universal with a rigidity axiom. -/
theorem rdfType_of_rigid {a x t : D}
    (hr : ∀ x, (∃ t, M.instanceOf x a t) → ∀ t, M.existsAt x t → M.instanceOf x a t)
    (hx : M.instanceOf x a t) : M.rdfType a x :=
  (rdfType_iff h a x).2 ⟨hr x ⟨t, hx⟩, t, existsAt_of_inst h hx⟩

/-- `rdf-type` from one instantiation, for an occurrent. -/
theorem rdfType_of_occ {a x t0 t : D} (ho : M.instanceOf x (M.u .occurrent) t0)
    (hx : M.instanceOf x a t) : M.rdfType a x :=
  (rdfType_iff h a x).2 ⟨fun _ he => occ_rigid h ho hx he, t, existsAt_of_inst h hx⟩

/-- `rdf-type` gives an instantiation. -/
theorem inst_of_rdfType {a x : D} (hx : M.rdfType a x) : ∃ t, M.instanceOf x a t := by
  obtain ⟨hall, t, he⟩ := (rdfType_iff h a x).1 hx
  exact ⟨t, hall t he⟩

/-- `rdf-type` gives an instantiation at every time of existence. -/
theorem inst_of_rdfType_at {a x t : D} (hx : M.rdfType a x) (he : M.existsAt x t) :
    M.instanceOf x a t :=
  ((rdfType_iff h a x).1 hx).1 t he

/-- SubClassOf between named universals from a first-order subclass axiom. -/
theorem rdfType_sub {a b x : D} (hab : ∀ t x, M.instanceOf x a t → M.instanceOf x b t)
    (hx : M.rdfType a x) : M.rdfType b x := by
  obtain ⟨hall, t, he⟩ := (rdfType_iff h a x).1 hx
  exact (rdfType_iff h b x).2 ⟨fun t he => hab t x (hall t he), t, he⟩

/-- DisjointClasses from a first-order disjointness axiom. -/
theorem rdfType_disj {a b x : D} (hab : ¬ ∃ x t, M.instanceOf x a t ∧ M.instanceOf x b t)
    (ha : M.rdfType a x) (hb : M.rdfType b x) : False := by
  obtain ⟨hall, t, he⟩ := (rdfType_iff h a x).1 ha
  exact hab ⟨x, t, hall t he, inst_of_rdfType_at h hb he⟩

end lemmas

/-- "R at some time" in the profile is `someTime` (definitions [asd-1] etc.). -/
theorem someTime_iff_of {M : TInterp D} {S : D → D → Prop} {R : D → D → D → Prop}
    (hd : ∀ p q, S p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R p q t) (p q : D) :
    S p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R p q t := hd p q

/-- Inverse of `-at-some-time` relations from inverse time-indexed relations. -/
theorem someTime_inverse {M : TInterp D} {S S' : D → D → Prop} {R R' : D → D → D → Prop}
    (hd : ∀ p q, S p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R p q t)
    (hd' : ∀ p q, S' p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R' p q t)
    (hinv : ∀ t a b, R a b t ↔ R' b a t) (x y : D) : S x y ↔ S' y x := by
  rw [hd, hd']
  constructor
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h2, h1, (hinv t x y).1 h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h2, h1, (hinv t x y).2 h3⟩

/-- Sub-property between `-at-some-time` relations from a time-indexed implication. -/
theorem someTime_sub {M : TInterp D} {S S' : D → D → Prop} {R R' : D → D → D → Prop}
    (hd : ∀ p q, S p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R p q t)
    (hd' : ∀ p q, S' p q ↔ ∃ t, M.existsAt p t ∧ M.existsAt q t ∧ R' p q t)
    (himp : ∀ a b t, R a b t → R' a b t) (x y : D) : S x y → S' x y := by
  rw [hd, hd']
  rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h1, h2, himp x y t h3⟩

end Owl2Verify.SemWeb.Full.Bfo
