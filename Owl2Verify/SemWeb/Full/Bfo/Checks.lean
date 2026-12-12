import Owl2Verify.SemWeb.Full.Bfo.OwlEntailClasses

/-!
# BFO 2020: validation of the translation

* [xtf-1] (the 595 inequalities between universal constants) is equivalent to injectivity of
  the constant map, and its list of pairs covers every pair of distinct universals exactly once;
* the class hierarchy drawn in the repository README (Mermaid diagram) is exactly the hierarchy
  of the 33 subclass axioms of `universal-declaration.cl` plus [vgn-1] for the two top classes,
  and exactly the named-class `SubClassOf` axioms of `bfo-core.ofn`;
* consequences that the files state or rely on: [aqu-1] follows from [aeu-1] and [zdq-1];
  `precedes` is irreflexive ([hew-1]); proper continuant parthood is irreflexive ([sls-1]);
  continuant parthood is transitive at one time ([bdd-1], [njq-1], [plp-1]); the consequence
  stated in the comment of [ibk-1]; occurrent parthood is a partial order on occurrents;
  the comment of [hew-1] says "antisymmetric", the formula is asymmetry, which implies it.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-! ## [xtf-1] -/

theorem xtf_1_pairs_length : xtf_1_pairs.length = 595 := by decide +kernel

/-- No pair of the list relates a constant to itself. -/
theorem xtf_1_pairs_ne : ∀ p ∈ xtf_1_pairs, p.1 ≠ p.2 := by decide +kernel

/-- Every pair of distinct universals occurs in the list, in one order or the other. -/
theorem xtf_1_pairs_complete_list :
    ∀ a ∈ Universal.all, ∀ b ∈ Universal.all,
      a ≠ b → (a, b) ∈ xtf_1_pairs ∨ (b, a) ∈ xtf_1_pairs := by decide +kernel

theorem xtf_1_pairs_complete (a b : Universal) (h : a ≠ b) :
    (a, b) ∈ xtf_1_pairs ∨ (b, a) ∈ xtf_1_pairs :=
  xtf_1_pairs_complete_list a (Universal.mem_all a) b (Universal.mem_all b) h

/-- [xtf-1] says exactly that distinct universal names denote distinct elements. -/
theorem xtf_1_iff_injective (M : Interp D) :
    ax_xtf_1 M ↔ ∀ a b : Universal, M.u a = M.u b → a = b := by
  constructor
  · intro h a b hab
    refine Classical.byContradiction fun hne => ?_
    rcases xtf_1_pairs_complete a b hne with hp | hp
    · exact h _ hp hab
    · exact h _ hp hab.symm
  · intro h p hp hu
    exact xtf_1_pairs_ne p hp (h _ _ hu)

/-! ## The README hierarchy -/

/-- The parent of each universal in the Mermaid diagram of the repository `README.md`
    (`continuant` and `occurrent` have parent `entity`, which is not a universal). -/
def readmeParent : Universal → Option Universal
  | .role => some .realizableEntity
  | .site => some .immaterialEntity
  | .object => some .materialEntity
  | .history => some .process
  | .process => some .occurrent
  | .quality => some .specificallyDependentContinuant
  | .function => some .disposition
  | .fiatLine => some .continuantFiatBoundary
  | .occurrent => none
  | .continuant => none
  | .fiatPoint => some .continuantFiatBoundary
  | .disposition => some .realizableEntity
  | .fiatSurface => some .continuantFiatBoundary
  | .spatialRegion => some .immaterialEntity
  | .materialEntity => some .independentContinuant
  | .temporalRegion => some .occurrent
  | .fiatObjectPart => some .materialEntity
  | .objectAggregate => some .materialEntity
  | .processBoundary => some .occurrent
  | .temporalInstant => some .zeroDimensionalTemporalRegion
  | .immaterialEntity => some .independentContinuant
  | .realizableEntity => some .specificallyDependentContinuant
  | .temporalInterval => some .oneDimensionalTemporalRegion
  | .relationalQuality => some .quality
  | .spatiotemporalRegion => some .occurrent
  | .independentContinuant => some .continuant
  | .continuantFiatBoundary => some .immaterialEntity
  | .oneDimensionalSpatialRegion => some .spatialRegion
  | .twoDimensionalSpatialRegion => some .spatialRegion
  | .oneDimensionalTemporalRegion => some .temporalRegion
  | .zeroDimensionalSpatialRegion => some .spatialRegion
  | .genericallyDependentContinuant => some .continuant
  | .threeDimensionalSpatialRegion => some .spatialRegion
  | .zeroDimensionalTemporalRegion => some .temporalRegion
  | .specificallyDependentContinuant => some .continuant

/-- Every edge of the README diagram between universals is an axiom of
    `universal-declaration.cl`. -/
theorem readme_edges (M : Interp D) (h : UniversalDeclaration M) (c p : Universal)
    (hp : readmeParent c = some p) :
    ∀ t x, M.instanceOf x (M.u c) t → M.instanceOf x (M.u p) t := by
  cases c <;> simp only [readmeParent, Option.some.injEq, reduceCtorEq] at hp <;> subst hp <;>
    first
    | exact h.zuj_1 | exact h.lso_1 | exact h.lnj_1 | exact h.vbm_1 | exact h.tcp_1
    | exact h.tcd_1 | exact h.ejl_1 | exact h.xot_1 | exact h.taj_1 | exact h.fxd_1
    | exact h.les_1 | exact h.lal_1 | exact h.fda_1 | exact h.bre_1 | exact h.wyq_1
    | exact h.dhy_1 | exact h.xlm_1 | exact h.kfj_1 | exact h.faf_1 | exact h.bzp_1
    | exact h.nbm_1 | exact h.tgs_1 | exact h.zyw_1 | exact h.dhv_1 | exact h.fzn_1
    | exact h.abo_1 | exact h.abh_1 | exact h.fpd_1 | exact h.apt_1 | exact h.pvu_1
    | exact h.bjp_1 | exact h.fye_1 | exact h.qix_1

/-- The two top universals fall under the predicate `entity` ([vgn-1]). -/
theorem readme_top (M : Interp D) (h : UniversalDeclaration M) (x t : D) :
    (M.instanceOf x (M.u .continuant) t → M.entity x) ∧
    (M.instanceOf x (M.u .occurrent) t → M.entity x) :=
  ⟨fun hx => h.vgn_1 x ⟨t, Or.inl hx⟩, fun hx => h.vgn_1 x ⟨t, Or.inr hx⟩⟩

/-- The named-class `SubClassOf` axioms of an OWL axiom, as pairs of optional universals
    (`none` = `entity`). -/
def atomicSub : OAxiom → Option (Option Universal × Option Universal)
  | .subClassOf (.atom c) (.atom d) => some (c.univ, d.univ)
  | _ => none

/-- The named-class sub-class axioms of `bfo-core.ofn`. -/
def owlAtomicSubs : List (Option Universal × Option Universal) :=
  bfoCoreAxioms.filterMap (fun a => atomicSub a.2)

/-- The README hierarchy as the same kind of pairs. -/
def readmeSubs : List (Option Universal × Option Universal) :=
  Universal.all.map (fun c => (some c, readmeParent c))

/-- `bfo-core.ofn` has 35 named sub-class axioms and they are exactly the README edges. -/
theorem owl_atomic_subs_eq_readme :
    owlAtomicSubs.length = 35 ∧ (∀ p ∈ owlAtomicSubs, p ∈ readmeSubs) ∧
    (∀ p ∈ readmeSubs, p ∈ owlAtomicSubs) := by decide +kernel

/-! ## Consequences stated in or relied on by the files -/

/-- [aqu-1] is redundant: it follows from [aeu-1] and [zdq-1]. -/
theorem aqu_1_of_aeu_zdq (M : Interp D) (h1 : ax_aeu_1 M) (h2 : ax_zdq_1 M) : ax_aqu_1 M := by
  intro a b hab hba
  have ⟨hab', hne⟩ := (h1 a b).1 hab
  have ⟨hba', _⟩ := (h1 b a).1 hba
  exact hne (h2 a b ⟨hab', hba'⟩)

/-- `precedes` is irreflexive ([hew-1]). -/
theorem precedes_irrefl (M : Interp D) (h : ax_hew_1 M) (a : D) : ¬ M.precedes a a :=
  fun ha => h a a ha ha

/-- The comment of [hew-1] says "antisymmetric"; the formula (asymmetry) implies it. -/
theorem precedes_antisymm (M : Interp D) (h : ax_hew_1 M) (a b : D) :
    M.precedes a b → M.precedes b a → a = b :=
  fun hab hba => absurd hba (h a b hab)

/-- Proper continuant parthood is irreflexive ([sls-1]). -/
theorem properContinuantPart_irrefl (M : Interp D) (h : ax_sls_1 M) (x t : D) :
    ¬ M.properContinuantPartOf x x t :=
  fun hx => ((h x x t).1 hx).2 ((h x x t).1 hx).1

/-- Proper occurrent parthood is irreflexive ([okr-1]). -/
theorem properOccurrentPart_irrefl (M : Interp D) (h : ax_okr_1 M) (x : D) :
    ¬ M.properOccurrentPartOf x x :=
  fun hx => ((h x x).1 hx).2 rfl

/-- Continuant parthood is transitive at one time: [bdd-1] makes the time a temporal region,
    [njq-1] makes it a temporal part of itself, and [plp-1] applies. -/
theorem continuantPart_trans (M : Interp D) (h : BFO2020 M) (a b c t : D)
    (hab : M.continuantPartOf a b t) (hbc : M.continuantPartOf b c t) :
    M.continuantPartOf a c t := by
  have ht := (h.cm.bdd_1 a b t hab).2.2
  exact h.cm.plp_1 a b c t t ⟨hab, hbc, h.ud.njq_1 t t ht⟩

/-- The consequence stated in the comment of [ibk-1] ("Along with qaf-1 ... a generically
    dependent continuant must always be concretized by something"): at every temporal part
    of a time at which `g` is a generically dependent continuant, some part of that part
    has a concretizer of `g`. -/
theorem ibk_1_consequence (M : Interp D) (h : BFO2020 M) (g t s : D)
    (hg : M.instanceOf g (M.u .genericallyDependentContinuant) t) (hs : M.temporalPartOf s t) :
    ∃ c tp, M.temporalPartOf tp s ∧ M.concretizes c g tp :=
  let ⟨c, tp, h1, h2⟩ := h.gd.ibk_1 s g (h.ei.qaf_1 g _ t s ⟨hg, hs⟩)
  ⟨c, tp, h1, h2⟩

/-- Occurrent parthood is reflexive on occurrents, antisymmetric and transitive. -/
theorem occurrentPart_partialOrder (M : Interp D) (h : BFO2020 M) :
    (∀ a t, M.instanceOf a (M.u .occurrent) t → M.occurrentPartOf a a) ∧
    (∀ a b, M.occurrentPartOf a b → M.occurrentPartOf b a → a = b) ∧
    (∀ a b c, M.occurrentPartOf a b → M.occurrentPartOf b c → M.occurrentPartOf a c) :=
  ⟨fun a t ha => h.om.hbj_1 a ⟨t, ha⟩, fun a b h1 h2 => h.om.xlu_1 a b ⟨h1, h2⟩,
   fun a b c h1 h2 => h.om.kad_1 a b c ⟨h1, h2⟩⟩

/-- `precedes` is a strict partial order ([hew-1], [ctz-1]). -/
theorem precedes_strictOrder (M : Interp D) (h : BFO2020 M) :
    (∀ a, ¬ M.precedes a a) ∧
    (∀ a b c, M.precedes a b → M.precedes b c → M.precedes a c) :=
  ⟨precedes_irrefl M h.ord.hew_1, fun a b c h1 h2 => h.ord.ctz_1 a b c ⟨h1, h2⟩⟩

end Owl2Verify.SemWeb.Full.Bfo
