import Owl2Verify.SemWeb.Full.Bfo.SpecificDependency

/-!
# BFO 2020 CLIF module `generic-dependence.cl`

Literal transcription of every axiom of `21838-2/common-logic/generic-dependence.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/generic-dependence.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`GenericDependence` collects the axioms of the module, and `GenericDependence.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: exists-at occurrent-part-of specifically-depends-on participates-in inheres-in instance-of temporal-part-of is-carrier-of generically-depends-on is-concretized-by concretizes.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [zba-1] `generic-dependence.cl`: "concretizes and is-concretized-by are inverse relations [zba-1]" -/
def ax_zba_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.concretizes a b t) ↔
     (M.isConcretizedBy b a t)))

/-- [mvp-1] `generic-dependence.cl`: "generically-depends-on and is-carrier-of are inverse relations [mvp-1]" -/
def ax_mvp_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.genericallyDependsOn a b t) ↔
     (M.isCarrierOf b a t)))

/-- [nyz-1] `generic-dependence.cl`: "concretizes is dissective on third argument, a temporal region [nyz-1]" -/
def ax_nyz_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.concretizes p q r) ∧ (M.temporalPartOf s r)) →
     (M.concretizes p q s)))

/-- [ibk-1] `generic-dependence.cl`: "Along with qaf-1 this axiom has the consequence that a generically dependent continuant must always be concretized by something [ibk-1]" -/
def ax_ibk_1 (M : Interp D) : Prop :=
  (∀ t g : D,
    ((M.instanceOf g (M.u .genericallyDependentContinuant) t) →
     (∃ s tp : D,
       ((M.temporalPartOf tp t) ∧ (M.concretizes s g tp)))))

/-- [otx-1] `generic-dependence.cl`: "a g-dependent continuant b g-depends on an independent continuant c at t means: there inheres in c at t an s-dependent continuant which concretizes b at t [otx-1]" -/
def ax_otx_1 (M : Interp D) : Prop :=
  (∀ g c t : D,
    ((M.genericallyDependsOn g c t) →
     (∃ s tp : D,
       ((M.temporalPartOf tp t) ∧ (M.inheresIn s c) ∧ (M.concretizes s g tp)))))

/-- [rog-1] `generic-dependence.cl`: "concretizes is time indexed and has domain: specifically-dependent-continuant or process  and range: generically-dependent-continuant [rog-1]" -/
def ax_rog_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.concretizes a b t) →
     (((M.instanceOf a (M.u .specificallyDependentContinuant) t) ∨ (M.instanceOf a (M.u .process) t)) ∧ (M.instanceOf b (M.u .genericallyDependentContinuant) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [ekp-1] `generic-dependence.cl`: "generically-depends-on is time indexed and has domain: generically-dependent-continuant and range: independent-continuant but not spatial-region [ekp-1]" -/
def ax_ekp_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.genericallyDependsOn a b t) →
     ((M.instanceOf a (M.u .genericallyDependentContinuant) t) ∧ ((M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .spatialRegion) t))) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [cik-1] `generic-dependence.cl`: "If a specifically-dependent-continuant concretizes a gdc then the gdc generically-depends-on the bearer of the sdc [cik-1]" -/
def ax_cik_1 (M : Interp D) : Prop :=
  (∀ g b sdc : D,
    (((∃ t : D,
        (M.instanceOf g (M.u .genericallyDependentContinuant) t)) ∧ (∃ t : D,
        (M.instanceOf sdc (M.u .specificallyDependentContinuant) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .independentContinuant) t))) →
     (∀ t : D,
       (((M.concretizes sdc g t) ∧ (M.inheresIn sdc b)) →
        (M.genericallyDependsOn g b t)))))

/-- [fmm-1] `generic-dependence.cl`: "If a generically dependent continuant participates in a process p then, if it is concretized as a process, that process is part of p, and if concretized as an sdc then the bearer of that sdc participates in the process [fmm-1]" -/
def ax_fmm_1 (M : Interp D) : Prop :=
  (∀ gdc p t : D,
    (((M.instanceOf gdc (M.u .genericallyDependentContinuant) t) ∧ (M.participatesIn gdc p t)) →
     (∃ tp b : D,
       ((M.temporalPartOf tp t) ∧ (M.concretizes b gdc tp) ∧ (((M.instanceOf b (M.u .specificallyDependentContinuant) tp) ∧ (∃ ic : D,
            ((M.specificallyDependsOn b ic) ∧ (M.participatesIn ic p tp)))) ∨ ((M.occurrentPartOf b p) ∧ (M.existsAt b tp)))))))

/-- All 9 axioms of `generic-dependence.cl`, one field per axiom, in file order. -/
structure GenericDependence (M : Interp D) : Prop where
  /-- [zba-1] -/
  zba_1 : ax_zba_1 M
  /-- [mvp-1] -/
  mvp_1 : ax_mvp_1 M
  /-- [nyz-1] -/
  nyz_1 : ax_nyz_1 M
  /-- [ibk-1] -/
  ibk_1 : ax_ibk_1 M
  /-- [otx-1] -/
  otx_1 : ax_otx_1 M
  /-- [rog-1] -/
  rog_1 : ax_rog_1 M
  /-- [ekp-1] -/
  ekp_1 : ax_ekp_1 M
  /-- [cik-1] -/
  cik_1 : ax_cik_1 M
  /-- [fmm-1] -/
  fmm_1 : ax_fmm_1 M

/-- The labels of `generic-dependence.cl`, in file order (9 axioms). -/
def GenericDependence.labels : List String :=
  ["zba-1",
   "mvp-1",
   "nyz-1",
   "ibk-1",
   "otx-1",
   "rog-1",
   "ekp-1",
   "cik-1",
   "fmm-1"]

theorem GenericDependence.labels_length : GenericDependence.labels.length = 9 := by decide

end Owl2Verify.SemWeb.Full.Bfo
