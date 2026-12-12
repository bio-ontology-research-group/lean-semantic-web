import Owl2Verify.SemWeb.Full.Bfo.GenericDependence

/-!
# BFO 2020 CLIF module `participation.cl`

Literal transcription of every axiom of `21838-2/common-logic/participation.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/participation.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`Participation` collects the axioms of the module, and `Participation.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: exists-at occurrent-part-of concretizes specifically-depends-on occupies-temporal-region temporal-part-of instance-of has-participant participates-in.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [xjr-1] `participation.cl`: "participates-in and has-participant are inverse relations [xjr-1]" -/
def ax_xjr_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.participatesIn a b t) ↔
     (M.hasParticipant b a t)))

/-- [trl-1] `participation.cl`: "At every time a process exists it has a participant [trl-1]" -/
def ax_trl_1 (M : Interp D) : Prop :=
  (∀ p t : D,
    ((M.instanceOf p (M.u .process) t) →
     (∃ c : D,
       (M.participatesIn c p t))))

/-- [yjm-1] `participation.cl`: "participates-in is dissective on third argument, a temporal region [yjm-1]" -/
def ax_yjm_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.participatesIn p q r) ∧ (M.temporalPartOf s r)) →
     (M.participatesIn p q s)))

/-- [kxe-1] `participation.cl`: "If c participates in p at t and p occupies-temporal-region r then t is part of r [kxe-1]" -/
def ax_kxe_1 (M : Interp D) : Prop :=
  (∀ c p r t : D,
    (((M.occupiesTemporalRegion p r) ∧ (M.participatesIn c p t)) →
     (M.temporalPartOf t r)))

/-- [ild-2] `participation.cl`: "participates-in is time indexed and has domain: independent-continuant or specifically-dependent-continuant or generically-dependent-continuant  but not spatial-region and range: process [ild-2]" -/
def ax_ild_2 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.participatesIn a b t) →
     ((((M.instanceOf a (M.u .independentContinuant) t) ∨ (M.instanceOf a (M.u .specificallyDependentContinuant) t) ∨ (M.instanceOf a (M.u .genericallyDependentContinuant) t)) ∧ (¬ (M.instanceOf a (M.u .spatialRegion) t))) ∧ (M.instanceOf b (M.u .process) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- All 7 axioms of `participation.cl`, one field per axiom, in file order. -/
structure Participation (M : Interp D) : Prop where
  /-- [xjr-1] -/
  xjr_1 : ax_xjr_1 M
  /-- [trl-1] -/
  trl_1 : ax_trl_1 M
  /-- [yjm-1] -/
  yjm_1 : ax_yjm_1 M
  /-- [kxe-1] -/
  kxe_1 : ax_kxe_1 M
  /-- [ild-2] -/
  ild_2 : ax_ild_2 M
  /-- [cgn-1] (also in `SpecificDependency`) -/
  cgn_1 : ax_cgn_1 M
  /-- [fmm-1] (also in `GenericDependence`) -/
  fmm_1 : ax_fmm_1 M

/-- The labels of `participation.cl`, in file order (7 axioms). -/
def Participation.labels : List String :=
  ["xjr-1",
   "trl-1",
   "yjm-1",
   "kxe-1",
   "ild-2",
   "cgn-1",
   "fmm-1"]

theorem Participation.labels_length : Participation.labels.length = 7 := by decide

end Owl2Verify.SemWeb.Full.Bfo
