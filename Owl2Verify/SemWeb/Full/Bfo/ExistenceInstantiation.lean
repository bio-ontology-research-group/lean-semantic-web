import Owl2Verify.SemWeb.Full.Bfo.UniversalDeclaration

/-!
# BFO 2020 CLIF module `existence-instantiation.cl`

Literal transcription of every axiom of `21838-2/common-logic/existence-instantiation.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/existence-instantiation.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`ExistenceInstantiation` collects the axioms of the module, and `ExistenceInstantiation.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: temporal-part-of continuant-part-of instance-of universal exists-at particular.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [nmq-1] `existence-instantiation.cl`: "Particulars exist at some time [nmq-1]" -/
def ax_nmq_1 (M : Interp D) : Prop :=
  (∀ p : D,
    ((M.particular p) →
     (∃ t : D,
       (M.existsAt p t))))

/-- [mbf-1] `existence-instantiation.cl`: "Every universal is instantiated at least once [mbf-1]" -/
def ax_mbf_1 (M : Interp D) : Prop :=
  (∀ «u» : D,
    ((M.universal «u») →
     (∃ p t : D,
       (M.instanceOf p «u» t))))

/-- [uns-1] `existence-instantiation.cl`: "exists-at is dissective on first argument when it is a continuant [uns-1]" -/
def ax_uns_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.existsAt p q) ∧ (M.continuantPartOf r p q)) →
     (M.existsAt r q)))

/-- [qaf-1] `existence-instantiation.cl`: "instance-of is dissective on third argument, a temporal region [qaf-1]" -/
def ax_qaf_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.instanceOf p q r) ∧ (M.temporalPartOf s r)) →
     (M.instanceOf p q s)))

/-- [oap-1] `existence-instantiation.cl`: "Relata of exists-at are particulars. [oap-1]" -/
def ax_oap_1 (M : Interp D) : Prop :=
  (∀ i t : D,
    ((M.existsAt i t) →
     ((M.particular i) ∧ (M.particular t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [lqn-1] `existence-instantiation.cl`: "Relata of instance-of are particular, universal, temporal-region. [lqn-1]" -/
def ax_lqn_1 (M : Interp D) : Prop :=
  (∀ i «u» t : D,
    ((M.instanceOf i «u» t) →
     ((M.particular i) ∧ (M.universal «u») ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [nis-1] `existence-instantiation.cl`: "There is always something that exists [nis-1]" -/
def ax_nis_1 (M : Interp D) : Prop :=
  (∀ t : D,
    ((M.instanceOf t (M.u .temporalRegion) t) →
     (∃ «u» i : D,
       ((¬ (i = t)) ∧ (M.universal «u») ∧ (M.particular i) ∧ (M.instanceOf i «u» t)))))

/-- [zuw-1] `existence-instantiation.cl`: "if m is a material entity, then there is some one-dimensional temporal region during which m exists [zuw-1]" -/
def ax_zuw_1 (M : Interp D) : Prop :=
  (∀ m : D,
    ((∃ t : D,
       (M.instanceOf m (M.u .materialEntity) t)) →
     (∃ t : D,
       ((M.instanceOf t (M.u .oneDimensionalTemporalRegion) t) ∧ (M.existsAt m t)))))

/-- [bee-1] `existence-instantiation.cl`: "If you exist you instantiate a universal and vice-versa [bee-1]" -/
def ax_bee_1 (M : Interp D) : Prop :=
  (∀ a t : D,
    ((∃ «u» : D,
       ((M.universal «u») ∧ (M.instanceOf a «u» t) ∧ (M.instanceOf t (M.u .temporalRegion) t))) ↔
     ((M.particular a) ∧ (M.instanceOf t (M.u .temporalRegion) t) ∧ (M.existsAt a t))))

/-- All 9 axioms of `existence-instantiation.cl`, one field per axiom, in file order. -/
structure ExistenceInstantiation (M : Interp D) : Prop where
  /-- [nmq-1] -/
  nmq_1 : ax_nmq_1 M
  /-- [mbf-1] -/
  mbf_1 : ax_mbf_1 M
  /-- [uns-1] -/
  uns_1 : ax_uns_1 M
  /-- [qaf-1] -/
  qaf_1 : ax_qaf_1 M
  /-- [oap-1] -/
  oap_1 : ax_oap_1 M
  /-- [lqn-1] -/
  lqn_1 : ax_lqn_1 M
  /-- [nis-1] -/
  nis_1 : ax_nis_1 M
  /-- [zuw-1] -/
  zuw_1 : ax_zuw_1 M
  /-- [bee-1] -/
  bee_1 : ax_bee_1 M

/-- The labels of `existence-instantiation.cl`, in file order (9 axioms). -/
def ExistenceInstantiation.labels : List String :=
  ["nmq-1",
   "mbf-1",
   "uns-1",
   "qaf-1",
   "oap-1",
   "lqn-1",
   "nis-1",
   "zuw-1",
   "bee-1"]

theorem ExistenceInstantiation.labels_length : ExistenceInstantiation.labels.length = 9 := by decide

end Owl2Verify.SemWeb.Full.Bfo
