import Owl2Verify.SemWeb.Full.Bfo.Spatiotemporal

/-!
# BFO 2020 CLIF module `material-entity.cl`

Literal transcription of every axiom of `21838-2/common-logic/material-entity.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/material-entity.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`MaterialEntity` collects the axioms of the module, and `MaterialEntity.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: generically-depends-on specifically-depends-on continuant-part-of proper-continuant-part-of instance-of temporal-part-of has-member-part member-part-of.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [jrm-1] `material-entity.cl`: "member-part-of and has-member-part are inverse relations [jrm-1]" -/
def ax_jrm_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.memberPartOf a b t) ↔
     (M.hasMemberPart b a t)))

/-- [yip-1] `material-entity.cl`: "member-part-of is dissective on third argument, a temporal region [yip-1]" -/
def ax_yip_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.memberPartOf p q r) ∧ (M.temporalPartOf s r)) →
     (M.memberPartOf p q s)))

/-- [uhs-1] `material-entity.cl`: "An object aggregate always has at least one member [uhs-1]" -/
def ax_uhs_1 (M : Interp D) : Prop :=
  (∀ ag t : D,
    ((M.instanceOf ag (M.u .objectAggregate) t) →
     (∃ o1 : D,
       ((M.instanceOf o1 (M.u .object) t) ∧ (M.memberPartOf o1 ag t)))))

/-- [dvq-1] `material-entity.cl`: "member-part-of is time indexed and has domain: object and range: object-aggregate [dvq-1]" -/
def ax_dvq_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.memberPartOf a b t) →
     ((M.instanceOf a (M.u .object) t) ∧ (M.instanceOf b (M.u .objectAggregate) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [yir-1] `material-entity.cl`: "A fiat object part =def a proper part of an object [yir-1]" -/
def ax_yir_1 (M : Interp D) : Prop :=
  (∀ f t : D,
    ((M.instanceOf f (M.u .fiatObjectPart) t) ↔
     (∃ o : D,
       ((M.instanceOf o (M.u .object) t) ∧ (M.properContinuantPartOf f o t) ∧ (¬ (M.instanceOf f (M.u .immaterialEntity) t))))))

/-- [udu-1] `material-entity.cl`: "i is an immaterial entity = Def. i is an independent continuant that has no material entities as parts. [udu-1]" -/
def ax_udu_1 (M : Interp D) : Prop :=
  (∀ i t : D,
    ((M.instanceOf i (M.u .immaterialEntity) t) ↔
     ((M.instanceOf i (M.u .independentContinuant) t) ∧ (¬ (∃ m : D,
         ((M.instanceOf m (M.u .materialEntity) t) ∧ (M.continuantPartOf m i t)))))))

/-- [ilw-1] `material-entity.cl`: "Any continuant that doesn't s-depend or g-depend on something is an independant continuant [ilw-1]" -/
def ax_ilw_1 (M : Interp D) : Prop :=
  (∀ c1 : D,
    ((∃ t : D,
       (M.instanceOf c1 (M.u .independentContinuant) t)) ↔
     ((∃ t : D,
        (M.instanceOf c1 (M.u .continuant) t)) ∧ (¬ (∃ c2 t : D,
         ((M.specificallyDependsOn c1 c2) ∨ (M.genericallyDependsOn c1 c2 t)))))))

/-- [ibd-1] `material-entity.cl`: "An object aggregate has more than one member at at least one time [ibd-1]" -/
def ax_ibd_1 (M : Interp D) : Prop :=
  (∀ ag : D,
    ((∃ t : D,
       (M.instanceOf ag (M.u .objectAggregate) t)) →
     (∃ o1 o2 t : D,
       ((¬ (o1 = o2)) ∧ (M.instanceOf o1 (M.u .object) t) ∧ (M.memberPartOf o1 ag t) ∧ (M.instanceOf o2 (M.u .object) t) ∧ (M.memberPartOf o2 ag t)))))

/-- [fsy-1] `material-entity.cl`: "all parts of an aggregate overlap some member [fsy-1]" -/
def ax_fsy_1 (M : Interp D) : Prop :=
  (∀ t b x : D,
    (((M.properContinuantPartOf x b t) ∧ (M.instanceOf b (M.u .objectAggregate) t)) →
     (∃ o : D,
       ((M.memberPartOf o b t) ∧ (∃ z : D,
          ((M.continuantPartOf z x t) ∧ (M.continuantPartOf z o t)))))))

/-- [evk-1] `material-entity.cl`: "An object aggregate has member parts only disjoint objects [evk-1]" -/
def ax_evk_1 (M : Interp D) : Prop :=
  (∀ b c t : D,
    ((M.memberPartOf b c t) ↔
     ((M.instanceOf b (M.u .object) t) ∧ (M.instanceOf c (M.u .objectAggregate) t) ∧ (M.properContinuantPartOf b c t) ∧ (∀ d : D,
        ((M.memberPartOf d c t) →
         ((b = d) ∨ (¬ (∃ z : D,
             ((M.continuantPartOf z b t) ∧ (M.continuantPartOf z d t))))))))))

/-- All 11 axioms of `material-entity.cl`, one field per axiom, in file order. -/
structure MaterialEntity (M : Interp D) : Prop where
  /-- [jrm-1] -/
  jrm_1 : ax_jrm_1 M
  /-- [yip-1] -/
  yip_1 : ax_yip_1 M
  /-- [uhs-1] -/
  uhs_1 : ax_uhs_1 M
  /-- [dvq-1] -/
  dvq_1 : ax_dvq_1 M
  /-- [yir-1] -/
  yir_1 : ax_yir_1 M
  /-- [udu-1] -/
  udu_1 : ax_udu_1 M
  /-- [ilw-1] -/
  ilw_1 : ax_ilw_1 M
  /-- [ibd-1] -/
  ibd_1 : ax_ibd_1 M
  /-- [fsy-1] -/
  fsy_1 : ax_fsy_1 M
  /-- [adm-1] (also in `ContinuantMereology`) -/
  adm_1 : ax_adm_1 M
  /-- [evk-1] -/
  evk_1 : ax_evk_1 M

/-- The labels of `material-entity.cl`, in file order (11 axioms). -/
def MaterialEntity.labels : List String :=
  ["jrm-1",
   "yip-1",
   "uhs-1",
   "dvq-1",
   "yir-1",
   "udu-1",
   "ilw-1",
   "ibd-1",
   "fsy-1",
   "adm-1",
   "evk-1"]

theorem MaterialEntity.labels_length : MaterialEntity.labels.length = 11 := by decide

end Owl2Verify.SemWeb.Full.Bfo
