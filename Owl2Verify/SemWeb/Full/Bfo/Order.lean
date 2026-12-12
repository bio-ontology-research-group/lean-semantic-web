import Owl2Verify.SemWeb.Full.Bfo.TemporalRegion

/-!
# BFO 2020 CLIF module `order.cl`

Literal transcription of every axiom of `21838-2/common-logic/order.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/order.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`Order` collects the axioms of the module, and `Order.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: temporally-projects-onto occupies-temporal-region temporal-part-of occurrent-part-of instance-of has-first-instant has-last-instant preceded-by precedes.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [tib-1] `order.cl`: "precedes and preceded-by are inverse relations [tib-1]" -/
def ax_tib_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.precedes a b) ↔
     (M.precededBy b a)))

/-- [hew-1] `order.cl`: "precedes is antisymmetric [hew-1]" -/
def ax_hew_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.precedes a b) →
     (¬ (M.precedes b a))))

/-- [ctz-1] `order.cl`: "precedes is transitive [ctz-1]" -/
def ax_ctz_1 (M : Interp D) : Prop :=
  (∀ a b c : D,
    (((M.precedes a b) ∧ (M.precedes b c)) →
     (M.precedes a c)))

/-- [sen-1] `order.cl`: "precedes has domain occurrent and range occurrent [sen-1]" -/
def ax_sen_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.precedes a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .occurrent) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .occurrent) t)))))

/-- [wix-1] `order.cl`: "If you are part of something that precedes something else, you also precede it [wix-1]" -/
def ax_wix_1 (M : Interp D) : Prop :=
  (∀ o1 o2 o1p o2p : D,
    (((M.occurrentPartOf o1p o1) ∧ (M.occurrentPartOf o2p o2) ∧ (M.precedes o1 o2)) →
     (M.precedes o1p o2p)))

/-- [aou-1] `order.cl`: "if one occurrent precedes another then they do not overlap temporally [aou-1]" -/
def ax_aou_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    (((M.precedes p q) ∨ (M.precedes q p)) →
     (¬ (∃ overlap : D,
        ((M.temporalPartOf overlap p) ∧ (M.temporalPartOf overlap q))))))

/-- [wff-1] `order.cl`: "If you temporally occupy part of something that precedes something else, you also precede it [wff-1]" -/
def ax_wff_1 (M : Interp D) : Prop :=
  (∀ o1 o2 : D,
    ((∃ t1 t2 : D,
       (((M.occupiesTemporalRegion o1 t1) ∨ (M.temporallyProjectsOnto o1 t1) ∨ (t1 = o1)) ∧ ((M.occupiesTemporalRegion o2 t2) ∨ (M.temporallyProjectsOnto o2 t2) ∨ (t2 = o2)) ∧ (M.precedes t1 t2))) ↔
     (M.precedes o1 o2)))

/-- [duz-1] `order.cl`: "If two processes that occupy temporal intervals do not overlap, one of them precedes the other [duz-1]" -/
def ax_duz_1 (M : Interp D) : Prop :=
  (∀ o1 o2 t1 t2 : D,
    (((M.occupiesTemporalRegion o1 t1) ∧ (M.occupiesTemporalRegion o2 t2) ∧ (M.instanceOf t1 (M.u .temporalInterval) t1) ∧ (M.instanceOf t2 (M.u .temporalInterval) t2) ∧ (¬ (∃ part : D,
         ((M.temporalPartOf part t1) ∧ (M.temporalPartOf part t2))))) →
     ((M.precedes o1 o2) ∨ (M.precedes o2 o1))))

/-- All 16 axioms of `order.cl`, one field per axiom, in file order. -/
structure Order (M : Interp D) : Prop where
  /-- [tib-1] -/
  tib_1 : ax_tib_1 M
  /-- [hew-1] -/
  hew_1 : ax_hew_1 M
  /-- [ctz-1] -/
  ctz_1 : ax_ctz_1 M
  /-- [qqv-1] (also in `TemporalRegion`) -/
  qqv_1 : ax_qqv_1 M
  /-- [sen-1] -/
  sen_1 : ax_sen_1 M
  /-- [wix-1] -/
  wix_1 : ax_wix_1 M
  /-- [rzv-1] (also in `TemporalRegion`) -/
  rzv_1 : ax_rzv_1 M
  /-- [miz-1] (also in `TemporalRegion`) -/
  miz_1 : ax_miz_1 M
  /-- [aou-1] -/
  aou_1 : ax_aou_1 M
  /-- [qnf-1] (also in `TemporalRegion`) -/
  qnf_1 : ax_qnf_1 M
  /-- [suk-1] (also in `TemporalRegion`) -/
  suk_1 : ax_suk_1 M
  /-- [acg-1] (also in `TemporalRegion`) -/
  acg_1 : ax_acg_1 M
  /-- [qga-1] (also in `TemporalRegion`) -/
  qga_1 : ax_qga_1 M
  /-- [owb-1] (also in `TemporalRegion`) -/
  owb_1 : ax_owb_1 M
  /-- [wff-1] -/
  wff_1 : ax_wff_1 M
  /-- [duz-1] -/
  duz_1 : ax_duz_1 M

/-- The labels of `order.cl`, in file order (16 axioms). -/
def Order.labels : List String :=
  ["tib-1",
   "hew-1",
   "ctz-1",
   "qqv-1",
   "sen-1",
   "wix-1",
   "rzv-1",
   "miz-1",
   "aou-1",
   "qnf-1",
   "suk-1",
   "acg-1",
   "qga-1",
   "owb-1",
   "wff-1",
   "duz-1"]

theorem Order.labels_length : Order.labels.length = 16 := by decide

end Owl2Verify.SemWeb.Full.Bfo
