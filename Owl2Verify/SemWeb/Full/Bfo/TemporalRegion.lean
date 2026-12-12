import Owl2Verify.SemWeb.Full.Bfo.OccurrentMereology

/-!
# BFO 2020 CLIF module `temporal-region.cl`

Literal transcription of every axiom of `21838-2/common-logic/temporal-region.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/temporal-region.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`TemporalRegion` collects the axioms of the module, and `TemporalRegion.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: precedes instance-of has-proper-temporal-part proper-temporal-part-of occurrent-part-of has-temporal-part temporal-part-of first-instant-of has-first-instant last-instant-of has-last-instant.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [wal-1] `temporal-region.cl`: "has-last-instant and last-instant-of are inverse relations [wal-1]" -/
def ax_wal_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.hasLastInstant a b) ↔
     (M.lastInstantOf b a)))

/-- [bon-1] `temporal-region.cl`: "has-first-instant and first-instant-of are inverse relations [bon-1]" -/
def ax_bon_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.hasFirstInstant a b) ↔
     (M.firstInstantOf b a)))

/-- [boo-1] `temporal-region.cl`: "temporal-part-of and has-temporal-part are inverse relations [boo-1]" -/
def ax_boo_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.temporalPartOf a b) ↔
     (M.hasTemporalPart b a)))

/-- [bal-1] `temporal-region.cl`: "temporal-part-of for occurrents implies occurrent-part-of [bal-1]" -/
def ax_bal_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.temporalPartOf a b) →
     (M.occurrentPartOf a b)))

/-- [dbc-1] `temporal-region.cl`: "proper-temporal-part-of and has-proper-temporal-part are inverse relations [dbc-1]" -/
def ax_dbc_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.properTemporalPartOf a b) ↔
     (M.hasProperTemporalPart b a)))

/-- [bvr-1] `temporal-region.cl`: "All occurrents are temporal parts of themselves [bvr-1]" -/
def ax_bvr_1 (M : Interp D) : Prop :=
  (∀ a : D,
    ((∃ t : D,
       (M.instanceOf a (M.u .occurrent) t)) →
     (M.temporalPartOf a a)))

/-- [zdq-1] `temporal-region.cl`: "temporal-part-of is antisymmetric [zdq-1]" -/
def ax_zdq_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    (((M.temporalPartOf a b) ∧ (M.temporalPartOf b a)) →
     (a = b)))

/-- [aqu-1] `temporal-region.cl`: "proper-temporal-part-of is asymmetric [aqu-1]" -/
def ax_aqu_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.properTemporalPartOf a b) →
     (¬ (M.properTemporalPartOf b a))))

/-- [ogd-1] `temporal-region.cl`: "has-last-instant is functional on second argument [ogd-1]" -/
def ax_ogd_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.hasLastInstant p q) ∧ (M.hasLastInstant p r)) →
     (q = r)))

/-- [fwf-1] `temporal-region.cl`: "has-first-instant is functional on second argument [fwf-1]" -/
def ax_fwf_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.hasFirstInstant p q) ∧ (M.hasFirstInstant p r)) →
     (q = r)))

/-- [aeu-1] `temporal-region.cl`: "a proper temporal part of b means a is a temporal part of b and b a is not the same as b [aeu-1]" -/
def ax_aeu_1 (M : Interp D) : Prop :=
  (∀ x y : D,
    ((M.properTemporalPartOf x y) ↔
     ((M.temporalPartOf x y) ∧ (¬ (x = y)))))

/-- [pir-2] `temporal-region.cl`: "The only part of a temporal instant is itself [pir-2]" -/
def ax_pir_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    (((M.instanceOf p (M.u .temporalInstant) p) ∧ (M.hasTemporalPart p q)) →
     (p = q)))

/-- [bfq-1] `temporal-region.cl`: "temporal-part-of is transitive [bfq-1]" -/
def ax_bfq_1 (M : Interp D) : Prop :=
  (∀ a b c : D,
    (((M.temporalPartOf a b) ∧ (M.temporalPartOf b c)) →
     (M.temporalPartOf a c)))

/-- [nfo-1] `temporal-region.cl`: "The first and last time points for an instant are the instant itself [nfo-1]" -/
def ax_nfo_1 (M : Interp D) : Prop :=
  (∀ i : D,
    ((M.instanceOf i (M.u .temporalInstant) i) ↔
     ((M.hasFirstInstant i i) ∧ (M.hasLastInstant i i))))

/-- [mjn-2] `temporal-region.cl`: "If a temporal-part-of b then if a is an instance of temporal-region then b is an instance of temporal-region, and vice-versa [mjn-2]" -/
def ax_mjn_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.temporalPartOf p q) →
     ((M.instanceOf p (M.u .temporalRegion) p) ↔
      (M.instanceOf q (M.u .temporalRegion) q))))

/-- [jtk-2] `temporal-region.cl`: "has-last-instant has domain temporal-region and range temporal-instant [jtk-2]" -/
def ax_jtk_2 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.hasLastInstant a b) →
     ((M.instanceOf a (M.u .temporalRegion) a) ∧ (M.instanceOf b (M.u .temporalInstant) b))))

/-- [mns-1] `temporal-region.cl`: "proper-temporal-part-of is transitive [mns-1]" -/
def ax_mns_1 (M : Interp D) : Prop :=
  (∀ a b c : D,
    (((M.properTemporalPartOf a b) ∧ (M.properTemporalPartOf b c)) →
     (M.properTemporalPartOf a c)))

/-- [fwk-2] `temporal-region.cl`: "has-first-instant has domain temporal-region and range temporal-instant [fwk-2]" -/
def ax_fwk_2 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.hasFirstInstant a b) →
     ((M.instanceOf a (M.u .temporalRegion) a) ∧ (M.instanceOf b (M.u .temporalInstant) b))))

/-- [qqv-1] `temporal-region.cl`: "If the last instant of a temporal region precedes the first instant of another, then the first region precedes the second [qqv-1]" -/
def ax_qqv_1 (M : Interp D) : Prop :=
  (∀ i1 i2 l1 f2 : D,
    (((M.hasLastInstant i1 l1) ∧ (M.hasFirstInstant i2 f2) ∧ (M.precedes l1 f2)) →
     (M.precedes i1 i2)))

/-- [daf-1] `temporal-region.cl`: "any temporal region has a first and last instant [daf-1]" -/
def ax_daf_1 (M : Interp D) : Prop :=
  (∀ i : D,
    ((M.instanceOf i (M.u .temporalRegion) i) →
     (∃ t1 t2 : D,
       ((M.hasFirstInstant i t1) ∧ (M.hasLastInstant i t2)))))

/-- [mvd-1] `temporal-region.cl`: "All temporal regions are part of a temporal interval [mvd-1]" -/
def ax_mvd_1 (M : Interp D) : Prop :=
  (∀ t : D,
    ((M.instanceOf t (M.u .temporalRegion) t) →
     (∃ i : D,
       ((M.instanceOf i (M.u .temporalInterval) i) ∧ (M.temporalPartOf t i)))))

/-- [ruj-1] `temporal-region.cl`: "temporal-part-of has domain occurrent and range occurrent [ruj-1]" -/
def ax_ruj_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.temporalPartOf a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .occurrent) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .occurrent) t)))))

/-- [rzv-1] `temporal-region.cl`: "First instant of a temporal region that is not an instant precedes last instant [rzv-1]" -/
def ax_rzv_1 (M : Interp D) : Prop :=
  (∀ t ft lt : D,
    (((¬ (M.instanceOf t (M.u .temporalInstant) t)) ∧ (M.hasFirstInstant t ft) ∧ (M.hasLastInstant t lt)) →
     (M.precedes ft lt)))

/-- [miz-1] `temporal-region.cl`: "If one temporal region precedes another then the first last time point precedes the second first time point [miz-1]" -/
def ax_miz_1 (M : Interp D) : Prop :=
  (∀ t1 t2 l1 f2 : D,
    (((M.precedes t1 t2) ∧ (M.hasLastInstant t1 l1) ∧ (M.hasFirstInstant t2 f2) ∧ (¬ (l1 = f2))) →
     (M.precedes l1 f2)))

/-- [jhe-2] `temporal-region.cl`: "A one-dimensional temporal region has at least one interval as part [jhe-2]" -/
def ax_jhe_2 (M : Interp D) : Prop :=
  (∀ t : D,
    ((M.instanceOf t (M.u .oneDimensionalTemporalRegion) t) →
     (∃ p : D,
       ((M.temporalPartOf p t) ∧ (M.instanceOf p (M.u .temporalInterval) p)))))

/-- [mei-2] `temporal-region.cl`: "If a temporal-part-of b then if a is an instance of one-dimensional-temporal-region then b is an instance of one-dimensional-temporal-region [mei-2]" -/
def ax_mei_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.temporalPartOf p q) →
     ((M.instanceOf p (M.u .oneDimensionalTemporalRegion) p) →
      (M.instanceOf q (M.u .oneDimensionalTemporalRegion) q))))

/-- [bnt-2] `temporal-region.cl`: "If a has-temporal-part b then if a is an instance of zero-dimensional-temporal-region then b is an instance of zero-dimensional-temporal-region [bnt-2]" -/
def ax_bnt_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.hasTemporalPart p q) →
     ((M.instanceOf p (M.u .zeroDimensionalTemporalRegion) p) →
      (M.instanceOf q (M.u .zeroDimensionalTemporalRegion) q))))

/-- [qnf-1] `temporal-region.cl`: "temporal instants are totally ordered [qnf-1]" -/
def ax_qnf_1 (M : Interp D) : Prop :=
  (∀ t1 t2 : D,
    (((M.instanceOf t1 (M.u .temporalInstant) t1) ∧ (M.instanceOf t2 (M.u .temporalInstant) t2)) →
     ((M.precedes t1 t2) ∨ (M.precedes t2 t1) ∨ (t1 = t2))))

/-- [hgs-1] `temporal-region.cl`: "temporal-region is the union of zero-dimensional-temporal-region and one-dimensional-temporal-region  [hgs-1]" -/
def ax_hgs_1 (M : Interp D) : Prop :=
  (∀ i t : D,
    ((M.instanceOf i (M.u .temporalRegion) t) →
     ((M.instanceOf i (M.u .zeroDimensionalTemporalRegion) t) ∨ (M.instanceOf i (M.u .oneDimensionalTemporalRegion) t))))

/-- [nhd-3] `temporal-region.cl`: "The last temporal instant is such that every part of the interval that doesn't have the last instant as part precedes it [nhd-3]" -/
def ax_nhd_3 (M : Interp D) : Prop :=
  (∀ i li ip : D,
    (((M.hasLastInstant i li) ∧ (M.temporalPartOf ip i)) →
     ((M.precedes ip li) ∨ (M.temporalPartOf li ip) ∨ (M.instanceOf i (M.u .temporalInstant) i))))

/-- [ixz-2] `temporal-region.cl`: "The first temporal instant is such that it precedes every part of the interval that doesn't have the first instant as part [ixz-2]" -/
def ax_ixz_2 (M : Interp D) : Prop :=
  (∀ i fi ip : D,
    (((M.hasFirstInstant i fi) ∧ (M.temporalPartOf ip i)) →
     ((M.precedes fi ip) ∨ (M.temporalPartOf fi ip) ∨ (M.instanceOf i (M.u .temporalInstant) i))))

/-- [tvx-3] `temporal-region.cl`: "temporal regions are instances at themselves [tvx-3]" -/
def ax_tvx_3 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((∀ c : D,
       (((M.instanceOf a b c) ∧ (M.instanceOf a (M.u .temporalRegion) c)) →
        (M.instanceOf a b a))) ∧ ((M.instanceOf a b a) →
      (M.instanceOf a (M.u .temporalRegion) a))))

/-- [suk-1] `temporal-region.cl`: "If the last instant of a temporal region is the first instant of another, the first region precedes the second [suk-1]" -/
def ax_suk_1 (M : Interp D) : Prop :=
  (∀ i1 i2 l1 f2 : D,
    (((¬ (M.instanceOf i1 (M.u .temporalInstant) i1)) ∧ (¬ (M.instanceOf i2 (M.u .temporalInstant) i2)) ∧ (M.hasLastInstant i1 l1) ∧ (M.hasFirstInstant i2 f2) ∧ (l1 = f2)) →
     (M.precedes i1 i2)))

/-- [eeg-2] `temporal-region.cl`: "If a has-temporal-part b then if a is an instance of one-dimensional-temporal-region then b is an instance of one-dimensional-temporal-region or zero-dimensional-temporal-region  [eeg-2]" -/
def ax_eeg_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.hasTemporalPart p q) →
     ((M.instanceOf p (M.u .oneDimensionalTemporalRegion) p) →
      ((M.instanceOf q (M.u .oneDimensionalTemporalRegion) q) ∨ (M.instanceOf q (M.u .zeroDimensionalTemporalRegion) q)))))

/-- [acg-1] `temporal-region.cl`: "A last instant is either part of an extended region or is preceded by it [acg-1]" -/
def ax_acg_1 (M : Interp D) : Prop :=
  (∀ l i : D,
    (((M.instanceOf l (M.u .temporalInstant) l) ∧ (M.instanceOf i (M.u .temporalRegion) i) ∧ (¬ (M.instanceOf i (M.u .temporalInstant) i)) ∧ (M.hasLastInstant i l)) →
     ((¬ (M.temporalPartOf l i)) ↔
      (M.precedes i l))))

/-- [qga-1] `temporal-region.cl`: "A first instant is either part of an extended region or precedes it [qga-1]" -/
def ax_qga_1 (M : Interp D) : Prop :=
  (∀ f i : D,
    (((M.instanceOf f (M.u .temporalInstant) f) ∧ (M.instanceOf i (M.u .temporalRegion) i) ∧ (¬ (M.instanceOf i (M.u .temporalInstant) i)) ∧ (M.hasFirstInstant i f)) →
     ((¬ (M.temporalPartOf f i)) ↔
      (M.precedes f i))))

/-- [owb-1] `temporal-region.cl`: "If two temporal intervals do not overlap then one of them precedes the other [owb-1]" -/
def ax_owb_1 (M : Interp D) : Prop :=
  (∀ t1 t2 : D,
    (((M.instanceOf t1 (M.u .temporalInterval) t1) ∧ (M.instanceOf t2 (M.u .temporalInterval) t2) ∧ (¬ (∃ part : D,
         ((M.temporalPartOf part t1) ∧ (M.temporalPartOf part t2))))) →
     ((M.precedes t1 t2) ∨ (M.precedes t2 t1))))

/-- [ekm-1] `temporal-region.cl`: "intervals have no internal gaps [ekm-1]" -/
def ax_ekm_1 (M : Interp D) : Prop :=
  (∀ i start «end» : D,
    (((M.instanceOf i (M.u .temporalInterval) i) ∧ (M.hasFirstInstant i start) ∧ (M.hasLastInstant i «end»)) →
     (¬ (∃ gap gap_start gap_end : D,
        ((M.hasFirstInstant gap gap_start) ∧ (M.hasLastInstant gap gap_end) ∧ (M.precedes gap_end «end») ∧ (M.precedes start gap_start) ∧ (¬ (M.temporalPartOf gap i)))))))

/-- [vbw-1] `temporal-region.cl`: "temporal-part-of has weak-supplementation [vbw-1]" -/
def ax_vbw_1 (M : Interp D) : Prop :=
  (∀ x y : D,
    (((M.instanceOf x (M.u .temporalRegion) x) ∧ (M.instanceOf y (M.u .temporalRegion) y)) →
     ((M.properTemporalPartOf x y) →
      (∃ z : D,
        ((M.properTemporalPartOf z y) ∧ (¬ (∃ overlap : D,
            ((M.instanceOf overlap (M.u .temporalRegion) overlap) ∧ (M.temporalPartOf overlap x) ∧ (M.temporalPartOf overlap z)))))))))

/-- [zlp-1] `temporal-region.cl`: "any temporal instant that precedes the last instant of an interval and which is preceded by the first instant is part of the interval [zlp-1]" -/
def ax_zlp_1 (M : Interp D) : Prop :=
  (∀ t r : D,
    (((M.instanceOf t (M.u .temporalInstant) t) ∧ (M.instanceOf r (M.u .temporalInterval) r)) →
     ((M.hasFirstInstant r t) ∨ (M.hasLastInstant r t) ∨ ((∃ f l : D,
         ((M.instanceOf r (M.u .temporalInterval) r) ∧ (M.hasFirstInstant r f) ∧ (M.hasLastInstant r l) ∧ (M.precedes t l) ∧ (M.precedes f t))) ↔
       (M.properTemporalPartOf t r)))))

/-- [xkl-1] `temporal-region.cl`: "two intervals are identical if their first and last instants are the same and if an instant is part of one of the intervals it is also part of the other [xkl-1]" -/
def ax_xkl_1 (M : Interp D) : Prop :=
  (∀ i1 i2 : D,
    (((M.instanceOf i1 (M.u .temporalInterval) i1) ∧ (M.instanceOf i2 (M.u .temporalInterval) i2)) →
     ((∃ f l : D,
        ((M.hasFirstInstant i1 f) ∧ (M.hasFirstInstant i2 f) ∧ (M.hasLastInstant i1 l) ∧ (M.hasLastInstant i2 l) ∧ ((M.temporalPartOf l i1) ↔
          (M.temporalPartOf l i2)) ∧ ((M.temporalPartOf f i1) ↔
          (M.temporalPartOf f i2)))) →
      (i1 = i2))))

/-- [wsg-2] `temporal-region.cl`: "temporal-part-of has unique-product [wsg-2]" -/
def ax_wsg_2 (M : Interp D) : Prop :=
  (∀ x y : D,
    (((M.instanceOf x (M.u .temporalRegion) x) ∧ (M.instanceOf y (M.u .temporalRegion) y)) →
     ((∃ o : D,
        ((M.temporalPartOf o x) ∧ (M.temporalPartOf o y))) →
      (∃ z : D,
        ((M.instanceOf z (M.u .temporalRegion) z) ∧ (∀ w : D,
           (((M.instanceOf w (M.u .temporalRegion) w) ∧ (M.instanceOf z (M.u .temporalRegion) z)) →
            ((M.temporalPartOf w z) ↔
             ((M.temporalPartOf w x) ∧ (M.temporalPartOf w y))))))))))

/-- [nui-1] `temporal-region.cl`: "An interval has no gaps [nui-1]" -/
def ax_nui_1 (M : Interp D) : Prop :=
  (∀ i start «end» : D,
    (((M.instanceOf i (M.u .temporalInterval) i) ∧ (M.hasFirstInstant i start) ∧ (M.hasLastInstant i «end»)) →
     (¬ (∃ gap gap_start gap_end : D,
        ((¬ (M.instanceOf gap (M.u .temporalInstant) gap)) ∧ (M.hasFirstInstant gap gap_start) ∧ (M.hasLastInstant gap gap_end) ∧ ((M.precedes gap_end «end») ∨ ((M.temporalPartOf «end» i) ∧ (gap_end = «end»))) ∧ ((M.precedes start gap_start) ∨ ((M.temporalPartOf start i) ∧ (gap_start = start))) ∧ (¬ (M.temporalPartOf gap i)))))))

/-- [cop-1] `temporal-region.cl`: "intervals have no gaps - strong version - every two instants without another in between bound an interval [cop-1]" -/
def ax_cop_1 (M : Interp D) : Prop :=
  (∀ i start «end» : D,
    (((M.instanceOf i (M.u .temporalInterval) i) ∧ (M.hasFirstInstant i start) ∧ (M.hasLastInstant i «end»)) →
     (∀ t1 t2 : D,
       (((M.temporalPartOf t1 i) ∧ (M.temporalPartOf t2 i) ∧ (M.instanceOf t1 (M.u .temporalInstant) t1) ∧ (M.instanceOf t2 (M.u .temporalInstant) t2) ∧ (M.precedes t1 t2) ∧ (¬ (∃ t3 : D,
            ((M.instanceOf t3 (M.u .temporalInstant) t3) ∧ (M.precedes t1 t3) ∧ (M.precedes t3 t2))))) →
        (∃ «fill» : D,
          ((M.instanceOf «fill» (M.u .temporalInterval) «fill») ∧ (M.hasFirstInstant «fill» t1) ∧ (M.hasLastInstant «fill» t2) ∧ (M.temporalPartOf «fill» i)))))))

/-- All 46 axioms of `temporal-region.cl`, one field per axiom, in file order. -/
structure TemporalRegion (M : Interp D) : Prop where
  /-- [wal-1] -/
  wal_1 : ax_wal_1 M
  /-- [bon-1] -/
  bon_1 : ax_bon_1 M
  /-- [boo-1] -/
  boo_1 : ax_boo_1 M
  /-- [bal-1] -/
  bal_1 : ax_bal_1 M
  /-- [dbc-1] -/
  dbc_1 : ax_dbc_1 M
  /-- [njq-1] (also in `UniversalDeclaration`) -/
  njq_1 : ax_njq_1 M
  /-- [bvr-1] -/
  bvr_1 : ax_bvr_1 M
  /-- [zdq-1] -/
  zdq_1 : ax_zdq_1 M
  /-- [aqu-1] -/
  aqu_1 : ax_aqu_1 M
  /-- [ogd-1] -/
  ogd_1 : ax_ogd_1 M
  /-- [fwf-1] -/
  fwf_1 : ax_fwf_1 M
  /-- [aeu-1] -/
  aeu_1 : ax_aeu_1 M
  /-- [pir-2] -/
  pir_2 : ax_pir_2 M
  /-- [qaf-1] (also in `ExistenceInstantiation`) -/
  qaf_1 : ax_qaf_1 M
  /-- [bfq-1] -/
  bfq_1 : ax_bfq_1 M
  /-- [nfo-1] -/
  nfo_1 : ax_nfo_1 M
  /-- [mjn-2] -/
  mjn_2 : ax_mjn_2 M
  /-- [jtk-2] -/
  jtk_2 : ax_jtk_2 M
  /-- [mns-1] -/
  mns_1 : ax_mns_1 M
  /-- [fwk-2] -/
  fwk_2 : ax_fwk_2 M
  /-- [qqv-1] -/
  qqv_1 : ax_qqv_1 M
  /-- [daf-1] -/
  daf_1 : ax_daf_1 M
  /-- [mvd-1] -/
  mvd_1 : ax_mvd_1 M
  /-- [ruj-1] -/
  ruj_1 : ax_ruj_1 M
  /-- [rzv-1] -/
  rzv_1 : ax_rzv_1 M
  /-- [miz-1] -/
  miz_1 : ax_miz_1 M
  /-- [jhe-2] -/
  jhe_2 : ax_jhe_2 M
  /-- [mei-2] -/
  mei_2 : ax_mei_2 M
  /-- [bnt-2] -/
  bnt_2 : ax_bnt_2 M
  /-- [qnf-1] -/
  qnf_1 : ax_qnf_1 M
  /-- [hgs-1] -/
  hgs_1 : ax_hgs_1 M
  /-- [nhd-3] -/
  nhd_3 : ax_nhd_3 M
  /-- [ixz-2] -/
  ixz_2 : ax_ixz_2 M
  /-- [tvx-3] -/
  tvx_3 : ax_tvx_3 M
  /-- [suk-1] -/
  suk_1 : ax_suk_1 M
  /-- [eeg-2] -/
  eeg_2 : ax_eeg_2 M
  /-- [acg-1] -/
  acg_1 : ax_acg_1 M
  /-- [qga-1] -/
  qga_1 : ax_qga_1 M
  /-- [owb-1] -/
  owb_1 : ax_owb_1 M
  /-- [ekm-1] -/
  ekm_1 : ax_ekm_1 M
  /-- [vbw-1] -/
  vbw_1 : ax_vbw_1 M
  /-- [zlp-1] -/
  zlp_1 : ax_zlp_1 M
  /-- [xkl-1] -/
  xkl_1 : ax_xkl_1 M
  /-- [wsg-2] -/
  wsg_2 : ax_wsg_2 M
  /-- [nui-1] -/
  nui_1 : ax_nui_1 M
  /-- [cop-1] -/
  cop_1 : ax_cop_1 M

/-- The labels of `temporal-region.cl`, in file order (46 axioms). -/
def TemporalRegion.labels : List String :=
  ["wal-1",
   "bon-1",
   "boo-1",
   "bal-1",
   "dbc-1",
   "njq-1",
   "bvr-1",
   "zdq-1",
   "aqu-1",
   "ogd-1",
   "fwf-1",
   "aeu-1",
   "pir-2",
   "qaf-1",
   "bfq-1",
   "nfo-1",
   "mjn-2",
   "jtk-2",
   "mns-1",
   "fwk-2",
   "qqv-1",
   "daf-1",
   "mvd-1",
   "ruj-1",
   "rzv-1",
   "miz-1",
   "jhe-2",
   "mei-2",
   "bnt-2",
   "qnf-1",
   "hgs-1",
   "nhd-3",
   "ixz-2",
   "tvx-3",
   "suk-1",
   "eeg-2",
   "acg-1",
   "qga-1",
   "owb-1",
   "ekm-1",
   "vbw-1",
   "zlp-1",
   "xkl-1",
   "wsg-2",
   "nui-1",
   "cop-1"]

theorem TemporalRegion.labels_length : TemporalRegion.labels.length = 46 := by decide

end Owl2Verify.SemWeb.Full.Bfo
