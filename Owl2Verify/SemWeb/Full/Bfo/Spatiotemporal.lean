import Owl2Verify.SemWeb.Full.Bfo.Spatial

/-!
# BFO 2020 CLIF module `spatiotemporal.cl`

Literal transcription of every axiom of `21838-2/common-logic/spatiotemporal.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/spatiotemporal.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`Spatiotemporal` collects the axioms of the module, and `Spatiotemporal.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: occurrent-part-of instance-of occupies-spatial-region located-in occurs-in occupies-spatiotemporal-region spatially-projects-onto temporally-projects-onto temporal-part-of exists-at occupies-temporal-region.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [bmc-1] `spatiotemporal.cl`: "If something occupies a temporal region, then it exists at that region [bmc-1]" -/
def ax_bmc_1 (M : Interp D) : Prop :=
  (∀ a t : D,
    ((M.occupiesTemporalRegion a t) →
     (M.existsAt a t)))

/-- [jqz-1] `spatiotemporal.cl`: "exists-at is a lower bound on first argument [jqz-1]" -/
def ax_jqz_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.existsAt p q) ∧ (M.temporalPartOf p r)) →
     (M.existsAt r q)))

/-- [wzd-1] `spatiotemporal.cl`: "occupies-temporal-region is functional on second argument [wzd-1]" -/
def ax_wzd_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.occupiesTemporalRegion p q) ∧ (M.occupiesTemporalRegion p r)) →
     (q = r)))

/-- [jtq-1] `spatiotemporal.cl`: "temporally-projects-onto is functional on second argument [jtq-1]" -/
def ax_jtq_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.temporallyProjectsOnto p q) ∧ (M.temporallyProjectsOnto p r)) →
     (q = r)))

/-- [fdb-1] `spatiotemporal.cl`: "spatially-projects-onto is functional on second argument [fdb-1]" -/
def ax_fdb_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.spatiallyProjectsOnto p q r) ∧ (M.spatiallyProjectsOnto p s r)) →
     (q = s)))

/-- [uqt-1] `spatiotemporal.cl`: "occupies-spatiotemporal-region is functional on second argument [uqt-1]" -/
def ax_uqt_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.occupiesSpatiotemporalRegion p q) ∧ (M.occupiesSpatiotemporalRegion p r)) →
     (q = r)))

/-- [yex-2] `spatiotemporal.cl`: "If a process occurs in c then it occurs in any place that c is located in at least as long as p exists [yex-2]" -/
def ax_yex_2 (M : Interp D) : Prop :=
  (∀ p c1 c2 : D,
    (((M.occursIn p c1) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.locatedIn c1 c2 t)))) →
     (M.occursIn p c2)))

/-- [uqb-1] `spatiotemporal.cl`: "If a occupies-spatial-region b then if a is an instance of site then b is an instance of three-dimensional-spatial-region [uqb-1]" -/
def ax_uqb_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.occupiesSpatialRegion p q t) ∧ (M.instanceOf p (M.u .site) t)) →
     (M.instanceOf q (M.u .threeDimensionalSpatialRegion) t)))

/-- [cur-1] `spatiotemporal.cl`: "The temporal region during which a process occurs is the same as that which the spatiotemporal region the process occupies temporally projects onto [cur-1]" -/
def ax_cur_1 (M : Interp D) : Prop :=
  (∀ p t : D,
    ((M.occupiesTemporalRegion p t) ↔
     (∃ st : D,
       ((M.occupiesSpatiotemporalRegion p st) ∧ (M.temporallyProjectsOnto st t)))))

/-- [cvr-2] `spatiotemporal.cl`: "temporally-projects-onto has domain spatiotemporal-region and range temporal-region [cvr-2]" -/
def ax_cvr_2 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.temporallyProjectsOnto a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .spatiotemporalRegion) t)) ∧ (M.instanceOf b (M.u .temporalRegion) b))))

/-- [ocw-1] `spatiotemporal.cl`: "If a occupies-spatial-region b then if a is an instance of material-entity then b is an instance of three-dimensional-spatial-region [ocw-1]" -/
def ax_ocw_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.occupiesSpatialRegion p q t) ∧ (M.instanceOf p (M.u .materialEntity) t)) →
     (M.instanceOf q (M.u .threeDimensionalSpatialRegion) t)))

/-- [atz-1] `spatiotemporal.cl`: "A process boundary occupies a spatiotemporal instant [atz-1]" -/
def ax_atz_1 (M : Interp D) : Prop :=
  (∀ pb tr : D,
    (((∃ t : D,
        (M.instanceOf pb (M.u .processBoundary) t)) ∧ (M.occupiesTemporalRegion pb tr)) →
     (M.instanceOf tr (M.u .temporalInstant) tr)))

/-- [qyy-1] `spatiotemporal.cl`: "for every process or process boundary there's a corresponding spatiotemporal region that it occupies [qyy-1]" -/
def ax_qyy_1 (M : Interp D) : Prop :=
  (∀ p : D,
    ((∃ t : D,
       ((M.instanceOf p (M.u .process) t) ∨ (M.instanceOf p (M.u .processBoundary) t))) →
     (∃ s : D,
       (M.occupiesSpatiotemporalRegion p s))))

/-- [scq-1] `spatiotemporal.cl`: "Spatiotemporal regions always project on to some temporal region [scq-1]" -/
def ax_scq_1 (M : Interp D) : Prop :=
  (∀ st : D,
    ((∃ t : D,
       (M.instanceOf st (M.u .spatiotemporalRegion) t)) →
     (∃ t : D,
       ((M.instanceOf t (M.u .temporalRegion) t) ∧ (M.temporallyProjectsOnto st t)))))

/-- [xco-2] `spatiotemporal.cl`: "Every temporal region is a projection from a spatiotemporal region [xco-2]" -/
def ax_xco_2 (M : Interp D) : Prop :=
  (∀ tr : D,
    ((M.instanceOf tr (M.u .temporalRegion) tr) →
     (∃ st : D,
       ((∃ t : D,
          (M.instanceOf st (M.u .spatiotemporalRegion) t)) ∧ (M.temporallyProjectsOnto st tr)))))

/-- [blj-1] `spatiotemporal.cl`: "spatially-projects-onto is time indexed and has domain: spatiotemporal-region and range: spatial-region [blj-1]" -/
def ax_blj_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.spatiallyProjectsOnto a b t) →
     ((M.instanceOf a (M.u .spatiotemporalRegion) t) ∧ (M.instanceOf b (M.u .spatialRegion) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [lyx-2] `spatiotemporal.cl`: "occupies-temporal-region has domain process or process-boundary  and range temporal-region [lyx-2]" -/
def ax_lyx_2 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occupiesTemporalRegion a b) →
     ((∃ t : D,
        ((M.instanceOf a (M.u .process) t) ∨ (M.instanceOf a (M.u .processBoundary) t))) ∧ (M.instanceOf b (M.u .temporalRegion) b))))

/-- [geq-1] `spatiotemporal.cl`: "Spatiotemporal regions always project on to some spatial region at any time [geq-1]" -/
def ax_geq_1 (M : Interp D) : Prop :=
  (∀ st t : D,
    ((M.instanceOf st (M.u .spatiotemporalRegion) t) →
     (∃ s tp : D,
       ((M.temporalPartOf tp t) ∧ (M.instanceOf s (M.u .spatialRegion) tp) ∧ (M.spatiallyProjectsOnto st s tp)))))

/-- [mdb-1] `spatiotemporal.cl`: "Every spatial region is a projection from a spatiotemporal region [mdb-1]" -/
def ax_mdb_1 (M : Interp D) : Prop :=
  (∀ sr : D,
    ((∃ t : D,
       (M.instanceOf sr (M.u .spatialRegion) t)) →
     (∃ st : D,
       ((∃ t : D,
          (M.instanceOf st (M.u .spatiotemporalRegion) t)) ∧ (∃ t : D,
          (M.spatiallyProjectsOnto st sr t))))))

/-- [vvo-1] `spatiotemporal.cl`: "occupies-spatiotemporal-region has domain process or process-boundary  and range spatiotemporal-region [vvo-1]" -/
def ax_vvo_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occupiesSpatiotemporalRegion a b) →
     ((∃ t : D,
        ((M.instanceOf a (M.u .process) t) ∨ (M.instanceOf a (M.u .processBoundary) t))) ∧ (∃ t : D,
        (M.instanceOf b (M.u .spatiotemporalRegion) t)))))

/-- [fzy-1] `spatiotemporal.cl`: "A process occupies at least a temporal interval [fzy-1]" -/
def ax_fzy_1 (M : Interp D) : Prop :=
  (∀ proc tr : D,
    (((∃ t : D,
        (M.instanceOf proc (M.u .process) t)) ∧ (M.occupiesTemporalRegion proc tr)) →
     (∃ interval : D,
       ((M.instanceOf interval (M.u .temporalInterval) interval) ∧ (M.temporalPartOf interval tr)))))

/-- [jiv-1] `spatiotemporal.cl`: "If one occurrent is part of another, then the temporal region of the first is part of the temporal region of the second [jiv-1]" -/
def ax_jiv_1 (M : Interp D) : Prop :=
  (∀ o1 o2 t1 t2 : D,
    (((∃ t : D,
        ((M.instanceOf o1 (M.u .process) t) ∨ (M.instanceOf o1 (M.u .processBoundary) t))) ∧ (∃ t : D,
        (M.instanceOf o2 (M.u .process) t)) ∧ (M.occurrentPartOf o1 o2) ∧ (M.occupiesTemporalRegion o1 t1) ∧ (M.occupiesTemporalRegion o2 t2)) →
     (M.temporalPartOf t1 t2)))

/-- [iqe-1] `spatiotemporal.cl`: "If one process or process boundary is part of another, then their corresponding temporal regions are also in a parthood relation [iqe-1]" -/
def ax_iqe_1 (M : Interp D) : Prop :=
  (∀ o1 o2 st1 st2 : D,
    (((∃ t : D,
        ((M.instanceOf o1 (M.u .process) t) ∨ (M.instanceOf o1 (M.u .processBoundary) t))) ∧ (∃ t : D,
        ((M.instanceOf o2 (M.u .process) t) ∨ (M.instanceOf o2 (M.u .processBoundary) t))) ∧ (M.occurrentPartOf o1 o2) ∧ (M.occupiesSpatiotemporalRegion o1 st1) ∧ (M.occupiesSpatiotemporalRegion o2 st2)) →
     (M.occurrentPartOf st1 st2)))

/-- [kqv-2] `spatiotemporal.cl`: "If a process or process boundary is part of another, their spatiotemporal regions are part too [kqv-2]" -/
def ax_kqv_2 (M : Interp D) : Prop :=
  (∀ p1 p2 : D,
    ((((∃ t : D,
         (M.instanceOf p1 (M.u .process) t)) ∨ (∃ t : D,
         (M.instanceOf p1 (M.u .processBoundary) t))) ∧ ((∃ t : D,
         (M.instanceOf p2 (M.u .process) t)) ∨ (∃ t : D,
         (M.instanceOf p2 (M.u .processBoundary) t)))) →
     ((M.occurrentPartOf p1 p2) →
      (∃ st1 st2 : D,
        ((M.occupiesSpatiotemporalRegion p1 st1) ∧ (M.occupiesSpatiotemporalRegion p2 st2) ∧ (M.occurrentPartOf st1 st2))))))

/-- [tao-1] `spatiotemporal.cl`: "process or process-boundary p occupies-temporal-region t iff every part of p temporally occupies a part of t, and there isn't a smaller part of t that p occupies. [tao-1]" -/
def ax_tao_1 (M : Interp D) : Prop :=
  (∀ o t : D,
    ((((∃ t1 : D,
         (M.instanceOf o (M.u .process) t1)) ∨ (∃ t1 : D,
         (M.instanceOf o (M.u .processBoundary) t1))) ∧ (M.instanceOf t (M.u .temporalRegion) t)) →
     ((M.occupiesTemporalRegion o t) ↔
      ((∀ op : D,
         ((M.occurrentPartOf op o) →
          (∀ tp : D,
            ((M.occupiesTemporalRegion op tp) →
             (M.occurrentPartOf tp t))))) ∧ (¬ (∃ tprime : D,
          ((¬ (tprime = t)) ∧ (M.occurrentPartOf tprime t) ∧ (M.occupiesTemporalRegion o tprime))))))))

/-- [dki-1] `spatiotemporal.cl`: "process p (or boundary) occupies-spatiotemporal-region st iff every part of p  occupies-spatiotemporal-region a part of st, and there isn't a smaller part of st that p occupies. [dki-1]" -/
def ax_dki_1 (M : Interp D) : Prop :=
  (∀ o st : D,
    ((((∃ t1 : D,
         (M.instanceOf o (M.u .process) t1)) ∨ (∃ t1 : D,
         (M.instanceOf o (M.u .processBoundary) t1))) ∧ (∃ t1 : D,
        (M.instanceOf st (M.u .spatiotemporalRegion) t1))) →
     ((M.occupiesSpatiotemporalRegion o st) ↔
      ((∀ op : D,
         ((M.occurrentPartOf op o) →
          (∀ stp : D,
            ((M.occupiesSpatiotemporalRegion op stp) →
             (M.occurrentPartOf stp st))))) ∧ (¬ (∃ stprime : D,
          ((¬ (stprime = st)) ∧ (M.occurrentPartOf stprime st) ∧ (M.occupiesSpatiotemporalRegion o stprime))))))))

/-- All 26 axioms of `spatiotemporal.cl`, one field per axiom, in file order. -/
structure Spatiotemporal (M : Interp D) : Prop where
  /-- [bmc-1] -/
  bmc_1 : ax_bmc_1 M
  /-- [jqz-1] -/
  jqz_1 : ax_jqz_1 M
  /-- [wzd-1] -/
  wzd_1 : ax_wzd_1 M
  /-- [jtq-1] -/
  jtq_1 : ax_jtq_1 M
  /-- [fdb-1] -/
  fdb_1 : ax_fdb_1 M
  /-- [uqt-1] -/
  uqt_1 : ax_uqt_1 M
  /-- [yex-2] -/
  yex_2 : ax_yex_2 M
  /-- [uqb-1] -/
  uqb_1 : ax_uqb_1 M
  /-- [cur-1] -/
  cur_1 : ax_cur_1 M
  /-- [cvr-2] -/
  cvr_2 : ax_cvr_2 M
  /-- [ocw-1] -/
  ocw_1 : ax_ocw_1 M
  /-- [atz-1] -/
  atz_1 : ax_atz_1 M
  /-- [qyy-1] -/
  qyy_1 : ax_qyy_1 M
  /-- [scq-1] -/
  scq_1 : ax_scq_1 M
  /-- [xco-2] -/
  xco_2 : ax_xco_2 M
  /-- [blj-1] -/
  blj_1 : ax_blj_1 M
  /-- [lyx-2] -/
  lyx_2 : ax_lyx_2 M
  /-- [geq-1] -/
  geq_1 : ax_geq_1 M
  /-- [mdb-1] -/
  mdb_1 : ax_mdb_1 M
  /-- [vvo-1] -/
  vvo_1 : ax_vvo_1 M
  /-- [fzy-1] -/
  fzy_1 : ax_fzy_1 M
  /-- [jiv-1] -/
  jiv_1 : ax_jiv_1 M
  /-- [iqe-1] -/
  iqe_1 : ax_iqe_1 M
  /-- [kqv-2] -/
  kqv_2 : ax_kqv_2 M
  /-- [tao-1] -/
  tao_1 : ax_tao_1 M
  /-- [dki-1] -/
  dki_1 : ax_dki_1 M

/-- The labels of `spatiotemporal.cl`, in file order (26 axioms). -/
def Spatiotemporal.labels : List String :=
  ["bmc-1",
   "jqz-1",
   "wzd-1",
   "jtq-1",
   "fdb-1",
   "uqt-1",
   "yex-2",
   "uqb-1",
   "cur-1",
   "cvr-2",
   "ocw-1",
   "atz-1",
   "qyy-1",
   "scq-1",
   "xco-2",
   "blj-1",
   "lyx-2",
   "geq-1",
   "mdb-1",
   "vvo-1",
   "fzy-1",
   "jiv-1",
   "iqe-1",
   "kqv-2",
   "tao-1",
   "dki-1"]

theorem Spatiotemporal.labels_length : Spatiotemporal.labels.length = 26 := by decide

end Owl2Verify.SemWeb.Full.Bfo
