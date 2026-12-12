import Owl2Verify.SemWeb.Full.Bfo.ContinuantMereology

/-!
# BFO 2020 CLIF module `occurrent-mereology.cl`

Literal transcription of every axiom of `21838-2/common-logic/occurrent-mereology.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/occurrent-mereology.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`OccurrentMereology` collects the axioms of the module, and `OccurrentMereology.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: continuant-part-of spatially-projects-onto temporally-projects-onto has-last-instant has-first-instant occupies-temporal-region temporal-part-of proper-temporal-part-of exists-at instance-of has-proper-occurrent-part proper-occurrent-part-of has-occurrent-part occurrent-part-of.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [yvi-1] `occurrent-mereology.cl`: "occurrent-part-of and has-occurrent-part are inverse relations [yvi-1]" -/
def ax_yvi_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occurrentPartOf a b) ↔
     (M.hasOccurrentPart b a)))

/-- [wim-1] `occurrent-mereology.cl`: "proper-occurrent-part-of and has-proper-occurrent-part are inverse relations [wim-1]" -/
def ax_wim_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.properOccurrentPartOf a b) ↔
     (M.hasProperOccurrentPart b a)))

/-- [hbj-1] `occurrent-mereology.cl`: "All occurrents are occurrent-part-of themselves [hbj-1]" -/
def ax_hbj_1 (M : Interp D) : Prop :=
  (∀ a : D,
    ((∃ t : D,
       (M.instanceOf a (M.u .occurrent) t)) →
     (M.occurrentPartOf a a)))

/-- [xlu-1] `occurrent-mereology.cl`: "occurrent-part-of is antisymmetric [xlu-1]" -/
def ax_xlu_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    (((M.occurrentPartOf a b) ∧ (M.occurrentPartOf b a)) →
     (a = b)))

/-- [okr-1] `occurrent-mereology.cl`: "A proper occurrent part of b means a is an occurrent part of b and a is not the same as b [okr-1]" -/
def ax_okr_1 (M : Interp D) : Prop :=
  (∀ x y : D,
    ((M.properOccurrentPartOf x y) ↔
     ((M.occurrentPartOf x y) ∧ (¬ (x = y)))))

/-- [kad-1] `occurrent-mereology.cl`: "occurrent-part-of is transitive [kad-1]" -/
def ax_kad_1 (M : Interp D) : Prop :=
  (∀ a b c : D,
    (((M.occurrentPartOf a b) ∧ (M.occurrentPartOf b c)) →
     (M.occurrentPartOf a c)))

/-- [ybr-1] `occurrent-mereology.cl`: "If one occurrent is part of another, then the temporal region on which the former projects is a part of the temporal region on which the latter projects [ybr-1]" -/
def ax_ybr_1 (M : Interp D) : Prop :=
  (∀ o1 o2 : D,
    ((M.occurrentPartOf o1 o2) →
     (∀ t : D,
       ((M.existsAt o1 t) →
        (M.existsAt o2 t)))))

/-- [gjl-2] `occurrent-mereology.cl`: "If a occurrent-part-of b then if a is an instance of temporal-region then b is an instance of temporal-region, and vice-versa [gjl-2]" -/
def ax_gjl_2 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.occurrentPartOf p q) →
     ((M.instanceOf p (M.u .temporalRegion) p) ↔
      (M.instanceOf q (M.u .temporalRegion) q))))

/-- [zmr-1] `occurrent-mereology.cl`: "occurrent-part-of has domain occurrent and range occurrent [zmr-1]" -/
def ax_zmr_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occurrentPartOf a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .occurrent) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .occurrent) t)))))

/-- [csk-1] `occurrent-mereology.cl`: "If a occurrent-part-of b then if a is an instance of process then b is an instance of process [csk-1]" -/
def ax_csk_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.occurrentPartOf p q) →
     ((∃ t : D,
        (M.instanceOf p (M.u .process) t)) →
      (∃ t : D,
        (M.instanceOf q (M.u .process) t)))))

/-- [ees-1] `occurrent-mereology.cl`: "proper-temporal-part-of has domain occurrent and range occurrent [ees-1]" -/
def ax_ees_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.properTemporalPartOf a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .occurrent) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .occurrent) t)))))

/-- [yhc-1] `occurrent-mereology.cl`: "proper-occurrent-part-of has domain occurrent and range occurrent [yhc-1]" -/
def ax_yhc_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.properOccurrentPartOf a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .occurrent) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .occurrent) t)))))

/-- [aff-1] `occurrent-mereology.cl`: "every process has a process boundary [aff-1]" -/
def ax_aff_1 (M : Interp D) : Prop :=
  (∀ p : D,
    ((∃ t : D,
       (M.instanceOf p (M.u .process) t)) →
     (∃ pb t : D,
       ((M.instanceOf pb (M.u .processBoundary) t) ∧ (M.occurrentPartOf pb p)))))

/-- [cmy-2] `occurrent-mereology.cl`: "definition of temporal part for temporal regions [cmy-2]" -/
def ax_cmy_2 (M : Interp D) : Prop :=
  (∀ b c : D,
    (((M.instanceOf b (M.u .temporalRegion) b) ∧ (M.instanceOf c (M.u .temporalRegion) c)) →
     ((M.temporalPartOf b c) ↔
      (M.occurrentPartOf b c))))

/-- [hdk-1] `occurrent-mereology.cl`: "If a has-occurrent-part b then if a is an instance of process-boundary then b is an instance of process-boundary [hdk-1]" -/
def ax_hdk_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.hasOccurrentPart p q) →
     ((∃ t : D,
        (M.instanceOf p (M.u .processBoundary) t)) →
      (∃ t : D,
        (M.instanceOf q (M.u .processBoundary) t)))))

/-- [myl-1] `occurrent-mereology.cl`: "If a occurrent-part-of b then if a is an instance of spatiotemporal-region then b is an instance of spatiotemporal-region, and vice-versa [myl-1]" -/
def ax_myl_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.occurrentPartOf p q) →
     ((∃ t : D,
        (M.instanceOf p (M.u .spatiotemporalRegion) t)) ↔
      (∃ t : D,
        (M.instanceOf q (M.u .spatiotemporalRegion) t)))))

/-- [ccz-1] `occurrent-mereology.cl`: "If a has-occurrent-part b then if a is an instance of process then b is an instance of process or process-boundary  [ccz-1]" -/
def ax_ccz_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.hasOccurrentPart p q) →
     ((∃ t : D,
        (M.instanceOf p (M.u .process) t)) →
      (∃ t : D,
        ((M.instanceOf q (M.u .process) t) ∨ (M.instanceOf q (M.u .processBoundary) t))))))

/-- [ptm-1] `occurrent-mereology.cl`: "If a occurrent-part-of b then if a is an instance of process-boundary then b is an instance of process or process-boundary  [ptm-1]" -/
def ax_ptm_1 (M : Interp D) : Prop :=
  (∀ p q : D,
    ((M.occurrentPartOf p q) →
     ((∃ t : D,
        (M.instanceOf p (M.u .processBoundary) t)) →
      (∃ t : D,
        ((M.instanceOf q (M.u .process) t) ∨ (M.instanceOf q (M.u .processBoundary) t))))))

/-- [esh-2] `occurrent-mereology.cl`: "a process boundary is any temporal part of a process that has no proper temporal parts. [esh-2]" -/
def ax_esh_2 (M : Interp D) : Prop :=
  (∀ pb t : D,
    ((M.instanceOf pb (M.u .processBoundary) t) ↔
     ((∃ p : D,
        ((M.temporalPartOf pb p) ∧ (∃ t : D,
           (M.instanceOf p (M.u .process) t)))) ∧ ((M.occupiesTemporalRegion pb t) ∧ (M.instanceOf t (M.u .temporalInstant) t)))))

/-- [hpc-1] `occurrent-mereology.cl`: "occurrent-part-of has a unique product [hpc-1]" -/
def ax_hpc_1 (M : Interp D) : Prop :=
  (∀ x y : D,
    ((∃ t : D,
       ((M.instanceOf x (M.u .occurrent) t) ∧ (M.instanceOf y (M.u .occurrent) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))) →
     ((∃ w : D,
        ((M.occurrentPartOf w x) ∧ (M.occurrentPartOf w y))) →
      (∃ z : D,
        (∀ w : D,
          ((M.occurrentPartOf w z) ↔
           ((M.occurrentPartOf w x) ∧ (M.occurrentPartOf w y))))))))

/-- [qsp-1] `occurrent-mereology.cl`: "At least one process boundary needs to be at the first or last instant of the process it bounds [qsp-1]" -/
def ax_qsp_1 (M : Interp D) : Prop :=
  (∀ p : D,
    ((∃ tp : D,
       (M.instanceOf p (M.u .process) tp)) →
     (∃ pb tb tp : D,
       ((M.occupiesTemporalRegion p tp) ∧ (M.occurrentPartOf pb p) ∧ (M.occupiesTemporalRegion pb tb) ∧ (M.instanceOf pb (M.u .processBoundary) tb) ∧ (∃ ltp ftp : D,
          ((M.hasFirstInstant tp ftp) ∧ (M.hasLastInstant tp ltp) ∧ ((tb = ftp) ∨ (tb = ltp))))))))

/-- [eom-2] `occurrent-mereology.cl`: "b temporal part c (both spatiotemporal regions) iff b temporal projection is part of c's temporal projection, and for all parts of b's existence, if it spatially-projects-onto s at that time, then so does c [eom-2]" -/
def ax_eom_2 (M : Interp D) : Prop :=
  (∀ b c : D,
    (((∃ t : D,
        (M.instanceOf b (M.u .spatiotemporalRegion) t)) ∧ (∃ t : D,
        (M.instanceOf c (M.u .spatiotemporalRegion) t))) →
     ((M.temporalPartOf b c) ↔
      (∃ tb tc : D,
        ((M.temporallyProjectsOnto b tb) ∧ (M.temporallyProjectsOnto c tc) ∧ (M.occurrentPartOf tb tc) ∧ (∀ tp : D,
           (((M.occurrentPartOf tp tb) ∧ (∃ s : D,
               (M.spatiallyProjectsOnto b s tp))) →
            (∃ s : D,
              ((M.spatiallyProjectsOnto b s tp) ∧ (M.spatiallyProjectsOnto c s tp))))))))))

/-- [txf-1] `occurrent-mereology.cl`: "Two spatiotemporal regions are parts when they are temporal parts and their spatial projects are always parts [txf-1]" -/
def ax_txf_1 (M : Interp D) : Prop :=
  (∀ st1 st2 : D,
    (((∃ t : D,
        (M.instanceOf st1 (M.u .spatiotemporalRegion) t)) ∧ (∃ t : D,
        (M.instanceOf st2 (M.u .spatiotemporalRegion) t))) →
     ((M.occurrentPartOf st1 st2) ↔
      ((∃ t1 t2 : D,
         ((M.temporallyProjectsOnto st1 t1) ∧ (M.temporallyProjectsOnto st2 t2) ∧ (M.temporalPartOf t1 t2))) ∧ (∀ t : D,
         ((M.existsAt st1 t) →
          (∃ s1 s2 tp : D,
            ((M.temporalPartOf tp t) ∧ (M.spatiallyProjectsOnto st1 s1 tp) ∧ (M.spatiallyProjectsOnto st2 s2 tp) ∧ (M.continuantPartOf s1 s2 tp)))))))))

/-- All 23 axioms of `occurrent-mereology.cl`, one field per axiom, in file order. -/
structure OccurrentMereology (M : Interp D) : Prop where
  /-- [yvi-1] -/
  yvi_1 : ax_yvi_1 M
  /-- [wim-1] -/
  wim_1 : ax_wim_1 M
  /-- [hbj-1] -/
  hbj_1 : ax_hbj_1 M
  /-- [xlu-1] -/
  xlu_1 : ax_xlu_1 M
  /-- [okr-1] -/
  okr_1 : ax_okr_1 M
  /-- [kad-1] -/
  kad_1 : ax_kad_1 M
  /-- [ybr-1] -/
  ybr_1 : ax_ybr_1 M
  /-- [gjl-2] -/
  gjl_2 : ax_gjl_2 M
  /-- [zmr-1] -/
  zmr_1 : ax_zmr_1 M
  /-- [csk-1] -/
  csk_1 : ax_csk_1 M
  /-- [ees-1] -/
  ees_1 : ax_ees_1 M
  /-- [yhc-1] -/
  yhc_1 : ax_yhc_1 M
  /-- [aff-1] -/
  aff_1 : ax_aff_1 M
  /-- [cmy-2] -/
  cmy_2 : ax_cmy_2 M
  /-- [hdk-1] -/
  hdk_1 : ax_hdk_1 M
  /-- [myl-1] -/
  myl_1 : ax_myl_1 M
  /-- [ccz-1] -/
  ccz_1 : ax_ccz_1 M
  /-- [ptm-1] -/
  ptm_1 : ax_ptm_1 M
  /-- [esh-2] -/
  esh_2 : ax_esh_2 M
  /-- [hpc-1] -/
  hpc_1 : ax_hpc_1 M
  /-- [qsp-1] -/
  qsp_1 : ax_qsp_1 M
  /-- [eom-2] -/
  eom_2 : ax_eom_2 M
  /-- [txf-1] -/
  txf_1 : ax_txf_1 M

/-- The labels of `occurrent-mereology.cl`, in file order (23 axioms). -/
def OccurrentMereology.labels : List String :=
  ["yvi-1",
   "wim-1",
   "hbj-1",
   "xlu-1",
   "okr-1",
   "kad-1",
   "ybr-1",
   "gjl-2",
   "zmr-1",
   "csk-1",
   "ees-1",
   "yhc-1",
   "aff-1",
   "cmy-2",
   "hdk-1",
   "myl-1",
   "ccz-1",
   "ptm-1",
   "esh-2",
   "hpc-1",
   "qsp-1",
   "eom-2",
   "txf-1"]

theorem OccurrentMereology.labels_length : OccurrentMereology.labels.length = 23 := by decide

end Owl2Verify.SemWeb.Full.Bfo
