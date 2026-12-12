import Owl2Verify.SemWeb.Full.Bfo.ExistenceInstantiation

/-!
# BFO 2020 CLIF module `continuant-mereology.cl`

Literal transcription of every axiom of `21838-2/common-logic/continuant-mereology.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/continuant-mereology.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`ContinuantMereology` collects the axioms of the module, and `ContinuantMereology.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: occupies-spatial-region temporal-part-of exists-at has-proper-continuant-part proper-continuant-part-of instance-of has-continuant-part continuant-part-of.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [eld-1] `continuant-mereology.cl`: "continuant-part-of and has-continuant-part are inverse relations [eld-1]" -/
def ax_eld_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.continuantPartOf a b t) ↔
     (M.hasContinuantPart b a t)))

/-- [mcd-1] `continuant-mereology.cl`: "All independent continuants are continuant part of themselves [mcd-1]" -/
def ax_mcd_1 (M : Interp D) : Prop :=
  (∀ a t : D,
    ((M.instanceOf a (M.u .independentContinuant) t) →
     (M.continuantPartOf a a t)))

/-- [hpm-1] `continuant-mereology.cl`: "proper-continuant-part-of and has-proper-continuant-part are inverse relations [hpm-1]" -/
def ax_hpm_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.properContinuantPartOf a b t) ↔
     (M.hasProperContinuantPart b a t)))

/-- [jgo-1] `continuant-mereology.cl`: "A fiat point has no parts other than itself [jgo-1]" -/
def ax_jgo_1 (M : Interp D) : Prop :=
  (∀ fp t p : D,
    (((M.instanceOf fp (M.u .fiatPoint) t) ∧ (M.continuantPartOf p fp t)) →
     (p = fp)))

/-- [mqp-1] `continuant-mereology.cl`: "continuant-part-of is dissective on third argument, a temporal region [mqp-1]" -/
def ax_mqp_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.continuantPartOf p q r) ∧ (M.temporalPartOf s r)) →
     (M.continuantPartOf p q s)))

/-- [jqd-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of fiat-point then b is an instance of fiat-point [jqd-1]" -/
def ax_jqd_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .fiatPoint) t)) →
     (M.instanceOf q (M.u .fiatPoint) t)))

/-- [kbr-2] `continuant-mereology.cl`: "If a continuant-part-of b then if a is an instance of spatial-region then b is an instance of spatial-region, and vice-versa [kbr-2]" -/
def ax_kbr_2 (M : Interp D) : Prop :=
  (∀ p q t : D,
    ((M.continuantPartOf p q t) →
     ((M.instanceOf p (M.u .spatialRegion) t) ↔
      (M.instanceOf q (M.u .spatialRegion) t))))

/-- [sls-1] `continuant-mereology.cl`: "x proper continuant part of y means x is a continuant part of y but y is not continuant part of x [sls-1]" -/
def ax_sls_1 (M : Interp D) : Prop :=
  (∀ x y t : D,
    ((M.properContinuantPartOf x y t) ↔
     ((M.continuantPartOf x y t) ∧ (¬ (M.continuantPartOf y x t)))))

/-- [vjv-1] `continuant-mereology.cl`: "proper-continuant-part-of is dissective on third argument, a temporal region [vjv-1]" -/
def ax_vjv_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.properContinuantPartOf p q r) ∧ (M.temporalPartOf s r)) →
     (M.properContinuantPartOf p q s)))

/-- [dok-1] `continuant-mereology.cl`: "If a continuant-part-of b then if a is an instance of material-entity then b is an instance of material-entity [dok-1]" -/
def ax_dok_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.continuantPartOf p q t) ∧ (M.instanceOf p (M.u .materialEntity) t)) →
     (M.instanceOf q (M.u .materialEntity) t)))

/-- [ysp-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of fiat-surface then b is an instance of continuant-fiat-boundary [ysp-1]" -/
def ax_ysp_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .fiatSurface) t)) →
     (M.instanceOf q (M.u .continuantFiatBoundary) t)))

/-- [cez-2] `continuant-mereology.cl`: "If a continuant-part-of b then if a is an instance of independent-continuant then b is an instance of independent-continuant, and vice-versa [cez-2]" -/
def ax_cez_2 (M : Interp D) : Prop :=
  (∀ p q t : D,
    ((M.continuantPartOf p q t) →
     ((M.instanceOf p (M.u .independentContinuant) t) ↔
      (M.instanceOf q (M.u .independentContinuant) t))))

/-- [fzg-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of three-dimensional-spatial-region then b is an instance of spatial-region [fzg-1]" -/
def ax_fzg_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .threeDimensionalSpatialRegion) t)) →
     (M.instanceOf q (M.u .spatialRegion) t)))

/-- [ixo-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of continuant-fiat-boundary then b is an instance of continuant-fiat-boundary [ixo-1]" -/
def ax_ixo_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .continuantFiatBoundary) t)) →
     (M.instanceOf q (M.u .continuantFiatBoundary) t)))

/-- [izr-1] `continuant-mereology.cl`: "If a continuant-part-of b then if a is an instance of site then b is an instance of site or material-entity  [izr-1]" -/
def ax_izr_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.continuantPartOf p q t) ∧ (M.instanceOf p (M.u .site) t)) →
     ((M.instanceOf q (M.u .site) t) ∨ (M.instanceOf q (M.u .materialEntity) t))))

/-- [plp-1] `continuant-mereology.cl`: "continuant-part-of is transitive at a time [plp-1]" -/
def ax_plp_1 (M : Interp D) : Prop :=
  (∀ a b c t t2 : D,
    (((M.continuantPartOf a b t) ∧ (M.continuantPartOf b c t2) ∧ (M.temporalPartOf t t2)) →
     (M.continuantPartOf a c t)))

/-- [bdd-1] `continuant-mereology.cl`: "continuant-part-of is time indexed and has domain: continuant and range: continuant [bdd-1]" -/
def ax_bdd_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.continuantPartOf a b t) →
     ((M.instanceOf a (M.u .continuant) t) ∧ (M.instanceOf b (M.u .continuant) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [cwp-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of fiat-line then b is an instance of fiat-line or fiat-point  [cwp-1]" -/
def ax_cwp_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .fiatLine) t)) →
     ((M.instanceOf q (M.u .fiatLine) t) ∨ (M.instanceOf q (M.u .fiatPoint) t))))

/-- [mjj-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of site then b is an instance of site or continuant-fiat-boundary  [mjj-1]" -/
def ax_mjj_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .site) t)) →
     ((M.instanceOf q (M.u .site) t) ∨ (M.instanceOf q (M.u .continuantFiatBoundary) t))))

/-- [kte-1] `continuant-mereology.cl`: "proper-continuant-part-of is time indexed and has domain: continuant and range: continuant [kte-1]" -/
def ax_kte_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.properContinuantPartOf a b t) →
     ((M.instanceOf a (M.u .continuant) t) ∧ (M.instanceOf b (M.u .continuant) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [bfv-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of zero-dimensional-spatial-region then b is an instance of zero-dimensional-spatial-region [bfv-1]" -/
def ax_bfv_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .zeroDimensionalSpatialRegion) t)) →
     (M.instanceOf q (M.u .zeroDimensionalSpatialRegion) t)))

/-- [xpg-1] `continuant-mereology.cl`: "proper-continuant-part-of is transitive at a time [xpg-1]" -/
def ax_xpg_1 (M : Interp D) : Prop :=
  (∀ a b c t t2 : D,
    (((M.properContinuantPartOf a b t) ∧ (M.properContinuantPartOf b c t2) ∧ (M.temporalPartOf t t2)) →
     (M.properContinuantPartOf a c t)))

/-- [kcq-2] `continuant-mereology.cl`: "A fiat line occupies a one-dimensional spatial region [kcq-2]" -/
def ax_kcq_2 (M : Interp D) : Prop :=
  (∀ x t : D,
    ((M.instanceOf x (M.u .fiatLine) t) →
     (∃ s tp : D,
       ((M.temporalPartOf tp t) ∧ (M.occupiesSpatialRegion x s tp) ∧ (M.instanceOf s (M.u .oneDimensionalSpatialRegion) tp)))))

/-- [alm-2] `continuant-mereology.cl`: "A fiat point occupies a zero-dimensional spatial region [alm-2]" -/
def ax_alm_2 (M : Interp D) : Prop :=
  (∀ x t : D,
    ((M.instanceOf x (M.u .fiatPoint) t) →
     (∃ tp s : D,
       ((M.temporalPartOf tp t) ∧ (M.occupiesSpatialRegion x s tp) ∧ (M.instanceOf s (M.u .zeroDimensionalSpatialRegion) tp)))))

/-- [fpl-2] `continuant-mereology.cl`: "A fiat surface occupies a two-dimensional spatial region [fpl-2]" -/
def ax_fpl_2 (M : Interp D) : Prop :=
  (∀ x t : D,
    ((M.instanceOf x (M.u .fiatSurface) t) →
     (∃ s tp : D,
       ((M.temporalPartOf tp t) ∧ (M.occupiesSpatialRegion x s tp) ∧ (M.instanceOf s (M.u .twoDimensionalSpatialRegion) tp)))))

/-- [mic-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of material-entity then b is an instance of site or continuant-fiat-boundary or material-entity  [mic-1]" -/
def ax_mic_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .materialEntity) t)) →
     ((M.instanceOf q (M.u .site) t) ∨ (M.instanceOf q (M.u .continuantFiatBoundary) t) ∨ (M.instanceOf q (M.u .materialEntity) t))))

/-- [wne-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of one-dimensional-spatial-region then b is an instance of one-dimensional-spatial-region or zero-dimensional-spatial-region  [wne-1]" -/
def ax_wne_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .oneDimensionalSpatialRegion) t)) →
     ((M.instanceOf q (M.u .oneDimensionalSpatialRegion) t) ∨ (M.instanceOf q (M.u .zeroDimensionalSpatialRegion) t))))

/-- [qfe-1] `continuant-mereology.cl`: "The dimensionality of the region of something occupying a one dimensional spatial region does not change [qfe-1]" -/
def ax_qfe_1 (M : Interp D) : Prop :=
  (∀ m s : D,
    ((∃ t : D,
       ((M.occupiesSpatialRegion m s t) ∧ (M.instanceOf s (M.u .oneDimensionalSpatialRegion) t))) →
     (∀ t1 s1 : D,
       ((M.occupiesSpatialRegion m s1 t1) →
        (M.instanceOf s1 (M.u .oneDimensionalSpatialRegion) t1)))))

/-- [dor-1] `continuant-mereology.cl`: "The dimensionality of the region of something occupying a two dimensional spatial region does not change [dor-1]" -/
def ax_dor_1 (M : Interp D) : Prop :=
  (∀ m s : D,
    ((∃ t : D,
       ((M.occupiesSpatialRegion m s t) ∧ (M.instanceOf s (M.u .twoDimensionalSpatialRegion) t))) →
     (∀ t1 s1 : D,
       ((M.occupiesSpatialRegion m s1 t1) →
        (M.instanceOf s1 (M.u .twoDimensionalSpatialRegion) t1)))))

/-- [fok-1] `continuant-mereology.cl`: "The dimensionality of the region of something occupying a zero dimensional spatial region does not change [fok-1]" -/
def ax_fok_1 (M : Interp D) : Prop :=
  (∀ m s : D,
    ((∃ t : D,
       ((M.occupiesSpatialRegion m s t) ∧ (M.instanceOf s (M.u .zeroDimensionalSpatialRegion) t))) →
     (∀ t1 s1 : D,
       ((M.occupiesSpatialRegion m s1 t1) →
        (M.instanceOf s1 (M.u .zeroDimensionalSpatialRegion) t1)))))

/-- [rlf-1] `continuant-mereology.cl`: "The dimensionality of the region of something occupying a three dimensional spatial region does not change [rlf-1]" -/
def ax_rlf_1 (M : Interp D) : Prop :=
  (∀ m s : D,
    ((∃ t : D,
       ((M.occupiesSpatialRegion m s t) ∧ (M.instanceOf s (M.u .threeDimensionalSpatialRegion) t))) →
     (∀ t1 s1 : D,
       ((M.occupiesSpatialRegion m s1 t1) →
        (M.instanceOf s1 (M.u .threeDimensionalSpatialRegion) t1)))))

/-- [adm-1] `continuant-mereology.cl`: "If a material entity has a proper part, then at least one of its proper parts is not an immaterial entity [adm-1]" -/
def ax_adm_1 (M : Interp D) : Prop :=
  (∀ m t : D,
    (((M.instanceOf m (M.u .materialEntity) t) ∧ (∃ mp : D,
        ((M.continuantPartOf mp m t) ∧ (¬ (mp = m))))) →
     (∃ mp : D,
       ((¬ (mp = m)) ∧ (M.continuantPartOf mp m t) ∧ (¬ (M.instanceOf mp (M.u .immaterialEntity) t))))))

/-- [hbn-1] `continuant-mereology.cl`: "If a has-continuant-part b then if a is an instance of two-dimensional-spatial-region then b is an instance of two-dimensional-spatial-region or one-dimensional-spatial-region or zero-dimensional-spatial-region  [hbn-1]" -/
def ax_hbn_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.hasContinuantPart p q t) ∧ (M.instanceOf p (M.u .twoDimensionalSpatialRegion) t)) →
     ((M.instanceOf q (M.u .twoDimensionalSpatialRegion) t) ∨ (M.instanceOf q (M.u .oneDimensionalSpatialRegion) t) ∨ (M.instanceOf q (M.u .zeroDimensionalSpatialRegion) t))))

/-- [tab-1] `continuant-mereology.cl`: "If at any time that two non-object aggregates exist each is part of the other, then they are identical [tab-1]" -/
def ax_tab_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((∃ t : D,
       ((M.instanceOf a (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf a (M.u .objectAggregate) t)) ∧ (M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .objectAggregate) t)) ∧ (M.continuantPartOf a b t) ∧ (M.continuantPartOf b a t))) →
     (a = b)))

/-- [glc-3] `continuant-mereology.cl`: "If at all times that two object-aggregates exist each is part of the other, then they are identical [glc-3]" -/
def ax_glc_3 (M : Interp D) : Prop :=
  (∀ a b : D,
    (((∃ t : D,
        ((M.instanceOf a (M.u .objectAggregate) t) ∧ (M.continuantPartOf a b t) ∧ (M.continuantPartOf b a t))) ∧ (∀ t : D,
        ((M.existsAt a t) ↔
         (M.existsAt b t))) ∧ (∀ t : D,
        ((M.existsAt a t) →
         ((M.instanceOf a (M.u .objectAggregate) t) ∧ (M.instanceOf b (M.u .objectAggregate) t) ∧ (M.continuantPartOf a b t) ∧ (M.continuantPartOf b a t))))) →
     (a = b)))

/-- [fyf-2] `continuant-mereology.cl`: "the continuant parthood relation satisfies weak supplementation [fyf-2]" -/
def ax_fyf_2 (M : Interp D) : Prop :=
  (∀ t x y : D,
    (((M.instanceOf x (M.u .continuant) t) ∧ (M.instanceOf y (M.u .continuant) t) ∧ (M.instanceOf t (M.u .temporalRegion) t)) →
     ((M.properContinuantPartOf x y t) →
      (∃ z : D,
        ((M.instanceOf z (M.u .continuant) t) ∧ (M.properContinuantPartOf z y t) ∧ (¬ (∃ overlap : D,
            ((M.instanceOf overlap (M.u .continuant) t) ∧ (M.continuantPartOf overlap x t) ∧ (M.continuantPartOf overlap z t)))))))))

/-- [gzr-1] `continuant-mereology.cl`: "continuant-part-of has a unique product at a time [gzr-1]" -/
def ax_gzr_1 (M : Interp D) : Prop :=
  (∀ x y t : D,
    (((M.instanceOf x (M.u .continuant) t) ∧ (M.instanceOf y (M.u .continuant) t) ∧ (M.instanceOf t (M.u .temporalRegion) t)) →
     ((∃ overlap : D,
        ((M.instanceOf overlap (M.u .continuant) t) ∧ (M.continuantPartOf overlap x t) ∧ (M.continuantPartOf overlap y t))) →
      (∃ overlap : D,
        ((M.instanceOf overlap (M.u .continuant) t) ∧ (∀ w : D,
           ((M.instanceOf w (M.u .continuant) t) →
            ((M.continuantPartOf w overlap t) ↔
             ((M.continuantPartOf w x t) ∧ (M.continuantPartOf w y t))))))))))

/-- All 38 axioms of `continuant-mereology.cl`, one field per axiom, in file order. -/
structure ContinuantMereology (M : Interp D) : Prop where
  /-- [eld-1] -/
  eld_1 : ax_eld_1 M
  /-- [mcd-1] -/
  mcd_1 : ax_mcd_1 M
  /-- [hpm-1] -/
  hpm_1 : ax_hpm_1 M
  /-- [uns-1] (also in `ExistenceInstantiation`) -/
  uns_1 : ax_uns_1 M
  /-- [jgo-1] -/
  jgo_1 : ax_jgo_1 M
  /-- [mqp-1] -/
  mqp_1 : ax_mqp_1 M
  /-- [jqd-1] -/
  jqd_1 : ax_jqd_1 M
  /-- [kbr-2] -/
  kbr_2 : ax_kbr_2 M
  /-- [sls-1] -/
  sls_1 : ax_sls_1 M
  /-- [vjv-1] -/
  vjv_1 : ax_vjv_1 M
  /-- [dok-1] -/
  dok_1 : ax_dok_1 M
  /-- [ysp-1] -/
  ysp_1 : ax_ysp_1 M
  /-- [cez-2] -/
  cez_2 : ax_cez_2 M
  /-- [fzg-1] -/
  fzg_1 : ax_fzg_1 M
  /-- [ixo-1] -/
  ixo_1 : ax_ixo_1 M
  /-- [izr-1] -/
  izr_1 : ax_izr_1 M
  /-- [plp-1] -/
  plp_1 : ax_plp_1 M
  /-- [bdd-1] -/
  bdd_1 : ax_bdd_1 M
  /-- [cwp-1] -/
  cwp_1 : ax_cwp_1 M
  /-- [mjj-1] -/
  mjj_1 : ax_mjj_1 M
  /-- [kte-1] -/
  kte_1 : ax_kte_1 M
  /-- [bfv-1] -/
  bfv_1 : ax_bfv_1 M
  /-- [xpg-1] -/
  xpg_1 : ax_xpg_1 M
  /-- [kcq-2] -/
  kcq_2 : ax_kcq_2 M
  /-- [alm-2] -/
  alm_2 : ax_alm_2 M
  /-- [fpl-2] -/
  fpl_2 : ax_fpl_2 M
  /-- [mic-1] -/
  mic_1 : ax_mic_1 M
  /-- [wne-1] -/
  wne_1 : ax_wne_1 M
  /-- [qfe-1] -/
  qfe_1 : ax_qfe_1 M
  /-- [dor-1] -/
  dor_1 : ax_dor_1 M
  /-- [fok-1] -/
  fok_1 : ax_fok_1 M
  /-- [rlf-1] -/
  rlf_1 : ax_rlf_1 M
  /-- [adm-1] -/
  adm_1 : ax_adm_1 M
  /-- [hbn-1] -/
  hbn_1 : ax_hbn_1 M
  /-- [tab-1] -/
  tab_1 : ax_tab_1 M
  /-- [glc-3] -/
  glc_3 : ax_glc_3 M
  /-- [fyf-2] -/
  fyf_2 : ax_fyf_2 M
  /-- [gzr-1] -/
  gzr_1 : ax_gzr_1 M

/-- The labels of `continuant-mereology.cl`, in file order (38 axioms). -/
def ContinuantMereology.labels : List String :=
  ["eld-1",
   "mcd-1",
   "hpm-1",
   "uns-1",
   "jgo-1",
   "mqp-1",
   "jqd-1",
   "kbr-2",
   "sls-1",
   "vjv-1",
   "dok-1",
   "ysp-1",
   "cez-2",
   "fzg-1",
   "ixo-1",
   "izr-1",
   "plp-1",
   "bdd-1",
   "cwp-1",
   "mjj-1",
   "kte-1",
   "bfv-1",
   "xpg-1",
   "kcq-2",
   "alm-2",
   "fpl-2",
   "mic-1",
   "wne-1",
   "qfe-1",
   "dor-1",
   "fok-1",
   "rlf-1",
   "adm-1",
   "hbn-1",
   "tab-1",
   "glc-3",
   "fyf-2",
   "gzr-1"]

theorem ContinuantMereology.labels_length : ContinuantMereology.labels.length = 38 := by decide

end Owl2Verify.SemWeb.Full.Bfo
