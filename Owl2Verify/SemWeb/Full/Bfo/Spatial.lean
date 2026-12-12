import Owl2Verify.SemWeb.Full.Bfo.Order

/-!
# BFO 2020 CLIF module `spatial.cl`

Literal transcription of every axiom of `21838-2/common-logic/spatial.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/spatial.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`Spatial` collects the axioms of the module, and `Spatial.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: instance-of spatially-projects-onto occupies-spatial-region continuant-part-of temporal-part-of exists-at occurrent-part-of location-of located-in environs occurs-in.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [uys-1] `spatial.cl`: "occurs-in and environs are inverse relations [uys-1]" -/
def ax_uys_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occursIn a b) ↔
     (M.environs b a)))

/-- [kaw-1] `spatial.cl`: "located-in and location-of are inverse relations [kaw-1]" -/
def ax_kaw_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.locatedIn a b t) ↔
     (M.locationOf b a t)))

/-- [jil-1] `spatial.cl`: "occurs-in is dissective on first argument when it is an occurrent [jil-1]" -/
def ax_jil_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.occursIn p q) ∧ (M.occurrentPartOf r p)) →
     (M.occursIn r q)))

/-- [dxv-1] `spatial.cl`: "If a process (or process-boundary) occurs in a continuant, that continuant exists at least as long as the process does [dxv-1]" -/
def ax_dxv_1 (M : Interp D) : Prop :=
  (∀ p c : D,
    ((M.occursIn p c) →
     (∀ t : D,
       ((M.existsAt p t) →
        (M.existsAt c t)))))

/-- [put-1] `spatial.cl`: "located-in is dissective on third argument, a temporal region [put-1]" -/
def ax_put_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.locatedIn p q r) ∧ (M.temporalPartOf s r)) →
     (M.locatedIn p q s)))

/-- [evu-1] `spatial.cl`: "located-in is a lower bound on second argument [evu-1]" -/
def ax_evu_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.locatedIn p q r) ∧ (M.continuantPartOf q s r)) →
     (M.locatedIn p s r)))

/-- [wty-1] `spatial.cl`: "located-in is dissective on first argument when it is a continuant [wty-1]" -/
def ax_wty_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.locatedIn p q r) ∧ (M.continuantPartOf s p r)) →
     (M.locatedIn s q r)))

/-- [zls-1] `spatial.cl`: "occupies-spatial-region is functional on second argument [zls-1]" -/
def ax_zls_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.occupiesSpatialRegion p q r) ∧ (M.occupiesSpatialRegion p s r)) →
     (q = s)))

/-- [csx-1] `spatial.cl`: "occupies-spatial-region is functional on first argument [csx-1]" -/
def ax_csx_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.occupiesSpatialRegion p q r) ∧ (M.occupiesSpatialRegion s q r)) →
     (p = s)))

/-- [mud-1] `spatial.cl`: "occupies-spatial-region is dissective on third argument, a temporal region [mud-1]" -/
def ax_mud_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.occupiesSpatialRegion p q r) ∧ (M.temporalPartOf s r)) →
     (M.occupiesSpatialRegion p q s)))

/-- [ivt-1] `spatial.cl`: "spatially-projects-onto is dissective on third argument, a temporal region [ivt-1]" -/
def ax_ivt_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.spatiallyProjectsOnto p q r) ∧ (M.temporalPartOf s r)) →
     (M.spatiallyProjectsOnto p q s)))

/-- [ets-1] `spatial.cl`: "located-in is transitive at a time [ets-1]" -/
def ax_ets_1 (M : Interp D) : Prop :=
  (∀ a b c t t2 : D,
    (((M.locatedIn a b t) ∧ (M.locatedIn b c t2) ∧ (M.temporalPartOf t t2)) →
     (M.locatedIn a c t)))

/-- [wte-1] `spatial.cl`: "If a location-of b then if a is an instance of continuant-fiat-boundary then b is an instance of continuant-fiat-boundary [wte-1]" -/
def ax_wte_1 (M : Interp D) : Prop :=
  (∀ p q t : D,
    (((M.locationOf p q t) ∧ (M.instanceOf p (M.u .continuantFiatBoundary) t)) →
     (M.instanceOf q (M.u .continuantFiatBoundary) t)))

/-- [czc-2] `spatial.cl`: "If a process occurs in c then it occurs in any place that c is part of at least as long as p exists [czc-2]" -/
def ax_czc_2 (M : Interp D) : Prop :=
  (∀ p c1 c2 : D,
    (((M.occursIn p c1) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.continuantPartOf c1 c2 t)))) →
     (M.occursIn p c2)))

/-- [xcx-1] `spatial.cl`: "All spatial regions are part of a 3-dimensional spatial region [xcx-1]" -/
def ax_xcx_1 (M : Interp D) : Prop :=
  (∀ s t : D,
    ((M.instanceOf s (M.u .spatialRegion) t) →
     (∃ s3 : D,
       ((M.instanceOf s3 (M.u .threeDimensionalSpatialRegion) t) ∧ (M.continuantPartOf s s3 t)))))

/-- [mlb-2] `spatial.cl`: "spatial regions don't change what they are part of. [mlb-2]" -/
def ax_mlb_2 (M : Interp D) : Prop :=
  (∀ sr1 sr2 t1 t2 : D,
    (((M.continuantPartOf sr1 sr2 t1) ∧ ((M.existsAt sr2 t2) ∨ (M.existsAt sr1 t2)) ∧ (M.instanceOf sr2 (M.u .spatialRegion) t1)) →
     (M.continuantPartOf sr1 sr2 t2)))

/-- [hpz-1] `spatial.cl`: "Material entities occupy three dimensional spatial regions [hpz-1]" -/
def ax_hpz_1 (M : Interp D) : Prop :=
  (∀ m t : D,
    ((M.instanceOf m (M.u .materialEntity) t) →
     (∃ t1 s : D,
       ((M.temporalPartOf t1 t) ∧ (M.instanceOf s (M.u .threeDimensionalSpatialRegion) t1) ∧ (M.occupiesSpatialRegion m s t1)))))

/-- [uas-1] `spatial.cl`: "If something is located in something else then the region of the first is part of the region of the second [uas-1]" -/
def ax_uas_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.locatedIn a b t) →
     (∃ r1 r2 t2 : D,
       ((M.temporalPartOf t2 t) ∧ (M.occupiesSpatialRegion a r1 t2) ∧ (M.occupiesSpatialRegion b r2 t2) ∧ (M.continuantPartOf r1 r2 t2)))))

/-- [tfw-1] `spatial.cl`: "occurs-in has domain process or process-boundary  and range material-entity or site  [tfw-1]" -/
def ax_tfw_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.occursIn a b) →
     ((∃ t : D,
        ((M.instanceOf a (M.u .process) t) ∨ (M.instanceOf a (M.u .processBoundary) t))) ∧ (∃ t : D,
        ((M.instanceOf b (M.u .materialEntity) t) ∨ (M.instanceOf b (M.u .site) t))))))

/-- [lzw-1] `spatial.cl`: "occupies-spatial-region is time indexed and has domain: independent-continuant but not spatial-region and range: spatial-region [lzw-1]" -/
def ax_lzw_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.occupiesSpatialRegion a b t) →
     (((M.instanceOf a (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf a (M.u .spatialRegion) t))) ∧ (M.instanceOf b (M.u .spatialRegion) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [bao-1] `spatial.cl`: "If there are two independent continuants that are not spatial regions, and one is part of the other, then it is located in the other [bao-1]" -/
def ax_bao_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    (((M.continuantPartOf a b t) ∧ (M.instanceOf a (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf a (M.u .spatialRegion) t)) ∧ (M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .spatialRegion) t))) →
     (M.locatedIn a b t)))

/-- [wnm-1] `spatial.cl`: "spatial-region is the union of zero-dimensional-spatial-region, one-dimensional-spatial-region, two-dimensional-spatial-region, and three-dimensional-spatial-region  [wnm-1]" -/
def ax_wnm_1 (M : Interp D) : Prop :=
  (∀ i t : D,
    ((M.instanceOf i (M.u .spatialRegion) t) →
     ((M.instanceOf i (M.u .zeroDimensionalSpatialRegion) t) ∨ (M.instanceOf i (M.u .oneDimensionalSpatialRegion) t) ∨ (M.instanceOf i (M.u .twoDimensionalSpatialRegion) t) ∨ (M.instanceOf i (M.u .threeDimensionalSpatialRegion) t))))

/-- [scr-1] `spatial.cl`: "No two material entities occupy the same space unless they coincide [scr-1]" -/
def ax_scr_1 (M : Interp D) : Prop :=
  (∀ m1 m2 s t : D,
    (((M.instanceOf m1 (M.u .materialEntity) t) ∧ (M.occupiesSpatialRegion m1 s t) ∧ (M.instanceOf m2 (M.u .materialEntity) t) ∧ (M.occupiesSpatialRegion m2 s t)) →
     (((M.continuantPartOf m2 m1 t) ∧ (M.continuantPartOf m1 m2 t)) ∨ (m1 = m2))))

/-- [bge-1] `spatial.cl`: "located-in is time indexed and has domain: independent-continuant but not spatial-region and range: independent-continuant but not spatial-region [bge-1]" -/
def ax_bge_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.locatedIn a b t) →
     (((M.instanceOf a (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf a (M.u .spatialRegion) t))) ∧ ((M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .spatialRegion) t))) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [grv-1] `spatial.cl`: "at all times t, there's a part of t when c occupies-spatial-region r iff every part of c occupies a part of r, and there isn't a smaller part of r that c occupies. [grv-1]" -/
def ax_grv_1 (M : Interp D) : Prop :=
  (∀ c r t : D,
    (((M.instanceOf c (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf c (M.u .spatialRegion) t)) ∧ (M.instanceOf r (M.u .spatialRegion) t)) →
     (∃ t2 : D,
       ((M.temporalPartOf t2 t) ∧ ((M.occupiesSpatialRegion c r t2) ↔
         ((∀ cp : D,
            ((M.continuantPartOf cp c t2) →
             (∀ rp : D,
               ((M.occupiesSpatialRegion cp rp t2) →
                (M.continuantPartOf rp r t2))))) ∧ (¬ (∃ rprime : D,
             ((¬ (rprime = r)) ∧ (M.continuantPartOf rprime r t2) ∧ (M.occupiesSpatialRegion c rprime t2))))))))))

/-- All 25 axioms of `spatial.cl`, one field per axiom, in file order. -/
structure Spatial (M : Interp D) : Prop where
  /-- [uys-1] -/
  uys_1 : ax_uys_1 M
  /-- [kaw-1] -/
  kaw_1 : ax_kaw_1 M
  /-- [jil-1] -/
  jil_1 : ax_jil_1 M
  /-- [dxv-1] -/
  dxv_1 : ax_dxv_1 M
  /-- [put-1] -/
  put_1 : ax_put_1 M
  /-- [evu-1] -/
  evu_1 : ax_evu_1 M
  /-- [wty-1] -/
  wty_1 : ax_wty_1 M
  /-- [zls-1] -/
  zls_1 : ax_zls_1 M
  /-- [csx-1] -/
  csx_1 : ax_csx_1 M
  /-- [mud-1] -/
  mud_1 : ax_mud_1 M
  /-- [ivt-1] -/
  ivt_1 : ax_ivt_1 M
  /-- [ets-1] -/
  ets_1 : ax_ets_1 M
  /-- [wte-1] -/
  wte_1 : ax_wte_1 M
  /-- [czc-2] -/
  czc_2 : ax_czc_2 M
  /-- [xcx-1] -/
  xcx_1 : ax_xcx_1 M
  /-- [mlb-2] -/
  mlb_2 : ax_mlb_2 M
  /-- [hpz-1] -/
  hpz_1 : ax_hpz_1 M
  /-- [uas-1] -/
  uas_1 : ax_uas_1 M
  /-- [tfw-1] -/
  tfw_1 : ax_tfw_1 M
  /-- [lzw-1] -/
  lzw_1 : ax_lzw_1 M
  /-- [bao-1] -/
  bao_1 : ax_bao_1 M
  /-- [wnm-1] -/
  wnm_1 : ax_wnm_1 M
  /-- [scr-1] -/
  scr_1 : ax_scr_1 M
  /-- [bge-1] -/
  bge_1 : ax_bge_1 M
  /-- [grv-1] -/
  grv_1 : ax_grv_1 M

/-- The labels of `spatial.cl`, in file order (25 axioms). -/
def Spatial.labels : List String :=
  ["uys-1",
   "kaw-1",
   "jil-1",
   "dxv-1",
   "put-1",
   "evu-1",
   "wty-1",
   "zls-1",
   "csx-1",
   "mud-1",
   "ivt-1",
   "ets-1",
   "wte-1",
   "czc-2",
   "xcx-1",
   "mlb-2",
   "hpz-1",
   "uas-1",
   "tfw-1",
   "lzw-1",
   "bao-1",
   "wnm-1",
   "scr-1",
   "bge-1",
   "grv-1"]

theorem Spatial.labels_length : Spatial.labels.length = 25 := by decide

end Owl2Verify.SemWeb.Full.Bfo
