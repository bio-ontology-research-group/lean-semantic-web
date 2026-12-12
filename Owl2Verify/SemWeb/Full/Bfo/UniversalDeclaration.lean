import Owl2Verify.SemWeb.Full.Bfo.Signature

/-!
# BFO 2020 CLIF module `universal-declaration.cl`

Literal transcription of every axiom of `21838-2/common-logic/universal-declaration.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/universal-declaration.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`UniversalDeclaration` collects the axioms of the module, and `UniversalDeclaration.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: exists-at entity temporal-part-of instance-of particular universal.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [ewm-1] `universal-declaration.cl`: "role is a universal [ewm-1]" -/
def ax_ewm_1 (M : Interp D) : Prop :=
  (M.universal (M.u .role))

/-- [yhb-1] `universal-declaration.cl`: "site is a universal [yhb-1]" -/
def ax_yhb_1 (M : Interp D) : Prop :=
  (M.universal (M.u .site))

/-- [kxo-1] `universal-declaration.cl`: "object is a universal [kxo-1]" -/
def ax_kxo_1 (M : Interp D) : Prop :=
  (M.universal (M.u .object))

/-- [gki-1] `universal-declaration.cl`: "history is a universal [gki-1]" -/
def ax_gki_1 (M : Interp D) : Prop :=
  (M.universal (M.u .history))

/-- [bsm-1] `universal-declaration.cl`: "process is a universal [bsm-1]" -/
def ax_bsm_1 (M : Interp D) : Prop :=
  (M.universal (M.u .process))

/-- [mit-1] `universal-declaration.cl`: "quality is a universal [mit-1]" -/
def ax_mit_1 (M : Interp D) : Prop :=
  (M.universal (M.u .quality))

/-- [rym-1] `universal-declaration.cl`: "function is a universal [rym-1]" -/
def ax_rym_1 (M : Interp D) : Prop :=
  (M.universal (M.u .function))

/-- [spk-1] `universal-declaration.cl`: "fiat-line is a universal [spk-1]" -/
def ax_spk_1 (M : Interp D) : Prop :=
  (M.universal (M.u .fiatLine))

/-- [lkt-1] `universal-declaration.cl`: "occurrent is a universal [lkt-1]" -/
def ax_lkt_1 (M : Interp D) : Prop :=
  (M.universal (M.u .occurrent))

/-- [axs-1] `universal-declaration.cl`: "continuant is a universal [axs-1]" -/
def ax_axs_1 (M : Interp D) : Prop :=
  (M.universal (M.u .continuant))

/-- [rns-1] `universal-declaration.cl`: "fiat-point is a universal [rns-1]" -/
def ax_rns_1 (M : Interp D) : Prop :=
  (M.universal (M.u .fiatPoint))

/-- [mld-1] `universal-declaration.cl`: "disposition is a universal [mld-1]" -/
def ax_mld_1 (M : Interp D) : Prop :=
  (M.universal (M.u .disposition))

/-- [ebw-1] `universal-declaration.cl`: "fiat-surface is a universal [ebw-1]" -/
def ax_ebw_1 (M : Interp D) : Prop :=
  (M.universal (M.u .fiatSurface))

/-- [rej-1] `universal-declaration.cl`: "spatial-region is a universal [rej-1]" -/
def ax_rej_1 (M : Interp D) : Prop :=
  (M.universal (M.u .spatialRegion))

/-- [hru-1] `universal-declaration.cl`: "material-entity is a universal [hru-1]" -/
def ax_hru_1 (M : Interp D) : Prop :=
  (M.universal (M.u .materialEntity))

/-- [toj-1] `universal-declaration.cl`: "temporal-region is a universal [toj-1]" -/
def ax_toj_1 (M : Interp D) : Prop :=
  (M.universal (M.u .temporalRegion))

/-- [csp-1] `universal-declaration.cl`: "fiat-object-part is a universal [csp-1]" -/
def ax_csp_1 (M : Interp D) : Prop :=
  (M.universal (M.u .fiatObjectPart))

/-- [cqv-1] `universal-declaration.cl`: "object-aggregate is a universal [cqv-1]" -/
def ax_cqv_1 (M : Interp D) : Prop :=
  (M.universal (M.u .objectAggregate))

/-- [zqv-1] `universal-declaration.cl`: "process-boundary is a universal [zqv-1]" -/
def ax_zqv_1 (M : Interp D) : Prop :=
  (M.universal (M.u .processBoundary))

/-- [bjs-1] `universal-declaration.cl`: "temporal-instant is a universal [bjs-1]" -/
def ax_bjs_1 (M : Interp D) : Prop :=
  (M.universal (M.u .temporalInstant))

/-- [zcc-1] `universal-declaration.cl`: "immaterial-entity is a universal [zcc-1]" -/
def ax_zcc_1 (M : Interp D) : Prop :=
  (M.universal (M.u .immaterialEntity))

/-- [gpp-1] `universal-declaration.cl`: "realizable-entity is a universal [gpp-1]" -/
def ax_gpp_1 (M : Interp D) : Prop :=
  (M.universal (M.u .realizableEntity))

/-- [kuz-1] `universal-declaration.cl`: "temporal-interval is a universal [kuz-1]" -/
def ax_kuz_1 (M : Interp D) : Prop :=
  (M.universal (M.u .temporalInterval))

/-- [zrp-1] `universal-declaration.cl`: "relational-quality is a universal [zrp-1]" -/
def ax_zrp_1 (M : Interp D) : Prop :=
  (M.universal (M.u .relationalQuality))

/-- [mdh-1] `universal-declaration.cl`: "spatiotemporal-region is a universal [mdh-1]" -/
def ax_mdh_1 (M : Interp D) : Prop :=
  (M.universal (M.u .spatiotemporalRegion))

/-- [ufw-1] `universal-declaration.cl`: "independent-continuant is a universal [ufw-1]" -/
def ax_ufw_1 (M : Interp D) : Prop :=
  (M.universal (M.u .independentContinuant))

/-- [zvi-1] `universal-declaration.cl`: "continuant-fiat-boundary is a universal [zvi-1]" -/
def ax_zvi_1 (M : Interp D) : Prop :=
  (M.universal (M.u .continuantFiatBoundary))

/-- [zwl-1] `universal-declaration.cl`: "one-dimensional-spatial-region is a universal [zwl-1]" -/
def ax_zwl_1 (M : Interp D) : Prop :=
  (M.universal (M.u .oneDimensionalSpatialRegion))

/-- [whi-1] `universal-declaration.cl`: "two-dimensional-spatial-region is a universal [whi-1]" -/
def ax_whi_1 (M : Interp D) : Prop :=
  (M.universal (M.u .twoDimensionalSpatialRegion))

/-- [qar-1] `universal-declaration.cl`: "one-dimensional-temporal-region is a universal [qar-1]" -/
def ax_qar_1 (M : Interp D) : Prop :=
  (M.universal (M.u .oneDimensionalTemporalRegion))

/-- [vij-1] `universal-declaration.cl`: "zero-dimensional-spatial-region is a universal [vij-1]" -/
def ax_vij_1 (M : Interp D) : Prop :=
  (M.universal (M.u .zeroDimensionalSpatialRegion))

/-- [qiz-1] `universal-declaration.cl`: "generically-dependent-continuant is a universal [qiz-1]" -/
def ax_qiz_1 (M : Interp D) : Prop :=
  (M.universal (M.u .genericallyDependentContinuant))

/-- [qov-1] `universal-declaration.cl`: "three-dimensional-spatial-region is a universal [qov-1]" -/
def ax_qov_1 (M : Interp D) : Prop :=
  (M.universal (M.u .threeDimensionalSpatialRegion))

/-- [bau-1] `universal-declaration.cl`: "zero-dimensional-temporal-region is a universal [bau-1]" -/
def ax_bau_1 (M : Interp D) : Prop :=
  (M.universal (M.u .zeroDimensionalTemporalRegion))

/-- [wda-1] `universal-declaration.cl`: "specifically-dependent-continuant is a universal [wda-1]" -/
def ax_wda_1 (M : Interp D) : Prop :=
  (M.universal (M.u .specificallyDependentContinuant))

/-- [qkp-1] `universal-declaration.cl`: "universals are not particulars [qkp-1]" -/
def ax_qkp_1 (M : Interp D) : Prop :=
  (¬ (∃ x : D,
     ((M.universal x) ∧ (M.particular x))))

/-- [zuj-1] `universal-declaration.cl`: "history is subclass of process [zuj-1]" -/
def ax_zuj_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .history) t) →
     (M.instanceOf x (M.u .process) t)))

/-- [lso-1] `universal-declaration.cl`: "process is subclass of occurrent [lso-1]" -/
def ax_lso_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .process) t) →
     (M.instanceOf x (M.u .occurrent) t)))

/-- [bwk-2] `universal-declaration.cl`: "disposition, role are mutually disjoint [bwk-2]" -/
def ax_bwk_2 (M : Interp D) : Prop :=
  (¬ (∃ x t : D,
     ((M.instanceOf x (M.u .disposition) t) ∧ (M.instanceOf x (M.u .role) t))))

/-- [lnj-1] `universal-declaration.cl`: "function is subclass of disposition [lnj-1]" -/
def ax_lnj_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .function) t) →
     (M.instanceOf x (M.u .disposition) t)))

/-- [vbm-1] `universal-declaration.cl`: "object is subclass of material-entity [vbm-1]" -/
def ax_vbm_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .object) t) →
     (M.instanceOf x (M.u .materialEntity) t)))

/-- [tcp-1] `universal-declaration.cl`: "role is subclass of realizable-entity [tcp-1]" -/
def ax_tcp_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .role) t) →
     (M.instanceOf x (M.u .realizableEntity) t)))

/-- [tcd-1] `universal-declaration.cl`: "site is subclass of immaterial-entity [tcd-1]" -/
def ax_tcd_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .site) t) →
     (M.instanceOf x (M.u .immaterialEntity) t)))

/-- [njq-1] `universal-declaration.cl`: "If something is an instance of temporal region at t, then t is part of that temporal region [njq-1]" -/
def ax_njq_1 (M : Interp D) : Prop :=
  (∀ ti t : D,
    ((M.instanceOf ti (M.u .temporalRegion) t) →
     (M.temporalPartOf t ti)))

/-- [wrf-2] `universal-declaration.cl`: "continuant, occurrent are mutually disjoint [wrf-2]" -/
def ax_wrf_2 (M : Interp D) : Prop :=
  (¬ (∃ x t : D,
     ((M.instanceOf x (M.u .continuant) t) ∧ (M.instanceOf x (M.u .occurrent) t))))

/-- [ejl-1] `universal-declaration.cl`: "temporal-region is subclass of occurrent [ejl-1]" -/
def ax_ejl_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .temporalRegion) t) →
     (M.instanceOf x (M.u .occurrent) t)))

/-- [xot-1] `universal-declaration.cl`: "process-boundary is subclass of occurrent [xot-1]" -/
def ax_xot_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .processBoundary) t) →
     (M.instanceOf x (M.u .occurrent) t)))

/-- [taj-1] `universal-declaration.cl`: "relational-quality is subclass of quality [taj-1]" -/
def ax_taj_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .relationalQuality) t) →
     (M.instanceOf x (M.u .quality) t)))

/-- [ksk-2] `universal-declaration.cl`: "quality, realizable-entity are mutually disjoint [ksk-2]" -/
def ax_ksk_2 (M : Interp D) : Prop :=
  (¬ (∃ x t : D,
     ((M.instanceOf x (M.u .quality) t) ∧ (M.instanceOf x (M.u .realizableEntity) t))))

/-- [fxd-1] `universal-declaration.cl`: "disposition is subclass of realizable-entity [fxd-1]" -/
def ax_fxd_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .disposition) t) →
     (M.instanceOf x (M.u .realizableEntity) t)))

/-- [les-1] `universal-declaration.cl`: "spatiotemporal-region is subclass of occurrent [les-1]" -/
def ax_les_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .spatiotemporalRegion) t) →
     (M.instanceOf x (M.u .occurrent) t)))

/-- [lal-1] `universal-declaration.cl`: "fiat-object-part is subclass of material-entity [lal-1]" -/
def ax_lal_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .fiatObjectPart) t) →
     (M.instanceOf x (M.u .materialEntity) t)))

/-- [fda-1] `universal-declaration.cl`: "object-aggregate is subclass of material-entity [fda-1]" -/
def ax_fda_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .objectAggregate) t) →
     (M.instanceOf x (M.u .materialEntity) t)))

/-- [bre-1] `universal-declaration.cl`: "spatial-region is subclass of immaterial-entity [bre-1]" -/
def ax_bre_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .spatialRegion) t) →
     (M.instanceOf x (M.u .immaterialEntity) t)))

/-- [wyq-1] `universal-declaration.cl`: "independent-continuant is subclass of continuant [wyq-1]" -/
def ax_wyq_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .independentContinuant) t) →
     (M.instanceOf x (M.u .continuant) t)))

/-- [dhy-1] `universal-declaration.cl`: "fiat-line is subclass of continuant-fiat-boundary [dhy-1]" -/
def ax_dhy_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .fiatLine) t) →
     (M.instanceOf x (M.u .continuantFiatBoundary) t)))

/-- [xlm-1] `universal-declaration.cl`: "fiat-point is subclass of continuant-fiat-boundary [xlm-1]" -/
def ax_xlm_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .fiatPoint) t) →
     (M.instanceOf x (M.u .continuantFiatBoundary) t)))

/-- [sij-2] `universal-declaration.cl`: "material-entity, immaterial-entity are mutually disjoint [sij-2]" -/
def ax_sij_2 (M : Interp D) : Prop :=
  (¬ (∃ x t : D,
     ((M.instanceOf x (M.u .materialEntity) t) ∧ (M.instanceOf x (M.u .immaterialEntity) t))))

/-- [kfj-1] `universal-declaration.cl`: "fiat-surface is subclass of continuant-fiat-boundary [kfj-1]" -/
def ax_kfj_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .fiatSurface) t) →
     (M.instanceOf x (M.u .continuantFiatBoundary) t)))

/-- [faf-1] `universal-declaration.cl`: "material-entity is subclass of independent-continuant [faf-1]" -/
def ax_faf_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .materialEntity) t) →
     (M.instanceOf x (M.u .independentContinuant) t)))

/-- [bzp-1] `universal-declaration.cl`: "immaterial-entity is subclass of independent-continuant [bzp-1]" -/
def ax_bzp_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .immaterialEntity) t) →
     (M.instanceOf x (M.u .independentContinuant) t)))

/-- [nbm-1] `universal-declaration.cl`: "quality is subclass of specifically-dependent-continuant [nbm-1]" -/
def ax_nbm_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .quality) t) →
     (M.instanceOf x (M.u .specificallyDependentContinuant) t)))

/-- [tgs-1] `universal-declaration.cl`: "continuant-fiat-boundary is subclass of immaterial-entity [tgs-1]" -/
def ax_tgs_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .continuantFiatBoundary) t) →
     (M.instanceOf x (M.u .immaterialEntity) t)))

/-- [zyw-1] `universal-declaration.cl`: "generically-dependent-continuant is subclass of continuant [zyw-1]" -/
def ax_zyw_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .genericallyDependentContinuant) t) →
     (M.instanceOf x (M.u .continuant) t)))

/-- [dhv-1] `universal-declaration.cl`: "specifically-dependent-continuant is subclass of continuant [dhv-1]" -/
def ax_dhv_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .specificallyDependentContinuant) t) →
     (M.instanceOf x (M.u .continuant) t)))

/-- [fzn-1] `universal-declaration.cl`: "one-dimensional-spatial-region is subclass of spatial-region [fzn-1]" -/
def ax_fzn_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .oneDimensionalSpatialRegion) t) →
     (M.instanceOf x (M.u .spatialRegion) t)))

/-- [abo-1] `universal-declaration.cl`: "two-dimensional-spatial-region is subclass of spatial-region [abo-1]" -/
def ax_abo_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .twoDimensionalSpatialRegion) t) →
     (M.instanceOf x (M.u .spatialRegion) t)))

/-- [abh-1] `universal-declaration.cl`: "zero-dimensional-spatial-region is subclass of spatial-region [abh-1]" -/
def ax_abh_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t) →
     (M.instanceOf x (M.u .spatialRegion) t)))

/-- [fpd-1] `universal-declaration.cl`: "one-dimensional-temporal-region is subclass of temporal-region [fpd-1]" -/
def ax_fpd_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .oneDimensionalTemporalRegion) t) →
     (M.instanceOf x (M.u .temporalRegion) t)))

/-- [apt-1] `universal-declaration.cl`: "three-dimensional-spatial-region is subclass of spatial-region [apt-1]" -/
def ax_apt_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .threeDimensionalSpatialRegion) t) →
     (M.instanceOf x (M.u .spatialRegion) t)))

/-- [pvu-1] `universal-declaration.cl`: "zero-dimensional-temporal-region is subclass of temporal-region [pvu-1]" -/
def ax_pvu_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .zeroDimensionalTemporalRegion) t) →
     (M.instanceOf x (M.u .temporalRegion) t)))

/-- [bjp-1] `universal-declaration.cl`: "temporal-instant is subclass of zero-dimensional-temporal-region [bjp-1]" -/
def ax_bjp_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .temporalInstant) t) →
     (M.instanceOf x (M.u .zeroDimensionalTemporalRegion) t)))

/-- [fye-1] `universal-declaration.cl`: "temporal-interval is subclass of one-dimensional-temporal-region [fye-1]" -/
def ax_fye_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .temporalInterval) t) →
     (M.instanceOf x (M.u .oneDimensionalTemporalRegion) t)))

/-- [vgn-1] `universal-declaration.cl`: "Entity is either universal or particular, so not all are instantiated. Instead make a predicate 'entity' analogous to particular universal [vgn-1]" -/
def ax_vgn_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       ((M.instanceOf x (M.u .continuant) t) ∨ (M.instanceOf x (M.u .occurrent) t))) →
     (M.entity x)))

/-- [qix-1] `universal-declaration.cl`: "realizable-entity is subclass of specifically-dependent-continuant [qix-1]" -/
def ax_qix_1 (M : Interp D) : Prop :=
  (∀ t x : D,
    ((M.instanceOf x (M.u .realizableEntity) t) →
     (M.instanceOf x (M.u .specificallyDependentContinuant) t)))

/-- [hxo-1] `universal-declaration.cl`: "If something is a role at any time then as long as it exists it is a role. [hxo-1]" -/
def ax_hxo_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .role) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .role) t)))))

/-- [txn-1] `universal-declaration.cl`: "If something is a site at any time then as long as it exists it is a site. [txn-1]" -/
def ax_txn_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .site) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .site) t)))))

/-- [zkj-2] `universal-declaration.cl`: "one-dimensional-temporal-region, zero-dimensional-temporal-region are mutually disjoint [zkj-2]" -/
def ax_zkj_2 (M : Interp D) : Prop :=
  (¬ (∃ x t : D,
     ((M.instanceOf x (M.u .oneDimensionalTemporalRegion) t) ∧ (M.instanceOf x (M.u .zeroDimensionalTemporalRegion) t))))

/-- [jdo-1] `universal-declaration.cl`: "If something is a quality at any time then as long as it exists it is a quality. [jdo-1]" -/
def ax_jdo_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .quality) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .quality) t)))))

/-- [hww-1] `universal-declaration.cl`: "If something is a function at any time then as long as it exists it is a function. [hww-1]" -/
def ax_hww_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .function) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .function) t)))))

/-- [ylr-1] `universal-declaration.cl`: "If something is a fiat-line at any time then as long as it exists it is a fiat-line. [ylr-1]" -/
def ax_ylr_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .fiatLine) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .fiatLine) t)))))

/-- [ghs-1] `universal-declaration.cl`: "If something is a continuant at any time then as long as it exists it is a continuant. [ghs-1]" -/
def ax_ghs_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .continuant) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .continuant) t)))))

/-- [cqf-1] `universal-declaration.cl`: "If something is a fiat-point at any time then as long as it exists it is a fiat-point. [cqf-1]" -/
def ax_cqf_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .fiatPoint) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .fiatPoint) t)))))

/-- [ijx-1] `universal-declaration.cl`: "If something is a disposition at any time then as long as it exists it is a disposition. [ijx-1]" -/
def ax_ijx_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .disposition) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .disposition) t)))))

/-- [dyv-1] `universal-declaration.cl`: "If something is a fiat-surface at any time then as long as it exists it is a fiat-surface. [dyv-1]" -/
def ax_dyv_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .fiatSurface) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .fiatSurface) t)))))

/-- [thk-1] `universal-declaration.cl`: "If something is a spatial-region at any time then as long as it exists it is a spatial-region. [thk-1]" -/
def ax_thk_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .spatialRegion) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .spatialRegion) t)))))

/-- [opd-1] `universal-declaration.cl`: "If something is a material-entity at any time then as long as it exists it is a material-entity. [opd-1]" -/
def ax_opd_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .materialEntity) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .materialEntity) t)))))

/-- [ayr-2] `universal-declaration.cl`: "No occurrent changes type during its existence [ayr-2]" -/
def ax_ayr_2 (M : Interp D) : Prop :=
  (∀ o «u» t1 t2 : D,
    (((M.instanceOf o (M.u .occurrent) t1) ∧ (M.instanceOf o «u» t2)) →
     ((M.instanceOf o (M.u .occurrent) t2) ∧ (M.instanceOf o «u» t1))))

/-- [nlc-1] `universal-declaration.cl`: "If something is a immaterial-entity at any time then as long as it exists it is a immaterial-entity. [nlc-1]" -/
def ax_nlc_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .immaterialEntity) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .immaterialEntity) t)))))

/-- [gsg-1] `universal-declaration.cl`: "If something is a realizable-entity at any time then as long as it exists it is a realizable-entity. [gsg-1]" -/
def ax_gsg_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .realizableEntity) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .realizableEntity) t)))))

/-- [jyh-1] `universal-declaration.cl`: "If something is a relational-quality at any time then as long as it exists it is a relational-quality. [jyh-1]" -/
def ax_jyh_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .relationalQuality) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .relationalQuality) t)))))

/-- [otk-1] `universal-declaration.cl`: "If something is a independent-continuant at any time then as long as it exists it is a independent-continuant. [otk-1]" -/
def ax_otk_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .independentContinuant) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .independentContinuant) t)))))

/-- [yuh-1] `universal-declaration.cl`: "If something is a continuant-fiat-boundary at any time then as long as it exists it is a continuant-fiat-boundary. [yuh-1]" -/
def ax_yuh_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .continuantFiatBoundary) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .continuantFiatBoundary) t)))))

/-- [bld-1] `universal-declaration.cl`: "If something is a one-dimensional-spatial-region at any time then as long as it exists it is a one-dimensional-spatial-region. [bld-1]" -/
def ax_bld_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .oneDimensionalSpatialRegion) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .oneDimensionalSpatialRegion) t)))))

/-- [uld-1] `universal-declaration.cl`: "If something is a two-dimensional-spatial-region at any time then as long as it exists it is a two-dimensional-spatial-region. [uld-1]" -/
def ax_uld_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .twoDimensionalSpatialRegion) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .twoDimensionalSpatialRegion) t)))))

/-- [vsa-1] `universal-declaration.cl`: "If something is a zero-dimensional-spatial-region at any time then as long as it exists it is a zero-dimensional-spatial-region. [vsa-1]" -/
def ax_vsa_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t)))))

/-- [iup-1] `universal-declaration.cl`: "If something is a generically-dependent-continuant at any time then as long as it exists it is a generically-dependent-continuant. [iup-1]" -/
def ax_iup_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .genericallyDependentContinuant) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .genericallyDependentContinuant) t)))))

/-- [qpr-1] `universal-declaration.cl`: "If something is a three-dimensional-spatial-region at any time then as long as it exists it is a three-dimensional-spatial-region. [qpr-1]" -/
def ax_qpr_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .threeDimensionalSpatialRegion) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .threeDimensionalSpatialRegion) t)))))

/-- [hke-1] `universal-declaration.cl`: "If something is a specifically-dependent-continuant at any time then as long as it exists it is a specifically-dependent-continuant. [hke-1]" -/
def ax_hke_1 (M : Interp D) : Prop :=
  (∀ x : D,
    ((∃ t : D,
       (M.instanceOf x (M.u .specificallyDependentContinuant) t)) →
     (∀ t : D,
       ((M.existsAt x t) →
        (M.instanceOf x (M.u .specificallyDependentContinuant) t)))))

/-- [sjf-1] `universal-declaration.cl`: "fiat-surface, fiat-line, fiat-point are mutually disjoint [sjf-1]" -/
def ax_sjf_1 (M : Interp D) : Prop :=
  ((¬ (∃ x t : D,
      ((M.instanceOf x (M.u .fiatSurface) t) ∧ (M.instanceOf x (M.u .fiatLine) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .fiatSurface) t) ∧ (M.instanceOf x (M.u .fiatPoint) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .fiatLine) t) ∧ (M.instanceOf x (M.u .fiatPoint) t)))))

/-- [twc-1] `universal-declaration.cl`: "site, spatial-region, continuant-fiat-boundary are mutually disjoint [twc-1]" -/
def ax_twc_1 (M : Interp D) : Prop :=
  ((¬ (∃ x t : D,
      ((M.instanceOf x (M.u .site) t) ∧ (M.instanceOf x (M.u .spatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .site) t) ∧ (M.instanceOf x (M.u .continuantFiatBoundary) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .spatialRegion) t) ∧ (M.instanceOf x (M.u .continuantFiatBoundary) t)))))

/-- [cig-1] `universal-declaration.cl`: "specifically-dependent-continuant, independent-continuant, generically-dependent-continuant are mutually disjoint [cig-1]" -/
def ax_cig_1 (M : Interp D) : Prop :=
  ((¬ (∃ x t : D,
      ((M.instanceOf x (M.u .specificallyDependentContinuant) t) ∧ (M.instanceOf x (M.u .independentContinuant) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .specificallyDependentContinuant) t) ∧ (M.instanceOf x (M.u .genericallyDependentContinuant) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .independentContinuant) t) ∧ (M.instanceOf x (M.u .genericallyDependentContinuant) t)))))

/-- [mem-1] `universal-declaration.cl`: "process, spatiotemporal-region, process-boundary, temporal-region are mutually disjoint [mem-1]" -/
def ax_mem_1 (M : Interp D) : Prop :=
  ((¬ (∃ x t : D,
      ((M.instanceOf x (M.u .process) t) ∧ (M.instanceOf x (M.u .spatiotemporalRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .process) t) ∧ (M.instanceOf x (M.u .processBoundary) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .process) t) ∧ (M.instanceOf x (M.u .temporalRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .spatiotemporalRegion) t) ∧ (M.instanceOf x (M.u .processBoundary) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .spatiotemporalRegion) t) ∧ (M.instanceOf x (M.u .temporalRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .processBoundary) t) ∧ (M.instanceOf x (M.u .temporalRegion) t)))))

/-- The 595 pairs of constants of [xtf-1], in file order. -/
def xtf_1_pairs : List (Universal × Universal) :=
  [(.continuant, .materialEntity), (.continuant, .object), (.continuant, .fiatObjectPart),
   (.continuant, .objectAggregate), (.continuant, .site), (.continuant, .immaterialEntity),
   (.continuant, .continuantFiatBoundary), (.continuant, .fiatSurface), (.continuant, .fiatLine),
   (.continuant, .fiatPoint), (.continuant, .spatialRegion), (.continuant, .threeDimensionalSpatialRegion),
   (.continuant, .twoDimensionalSpatialRegion), (.continuant, .oneDimensionalSpatialRegion), (.continuant, .zeroDimensionalSpatialRegion),
   (.continuant, .independentContinuant), (.continuant, .genericallyDependentContinuant), (.continuant, .specificallyDependentContinuant),
   (.continuant, .quality), (.continuant, .relationalQuality), (.continuant, .function),
   (.continuant, .disposition), (.continuant, .realizableEntity), (.continuant, .role),
   (.continuant, .occurrent), (.continuant, .process), (.continuant, .processBoundary),
   (.continuant, .temporalRegion), (.continuant, .zeroDimensionalTemporalRegion), (.continuant, .temporalInstant),
   (.continuant, .oneDimensionalTemporalRegion), (.continuant, .temporalInterval), (.continuant, .history),
   (.continuant, .spatiotemporalRegion), (.materialEntity, .object), (.materialEntity, .fiatObjectPart),
   (.materialEntity, .objectAggregate), (.materialEntity, .site), (.materialEntity, .immaterialEntity),
   (.materialEntity, .continuantFiatBoundary), (.materialEntity, .fiatSurface), (.materialEntity, .fiatLine),
   (.materialEntity, .fiatPoint), (.materialEntity, .spatialRegion), (.materialEntity, .threeDimensionalSpatialRegion),
   (.materialEntity, .twoDimensionalSpatialRegion), (.materialEntity, .oneDimensionalSpatialRegion), (.materialEntity, .zeroDimensionalSpatialRegion),
   (.materialEntity, .independentContinuant), (.materialEntity, .genericallyDependentContinuant), (.materialEntity, .specificallyDependentContinuant),
   (.materialEntity, .quality), (.materialEntity, .relationalQuality), (.materialEntity, .function),
   (.materialEntity, .disposition), (.materialEntity, .realizableEntity), (.materialEntity, .role),
   (.materialEntity, .occurrent), (.materialEntity, .process), (.materialEntity, .processBoundary),
   (.materialEntity, .temporalRegion), (.materialEntity, .zeroDimensionalTemporalRegion), (.materialEntity, .temporalInstant),
   (.materialEntity, .oneDimensionalTemporalRegion), (.materialEntity, .temporalInterval), (.materialEntity, .history),
   (.materialEntity, .spatiotemporalRegion), (.object, .fiatObjectPart), (.object, .objectAggregate),
   (.object, .site), (.object, .immaterialEntity), (.object, .continuantFiatBoundary),
   (.object, .fiatSurface), (.object, .fiatLine), (.object, .fiatPoint),
   (.object, .spatialRegion), (.object, .threeDimensionalSpatialRegion), (.object, .twoDimensionalSpatialRegion),
   (.object, .oneDimensionalSpatialRegion), (.object, .zeroDimensionalSpatialRegion), (.object, .independentContinuant),
   (.object, .genericallyDependentContinuant), (.object, .specificallyDependentContinuant), (.object, .quality),
   (.object, .relationalQuality), (.object, .function), (.object, .disposition),
   (.object, .realizableEntity), (.object, .role), (.object, .occurrent),
   (.object, .process), (.object, .processBoundary), (.object, .temporalRegion),
   (.object, .zeroDimensionalTemporalRegion), (.object, .temporalInstant), (.object, .oneDimensionalTemporalRegion),
   (.object, .temporalInterval), (.object, .history), (.object, .spatiotemporalRegion),
   (.fiatObjectPart, .objectAggregate), (.fiatObjectPart, .site), (.fiatObjectPart, .immaterialEntity),
   (.fiatObjectPart, .continuantFiatBoundary), (.fiatObjectPart, .fiatSurface), (.fiatObjectPart, .fiatLine),
   (.fiatObjectPart, .fiatPoint), (.fiatObjectPart, .spatialRegion), (.fiatObjectPart, .threeDimensionalSpatialRegion),
   (.fiatObjectPart, .twoDimensionalSpatialRegion), (.fiatObjectPart, .oneDimensionalSpatialRegion), (.fiatObjectPart, .zeroDimensionalSpatialRegion),
   (.fiatObjectPart, .independentContinuant), (.fiatObjectPart, .genericallyDependentContinuant), (.fiatObjectPart, .specificallyDependentContinuant),
   (.fiatObjectPart, .quality), (.fiatObjectPart, .relationalQuality), (.fiatObjectPart, .function),
   (.fiatObjectPart, .disposition), (.fiatObjectPart, .realizableEntity), (.fiatObjectPart, .role),
   (.fiatObjectPart, .occurrent), (.fiatObjectPart, .process), (.fiatObjectPart, .processBoundary),
   (.fiatObjectPart, .temporalRegion), (.fiatObjectPart, .zeroDimensionalTemporalRegion), (.fiatObjectPart, .temporalInstant),
   (.fiatObjectPart, .oneDimensionalTemporalRegion), (.fiatObjectPart, .temporalInterval), (.fiatObjectPart, .history),
   (.fiatObjectPart, .spatiotemporalRegion), (.objectAggregate, .site), (.objectAggregate, .immaterialEntity),
   (.objectAggregate, .continuantFiatBoundary), (.objectAggregate, .fiatSurface), (.objectAggregate, .fiatLine),
   (.objectAggregate, .fiatPoint), (.objectAggregate, .spatialRegion), (.objectAggregate, .threeDimensionalSpatialRegion),
   (.objectAggregate, .twoDimensionalSpatialRegion), (.objectAggregate, .oneDimensionalSpatialRegion), (.objectAggregate, .zeroDimensionalSpatialRegion),
   (.objectAggregate, .independentContinuant), (.objectAggregate, .genericallyDependentContinuant), (.objectAggregate, .specificallyDependentContinuant),
   (.objectAggregate, .quality), (.objectAggregate, .relationalQuality), (.objectAggregate, .function),
   (.objectAggregate, .disposition), (.objectAggregate, .realizableEntity), (.objectAggregate, .role),
   (.objectAggregate, .occurrent), (.objectAggregate, .process), (.objectAggregate, .processBoundary),
   (.objectAggregate, .temporalRegion), (.objectAggregate, .zeroDimensionalTemporalRegion), (.objectAggregate, .temporalInstant),
   (.objectAggregate, .oneDimensionalTemporalRegion), (.objectAggregate, .temporalInterval), (.objectAggregate, .history),
   (.objectAggregate, .spatiotemporalRegion), (.site, .immaterialEntity), (.site, .continuantFiatBoundary),
   (.site, .fiatSurface), (.site, .fiatLine), (.site, .fiatPoint),
   (.site, .spatialRegion), (.site, .threeDimensionalSpatialRegion), (.site, .twoDimensionalSpatialRegion),
   (.site, .oneDimensionalSpatialRegion), (.site, .zeroDimensionalSpatialRegion), (.site, .independentContinuant),
   (.site, .genericallyDependentContinuant), (.site, .specificallyDependentContinuant), (.site, .quality),
   (.site, .relationalQuality), (.site, .function), (.site, .disposition),
   (.site, .realizableEntity), (.site, .role), (.site, .occurrent),
   (.site, .process), (.site, .processBoundary), (.site, .temporalRegion),
   (.site, .zeroDimensionalTemporalRegion), (.site, .temporalInstant), (.site, .oneDimensionalTemporalRegion),
   (.site, .temporalInterval), (.site, .history), (.site, .spatiotemporalRegion),
   (.immaterialEntity, .continuantFiatBoundary), (.immaterialEntity, .fiatSurface), (.immaterialEntity, .fiatLine),
   (.immaterialEntity, .fiatPoint), (.immaterialEntity, .spatialRegion), (.immaterialEntity, .threeDimensionalSpatialRegion),
   (.immaterialEntity, .twoDimensionalSpatialRegion), (.immaterialEntity, .oneDimensionalSpatialRegion), (.immaterialEntity, .zeroDimensionalSpatialRegion),
   (.immaterialEntity, .independentContinuant), (.immaterialEntity, .genericallyDependentContinuant), (.immaterialEntity, .specificallyDependentContinuant),
   (.immaterialEntity, .quality), (.immaterialEntity, .relationalQuality), (.immaterialEntity, .function),
   (.immaterialEntity, .disposition), (.immaterialEntity, .realizableEntity), (.immaterialEntity, .role),
   (.immaterialEntity, .occurrent), (.immaterialEntity, .process), (.immaterialEntity, .processBoundary),
   (.immaterialEntity, .temporalRegion), (.immaterialEntity, .zeroDimensionalTemporalRegion), (.immaterialEntity, .temporalInstant),
   (.immaterialEntity, .oneDimensionalTemporalRegion), (.immaterialEntity, .temporalInterval), (.immaterialEntity, .history),
   (.immaterialEntity, .spatiotemporalRegion), (.continuantFiatBoundary, .fiatSurface), (.continuantFiatBoundary, .fiatLine),
   (.continuantFiatBoundary, .fiatPoint), (.continuantFiatBoundary, .spatialRegion), (.continuantFiatBoundary, .threeDimensionalSpatialRegion),
   (.continuantFiatBoundary, .twoDimensionalSpatialRegion), (.continuantFiatBoundary, .oneDimensionalSpatialRegion), (.continuantFiatBoundary, .zeroDimensionalSpatialRegion),
   (.continuantFiatBoundary, .independentContinuant), (.continuantFiatBoundary, .genericallyDependentContinuant), (.continuantFiatBoundary, .specificallyDependentContinuant),
   (.continuantFiatBoundary, .quality), (.continuantFiatBoundary, .relationalQuality), (.continuantFiatBoundary, .function),
   (.continuantFiatBoundary, .disposition), (.continuantFiatBoundary, .realizableEntity), (.continuantFiatBoundary, .role),
   (.continuantFiatBoundary, .occurrent), (.continuantFiatBoundary, .process), (.continuantFiatBoundary, .processBoundary),
   (.continuantFiatBoundary, .temporalRegion), (.continuantFiatBoundary, .zeroDimensionalTemporalRegion), (.continuantFiatBoundary, .temporalInstant),
   (.continuantFiatBoundary, .oneDimensionalTemporalRegion), (.continuantFiatBoundary, .temporalInterval), (.continuantFiatBoundary, .history),
   (.continuantFiatBoundary, .spatiotemporalRegion), (.fiatSurface, .fiatLine), (.fiatSurface, .fiatPoint),
   (.fiatSurface, .spatialRegion), (.fiatSurface, .threeDimensionalSpatialRegion), (.fiatSurface, .twoDimensionalSpatialRegion),
   (.fiatSurface, .oneDimensionalSpatialRegion), (.fiatSurface, .zeroDimensionalSpatialRegion), (.fiatSurface, .independentContinuant),
   (.fiatSurface, .genericallyDependentContinuant), (.fiatSurface, .specificallyDependentContinuant), (.fiatSurface, .quality),
   (.fiatSurface, .relationalQuality), (.fiatSurface, .function), (.fiatSurface, .disposition),
   (.fiatSurface, .realizableEntity), (.fiatSurface, .role), (.fiatSurface, .occurrent),
   (.fiatSurface, .process), (.fiatSurface, .processBoundary), (.fiatSurface, .temporalRegion),
   (.fiatSurface, .zeroDimensionalTemporalRegion), (.fiatSurface, .temporalInstant), (.fiatSurface, .oneDimensionalTemporalRegion),
   (.fiatSurface, .temporalInterval), (.fiatSurface, .history), (.fiatSurface, .spatiotemporalRegion),
   (.fiatLine, .fiatPoint), (.fiatLine, .spatialRegion), (.fiatLine, .threeDimensionalSpatialRegion),
   (.fiatLine, .twoDimensionalSpatialRegion), (.fiatLine, .oneDimensionalSpatialRegion), (.fiatLine, .zeroDimensionalSpatialRegion),
   (.fiatLine, .independentContinuant), (.fiatLine, .genericallyDependentContinuant), (.fiatLine, .specificallyDependentContinuant),
   (.fiatLine, .quality), (.fiatLine, .relationalQuality), (.fiatLine, .function),
   (.fiatLine, .disposition), (.fiatLine, .realizableEntity), (.fiatLine, .role),
   (.fiatLine, .occurrent), (.fiatLine, .process), (.fiatLine, .processBoundary),
   (.fiatLine, .temporalRegion), (.fiatLine, .zeroDimensionalTemporalRegion), (.fiatLine, .temporalInstant),
   (.fiatLine, .oneDimensionalTemporalRegion), (.fiatLine, .temporalInterval), (.fiatLine, .history),
   (.fiatLine, .spatiotemporalRegion), (.fiatPoint, .spatialRegion), (.fiatPoint, .threeDimensionalSpatialRegion),
   (.fiatPoint, .twoDimensionalSpatialRegion), (.fiatPoint, .oneDimensionalSpatialRegion), (.fiatPoint, .zeroDimensionalSpatialRegion),
   (.fiatPoint, .independentContinuant), (.fiatPoint, .genericallyDependentContinuant), (.fiatPoint, .specificallyDependentContinuant),
   (.fiatPoint, .quality), (.fiatPoint, .relationalQuality), (.fiatPoint, .function),
   (.fiatPoint, .disposition), (.fiatPoint, .realizableEntity), (.fiatPoint, .role),
   (.fiatPoint, .occurrent), (.fiatPoint, .process), (.fiatPoint, .processBoundary),
   (.fiatPoint, .temporalRegion), (.fiatPoint, .zeroDimensionalTemporalRegion), (.fiatPoint, .temporalInstant),
   (.fiatPoint, .oneDimensionalTemporalRegion), (.fiatPoint, .temporalInterval), (.fiatPoint, .history),
   (.fiatPoint, .spatiotemporalRegion), (.spatialRegion, .threeDimensionalSpatialRegion), (.spatialRegion, .twoDimensionalSpatialRegion),
   (.spatialRegion, .oneDimensionalSpatialRegion), (.spatialRegion, .zeroDimensionalSpatialRegion), (.spatialRegion, .independentContinuant),
   (.spatialRegion, .genericallyDependentContinuant), (.spatialRegion, .specificallyDependentContinuant), (.spatialRegion, .quality),
   (.spatialRegion, .relationalQuality), (.spatialRegion, .function), (.spatialRegion, .disposition),
   (.spatialRegion, .realizableEntity), (.spatialRegion, .role), (.spatialRegion, .occurrent),
   (.spatialRegion, .process), (.spatialRegion, .processBoundary), (.spatialRegion, .temporalRegion),
   (.spatialRegion, .zeroDimensionalTemporalRegion), (.spatialRegion, .temporalInstant), (.spatialRegion, .oneDimensionalTemporalRegion),
   (.spatialRegion, .temporalInterval), (.spatialRegion, .history), (.spatialRegion, .spatiotemporalRegion),
   (.threeDimensionalSpatialRegion, .twoDimensionalSpatialRegion), (.threeDimensionalSpatialRegion, .oneDimensionalSpatialRegion), (.threeDimensionalSpatialRegion, .zeroDimensionalSpatialRegion),
   (.threeDimensionalSpatialRegion, .independentContinuant), (.threeDimensionalSpatialRegion, .genericallyDependentContinuant), (.threeDimensionalSpatialRegion, .specificallyDependentContinuant),
   (.threeDimensionalSpatialRegion, .quality), (.threeDimensionalSpatialRegion, .relationalQuality), (.threeDimensionalSpatialRegion, .function),
   (.threeDimensionalSpatialRegion, .disposition), (.threeDimensionalSpatialRegion, .realizableEntity), (.threeDimensionalSpatialRegion, .role),
   (.threeDimensionalSpatialRegion, .occurrent), (.threeDimensionalSpatialRegion, .process), (.threeDimensionalSpatialRegion, .processBoundary),
   (.threeDimensionalSpatialRegion, .temporalRegion), (.threeDimensionalSpatialRegion, .zeroDimensionalTemporalRegion), (.threeDimensionalSpatialRegion, .temporalInstant),
   (.threeDimensionalSpatialRegion, .oneDimensionalTemporalRegion), (.threeDimensionalSpatialRegion, .temporalInterval), (.threeDimensionalSpatialRegion, .history),
   (.threeDimensionalSpatialRegion, .spatiotemporalRegion), (.twoDimensionalSpatialRegion, .oneDimensionalSpatialRegion), (.twoDimensionalSpatialRegion, .zeroDimensionalSpatialRegion),
   (.twoDimensionalSpatialRegion, .independentContinuant), (.twoDimensionalSpatialRegion, .genericallyDependentContinuant), (.twoDimensionalSpatialRegion, .specificallyDependentContinuant),
   (.twoDimensionalSpatialRegion, .quality), (.twoDimensionalSpatialRegion, .relationalQuality), (.twoDimensionalSpatialRegion, .function),
   (.twoDimensionalSpatialRegion, .disposition), (.twoDimensionalSpatialRegion, .realizableEntity), (.twoDimensionalSpatialRegion, .role),
   (.twoDimensionalSpatialRegion, .occurrent), (.twoDimensionalSpatialRegion, .process), (.twoDimensionalSpatialRegion, .processBoundary),
   (.twoDimensionalSpatialRegion, .temporalRegion), (.twoDimensionalSpatialRegion, .zeroDimensionalTemporalRegion), (.twoDimensionalSpatialRegion, .temporalInstant),
   (.twoDimensionalSpatialRegion, .oneDimensionalTemporalRegion), (.twoDimensionalSpatialRegion, .temporalInterval), (.twoDimensionalSpatialRegion, .history),
   (.twoDimensionalSpatialRegion, .spatiotemporalRegion), (.oneDimensionalSpatialRegion, .zeroDimensionalSpatialRegion), (.oneDimensionalSpatialRegion, .independentContinuant),
   (.oneDimensionalSpatialRegion, .genericallyDependentContinuant), (.oneDimensionalSpatialRegion, .specificallyDependentContinuant), (.oneDimensionalSpatialRegion, .quality),
   (.oneDimensionalSpatialRegion, .relationalQuality), (.oneDimensionalSpatialRegion, .function), (.oneDimensionalSpatialRegion, .disposition),
   (.oneDimensionalSpatialRegion, .realizableEntity), (.oneDimensionalSpatialRegion, .role), (.oneDimensionalSpatialRegion, .occurrent),
   (.oneDimensionalSpatialRegion, .process), (.oneDimensionalSpatialRegion, .processBoundary), (.oneDimensionalSpatialRegion, .temporalRegion),
   (.oneDimensionalSpatialRegion, .zeroDimensionalTemporalRegion), (.oneDimensionalSpatialRegion, .temporalInstant), (.oneDimensionalSpatialRegion, .oneDimensionalTemporalRegion),
   (.oneDimensionalSpatialRegion, .temporalInterval), (.oneDimensionalSpatialRegion, .history), (.oneDimensionalSpatialRegion, .spatiotemporalRegion),
   (.zeroDimensionalSpatialRegion, .independentContinuant), (.zeroDimensionalSpatialRegion, .genericallyDependentContinuant), (.zeroDimensionalSpatialRegion, .specificallyDependentContinuant),
   (.zeroDimensionalSpatialRegion, .quality), (.zeroDimensionalSpatialRegion, .relationalQuality), (.zeroDimensionalSpatialRegion, .function),
   (.zeroDimensionalSpatialRegion, .disposition), (.zeroDimensionalSpatialRegion, .realizableEntity), (.zeroDimensionalSpatialRegion, .role),
   (.zeroDimensionalSpatialRegion, .occurrent), (.zeroDimensionalSpatialRegion, .process), (.zeroDimensionalSpatialRegion, .processBoundary),
   (.zeroDimensionalSpatialRegion, .temporalRegion), (.zeroDimensionalSpatialRegion, .zeroDimensionalTemporalRegion), (.zeroDimensionalSpatialRegion, .temporalInstant),
   (.zeroDimensionalSpatialRegion, .oneDimensionalTemporalRegion), (.zeroDimensionalSpatialRegion, .temporalInterval), (.zeroDimensionalSpatialRegion, .history),
   (.zeroDimensionalSpatialRegion, .spatiotemporalRegion), (.independentContinuant, .genericallyDependentContinuant), (.independentContinuant, .specificallyDependentContinuant),
   (.independentContinuant, .quality), (.independentContinuant, .relationalQuality), (.independentContinuant, .function),
   (.independentContinuant, .disposition), (.independentContinuant, .realizableEntity), (.independentContinuant, .role),
   (.independentContinuant, .occurrent), (.independentContinuant, .process), (.independentContinuant, .processBoundary),
   (.independentContinuant, .temporalRegion), (.independentContinuant, .zeroDimensionalTemporalRegion), (.independentContinuant, .temporalInstant),
   (.independentContinuant, .oneDimensionalTemporalRegion), (.independentContinuant, .temporalInterval), (.independentContinuant, .history),
   (.independentContinuant, .spatiotemporalRegion), (.genericallyDependentContinuant, .specificallyDependentContinuant), (.genericallyDependentContinuant, .quality),
   (.genericallyDependentContinuant, .relationalQuality), (.genericallyDependentContinuant, .function), (.genericallyDependentContinuant, .disposition),
   (.genericallyDependentContinuant, .realizableEntity), (.genericallyDependentContinuant, .role), (.genericallyDependentContinuant, .occurrent),
   (.genericallyDependentContinuant, .process), (.genericallyDependentContinuant, .processBoundary), (.genericallyDependentContinuant, .temporalRegion),
   (.genericallyDependentContinuant, .zeroDimensionalTemporalRegion), (.genericallyDependentContinuant, .temporalInstant), (.genericallyDependentContinuant, .oneDimensionalTemporalRegion),
   (.genericallyDependentContinuant, .temporalInterval), (.genericallyDependentContinuant, .history), (.genericallyDependentContinuant, .spatiotemporalRegion),
   (.specificallyDependentContinuant, .quality), (.specificallyDependentContinuant, .relationalQuality), (.specificallyDependentContinuant, .function),
   (.specificallyDependentContinuant, .disposition), (.specificallyDependentContinuant, .realizableEntity), (.specificallyDependentContinuant, .role),
   (.specificallyDependentContinuant, .occurrent), (.specificallyDependentContinuant, .process), (.specificallyDependentContinuant, .processBoundary),
   (.specificallyDependentContinuant, .temporalRegion), (.specificallyDependentContinuant, .zeroDimensionalTemporalRegion), (.specificallyDependentContinuant, .temporalInstant),
   (.specificallyDependentContinuant, .oneDimensionalTemporalRegion), (.specificallyDependentContinuant, .temporalInterval), (.specificallyDependentContinuant, .history),
   (.specificallyDependentContinuant, .spatiotemporalRegion), (.quality, .relationalQuality), (.quality, .function),
   (.quality, .disposition), (.quality, .realizableEntity), (.quality, .role),
   (.quality, .occurrent), (.quality, .process), (.quality, .processBoundary),
   (.quality, .temporalRegion), (.quality, .zeroDimensionalTemporalRegion), (.quality, .temporalInstant),
   (.quality, .oneDimensionalTemporalRegion), (.quality, .temporalInterval), (.quality, .history),
   (.quality, .spatiotemporalRegion), (.relationalQuality, .function), (.relationalQuality, .disposition),
   (.relationalQuality, .realizableEntity), (.relationalQuality, .role), (.relationalQuality, .occurrent),
   (.relationalQuality, .process), (.relationalQuality, .processBoundary), (.relationalQuality, .temporalRegion),
   (.relationalQuality, .zeroDimensionalTemporalRegion), (.relationalQuality, .temporalInstant), (.relationalQuality, .oneDimensionalTemporalRegion),
   (.relationalQuality, .temporalInterval), (.relationalQuality, .history), (.relationalQuality, .spatiotemporalRegion),
   (.function, .disposition), (.function, .realizableEntity), (.function, .role),
   (.function, .occurrent), (.function, .process), (.function, .processBoundary),
   (.function, .temporalRegion), (.function, .zeroDimensionalTemporalRegion), (.function, .temporalInstant),
   (.function, .oneDimensionalTemporalRegion), (.function, .temporalInterval), (.function, .history),
   (.function, .spatiotemporalRegion), (.disposition, .realizableEntity), (.disposition, .role),
   (.disposition, .occurrent), (.disposition, .process), (.disposition, .processBoundary),
   (.disposition, .temporalRegion), (.disposition, .zeroDimensionalTemporalRegion), (.disposition, .temporalInstant),
   (.disposition, .oneDimensionalTemporalRegion), (.disposition, .temporalInterval), (.disposition, .history),
   (.disposition, .spatiotemporalRegion), (.realizableEntity, .role), (.realizableEntity, .occurrent),
   (.realizableEntity, .process), (.realizableEntity, .processBoundary), (.realizableEntity, .temporalRegion),
   (.realizableEntity, .zeroDimensionalTemporalRegion), (.realizableEntity, .temporalInstant), (.realizableEntity, .oneDimensionalTemporalRegion),
   (.realizableEntity, .temporalInterval), (.realizableEntity, .history), (.realizableEntity, .spatiotemporalRegion),
   (.role, .occurrent), (.role, .process), (.role, .processBoundary),
   (.role, .temporalRegion), (.role, .zeroDimensionalTemporalRegion), (.role, .temporalInstant),
   (.role, .oneDimensionalTemporalRegion), (.role, .temporalInterval), (.role, .history),
   (.role, .spatiotemporalRegion), (.occurrent, .process), (.occurrent, .processBoundary),
   (.occurrent, .temporalRegion), (.occurrent, .zeroDimensionalTemporalRegion), (.occurrent, .temporalInstant),
   (.occurrent, .oneDimensionalTemporalRegion), (.occurrent, .temporalInterval), (.occurrent, .history),
   (.occurrent, .spatiotemporalRegion), (.process, .processBoundary), (.process, .temporalRegion),
   (.process, .zeroDimensionalTemporalRegion), (.process, .temporalInstant), (.process, .oneDimensionalTemporalRegion),
   (.process, .temporalInterval), (.process, .history), (.process, .spatiotemporalRegion),
   (.processBoundary, .temporalRegion), (.processBoundary, .zeroDimensionalTemporalRegion), (.processBoundary, .temporalInstant),
   (.processBoundary, .oneDimensionalTemporalRegion), (.processBoundary, .temporalInterval), (.processBoundary, .history),
   (.processBoundary, .spatiotemporalRegion), (.temporalRegion, .zeroDimensionalTemporalRegion), (.temporalRegion, .temporalInstant),
   (.temporalRegion, .oneDimensionalTemporalRegion), (.temporalRegion, .temporalInterval), (.temporalRegion, .history),
   (.temporalRegion, .spatiotemporalRegion), (.zeroDimensionalTemporalRegion, .temporalInstant), (.zeroDimensionalTemporalRegion, .oneDimensionalTemporalRegion),
   (.zeroDimensionalTemporalRegion, .temporalInterval), (.zeroDimensionalTemporalRegion, .history), (.zeroDimensionalTemporalRegion, .spatiotemporalRegion),
   (.temporalInstant, .oneDimensionalTemporalRegion), (.temporalInstant, .temporalInterval), (.temporalInstant, .history),
   (.temporalInstant, .spatiotemporalRegion), (.oneDimensionalTemporalRegion, .temporalInterval), (.oneDimensionalTemporalRegion, .history),
   (.oneDimensionalTemporalRegion, .spatiotemporalRegion), (.temporalInterval, .history), (.temporalInterval, .spatiotemporalRegion),
   (.history, .spatiotemporalRegion)]

/-- [xtf-1] `universal-declaration.cl`: "continuant, material-entity, object, fiat-object-part, object-aggregate, site, immaterial-entity, continuant-fiat-boundary, fiat-surface, fiat-line, fiat-point, spatial-region, three-dimensional-spatial-region, two-dimensional-spatial-region, one-dimensional-spatial-region, zero-dimensional-spatial-region, independent-continuant, generically-dependent-continuant, specifically-dependent-continuant, quality, relational-quality, function, disposition, realizable-entity, role, occurrent, process, process-boundary, temporal-region, zero-dimensional-temporal-region, temporal-instant, one-dimensional-temporal-region, temporal-interval, history, spatiotemporal-region are all different [xtf-1]"
    The file states a conjunction of 595 formulas `(not (= c d))`; it is
    transcribed as the same conjunction indexed by the list `xtf_1_pairs`
    (a single nested `∧` of this size exceeds Lean's elaboration depth). -/
def ax_xtf_1 (M : Interp D) : Prop :=
  ∀ p ∈ xtf_1_pairs, ¬ (M.u p.1 = M.u p.2)

/-- [luc-1] `universal-declaration.cl`: "zero-dimensional-spatial-region, one-dimensional-spatial-region, two-dimensional-spatial-region, three-dimensional-spatial-region are mutually disjoint [luc-1]" -/
def ax_luc_1 (M : Interp D) : Prop :=
  ((¬ (∃ x t : D,
      ((M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .oneDimensionalSpatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .twoDimensionalSpatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .zeroDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .threeDimensionalSpatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .oneDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .twoDimensionalSpatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .oneDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .threeDimensionalSpatialRegion) t)))) ∧ (¬ (∃ x t : D,
      ((M.instanceOf x (M.u .twoDimensionalSpatialRegion) t) ∧ (M.instanceOf x (M.u .threeDimensionalSpatialRegion) t)))))

/-- All 105 axioms of `universal-declaration.cl`, one field per axiom, in file order. -/
structure UniversalDeclaration (M : Interp D) : Prop where
  /-- [ewm-1] -/
  ewm_1 : ax_ewm_1 M
  /-- [yhb-1] -/
  yhb_1 : ax_yhb_1 M
  /-- [kxo-1] -/
  kxo_1 : ax_kxo_1 M
  /-- [gki-1] -/
  gki_1 : ax_gki_1 M
  /-- [bsm-1] -/
  bsm_1 : ax_bsm_1 M
  /-- [mit-1] -/
  mit_1 : ax_mit_1 M
  /-- [rym-1] -/
  rym_1 : ax_rym_1 M
  /-- [spk-1] -/
  spk_1 : ax_spk_1 M
  /-- [lkt-1] -/
  lkt_1 : ax_lkt_1 M
  /-- [axs-1] -/
  axs_1 : ax_axs_1 M
  /-- [rns-1] -/
  rns_1 : ax_rns_1 M
  /-- [mld-1] -/
  mld_1 : ax_mld_1 M
  /-- [ebw-1] -/
  ebw_1 : ax_ebw_1 M
  /-- [rej-1] -/
  rej_1 : ax_rej_1 M
  /-- [hru-1] -/
  hru_1 : ax_hru_1 M
  /-- [toj-1] -/
  toj_1 : ax_toj_1 M
  /-- [csp-1] -/
  csp_1 : ax_csp_1 M
  /-- [cqv-1] -/
  cqv_1 : ax_cqv_1 M
  /-- [zqv-1] -/
  zqv_1 : ax_zqv_1 M
  /-- [bjs-1] -/
  bjs_1 : ax_bjs_1 M
  /-- [zcc-1] -/
  zcc_1 : ax_zcc_1 M
  /-- [gpp-1] -/
  gpp_1 : ax_gpp_1 M
  /-- [kuz-1] -/
  kuz_1 : ax_kuz_1 M
  /-- [zrp-1] -/
  zrp_1 : ax_zrp_1 M
  /-- [mdh-1] -/
  mdh_1 : ax_mdh_1 M
  /-- [ufw-1] -/
  ufw_1 : ax_ufw_1 M
  /-- [zvi-1] -/
  zvi_1 : ax_zvi_1 M
  /-- [zwl-1] -/
  zwl_1 : ax_zwl_1 M
  /-- [whi-1] -/
  whi_1 : ax_whi_1 M
  /-- [qar-1] -/
  qar_1 : ax_qar_1 M
  /-- [vij-1] -/
  vij_1 : ax_vij_1 M
  /-- [qiz-1] -/
  qiz_1 : ax_qiz_1 M
  /-- [qov-1] -/
  qov_1 : ax_qov_1 M
  /-- [bau-1] -/
  bau_1 : ax_bau_1 M
  /-- [wda-1] -/
  wda_1 : ax_wda_1 M
  /-- [qkp-1] -/
  qkp_1 : ax_qkp_1 M
  /-- [zuj-1] -/
  zuj_1 : ax_zuj_1 M
  /-- [lso-1] -/
  lso_1 : ax_lso_1 M
  /-- [bwk-2] -/
  bwk_2 : ax_bwk_2 M
  /-- [lnj-1] -/
  lnj_1 : ax_lnj_1 M
  /-- [vbm-1] -/
  vbm_1 : ax_vbm_1 M
  /-- [tcp-1] -/
  tcp_1 : ax_tcp_1 M
  /-- [tcd-1] -/
  tcd_1 : ax_tcd_1 M
  /-- [njq-1] -/
  njq_1 : ax_njq_1 M
  /-- [wrf-2] -/
  wrf_2 : ax_wrf_2 M
  /-- [ejl-1] -/
  ejl_1 : ax_ejl_1 M
  /-- [xot-1] -/
  xot_1 : ax_xot_1 M
  /-- [taj-1] -/
  taj_1 : ax_taj_1 M
  /-- [ksk-2] -/
  ksk_2 : ax_ksk_2 M
  /-- [fxd-1] -/
  fxd_1 : ax_fxd_1 M
  /-- [les-1] -/
  les_1 : ax_les_1 M
  /-- [lal-1] -/
  lal_1 : ax_lal_1 M
  /-- [fda-1] -/
  fda_1 : ax_fda_1 M
  /-- [bre-1] -/
  bre_1 : ax_bre_1 M
  /-- [wyq-1] -/
  wyq_1 : ax_wyq_1 M
  /-- [dhy-1] -/
  dhy_1 : ax_dhy_1 M
  /-- [xlm-1] -/
  xlm_1 : ax_xlm_1 M
  /-- [sij-2] -/
  sij_2 : ax_sij_2 M
  /-- [kfj-1] -/
  kfj_1 : ax_kfj_1 M
  /-- [faf-1] -/
  faf_1 : ax_faf_1 M
  /-- [bzp-1] -/
  bzp_1 : ax_bzp_1 M
  /-- [nbm-1] -/
  nbm_1 : ax_nbm_1 M
  /-- [tgs-1] -/
  tgs_1 : ax_tgs_1 M
  /-- [zyw-1] -/
  zyw_1 : ax_zyw_1 M
  /-- [dhv-1] -/
  dhv_1 : ax_dhv_1 M
  /-- [fzn-1] -/
  fzn_1 : ax_fzn_1 M
  /-- [abo-1] -/
  abo_1 : ax_abo_1 M
  /-- [abh-1] -/
  abh_1 : ax_abh_1 M
  /-- [fpd-1] -/
  fpd_1 : ax_fpd_1 M
  /-- [apt-1] -/
  apt_1 : ax_apt_1 M
  /-- [pvu-1] -/
  pvu_1 : ax_pvu_1 M
  /-- [bjp-1] -/
  bjp_1 : ax_bjp_1 M
  /-- [fye-1] -/
  fye_1 : ax_fye_1 M
  /-- [vgn-1] -/
  vgn_1 : ax_vgn_1 M
  /-- [qix-1] -/
  qix_1 : ax_qix_1 M
  /-- [hxo-1] -/
  hxo_1 : ax_hxo_1 M
  /-- [txn-1] -/
  txn_1 : ax_txn_1 M
  /-- [zkj-2] -/
  zkj_2 : ax_zkj_2 M
  /-- [jdo-1] -/
  jdo_1 : ax_jdo_1 M
  /-- [hww-1] -/
  hww_1 : ax_hww_1 M
  /-- [ylr-1] -/
  ylr_1 : ax_ylr_1 M
  /-- [ghs-1] -/
  ghs_1 : ax_ghs_1 M
  /-- [cqf-1] -/
  cqf_1 : ax_cqf_1 M
  /-- [ijx-1] -/
  ijx_1 : ax_ijx_1 M
  /-- [dyv-1] -/
  dyv_1 : ax_dyv_1 M
  /-- [thk-1] -/
  thk_1 : ax_thk_1 M
  /-- [opd-1] -/
  opd_1 : ax_opd_1 M
  /-- [ayr-2] -/
  ayr_2 : ax_ayr_2 M
  /-- [nlc-1] -/
  nlc_1 : ax_nlc_1 M
  /-- [gsg-1] -/
  gsg_1 : ax_gsg_1 M
  /-- [jyh-1] -/
  jyh_1 : ax_jyh_1 M
  /-- [otk-1] -/
  otk_1 : ax_otk_1 M
  /-- [yuh-1] -/
  yuh_1 : ax_yuh_1 M
  /-- [bld-1] -/
  bld_1 : ax_bld_1 M
  /-- [uld-1] -/
  uld_1 : ax_uld_1 M
  /-- [vsa-1] -/
  vsa_1 : ax_vsa_1 M
  /-- [iup-1] -/
  iup_1 : ax_iup_1 M
  /-- [qpr-1] -/
  qpr_1 : ax_qpr_1 M
  /-- [hke-1] -/
  hke_1 : ax_hke_1 M
  /-- [sjf-1] -/
  sjf_1 : ax_sjf_1 M
  /-- [twc-1] -/
  twc_1 : ax_twc_1 M
  /-- [cig-1] -/
  cig_1 : ax_cig_1 M
  /-- [mem-1] -/
  mem_1 : ax_mem_1 M
  /-- [xtf-1] -/
  xtf_1 : ax_xtf_1 M
  /-- [luc-1] -/
  luc_1 : ax_luc_1 M

/-- The labels of `universal-declaration.cl`, in file order (105 axioms). -/
def UniversalDeclaration.labels : List String :=
  ["ewm-1",
   "yhb-1",
   "kxo-1",
   "gki-1",
   "bsm-1",
   "mit-1",
   "rym-1",
   "spk-1",
   "lkt-1",
   "axs-1",
   "rns-1",
   "mld-1",
   "ebw-1",
   "rej-1",
   "hru-1",
   "toj-1",
   "csp-1",
   "cqv-1",
   "zqv-1",
   "bjs-1",
   "zcc-1",
   "gpp-1",
   "kuz-1",
   "zrp-1",
   "mdh-1",
   "ufw-1",
   "zvi-1",
   "zwl-1",
   "whi-1",
   "qar-1",
   "vij-1",
   "qiz-1",
   "qov-1",
   "bau-1",
   "wda-1",
   "qkp-1",
   "zuj-1",
   "lso-1",
   "bwk-2",
   "lnj-1",
   "vbm-1",
   "tcp-1",
   "tcd-1",
   "njq-1",
   "wrf-2",
   "ejl-1",
   "xot-1",
   "taj-1",
   "ksk-2",
   "fxd-1",
   "les-1",
   "lal-1",
   "fda-1",
   "bre-1",
   "wyq-1",
   "dhy-1",
   "xlm-1",
   "sij-2",
   "kfj-1",
   "faf-1",
   "bzp-1",
   "nbm-1",
   "tgs-1",
   "zyw-1",
   "dhv-1",
   "fzn-1",
   "abo-1",
   "abh-1",
   "fpd-1",
   "apt-1",
   "pvu-1",
   "bjp-1",
   "fye-1",
   "vgn-1",
   "qix-1",
   "hxo-1",
   "txn-1",
   "zkj-2",
   "jdo-1",
   "hww-1",
   "ylr-1",
   "ghs-1",
   "cqf-1",
   "ijx-1",
   "dyv-1",
   "thk-1",
   "opd-1",
   "ayr-2",
   "nlc-1",
   "gsg-1",
   "jyh-1",
   "otk-1",
   "yuh-1",
   "bld-1",
   "uld-1",
   "vsa-1",
   "iup-1",
   "qpr-1",
   "hke-1",
   "sjf-1",
   "twc-1",
   "cig-1",
   "mem-1",
   "xtf-1",
   "luc-1"]

theorem UniversalDeclaration.labels_length : UniversalDeclaration.labels.length = 105 := by decide

end Owl2Verify.SemWeb.Full.Bfo
