import Owl2Verify.SemWeb.Full.Bfo.History

/-!
# BFO 2020 CLIF module `temporalized-relations.cl`

Literal transcription of every axiom of `21838-2/common-logic/temporalized-relations.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/temporalized-relations.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`Temporalized` collects the axioms of the module, and `Temporalized.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: has-proper-continuant-part-at-all-times proper-continuant-part-of-at-all-times spatially-projects-onto-at-all-times occupies-spatial-region-at-all-times generically-depends-on-at-all-times has-continuant-part-at-all-times has-material-basis-at-all-times continuant-part-of-at-all-times material-basis-of-at-all-times is-concretized-by-at-all-times participates-in-at-all-times has-participant-at-all-times has-member-part-at-all-times member-part-of-at-all-times is-carrier-of-at-all-times location-of-at-all-times concretizes-at-all-times located-in-at-all-times has-proper-continuant-part has-proper-continuant-part-at-some-time proper-continuant-part-of proper-continuant-part-of-at-some-time spatially-projects-onto spatially-projects-onto-at-some-time occupies-spatial-region occupies-spatial-region-at-some-time generically-depends-on generically-depends-on-at-some-time has-continuant-part has-continuant-part-at-some-time has-material-basis has-material-basis-at-some-time continuant-part-of continuant-part-of-at-some-time material-basis-of material-basis-of-at-some-time is-concretized-by is-concretized-by-at-some-time instance-of rdf-type participates-in participates-in-at-some-time has-participant has-participant-at-some-time has-member-part has-member-part-at-some-time member-part-of member-part-of-at-some-time is-carrier-of is-carrier-of-at-some-time location-of location-of-at-some-time concretizes concretizes-at-some-time located-in exists-at located-in-at-some-time.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [asd-1] `temporalized-relations.cl`: "located-in at some time [asd-1]" -/
def ax_asd_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.locatedInAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.locatedIn p q t)))))

/-- [gkc-1] `temporalized-relations.cl`: "concretizes at some time [gkc-1]" -/
def ax_gkc_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.concretizesAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.concretizes p q t)))))

/-- [spm-1] `temporalized-relations.cl`: "location-of at some time [spm-1]" -/
def ax_spm_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.locationOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.locationOf p q t)))))

/-- [qkm-1] `temporalized-relations.cl`: "is-carrier-of at some time [qkm-1]" -/
def ax_qkm_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.isCarrierOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.isCarrierOf p q t)))))

/-- [kax-1] `temporalized-relations.cl`: "member-part-of at some time [kax-1]" -/
def ax_kax_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.memberPartOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.memberPartOf p q t)))))

/-- [smy-1] `temporalized-relations.cl`: "has-member-part at some time [smy-1]" -/
def ax_smy_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasMemberPartAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.hasMemberPart p q t)))))

/-- [ebs-1] `temporalized-relations.cl`: "has-participant at some time [ebs-1]" -/
def ax_ebs_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasParticipantAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.hasParticipant p q t)))))

/-- [oia-1] `temporalized-relations.cl`: "participates-in at some time [oia-1]" -/
def ax_oia_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.participatesInAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.participatesIn p q t)))))

/-- [fyy-1] `temporalized-relations.cl`: "rdf:type is interpreted as meaning an instance is a given type whenever it exists, and that the instance exists at some point. [fyy-1]" -/
def ax_fyy_1 (M : TInterp D) : Prop :=
  (∀ c i : D,
    ((M.rdfType c i) ↔
     ((∀ t : D,
        ((M.existsAt i t) →
         (M.instanceOf i c t))) ∧ (∃ t : D,
        (M.existsAt i t)))))

/-- [zgk-1] `temporalized-relations.cl`: "is-concretized-by at some time [zgk-1]" -/
def ax_zgk_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.isConcretizedByAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.isConcretizedBy p q t)))))

/-- [exa-1] `temporalized-relations.cl`: "material-basis-of at some time [exa-1]" -/
def ax_exa_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.materialBasisOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.materialBasisOf p q t)))))

/-- [lzq-1] `temporalized-relations.cl`: "continuant-part-of at some time [lzq-1]" -/
def ax_lzq_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.continuantPartOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.continuantPartOf p q t)))))

/-- [fqc-1] `temporalized-relations.cl`: "has-material-basis at some time [fqc-1]" -/
def ax_fqc_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasMaterialBasisAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.hasMaterialBasis p q t)))))

/-- [jvz-1] `temporalized-relations.cl`: "has-continuant-part at some time [jvz-1]" -/
def ax_jvz_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasContinuantPartAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.hasContinuantPart p q t)))))

/-- [vrq-1] `temporalized-relations.cl`: "generically-depends-on at some time [vrq-1]" -/
def ax_vrq_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.genericallyDependsOnAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.genericallyDependsOn p q t)))))

/-- [yci-1] `temporalized-relations.cl`: "occupies-spatial-region at some time [yci-1]" -/
def ax_yci_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.occupiesSpatialRegionAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.occupiesSpatialRegion p q t)))))

/-- [epa-1] `temporalized-relations.cl`: "spatially-projects-onto at some time [epa-1]" -/
def ax_epa_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.spatiallyProjectsOntoAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.spatiallyProjectsOnto p q t)))))

/-- [sql-1] `temporalized-relations.cl`: "proper-continuant-part-of at some time [sql-1]" -/
def ax_sql_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.properContinuantPartOfAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.properContinuantPartOf p q t)))))

/-- [ule-1] `temporalized-relations.cl`: "has-proper-continuant-part at some time [ule-1]" -/
def ax_ule_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasProperContinuantPartAtSomeTime p q) ↔
     (∃ t : D,
       ((M.existsAt p t) ∧ (M.existsAt q t) ∧ (M.hasProperContinuantPart p q t)))))

/-- [vdo-1] `temporalized-relations.cl`: "located-in at all times [vdo-1]" -/
def ax_vdo_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.locatedInAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.locatedIn p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.locatedIn p q t))))))

/-- [uge-1] `temporalized-relations.cl`: "concretizes at all times [uge-1]" -/
def ax_uge_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.concretizesAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.concretizes p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.concretizes p q t))))))

/-- [imi-1] `temporalized-relations.cl`: "location-of at all times [imi-1]" -/
def ax_imi_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.locationOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.locationOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.locationOf p q t))))))

/-- [fya-1] `temporalized-relations.cl`: "is-carrier-of at all times [fya-1]" -/
def ax_fya_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.isCarrierOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.isCarrierOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.isCarrierOf p q t))))))

/-- [maf-1] `temporalized-relations.cl`: "member-part-of at all times [maf-1]" -/
def ax_maf_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.memberPartOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.memberPartOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.memberPartOf p q t))))))

/-- [xwi-1] `temporalized-relations.cl`: "has-member-part at all times [xwi-1]" -/
def ax_xwi_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasMemberPartAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.hasMemberPart p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.hasMemberPart p q t))))))

/-- [wyo-1] `temporalized-relations.cl`: "has-participant at all times [wyo-1]" -/
def ax_wyo_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasParticipantAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.hasParticipant p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.hasParticipant p q t))))))

/-- [ghl-1] `temporalized-relations.cl`: "participates-in at all times [ghl-1]" -/
def ax_ghl_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.participatesInAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.participatesIn p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.participatesIn p q t))))))

/-- [qhq-1] `temporalized-relations.cl`: "is-concretized-by at all times [qhq-1]" -/
def ax_qhq_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.isConcretizedByAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.isConcretizedBy p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.isConcretizedBy p q t))))))

/-- [scx-1] `temporalized-relations.cl`: "material-basis-of at all times [scx-1]" -/
def ax_scx_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.materialBasisOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.materialBasisOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.materialBasisOf p q t))))))

/-- [ztt-1] `temporalized-relations.cl`: "continuant-part-of at all times [ztt-1]" -/
def ax_ztt_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.continuantPartOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.continuantPartOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.continuantPartOf p q t))))))

/-- [qdl-1] `temporalized-relations.cl`: "has-material-basis at all times [qdl-1]" -/
def ax_qdl_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasMaterialBasisAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.hasMaterialBasis p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.hasMaterialBasis p q t))))))

/-- [uhy-1] `temporalized-relations.cl`: "has-continuant-part at all times [uhy-1]" -/
def ax_uhy_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasContinuantPartAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.hasContinuantPart p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.hasContinuantPart p q t))))))

/-- [wie-1] `temporalized-relations.cl`: "generically-depends-on at all times [wie-1]" -/
def ax_wie_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.genericallyDependsOnAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.genericallyDependsOn p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.genericallyDependsOn p q t))))))

/-- [tpr-1] `temporalized-relations.cl`: "occupies-spatial-region at all times [tpr-1]" -/
def ax_tpr_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.occupiesSpatialRegionAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.occupiesSpatialRegion p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.occupiesSpatialRegion p q t))))))

/-- [ogh-1] `temporalized-relations.cl`: "spatially-projects-onto at all times [ogh-1]" -/
def ax_ogh_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.spatiallyProjectsOntoAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.spatiallyProjectsOnto p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.spatiallyProjectsOnto p q t))))))

/-- [jiz-1] `temporalized-relations.cl`: "proper-continuant-part-of at all times [jiz-1]" -/
def ax_jiz_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.properContinuantPartOfAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.properContinuantPartOf p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.properContinuantPartOf p q t))))))

/-- [mxe-1] `temporalized-relations.cl`: "has-proper-continuant-part at all times [mxe-1]" -/
def ax_mxe_1 (M : TInterp D) : Prop :=
  (∀ p q : D,
    ((M.hasProperContinuantPartAtAllTimes p q) ↔
     ((∃ t : D,
        ((M.hasProperContinuantPart p q t) ∧ (M.existsAt p t))) ∧ (∀ t : D,
        ((M.existsAt p t) →
         (M.hasProperContinuantPart p q t))))))

/-- All 37 axioms of `temporalized-relations.cl`, one field per axiom, in file order. -/
structure Temporalized (M : TInterp D) : Prop where
  /-- [asd-1] -/
  asd_1 : ax_asd_1 M
  /-- [gkc-1] -/
  gkc_1 : ax_gkc_1 M
  /-- [spm-1] -/
  spm_1 : ax_spm_1 M
  /-- [qkm-1] -/
  qkm_1 : ax_qkm_1 M
  /-- [kax-1] -/
  kax_1 : ax_kax_1 M
  /-- [smy-1] -/
  smy_1 : ax_smy_1 M
  /-- [ebs-1] -/
  ebs_1 : ax_ebs_1 M
  /-- [oia-1] -/
  oia_1 : ax_oia_1 M
  /-- [fyy-1] -/
  fyy_1 : ax_fyy_1 M
  /-- [zgk-1] -/
  zgk_1 : ax_zgk_1 M
  /-- [exa-1] -/
  exa_1 : ax_exa_1 M
  /-- [lzq-1] -/
  lzq_1 : ax_lzq_1 M
  /-- [fqc-1] -/
  fqc_1 : ax_fqc_1 M
  /-- [jvz-1] -/
  jvz_1 : ax_jvz_1 M
  /-- [vrq-1] -/
  vrq_1 : ax_vrq_1 M
  /-- [yci-1] -/
  yci_1 : ax_yci_1 M
  /-- [epa-1] -/
  epa_1 : ax_epa_1 M
  /-- [sql-1] -/
  sql_1 : ax_sql_1 M
  /-- [ule-1] -/
  ule_1 : ax_ule_1 M
  /-- [vdo-1] -/
  vdo_1 : ax_vdo_1 M
  /-- [uge-1] -/
  uge_1 : ax_uge_1 M
  /-- [imi-1] -/
  imi_1 : ax_imi_1 M
  /-- [fya-1] -/
  fya_1 : ax_fya_1 M
  /-- [maf-1] -/
  maf_1 : ax_maf_1 M
  /-- [xwi-1] -/
  xwi_1 : ax_xwi_1 M
  /-- [wyo-1] -/
  wyo_1 : ax_wyo_1 M
  /-- [ghl-1] -/
  ghl_1 : ax_ghl_1 M
  /-- [qhq-1] -/
  qhq_1 : ax_qhq_1 M
  /-- [scx-1] -/
  scx_1 : ax_scx_1 M
  /-- [ztt-1] -/
  ztt_1 : ax_ztt_1 M
  /-- [qdl-1] -/
  qdl_1 : ax_qdl_1 M
  /-- [uhy-1] -/
  uhy_1 : ax_uhy_1 M
  /-- [wie-1] -/
  wie_1 : ax_wie_1 M
  /-- [tpr-1] -/
  tpr_1 : ax_tpr_1 M
  /-- [ogh-1] -/
  ogh_1 : ax_ogh_1 M
  /-- [jiz-1] -/
  jiz_1 : ax_jiz_1 M
  /-- [mxe-1] -/
  mxe_1 : ax_mxe_1 M

/-- The labels of `temporalized-relations.cl`, in file order (37 axioms). -/
def Temporalized.labels : List String :=
  ["asd-1",
   "gkc-1",
   "spm-1",
   "qkm-1",
   "kax-1",
   "smy-1",
   "ebs-1",
   "oia-1",
   "fyy-1",
   "zgk-1",
   "exa-1",
   "lzq-1",
   "fqc-1",
   "jvz-1",
   "vrq-1",
   "yci-1",
   "epa-1",
   "sql-1",
   "ule-1",
   "vdo-1",
   "uge-1",
   "imi-1",
   "fya-1",
   "maf-1",
   "xwi-1",
   "wyo-1",
   "ghl-1",
   "qhq-1",
   "scx-1",
   "ztt-1",
   "qdl-1",
   "uhy-1",
   "wie-1",
   "tpr-1",
   "ogh-1",
   "jiz-1",
   "mxe-1"]

theorem Temporalized.labels_length : Temporalized.labels.length = 37 := by decide

end Owl2Verify.SemWeb.Full.Bfo
