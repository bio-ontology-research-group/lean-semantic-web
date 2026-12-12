import Owl2Verify.SemWeb.Full.Bfo.MaterialEntity

/-!
# BFO 2020 CLIF module `specific-dependency.cl`

Literal transcription of every axiom of `21838-2/common-logic/specific-dependency.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/specific-dependency.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`SpecificDependency` collects the axioms of the module, and `SpecificDependency.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: exists-at has-first-instant occupies-temporal-region continuant-part-of instance-of temporal-part-of participates-in specifically-depended-on-by specifically-depends-on material-basis-of has-material-basis has-realization realizes bearer-of inheres-in.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [dzz-1] `specific-dependency.cl`: "inheres-in and bearer-of are inverse relations [dzz-1]" -/
def ax_dzz_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.inheresIn a b) ↔
     (M.bearerOf b a)))

/-- [pvk-1] `specific-dependency.cl`: "realizes and has-realization are inverse relations [pvk-1]" -/
def ax_pvk_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.realizes a b) ↔
     (M.hasRealization b a)))

/-- [tla-1] `specific-dependency.cl`: "has-material-basis and material-basis-of are inverse relations [tla-1]" -/
def ax_tla_1 (M : Interp D) : Prop :=
  (∀ t a b : D,
    ((M.hasMaterialBasis a b t) ↔
     (M.materialBasisOf b a t)))

/-- [yct-1] `specific-dependency.cl`: "specifically-depends-on and specifically-depended-on-by are inverse relations [yct-1]" -/
def ax_yct_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.specificallyDependsOn a b) ↔
     (M.specificallyDependedOnBy b a)))

/-- [grx-1] `specific-dependency.cl`: "When a realizable entity is realized, the bearer of the thing realized participates in the realization process [grx-1]" -/
def ax_grx_1 (M : Interp D) : Prop :=
  (∀ r p b : D,
    (((M.realizes p r) ∧ (M.inheresIn r b)) →
     (∃ t : D,
       (M.participatesIn b p t))))

/-- [hnl-1] `specific-dependency.cl`: "has-material-basis is dissective on third argument, a temporal region [hnl-1]" -/
def ax_hnl_1 (M : Interp D) : Prop :=
  (∀ p q r s : D,
    (((M.hasMaterialBasis p q r) ∧ (M.temporalPartOf s r)) →
     (M.hasMaterialBasis p q s)))

/-- [oot-1] `specific-dependency.cl`: "realizes has domain process and range realizable-entity [oot-1]" -/
def ax_oot_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.realizes a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .process) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .realizableEntity) t)))))

/-- [bks-2] `specific-dependency.cl`: "No role changes type during its existence [bks-2]" -/
def ax_bks_2 (M : Interp D) : Prop :=
  (∀ o «u» t1 t2 : D,
    (((M.instanceOf o (M.u .role) t1) ∧ (M.instanceOf o «u» t2)) →
     ((M.instanceOf o (M.u .role) t2) ∧ (M.instanceOf o «u» t1))))

/-- [myu-1] `specific-dependency.cl`: "specifically-depends-on is transitive [myu-1]" -/
def ax_myu_1 (M : Interp D) : Prop :=
  (∀ a b c : D,
    (((M.specificallyDependsOn a b) ∧ (M.specificallyDependsOn b c) ∧ (¬ (a = c))) →
     (M.specificallyDependsOn a c)))

/-- [nfe-1] `specific-dependency.cl`: "if s s-depends_on c then s and c never share common parts (s,c continuants) [nfe-1]" -/
def ax_nfe_1 (M : Interp D) : Prop :=
  (∀ s c : D,
    ((M.specificallyDependsOn s c) →
     (¬ (∃ w t : D,
        ((M.continuantPartOf w s t) ∧ (M.continuantPartOf w c t))))))

/-- [vhg-1] `specific-dependency.cl`: "A realizable entity exists at least at the beginning of the realization process [vhg-1]" -/
def ax_vhg_1 (M : Interp D) : Prop :=
  (∀ r p : D,
    ((M.realizes p r) →
     (∃ proct «first» : D,
       ((M.occupiesTemporalRegion p proct) ∧ (M.hasFirstInstant proct «first») ∧ (M.existsAt r «first»)))))

/-- [cfs-1] `specific-dependency.cl`: "has-material-basis is time indexed and has domain: disposition and range: material-entity [cfs-1]" -/
def ax_cfs_1 (M : Interp D) : Prop :=
  (∀ a b t : D,
    ((M.hasMaterialBasis a b t) →
     ((M.instanceOf a (M.u .disposition) t) ∧ (M.instanceOf b (M.u .materialEntity) t) ∧ (M.instanceOf t (M.u .temporalRegion) t))))

/-- [iyu-1] `specific-dependency.cl`: "If s s-depends-on c then there's at least one time when they both exist and whenever s exists, c must also exist [iyu-1]" -/
def ax_iyu_1 (M : Interp D) : Prop :=
  (∀ s c : D,
    ((M.specificallyDependsOn s c) →
     ((∃ t : D,
        ((M.existsAt s t) ∧ (M.existsAt c t))) ∧ (∀ t : D,
        ((M.existsAt s t) →
         (M.existsAt c t))))))

/-- [dbp-4] `specific-dependency.cl`: "b is a relational quality =Def. b is a quality and there exists c and d such that b and c are not identical, & b specifically depends on on c & b specifically depends on d [dbp-4]" -/
def ax_dbp_4 (M : Interp D) : Prop :=
  (∀ b : D,
    ((∃ t : D,
       (M.instanceOf b (M.u .relationalQuality) t)) ↔
     ((∃ c d : D,
        ((¬ (c = d)) ∧ (M.specificallyDependsOn b c) ∧ (M.specificallyDependsOn b d))) ∧ (∃ t : D,
        (M.instanceOf b (M.u .quality) t)))))

/-- [tht-1] `specific-dependency.cl`: "a inheres_in b =Def. a is a specifically dependent continuant and b is an independent continuant that is not a spatial region and a s-depends_on b. [tht-1]" -/
def ax_tht_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.inheresIn a b) ↔
     ((M.specificallyDependsOn a b) ∧ (∃ t : D,
        ((M.instanceOf a (M.u .specificallyDependentContinuant) t) ∧ (M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .spatialRegion) t)))))))

/-- [akq-1] `specific-dependency.cl`: "Definition of specifically dependent continuant. [akq-1]" -/
def ax_akq_1 (M : Interp D) : Prop :=
  (∀ s : D,
    ((∃ t : D,
       (M.instanceOf s (M.u .specificallyDependentContinuant) t)) ↔
     (∃ c t : D,
       ((M.instanceOf s (M.u .continuant) t) ∧ (M.instanceOf c (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf c (M.u .spatialRegion) t)) ∧ (M.specificallyDependsOn s c)))))

/-- [uxo-1] `specific-dependency.cl`: "The material basis of a disposition is part of the bearer of the disposition [uxo-1]" -/
def ax_uxo_1 (M : Interp D) : Prop :=
  (∀ m d b : D,
    (((∃ t : D,
        (M.instanceOf m (M.u .materialEntity) t)) ∧ (∃ t : D,
        (M.instanceOf d (M.u .disposition) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .materialEntity) t)) ∧ (M.inheresIn d b)) →
     (∀ t : D,
       ((M.hasMaterialBasis d m t) →
        (M.continuantPartOf m b t)))))

/-- [kkl-1] `specific-dependency.cl`: "specifically-depends-on has domain specifically-dependent-continuant and range specifically-dependent-continuant or independent-continuant but not spatial-region  [kkl-1]" -/
def ax_kkl_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.specificallyDependsOn a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .specificallyDependentContinuant) t)) ∧ (∃ t : D,
        ((M.instanceOf b (M.u .specificallyDependentContinuant) t) ∨ ((M.instanceOf b (M.u .independentContinuant) t) ∧ (¬ (M.instanceOf b (M.u .spatialRegion) t))))))))

/-- [cgn-1] `specific-dependency.cl`: "At every time a specific dependent s participates in a process p there's a part of that time, during which there's an independent-continuant that s s-depends on, and that participates in p at that time [cgn-1]" -/
def ax_cgn_1 (M : Interp D) : Prop :=
  (∀ sdc p t : D,
    (((M.instanceOf sdc (M.u .specificallyDependentContinuant) t) ∧ (M.participatesIn sdc p t)) →
     (∃ tp ic : D,
       ((M.instanceOf tp (M.u .temporalRegion) tp) ∧ (M.temporalPartOf tp t) ∧ (M.instanceOf ic (M.u .independentContinuant) tp) ∧ (¬ (M.instanceOf ic (M.u .spatialRegion) tp)) ∧ (M.specificallyDependsOn sdc ic) ∧ (M.participatesIn ic p tp)))))

/-- All 19 axioms of `specific-dependency.cl`, one field per axiom, in file order. -/
structure SpecificDependency (M : Interp D) : Prop where
  /-- [dzz-1] -/
  dzz_1 : ax_dzz_1 M
  /-- [pvk-1] -/
  pvk_1 : ax_pvk_1 M
  /-- [tla-1] -/
  tla_1 : ax_tla_1 M
  /-- [yct-1] -/
  yct_1 : ax_yct_1 M
  /-- [grx-1] -/
  grx_1 : ax_grx_1 M
  /-- [hnl-1] -/
  hnl_1 : ax_hnl_1 M
  /-- [oot-1] -/
  oot_1 : ax_oot_1 M
  /-- [bks-2] -/
  bks_2 : ax_bks_2 M
  /-- [myu-1] -/
  myu_1 : ax_myu_1 M
  /-- [nfe-1] -/
  nfe_1 : ax_nfe_1 M
  /-- [vhg-1] -/
  vhg_1 : ax_vhg_1 M
  /-- [cfs-1] -/
  cfs_1 : ax_cfs_1 M
  /-- [iyu-1] -/
  iyu_1 : ax_iyu_1 M
  /-- [dbp-4] -/
  dbp_4 : ax_dbp_4 M
  /-- [tht-1] -/
  tht_1 : ax_tht_1 M
  /-- [akq-1] -/
  akq_1 : ax_akq_1 M
  /-- [uxo-1] -/
  uxo_1 : ax_uxo_1 M
  /-- [kkl-1] -/
  kkl_1 : ax_kkl_1 M
  /-- [cgn-1] -/
  cgn_1 : ax_cgn_1 M

/-- The labels of `specific-dependency.cl`, in file order (19 axioms). -/
def SpecificDependency.labels : List String :=
  ["dzz-1",
   "pvk-1",
   "tla-1",
   "yct-1",
   "grx-1",
   "hnl-1",
   "oot-1",
   "bks-2",
   "myu-1",
   "nfe-1",
   "vhg-1",
   "cfs-1",
   "iyu-1",
   "dbp-4",
   "tht-1",
   "akq-1",
   "uxo-1",
   "kkl-1",
   "cgn-1"]

theorem SpecificDependency.labels_length : SpecificDependency.labels.length = 19 := by decide

end Owl2Verify.SemWeb.Full.Bfo
