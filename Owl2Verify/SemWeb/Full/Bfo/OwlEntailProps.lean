import Owl2Verify.SemWeb.Full.Bfo.Bridge

/-!
# BFO 2020: the OWL property axioms are entailed by the first-order theory

Axioms 0 to 115 of `bfoCoreAxioms` (inverse, transitive, functional, inverse-functional and
sub-property axioms, domains and ranges). `owl_i` proves `Entailed` for the axiom at position `i`
(counting from 0 in file order). Position 30, `ObjectPropertyDomain(exists at, entity)`, is not
proved (see the coverage file, Observations).
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

section helpers
variable {M : TInterp D} (h : BFO2020T M)
include h

/-- An instance of an occurrent universal `a` (with a first-order path from `a` to occurrent)
    is in the OWL class. -/
theorem rd_occ {a x t : D} (hocc : ∀ t x, M.instanceOf x a t → M.instanceOf x (M.u .occurrent) t)
    (hx : M.instanceOf x a t) : M.rdfType a x :=
  rdfType_of_occ h (hocc t x hx) hx

/-- `independent continuant and not spatial region` at one time gives the OWL intersection. -/
theorem icNotSR {x t : D} (hic : M.instanceOf x (M.u .independentContinuant) t)
    (hn : ¬ M.instanceOf x (M.u .spatialRegion) t) :
    CE.sem (owlOf M) (.interOf [.atom .independentContinuant, .compl (.atom .spatialRegion)]) x :=
  ⟨rdfType_of_rigid h h.core.ud.otk_1 hic,
   fun hsr => hn (inst_of_rdfType_at h hsr (existsAt_of_inst h hic)), trivial⟩

theorem occ_process : ∀ t x, M.instanceOf x (M.u .process) t → M.instanceOf x (M.u .occurrent) t :=
  h.core.ud.lso_1
theorem occ_pb : ∀ t x, M.instanceOf x (M.u .processBoundary) t →
    M.instanceOf x (M.u .occurrent) t := h.core.ud.xot_1
theorem occ_tr : ∀ t x, M.instanceOf x (M.u .temporalRegion) t →
    M.instanceOf x (M.u .occurrent) t := h.core.ud.ejl_1
theorem occ_str : ∀ t x, M.instanceOf x (M.u .spatiotemporalRegion) t →
    M.instanceOf x (M.u .occurrent) t := h.core.ud.les_1
theorem occ_ti : ∀ t x, M.instanceOf x (M.u .temporalInstant) t →
    M.instanceOf x (M.u .occurrent) t :=
  fun t x hx => h.core.ud.ejl_1 t x (h.core.ud.pvu_1 t x (h.core.ud.bjp_1 t x hx))
theorem occ_history : ∀ t x, M.instanceOf x (M.u .history) t →
    M.instanceOf x (M.u .occurrent) t :=
  fun t x hx => h.core.ud.lso_1 t x (h.core.ud.zuj_1 t x hx)
theorem occ_1dtr : ∀ t x, M.instanceOf x (M.u .oneDimensionalTemporalRegion) t →
    M.instanceOf x (M.u .occurrent) t :=
  fun t x hx => h.core.ud.ejl_1 t x (h.core.ud.fpd_1 t x hx)
theorem occ_0dtr : ∀ t x, M.instanceOf x (M.u .zeroDimensionalTemporalRegion) t →
    M.instanceOf x (M.u .occurrent) t :=
  fun t x hx => h.core.ud.ejl_1 t x (h.core.ud.pvu_1 t x hx)

/-- process or process boundary at some time gives the OWL union. -/
theorem procOrPB {x : D} (hx : ∃ t, M.instanceOf x (M.u .process) t ∨
    M.instanceOf x (M.u .processBoundary) t) :
    CE.sem (owlOf M) (.unionOf [.atom .process, .atom .processBoundary]) x := by
  obtain ⟨t, hp | hb⟩ := hx
  · exact Or.inl (rd_occ h (occ_process h) hp)
  · exact Or.inr (Or.inl (rd_occ h (occ_pb h) hb))

/-- material entity or site at some time gives the OWL union `site or material entity`. -/
theorem siteOrME {x : D} (hx : ∃ t, M.instanceOf x (M.u .materialEntity) t ∨
    M.instanceOf x (M.u .site) t) :
    CE.sem (owlOf M) (.unionOf [.atom .site, .atom .materialEntity]) x := by
  obtain ⟨t, hm | hs⟩ := hx
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.opd_1 hm))
  · exact Or.inl (rdfType_of_rigid h h.core.ud.txn_1 hs)

/-- The participant union `sdc or gdc or (ic and not sr)` from [ild-2]. -/
theorem participantUnion {x t : D}
    (hx : (M.instanceOf x (M.u .independentContinuant) t ∨
      M.instanceOf x (M.u .specificallyDependentContinuant) t ∨
      M.instanceOf x (M.u .genericallyDependentContinuant) t) ∧
      ¬ M.instanceOf x (M.u .spatialRegion) t) :
    CE.sem (owlOf M) (.unionOf [.atom .specificallyDependentContinuant,
      .atom .genericallyDependentContinuant,
      .interOf [.atom .independentContinuant, .compl (.atom .spatialRegion)]]) x := by
  obtain ⟨hic | hs | hg, hn⟩ := hx
  · exact Or.inr (Or.inr (Or.inl (icNotSR h hic hn)))
  · exact Or.inl (rdfType_of_rigid h h.core.ud.hke_1 hs)
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.iup_1 hg))

/-- `process or sdc` from [rog-1]. -/
theorem procOrSDC {x t : D}
    (hx : M.instanceOf x (M.u .specificallyDependentContinuant) t ∨
      M.instanceOf x (M.u .process) t) :
    CE.sem (owlOf M) (.unionOf [.atom .process, .atom .specificallyDependentContinuant]) x := by
  rcases hx with hs | hp
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.hke_1 hs))
  · exact Or.inl (rd_occ h (occ_process h) hp)

/-- `sdc or (ic and not sr)` from [kkl-1]. -/
theorem sdcOrIC {x : D}
    (hx : ∃ t, M.instanceOf x (M.u .specificallyDependentContinuant) t ∨
      (M.instanceOf x (M.u .independentContinuant) t ∧ ¬ M.instanceOf x (M.u .spatialRegion) t)) :
    CE.sem (owlOf M) (.unionOf [.atom .specificallyDependentContinuant,
      .interOf [.atom .independentContinuant, .compl (.atom .spatialRegion)]]) x := by
  obtain ⟨t, hs | ⟨hic, hn⟩⟩ := hx
  · exact Or.inl (rdfType_of_rigid h h.core.ud.hke_1 hs)
  · exact Or.inr (Or.inl (icNotSR h hic hn))

end helpers

/-! ## Inverse properties -/

theorem owl_0 : Entailed (owlAx 0) := by
  intro D M h x y; exact (h.core.sd.pvk_1 y x).symm
theorem owl_5 : Entailed (owlAx 5) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.oia_1 h.temporalized.ebs_1 h.core.pa.xjr_1 x y
theorem owl_10 : Entailed (owlAx 10) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.zgk_1 h.temporalized.gkc_1
    (fun t a b => (h.core.gd.zba_1 t b a).symm) x y
theorem owl_15 : Entailed (owlAx 15) := by
  intro D M h x y; exact (h.core.ord.tib_1 y x).symm
theorem owl_22 : Entailed (owlAx 22) := by
  intro D M h x y; exact h.core.sp.uys_1 x y
theorem owl_25 : Entailed (owlAx 25) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.vrq_1 h.temporalized.qkm_1 h.core.gd.mvp_1 x y
theorem owl_33 : Entailed (owlAx 33) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.smy_1 h.temporalized.kax_1
    (fun t a b => (h.core.me.jrm_1 t b a).symm) x y
theorem owl_36 : Entailed (owlAx 36) := by
  intro D M h x y; exact (h.core.om.yvi_1 y x).symm
theorem owl_41 : Entailed (owlAx 41) := by
  intro D M h x y; exact (h.core.tr.boo_1 y x).symm
theorem owl_45 : Entailed (owlAx 45) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.spm_1 h.temporalized.asd_1
    (fun t a b => (h.core.sp.kaw_1 t b a).symm) x y
theorem owl_48 : Entailed (owlAx 48) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.exa_1 h.temporalized.fqc_1
    (fun t a b => (h.core.sd.tla_1 t b a).symm) x y
theorem owl_66 : Entailed (owlAx 66) := by
  intro D M h x y
  exact someTime_inverse h.temporalized.lzq_1 h.temporalized.jvz_1 h.core.cm.eld_1 x y
theorem owl_73 : Entailed (owlAx 73) := by
  intro D M h x y; exact h.core.hi.abx_1 x y
theorem owl_80 : Entailed (owlAx 80) := by
  intro D M h x y; exact (h.core.sd.yct_1 y x).symm
theorem owl_86 : Entailed (owlAx 86) := by
  intro D M h x y; exact (h.core.sd.dzz_1 y x).symm
theorem owl_104 : Entailed (owlAx 104) := by
  intro D M h x y; exact (h.core.tr.bon_1 y x).symm
theorem owl_110 : Entailed (owlAx 110) := by
  intro D M h x y; exact (h.core.tr.wal_1 y x).symm

/-! ## Transitive, functional, inverse-functional -/

theorem owl_16 : Entailed (owlAx 16) := by
  intro D M h x y z hxy hyz
  have := h.core.ord.ctz_1 z y x ⟨(h.core.ord.tib_1 z y).2 hyz, (h.core.ord.tib_1 y x).2 hxy⟩
  exact (h.core.ord.tib_1 z x).1 this
theorem owl_19 : Entailed (owlAx 19) := by
  intro D M h x y z hxy hyz; exact h.core.ord.ctz_1 x y z ⟨hxy, hyz⟩
theorem owl_37 : Entailed (owlAx 37) := by
  intro D M h x y z hxy hyz
  have := h.core.om.kad_1 z y x ⟨(h.core.om.yvi_1 z y).2 hyz, (h.core.om.yvi_1 y x).2 hxy⟩
  exact (h.core.om.yvi_1 z x).1 this
theorem owl_42 : Entailed (owlAx 42) := by
  intro D M h x y z hxy hyz
  have := h.core.tr.bfq_1 z y x ⟨(h.core.tr.boo_1 z y).2 hyz, (h.core.tr.boo_1 y x).2 hxy⟩
  exact (h.core.tr.boo_1 z x).1 this
theorem owl_54 : Entailed (owlAx 54) := by
  intro D M h x y z hxy hyz; exact h.core.om.kad_1 x y z ⟨hxy, hyz⟩
theorem owl_58 : Entailed (owlAx 58) := by
  intro D M h x y z hxy hyz; exact h.core.tr.bfq_1 x y z ⟨hxy, hyz⟩
theorem owl_61 : Entailed (owlAx 61) := by
  intro D M h x y z hy hz; exact h.core.st.jtq_1 x y z ⟨hy, hz⟩
theorem owl_74 : Entailed (owlAx 74) := by
  intro D M h x y z hy hz; exact h.core.hi.zek_1 x y z ⟨hy, hz⟩
theorem owl_75 : Entailed (owlAx 75) := by
  intro D M h x y z hx hy; exact h.core.hi.woe_1 x z y ⟨hx, hy⟩
theorem owl_92 : Entailed (owlAx 92) := by
  intro D M h x y z hy hz; exact h.core.st.wzd_1 x y z ⟨hy, hz⟩
theorem owl_95 : Entailed (owlAx 95) := by
  intro D M h x y z hy hz; exact h.core.st.uqt_1 x y z ⟨hy, hz⟩
theorem owl_107 : Entailed (owlAx 107) := by
  intro D M h x y z hy hz; exact h.core.tr.fwf_1 x y z ⟨hy, hz⟩
theorem owl_113 : Entailed (owlAx 113) := by
  intro D M h x y z hy hz; exact h.core.tr.ogd_1 x y z ⟨hy, hz⟩

/-! ## Sub-properties -/

theorem owl_32 : Entailed (owlAx 32) := by
  intro D M h x y
  refine someTime_sub h.temporalized.smy_1 h.temporalized.jvz_1 ?_ x y
  intro a b t hab
  have hm := (h.core.me.jrm_1 t b a).2 hab
  have hp := ((h.core.me.evk_1 b a t).1 hm).2.2.1
  exact (h.core.cm.eld_1 t b a).1 ((h.core.cm.sls_1 b a t).1 hp).1
theorem owl_40 : Entailed (owlAx 40) := by
  intro D M h x y hxy
  exact (h.core.om.yvi_1 y x).1 (h.core.tr.bal_1 y x ((h.core.tr.boo_1 y x).2 hxy))
theorem owl_51 : Entailed (owlAx 51) := by
  intro D M h x y
  refine someTime_sub h.temporalized.kax_1 h.temporalized.lzq_1 ?_ x y
  intro a b t hab
  exact ((h.core.cm.sls_1 a b t).1 ((h.core.me.evk_1 a b t).1 hab).2.2.1).1
theorem owl_57 : Entailed (owlAx 57) := by
  intro D M h x y hxy; exact h.core.tr.bal_1 x y hxy
theorem owl_85 : Entailed (owlAx 85) := by
  intro D M h x y hxy
  exact (h.core.sd.yct_1 y x).1 ((h.core.sd.tht_1 y x).1 ((h.core.sd.dzz_1 y x).2 hxy)).1
theorem owl_89 : Entailed (owlAx 89) := by
  intro D M h x y hxy; exact ((h.core.sd.tht_1 x y).1 hxy).1

/-! ## Domains and ranges -/

theorem owl_1 : Entailed (owlAx 1) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.sd.oot_1 y x ((h.core.sd.pvk_1 y x).2 hxy)
  exact rdfType_of_rigid h h.core.ud.gsg_1 hb
theorem owl_2 : Entailed (owlAx 2) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.sd.oot_1 y x ((h.core.sd.pvk_1 y x).2 hxy)
  exact rd_occ h (occ_process h) ha
theorem owl_3 : Entailed (owlAx 3) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.sd.oot_1 x y hxy
  exact rd_occ h (occ_process h) ha
theorem owl_4 : Entailed (owlAx 4) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.sd.oot_1 x y hxy
  exact rdfType_of_rigid h h.core.ud.gsg_1 hb
theorem owl_6 : Entailed (owlAx 6) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.oia_1 x y).1 hxy
  exact participantUnion h (h.core.pa.ild_2 x y t hr).1
theorem owl_7 : Entailed (owlAx 7) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.oia_1 x y).1 hxy
  exact rd_occ h (occ_process h) (h.core.pa.ild_2 x y t hr).2.1
theorem owl_8 : Entailed (owlAx 8) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.ebs_1 x y).1 hxy
  exact rd_occ h (occ_process h) (h.core.pa.ild_2 y x t ((h.core.pa.xjr_1 t y x).2 hr)).2.1
theorem owl_9 : Entailed (owlAx 9) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.ebs_1 x y).1 hxy
  exact participantUnion h (h.core.pa.ild_2 y x t ((h.core.pa.xjr_1 t y x).2 hr)).1
theorem owl_11 : Entailed (owlAx 11) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.zgk_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.iup_1
    (h.core.gd.rog_1 y x t ((h.core.gd.zba_1 t y x).2 hr)).2.1
theorem owl_12 : Entailed (owlAx 12) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.zgk_1 x y).1 hxy
  exact procOrSDC h (h.core.gd.rog_1 y x t ((h.core.gd.zba_1 t y x).2 hr)).1
theorem owl_13 : Entailed (owlAx 13) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.gkc_1 x y).1 hxy
  exact procOrSDC h (h.core.gd.rog_1 x y t hr).1
theorem owl_14 : Entailed (owlAx 14) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.gkc_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.iup_1 (h.core.gd.rog_1 x y t hr).2.1
theorem owl_17 : Entailed (owlAx 17) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.ord.sen_1 y x ((h.core.ord.tib_1 y x).2 hxy)
  exact rdfType_of_occ h hb hb
theorem owl_18 : Entailed (owlAx 18) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.ord.sen_1 y x ((h.core.ord.tib_1 y x).2 hxy)
  exact rdfType_of_occ h ha ha
theorem owl_20 : Entailed (owlAx 20) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.ord.sen_1 x y hxy
  exact rdfType_of_occ h ha ha
theorem owl_21 : Entailed (owlAx 21) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.ord.sen_1 x y hxy
  exact rdfType_of_occ h hb hb
theorem owl_23 : Entailed (owlAx 23) := by
  intro D M h x y hxy; exact procOrPB h (h.core.sp.tfw_1 x y hxy).1
theorem owl_24 : Entailed (owlAx 24) := by
  intro D M h x y hxy; exact siteOrME h (h.core.sp.tfw_1 x y hxy).2
theorem owl_26 : Entailed (owlAx 26) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.vrq_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.iup_1 (h.core.gd.ekp_1 x y t hr).1
theorem owl_27 : Entailed (owlAx 27) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.vrq_1 x y).1 hxy
  obtain ⟨_, ⟨hic, hn⟩, _⟩ := h.core.gd.ekp_1 x y t hr
  exact icNotSR h hic hn
theorem owl_28 : Entailed (owlAx 28) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.qkm_1 x y).1 hxy
  obtain ⟨_, ⟨hic, hn⟩, _⟩ := h.core.gd.ekp_1 y x t ((h.core.gd.mvp_1 t y x).2 hr)
  exact icNotSR h hic hn
theorem owl_29 : Entailed (owlAx 29) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.qkm_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.iup_1
    (h.core.gd.ekp_1 y x t ((h.core.gd.mvp_1 t y x).2 hr)).1
theorem owl_31 : Entailed (owlAx 31) := by
  intro D M h x y hxy
  have ht := (h.core.ei.oap_1 x y hxy).2.2
  exact rd_occ h (occ_tr h) ht
theorem owl_34 : Entailed (owlAx 34) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.smy_1 x y).1 hxy
  have hb := (h.core.me.dvq_1 y x t ((h.core.me.jrm_1 t y x).2 hr)).2.1
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.ud.fda_1 t x hb)
theorem owl_35 : Entailed (owlAx 35) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.smy_1 x y).1 hxy
  have ha := (h.core.me.dvq_1 y x t ((h.core.me.jrm_1 t y x).2 hr)).1
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.ud.vbm_1 t y ha)
theorem owl_38 : Entailed (owlAx 38) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.om.zmr_1 y x ((h.core.om.yvi_1 y x).2 hxy)
  exact rdfType_of_occ h hb hb
theorem owl_39 : Entailed (owlAx 39) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.om.zmr_1 y x ((h.core.om.yvi_1 y x).2 hxy)
  exact rdfType_of_occ h ha ha
theorem owl_43 : Entailed (owlAx 43) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.tr.ruj_1 y x ((h.core.tr.boo_1 y x).2 hxy)
  exact rdfType_of_occ h hb hb
theorem owl_44 : Entailed (owlAx 44) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.tr.ruj_1 y x ((h.core.tr.boo_1 y x).2 hxy)
  exact rdfType_of_occ h ha ha
theorem owl_46 : Entailed (owlAx 46) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.spm_1 x y).1 hxy
  obtain ⟨_, ⟨hic, hn⟩, _⟩ := h.core.sp.bge_1 y x t ((h.core.sp.kaw_1 t y x).2 hr)
  exact icNotSR h hic hn
theorem owl_47 : Entailed (owlAx 47) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.spm_1 x y).1 hxy
  obtain ⟨⟨hic, hn⟩, _, _⟩ := h.core.sp.bge_1 y x t ((h.core.sp.kaw_1 t y x).2 hr)
  exact icNotSR h hic hn
theorem owl_49 : Entailed (owlAx 49) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.exa_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.opd_1
    (h.core.sd.cfs_1 y x t ((h.core.sd.tla_1 t y x).2 hr)).2.1
theorem owl_50 : Entailed (owlAx 50) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.exa_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ijx_1
    (h.core.sd.cfs_1 y x t ((h.core.sd.tla_1 t y x).2 hr)).1
theorem owl_52 : Entailed (owlAx 52) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.kax_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.ud.vbm_1 t x (h.core.me.dvq_1 x y t hr).1)
theorem owl_53 : Entailed (owlAx 53) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.kax_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.ud.fda_1 t y (h.core.me.dvq_1 x y t hr).2.1)
theorem owl_55 : Entailed (owlAx 55) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.om.zmr_1 x y hxy
  exact rdfType_of_occ h ha ha
theorem owl_56 : Entailed (owlAx 56) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.om.zmr_1 x y hxy
  exact rdfType_of_occ h hb hb
theorem owl_59 : Entailed (owlAx 59) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.tr.ruj_1 x y hxy
  exact rdfType_of_occ h ha ha
theorem owl_60 : Entailed (owlAx 60) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.tr.ruj_1 x y hxy
  exact rdfType_of_occ h hb hb
theorem owl_62 : Entailed (owlAx 62) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.st.cvr_2 x y hxy
  exact rd_occ h (occ_str h) ha
theorem owl_63 : Entailed (owlAx 63) := by
  intro D M h x y hxy
  exact rd_occ h (occ_tr h) (h.core.st.cvr_2 x y hxy).2
theorem owl_64 : Entailed (owlAx 64) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.asd_1 x y).1 hxy
  obtain ⟨⟨hic, hn⟩, _, _⟩ := h.core.sp.bge_1 x y t hr
  exact icNotSR h hic hn
theorem owl_65 : Entailed (owlAx 65) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.asd_1 x y).1 hxy
  obtain ⟨_, ⟨hic, hn⟩, _⟩ := h.core.sp.bge_1 x y t hr
  exact icNotSR h hic hn
theorem owl_67 : Entailed (owlAx 67) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ghs_1 (h.core.cm.bdd_1 x y t hr).1
theorem owl_68 : Entailed (owlAx 68) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ghs_1 (h.core.cm.bdd_1 x y t hr).2.1
theorem owl_69 : Entailed (owlAx 69) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ghs_1
    (h.core.cm.bdd_1 y x t ((h.core.cm.eld_1 t y x).2 hr)).2.1
theorem owl_70 : Entailed (owlAx 70) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ghs_1
    (h.core.cm.bdd_1 y x t ((h.core.cm.eld_1 t y x).2 hr)).1
theorem owl_71 : Entailed (owlAx 71) := by
  intro D M h x y hxy
  exact siteOrME h (h.core.sp.tfw_1 y x ((h.core.sp.uys_1 y x).2 hxy)).2
theorem owl_72 : Entailed (owlAx 72) := by
  intro D M h x y hxy
  exact procOrPB h (h.core.sp.tfw_1 y x ((h.core.sp.uys_1 y x).2 hxy)).1
theorem owl_76 : Entailed (owlAx 76) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.hi.rph_1 x y hxy
  exact rd_occ h (occ_history h) ha
theorem owl_77 : Entailed (owlAx 77) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.hi.rph_1 x y hxy
  exact rdfType_of_rigid h h.core.ud.opd_1 hb
theorem owl_78 : Entailed (owlAx 78) := by
  intro D M h x y hxy
  obtain ⟨_, t, hb⟩ := h.core.hi.rph_1 y x ((h.core.hi.abx_1 y x).2 hxy)
  exact rdfType_of_rigid h h.core.ud.opd_1 hb
theorem owl_79 : Entailed (owlAx 79) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.hi.rph_1 y x ((h.core.hi.abx_1 y x).2 hxy)
  exact rd_occ h (occ_history h) ha
theorem owl_81 : Entailed (owlAx 81) := by
  intro D M h x y hxy
  exact sdcOrIC h (h.core.sd.kkl_1 y x ((h.core.sd.yct_1 y x).2 hxy)).2
theorem owl_82 : Entailed (owlAx 82) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.sd.kkl_1 y x ((h.core.sd.yct_1 y x).2 hxy)
  exact rdfType_of_rigid h h.core.ud.hke_1 ha
theorem owl_83 : Entailed (owlAx 83) := by
  intro D M h x y hxy
  obtain ⟨⟨t, ha⟩, _⟩ := h.core.sd.kkl_1 x y hxy
  exact rdfType_of_rigid h h.core.ud.hke_1 ha
theorem owl_84 : Entailed (owlAx 84) := by
  intro D M h x y hxy
  exact sdcOrIC h (h.core.sd.kkl_1 x y hxy).2
theorem owl_87 : Entailed (owlAx 87) := by
  intro D M h x y hxy
  obtain ⟨_, t, _, hic, hn⟩ := (h.core.sd.tht_1 y x).1 ((h.core.sd.dzz_1 y x).2 hxy)
  exact icNotSR h hic hn
theorem owl_88 : Entailed (owlAx 88) := by
  intro D M h x y hxy
  obtain ⟨_, t, ha, _, _⟩ := (h.core.sd.tht_1 y x).1 ((h.core.sd.dzz_1 y x).2 hxy)
  exact rdfType_of_rigid h h.core.ud.hke_1 ha
theorem owl_90 : Entailed (owlAx 90) := by
  intro D M h x y hxy
  obtain ⟨_, t, ha, _, _⟩ := (h.core.sd.tht_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.hke_1 ha
theorem owl_91 : Entailed (owlAx 91) := by
  intro D M h x y hxy
  obtain ⟨_, t, _, hic, hn⟩ := (h.core.sd.tht_1 x y).1 hxy
  exact icNotSR h hic hn
theorem owl_93 : Entailed (owlAx 93) := by
  intro D M h x y hxy; exact procOrPB h (h.core.st.lyx_2 x y hxy).1
theorem owl_94 : Entailed (owlAx 94) := by
  intro D M h x y hxy; exact rd_occ h (occ_tr h) (h.core.st.lyx_2 x y hxy).2
theorem owl_96 : Entailed (owlAx 96) := by
  intro D M h x y hxy; exact procOrPB h (h.core.st.vvo_1 x y hxy).1
theorem owl_97 : Entailed (owlAx 97) := by
  intro D M h x y hxy
  obtain ⟨t, hb⟩ := (h.core.st.vvo_1 x y hxy).2
  exact rd_occ h (occ_str h) hb
theorem owl_98 : Entailed (owlAx 98) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.yci_1 x y).1 hxy
  obtain ⟨⟨hic, hn⟩, _, _⟩ := h.core.sp.lzw_1 x y t hr
  exact icNotSR h hic hn
theorem owl_99 : Entailed (owlAx 99) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.yci_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.thk_1 (h.core.sp.lzw_1 x y t hr).2.1
theorem owl_100 : Entailed (owlAx 100) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.epa_1 x y).1 hxy
  exact rd_occ h (occ_str h) (h.core.st.blj_1 x y t hr).1
theorem owl_101 : Entailed (owlAx 101) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.epa_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.thk_1 (h.core.st.blj_1 x y t hr).2.1
theorem owl_102 : Entailed (owlAx 102) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.fqc_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.ijx_1 (h.core.sd.cfs_1 x y t hr).1
theorem owl_103 : Entailed (owlAx 103) := by
  intro D M h x y hxy
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.fqc_1 x y).1 hxy
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.sd.cfs_1 x y t hr).2.1
theorem owl_105 : Entailed (owlAx 105) := by
  intro D M h x y hxy
  exact rd_occ h (occ_ti h) (h.core.tr.fwk_2 y x ((h.core.tr.bon_1 y x).2 hxy)).2
theorem owl_106 : Entailed (owlAx 106) := by
  intro D M h x y hxy
  exact rd_occ h (occ_tr h) (h.core.tr.fwk_2 y x ((h.core.tr.bon_1 y x).2 hxy)).1
theorem owl_108 : Entailed (owlAx 108) := by
  intro D M h x y hxy; exact rd_occ h (occ_tr h) (h.core.tr.fwk_2 x y hxy).1
theorem owl_109 : Entailed (owlAx 109) := by
  intro D M h x y hxy; exact rd_occ h (occ_ti h) (h.core.tr.fwk_2 x y hxy).2
theorem owl_111 : Entailed (owlAx 111) := by
  intro D M h x y hxy
  exact rd_occ h (occ_ti h) (h.core.tr.jtk_2 y x ((h.core.tr.wal_1 y x).2 hxy)).2
theorem owl_112 : Entailed (owlAx 112) := by
  intro D M h x y hxy
  exact rd_occ h (occ_tr h) (h.core.tr.jtk_2 y x ((h.core.tr.wal_1 y x).2 hxy)).1
theorem owl_114 : Entailed (owlAx 114) := by
  intro D M h x y hxy; exact rd_occ h (occ_tr h) (h.core.tr.jtk_2 x y hxy).1
theorem owl_115 : Entailed (owlAx 115) := by
  intro D M h x y hxy; exact rd_occ h (occ_ti h) (h.core.tr.jtk_2 x y hxy).2

end Owl2Verify.SemWeb.Full.Bfo
