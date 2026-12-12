import Owl2Verify.SemWeb.Full.Bfo.OwlEntailProps

/-!
# BFO 2020: the OWL class axioms are entailed by the first-order theory

Axioms 116 to 191 of `bfoCoreAxioms` (sub-class axioms, `ObjectAllValuesFrom` restrictions and
disjointness), each proved `Entailed` under the reading `owlOf` of `Bridge.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

theorem nswap {P Q : D → D → Prop} (h : ¬ ∃ x t, P x t ∧ Q x t) : ¬ ∃ x t, Q x t ∧ P x t :=
  fun ⟨x, t, hq, hp⟩ => h ⟨x, t, hp, hq⟩

/-- Disjointness of two OWL classes named by universals, from first-order disjointness. -/
theorem disj2 {M : TInterp D} (h : BFO2020T M) {a b : OClass} {ua ub : Universal}
    (ha : a.univ = some ua) (hb : b.univ = some ub)
    (hd : ¬ ∃ x t, M.instanceOf x (M.u ua) t ∧ M.instanceOf x (M.u ub) t) :
    ∀ x, ¬ ((owlOf M).cls a x ∧ (owlOf M).cls b x) := by
  intro x ⟨h1, h2⟩
  simp only [owlOf, owlCls, ha, hb] at h1 h2
  exact rdfType_disj h hd h1 h2

theorem pd2 {I : OInterp D} {a b : OClass} (hab : ∀ x, ¬ (I.cls a x ∧ I.cls b x)) :
    pairwiseDisjoint I [a, b] := by
  refine ⟨?_, ?_, trivial⟩
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd; subst hd; exact hab
  · intro d hd; simp at hd

theorem pd3 {I : OInterp D} {a b c : OClass} (hab : ∀ x, ¬ (I.cls a x ∧ I.cls b x))
    (hac : ∀ x, ¬ (I.cls a x ∧ I.cls c x)) (hbc : ∀ x, ¬ (I.cls b x ∧ I.cls c x)) :
    pairwiseDisjoint I [a, b, c] := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact hab
    · exact hac
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd; subst hd; exact hbc
  · intro d hd; simp at hd

theorem pd4 {I : OInterp D} {a b c e : OClass} (hab : ∀ x, ¬ (I.cls a x ∧ I.cls b x))
    (hac : ∀ x, ¬ (I.cls a x ∧ I.cls c x)) (hae : ∀ x, ¬ (I.cls a x ∧ I.cls e x))
    (hbc : ∀ x, ¬ (I.cls b x ∧ I.cls c x)) (hbe : ∀ x, ¬ (I.cls b x ∧ I.cls e x))
    (hce : ∀ x, ¬ (I.cls c x ∧ I.cls e x)) :
    pairwiseDisjoint I [a, b, c, e] := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact hab
    · exact hac
    · exact hae
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact hbc
    · exact hbe
  · intro d hd; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd; subst hd; exact hce
  · intro d hd; simp at hd

/-! ## Named sub-classes -/

theorem owl_116 : Entailed (owlAx 116) := by
  intro D M h x hx
  obtain ⟨t, ht⟩ := inst_of_rdfType h hx
  exact h.core.ud.vgn_1 x ⟨t, Or.inl ht⟩
theorem owl_119 : Entailed (owlAx 119) := by
  intro D M h x hx
  obtain ⟨t, ht⟩ := inst_of_rdfType h hx
  exact h.core.ud.vgn_1 x ⟨t, Or.inr ht⟩
theorem owl_120 : Entailed (owlAx 120) := fun _ _ h _ hx => rdfType_sub h h.core.ud.wyq_1 hx
theorem owl_122 : Entailed (owlAx 122) := fun _ _ h _ hx => rdfType_sub h h.core.ud.bre_1 hx
theorem owl_124 : Entailed (owlAx 124) := fun _ _ h _ hx => rdfType_sub h h.core.ud.ejl_1 hx
theorem owl_127 : Entailed (owlAx 127) := fun _ _ h _ hx => rdfType_sub h h.core.ud.abo_1 hx
theorem owl_129 : Entailed (owlAx 129) := fun _ _ h _ hx => rdfType_sub h h.core.ud.les_1 hx
theorem owl_132 : Entailed (owlAx 132) := fun _ _ h _ hx => rdfType_sub h h.core.ud.lso_1 hx
theorem owl_136 : Entailed (owlAx 136) := fun _ _ h _ hx => rdfType_sub h h.core.ud.fxd_1 hx
theorem owl_138 : Entailed (owlAx 138) := fun _ _ h _ hx => rdfType_sub h h.core.ud.qix_1 hx
theorem owl_140 : Entailed (owlAx 140) := fun _ _ h _ hx => rdfType_sub h h.core.ud.abh_1 hx
theorem owl_142 : Entailed (owlAx 142) := fun _ _ h _ hx => rdfType_sub h h.core.ud.nbm_1 hx
theorem owl_143 : Entailed (owlAx 143) := fun _ _ h _ hx => rdfType_sub h h.core.ud.dhv_1 hx
theorem owl_144 : Entailed (owlAx 144) := fun _ _ h _ hx => rdfType_sub h h.core.ud.tcp_1 hx
theorem owl_145 : Entailed (owlAx 145) := fun _ _ h _ hx => rdfType_sub h h.core.ud.lal_1 hx
theorem owl_146 : Entailed (owlAx 146) := fun _ _ h _ hx => rdfType_sub h h.core.ud.fzn_1 hx
theorem owl_148 : Entailed (owlAx 148) := fun _ _ h _ hx => rdfType_sub h h.core.ud.fda_1 hx
theorem owl_149 : Entailed (owlAx 149) := fun _ _ h _ hx => rdfType_sub h h.core.ud.apt_1 hx
theorem owl_151 : Entailed (owlAx 151) := fun _ _ h _ hx => rdfType_sub h h.core.ud.tcd_1 hx
theorem owl_155 : Entailed (owlAx 155) := fun _ _ h _ hx => rdfType_sub h h.core.ud.vbm_1 hx
theorem owl_156 : Entailed (owlAx 156) := fun _ _ h _ hx => rdfType_sub h h.core.ud.zyw_1 hx
theorem owl_157 : Entailed (owlAx 157) := fun _ _ h _ hx => rdfType_sub h h.core.ud.lnj_1 hx
theorem owl_158 : Entailed (owlAx 158) := fun _ _ h _ hx => rdfType_sub h h.core.ud.xot_1 hx
theorem owl_163 : Entailed (owlAx 163) := fun _ _ h _ hx => rdfType_sub h h.core.ud.fpd_1 hx
theorem owl_167 : Entailed (owlAx 167) := fun _ _ h _ hx => rdfType_sub h h.core.ud.faf_1 hx
theorem owl_171 : Entailed (owlAx 171) := fun _ _ h _ hx => rdfType_sub h h.core.ud.tgs_1 hx
theorem owl_174 : Entailed (owlAx 174) := fun _ _ h _ hx => rdfType_sub h h.core.ud.bzp_1 hx
theorem owl_175 : Entailed (owlAx 175) := fun _ _ h _ hx => rdfType_sub h h.core.ud.dhy_1 hx
theorem owl_177 : Entailed (owlAx 177) := fun _ _ h _ hx => rdfType_sub h h.core.ud.taj_1 hx
theorem owl_178 : Entailed (owlAx 178) := fun _ _ h _ hx => rdfType_sub h h.core.ud.kfj_1 hx
theorem owl_180 : Entailed (owlAx 180) := fun _ _ h _ hx => rdfType_sub h h.core.ud.xlm_1 hx
theorem owl_182 : Entailed (owlAx 182) := fun _ _ h _ hx => rdfType_sub h h.core.ud.pvu_1 hx
theorem owl_184 : Entailed (owlAx 184) := fun _ _ h _ hx => rdfType_sub h h.core.ud.zuj_1 hx
theorem owl_185 : Entailed (owlAx 185) := fun _ _ h _ hx => rdfType_sub h h.core.ud.fye_1 hx
theorem owl_186 : Entailed (owlAx 186) := fun _ _ h _ hx => rdfType_sub h h.core.ud.bjp_1 hx

/-! ## Disjointness -/

theorem owl_118 : Entailed (owlAx 118) := fun _ _ h => pd2 (disj2 h rfl rfl h.core.ud.wrf_2)
theorem owl_137 : Entailed (owlAx 137) := fun _ _ h => pd2 (disj2 h rfl rfl h.core.ud.bwk_2)
theorem owl_139 : Entailed (owlAx 139) := fun _ _ h => pd2 (disj2 h rfl rfl (nswap h.core.ud.ksk_2))
theorem owl_166 : Entailed (owlAx 166) := fun _ _ h => pd2 (disj2 h rfl rfl h.core.ud.zkj_2)
theorem owl_170 : Entailed (owlAx 170) := fun _ _ h => pd2 (disj2 h rfl rfl h.core.ud.sij_2)
theorem owl_187 : Entailed (owlAx 187) := fun _ _ h =>
  pd3 (disj2 h rfl rfl (nswap h.core.ud.cig_1.1)) (disj2 h rfl rfl h.core.ud.cig_1.2.2)
    (disj2 h rfl rfl h.core.ud.cig_1.2.1)
theorem owl_188 : Entailed (owlAx 188) := fun _ _ h =>
  pd3 (disj2 h rfl rfl (nswap h.core.ud.twc_1.1)) (disj2 h rfl rfl h.core.ud.twc_1.2.2)
    (disj2 h rfl rfl h.core.ud.twc_1.2.1)
theorem owl_189 : Entailed (owlAx 189) := fun _ _ h =>
  pd4 (disj2 h rfl rfl (nswap h.core.ud.mem_1.2.2.2.2.1))
    (disj2 h rfl rfl (nswap h.core.ud.mem_1.2.2.1))
    (disj2 h rfl rfl (nswap h.core.ud.mem_1.2.2.2.2.2))
    (disj2 h rfl rfl (nswap h.core.ud.mem_1.1))
    (disj2 h rfl rfl h.core.ud.mem_1.2.2.2.1)
    (disj2 h rfl rfl h.core.ud.mem_1.2.1)
theorem owl_190 : Entailed (owlAx 190) := fun _ _ h =>
  pd4 (disj2 h rfl rfl (nswap h.core.ud.luc_1.2.1))
    (disj2 h rfl rfl (nswap h.core.ud.luc_1.2.2.2.1))
    (disj2 h rfl rfl h.core.ud.luc_1.2.2.2.2.2)
    (disj2 h rfl rfl h.core.ud.luc_1.1)
    (disj2 h rfl rfl h.core.ud.luc_1.2.2.1)
    (disj2 h rfl rfl h.core.ud.luc_1.2.2.2.2.1)
theorem owl_191 : Entailed (owlAx 191) := fun _ _ h =>
  pd3 (disj2 h rfl rfl (nswap h.core.ud.sjf_1.1)) (disj2 h rfl rfl h.core.ud.sjf_1.2.2)
    (disj2 h rfl rfl h.core.ud.sjf_1.2.1)

/-! ## Universal restrictions over occurrent relations -/

theorem owl_125 : Entailed (owlAx 125) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hxx := (h.core.tr.tvx_3 x _).1 t ⟨hxt, hxt⟩
  exact rd_occ h (occ_tr h) ((h.core.om.gjl_2 x y hy).1 hxx)
theorem owl_126 : Entailed (owlAx 126) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hxx := (h.core.tr.tvx_3 x _).1 t ⟨hxt, hxt⟩
  exact rd_occ h (occ_tr h) ((h.core.tr.mjn_2 x y hy).1 hxx)
theorem owl_130 : Entailed (owlAx 130) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  obtain ⟨t', hyt⟩ := (h.core.om.myl_1 x y hy).1 ⟨t, hxt⟩
  exact rd_occ h (occ_str h) hyt
theorem owl_131 : Entailed (owlAx 131) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  obtain ⟨t', hyt⟩ := (h.core.om.myl_1 x y (h.core.tr.bal_1 x y hy)).1 ⟨t, hxt⟩
  exact rd_occ h (occ_str h) hyt
theorem owl_133 : Entailed (owlAx 133) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  exact procOrPB h (h.core.om.ccz_1 x y hy ⟨t, hxt⟩)
theorem owl_134 : Entailed (owlAx 134) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  obtain ⟨t', hyt⟩ := h.core.om.csk_1 x y hy ⟨t, hxt⟩
  exact rd_occ h (occ_process h) hyt
theorem owl_135 : Entailed (owlAx 135) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  obtain ⟨t', hyt⟩ := h.core.om.csk_1 x y (h.core.tr.bal_1 x y hy) ⟨t, hxt⟩
  exact rd_occ h (occ_process h) hyt
theorem owl_159 : Entailed (owlAx 159) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  obtain ⟨t', hyt⟩ := h.core.om.hdk_1 x y hy ⟨t, hxt⟩
  exact rd_occ h (occ_pb h) hyt
theorem owl_160 : Entailed (owlAx 160) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hop : M.hasOccurrentPart x y :=
    (h.core.om.yvi_1 y x).1 (h.core.tr.bal_1 y x ((h.core.tr.boo_1 y x).2 hy))
  obtain ⟨t', hyt⟩ := h.core.om.hdk_1 x y hop ⟨t, hxt⟩
  exact rd_occ h (occ_pb h) hyt
theorem owl_161 : Entailed (owlAx 161) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  exact procOrPB h (h.core.om.ptm_1 x y hy ⟨t, hxt⟩)
theorem owl_162 : Entailed (owlAx 162) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  exact procOrPB h (h.core.om.ptm_1 x y (h.core.tr.bal_1 x y hy) ⟨t, hxt⟩)
theorem owl_164 : Entailed (owlAx 164) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hxx := (h.core.tr.tvx_3 x _).1 t ⟨hxt, h.core.ud.fpd_1 t x hxt⟩
  rcases h.core.tr.eeg_2 x y hy hxx with h1 | h0
  · exact Or.inl (rd_occ h (occ_1dtr h) h1)
  · exact Or.inr (Or.inl (rd_occ h (occ_0dtr h) h0))
theorem owl_165 : Entailed (owlAx 165) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hxx := (h.core.tr.tvx_3 x _).1 t ⟨hxt, h.core.ud.fpd_1 t x hxt⟩
  exact rd_occ h (occ_1dtr h) (h.core.tr.mei_2 x y hy hxx)
theorem owl_183 : Entailed (owlAx 183) := by
  intro D M h x hx y hy
  obtain ⟨t, hxt⟩ := inst_of_rdfType h hx
  have hxx := (h.core.tr.tvx_3 x _).1 t ⟨hxt, h.core.ud.pvu_1 t x hxt⟩
  exact rd_occ h (occ_0dtr h) (h.core.tr.bnt_2 x y hy hxx)

/-! ## Universal restrictions over time-indexed relations (read at some time) -/

theorem owl_117 : Entailed (owlAx 117) := by
  intro D M h x hx y hs
  obtain ⟨t, _, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.ghs_1 (h.core.cm.bdd_1 x y t hr).2.1
theorem owl_121 : Entailed (owlAx 121) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.otk_1
    ((h.core.cm.cez_2 x y t hr).1 (inst_of_rdfType_at h hx hex))
theorem owl_123 : Entailed (owlAx 123) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.thk_1
    ((h.core.cm.kbr_2 x y t hr).1 (inst_of_rdfType_at h hx hex))
theorem owl_128 : Entailed (owlAx 128) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  rcases h.core.cm.hbn_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with h2 | h1 | h0
  · exact Or.inl (rdfType_of_rigid h h.core.ud.uld_1 h2)
  · exact Or.inr (Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.bld_1 h1)))
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.vsa_1 h0))
theorem owl_141 : Entailed (owlAx 141) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.vsa_1 (h.core.cm.bfv_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_147 : Entailed (owlAx 147) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  rcases h.core.cm.wne_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with h1 | h0
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.bld_1 h1))
  · exact Or.inl (rdfType_of_rigid h h.core.ud.vsa_1 h0)
theorem owl_150 : Entailed (owlAx 150) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.thk_1 (h.core.cm.fzg_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_152 : Entailed (owlAx 152) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hs
  rcases h.core.cm.izr_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with hsi | hm
  · exact Or.inl (rdfType_of_rigid h h.core.ud.txn_1 hsi)
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.opd_1 hm))
theorem owl_153 : Entailed (owlAx 153) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  rcases h.core.cm.mjj_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with hsi | hc
  · exact Or.inl (rdfType_of_rigid h h.core.ud.txn_1 hsi)
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.yuh_1 hc))
theorem owl_154 : Entailed (owlAx 154) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.yci_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.qpr_1 (h.core.st.uqb_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_168 : Entailed (owlAx 168) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.lzq_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.opd_1 (h.core.cm.dok_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_169 : Entailed (owlAx 169) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  rcases h.core.cm.mic_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with hsi | hc | hm
  · exact Or.inl (rdfType_of_rigid h h.core.ud.txn_1 hsi)
  · exact Or.inr (Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.yuh_1 hc)))
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.opd_1 hm))
theorem owl_172 : Entailed (owlAx 172) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.spm_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.yuh_1 (h.core.sp.wte_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_173 : Entailed (owlAx 173) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.yuh_1 (h.core.cm.ixo_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_176 : Entailed (owlAx 176) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  rcases h.core.cm.cwp_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩ with hl | hp
  · exact Or.inl (rdfType_of_rigid h h.core.ud.ylr_1 hl)
  · exact Or.inr (Or.inl (rdfType_of_rigid h h.core.ud.cqf_1 hp))
theorem owl_179 : Entailed (owlAx 179) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.yuh_1 (h.core.cm.ysp_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)
theorem owl_181 : Entailed (owlAx 181) := by
  intro D M h x hx y hs
  obtain ⟨t, hex, _, hr⟩ := (h.temporalized.jvz_1 x y).1 hs
  exact rdfType_of_rigid h h.core.ud.cqf_1 (h.core.cm.jqd_1 x y t ⟨hr, inst_of_rdfType_at h hx hex⟩)

end Owl2Verify.SemWeb.Full.Bfo
