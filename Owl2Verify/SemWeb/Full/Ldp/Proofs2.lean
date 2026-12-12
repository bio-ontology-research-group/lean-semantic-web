import Owl2Verify.SemWeb.Full.Ldp.Proofs
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs2

  Conformance of `serve` to the header and negotiation clauses (4.2.1.x, 4.2.2.x, 4.2.7.1,
  4.2.8.x, 4.3.1.4, 4.3.2.x, 4.4.1.2, 5.2.1.4, 5.2.1.5, 5.2.8.1, 7.1.2).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

theorem mem_allowList (P : Policy) (r : Res) (m : Method) :
    m ∈ allowList P r ↔ allowed P r m = true := by
  cases m <;> simp [allowList]

/-- The options headers hold on every response to an LDPR (4.2.2.2, 4.2.7.1, 5.2.3.13). -/
theorem optionsHeaders_decorate (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    OptionsHeaders (decorate P σ' r rq rs) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [decorate] using allow_nonempty P r
  · intro h
    simp only [decorate, mem_allowList] at h ⊢
    simp [h]
  · intro h
    simp only [decorate, mem_allowList] at h ⊢
    simp [h]

/-- 4.2.2.2. -/
theorem serve_c4_2_2_2 (P : Policy) (σ : Server) (rq : Req) : c4_2_2_2 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ _
  rw [serve_fst P σ rq h]
  exact optionsHeaders_decorate ..

/-- 4.2.7.1. -/
theorem serve_c4_2_7_1 (P : Policy) (σ : Server) (rq : Req) : c4_2_7_1 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ _ hm
  rw [serve_fst P σ rq h] at hm ⊢
  exact (optionsHeaders_decorate P _ r rq _).2.2 hm

/-- 5.2.3.13. -/
theorem serve_c5_2_3_13 (P : Policy) (σ : Server) (rq : Req) : c5_2_3_13 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ _ hm
  rw [serve_fst P σ rq h] at hm ⊢
  exact (optionsHeaders_decorate P _ r rq _).2.1 hm

/-- 7.1.2. -/
theorem serve_c7_1_2 (P : Policy) (σ : Server) (rq : Req) : c7_1_2 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩
  rw [serve_fst P σ rq h]
  simp only [decorate, mem_allowList]
  by_cases hp : allowed P r .POST = true <;> simp [hp]

/-- 4.2.8.2 (first form). -/
theorem serve_c4_2_8_2 (P : Policy) (σ : Server) (rq : Req) : c4_2_8_2 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ _
  rw [serve_fst P σ rq h]
  refine ⟨by simpa [decorate] using allow_nonempty P r, ?_⟩
  intro m _
  cases m <;> simp

/-- 4.2.8.1. -/
theorem serve_c4_2_8_1 (P : Policy) (σ : Server) (rq : Req) : c4_2_8_1 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ hm
  rw [serve_fst P σ rq h]
  simp [dispatch, allowed, hm, decorate, Is2xx]

/-- Statuses of the writing outcomes are never 405. -/
theorem ne405_doGet (P : Policy) (σ : Server) (r : Res) (rq : Req) (b : Bool) :
    (doGet P σ r rq b).status ≠ 405 := by
  unfold doGet
  dsimp only
  repeat' split
  all_goals simp

theorem ne405_replaceRs (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    (replaceRs P σ r rq tg).1.status ≠ 405 := by
  rcases replaceRs_cases P σ r rq tg with h | h | ⟨n, hn, h⟩ | ⟨_, _, _, _, h⟩
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; have := precond_val P r rq n hn; simp; omega
  · rw [h]; simp

theorem ne405_doPut (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    (doPut P σ r rq).1.status ≠ 405 := by
  unfold doPut
  repeat' split
  all_goals first
    | exact (ne405_replaceRs _ _ _ _ _)
    | (simp; done)
    | (have := precond_val P r rq _ ‹_›; simp; omega)

theorem ne405_doPatch (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    (doPatch P σ r rq).1.status ≠ 405 := by
  unfold doPatch
  repeat' split
  all_goals first
    | exact (ne405_replaceRs _ _ _ _ _)
    | (simp; done)

theorem ne405_doPost (P : Policy) (σ : Server) (c : Res) (rq : Req) :
    (doPost P σ c rq).1.status ≠ 405 := by
  unfold doPost
  split
  · rename_i n h
    have := planPost_error P σ c rq n h
    simp; omega
  · simp

/-- 4.2.8.2 (second form): 405 iff the method is not allowed. -/
theorem serve_c4_2_8_2' (P : Policy) (σ : Server) (rq : Req) : c4_2_8_2' σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩
  rw [serve_fst P σ rq h]
  simp only [decorate_status, decorate_allow, mem_allowList]
  unfold dispatch
  by_cases ha : allowed P r rq.method = true
  · simp only [ha]
    cases hm : rq.method <;> simp [ne405_doGet, ne405_doPut, ne405_doPatch, ne405_doPost,
      doDelete]
  · simp [ha]

/-- 4.2.1.5. -/
theorem serve_c4_2_1_5 (P : Policy) (σ : Server) (rq : Req) : c4_2_1_5 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩
  rw [serve_fst P σ rq h]
  rcases dispatch_base P σ r rq with ⟨hb, hn⟩ | ⟨hm, hs, hb⟩
  · simp only [decorate, hb]
    rw [if_neg]
    intro ⟨h1, h2⟩; exact hn h2
  · obtain ⟨u, hbu, hlu⟩ := hb
    rw [if_pos ⟨hm, hs⟩]
    simp [decorate, hbu, hlu]

/-- 4.2.1.6, the MAY: the link on every 4xx answer to POST, PUT, PATCH. -/
theorem serve_c4_2_1_6_all4xx (P : Policy) (σ : Server) (rq : Req) :
    c4_2_1_6_all4xx σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ hm h4
  rw [serve_fst P σ rq h] at h4 ⊢
  refine ⟨⟨P.constraints, V.constrainedBy, some rq.uri⟩, ?_, rfl, rfl⟩
  simp only [Is4xx, decorate_status] at h4
  simp [decorate, hm, h4]

/-- 4.2.1.6. -/
theorem serve_c4_2_1_6 (P : Policy) (σ : Server) (rq : Req) : c4_2_1_6 P σ rq (serve P σ rq).1 := by
  rintro ⟨r, h, hc⟩ h4
  have hm : rq.method = .POST ∨ rq.method = .PUT ∨ rq.method = .PATCH := by
    rcases hc with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm]
  rw [serve_fst P σ rq h] at h4 ⊢
  refine ⟨⟨P.constraints, V.constrainedBy, some rq.uri⟩, ?_, rfl, rfl, rfl⟩
  simp only [Is4xx, decorate_status] at h4
  simp [decorate, hm, h4]

/-- 4.2.2.1. -/
theorem serve_c4_2_2_1 (P : Policy) (σ : Server) (rq : Req) : c4_2_2_1 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ hm
  rw [serve_fst P σ rq h]
  simp only [decorate_status]
  simp [dispatch, allowed, hm, doGet]
  repeat' split
  all_goals simp

/-- 5.2.1.4 and 4.4.1.2 (a model's own type link is on every response). -/
theorem serve_typeLink (P : Policy) (σ : Server) (rq : Req) (r : Res) (h : Hosted σ rq r) :
    HasTypeLink (serve P σ rq).1 r.model.cls.iri := by
  rw [serve_fst P σ rq h]
  refine ⟨⟨r.model.cls.iri, "type", none⟩, ?_, rfl, rfl⟩
  simp [decorate, Model.typeLinks]

theorem serve_c5_2_1_4 (P : Policy) (σ : Server) (rq : Req) : c5_2_1_4 σ rq (serve P σ rq).1 := by
  intro r h _
  exact serve_typeLink P σ rq r h

theorem serve_c4_4_1_2 (P : Policy) (σ : Server) (rq : Req) : c4_4_1_2 σ rq (serve P σ rq).1 := by
  intro r h hm
  have := serve_typeLink P σ rq r h
  simpa [hm, Model.cls, LdpClass.iri] using this

/-- 5.2.8.1. -/
theorem serve_c5_2_8_1 (P : Policy) (σ : Server) (rq : Req) : c5_2_8_1 σ rq (serve P σ rq).1 := by
  intro r a h hd
  have hu := get?_uri h
  rw [serve_fst P σ rq h]
  simp [decorate, hd, hu]

end Owl2Verify.SemWeb.Full.Ldp
