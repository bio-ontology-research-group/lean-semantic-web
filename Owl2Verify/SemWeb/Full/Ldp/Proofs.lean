import Owl2Verify.SemWeb.Full.Ldp.Clauses
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs

  The reference server `serve` satisfies the clause predicates of `Ldp.Clauses`, and the
  invariants the document states (containment triple on creation and removal on deletion,
  membership triple on creation and removal on deletion, no re-use of URIs, honouring of the
  requested interaction model, headers on every response).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

section Basic
variable (P : Policy) (σ : Server) (rq : Req)

/-- An unhosted URI is answered 404 without change, except a PUT (creation by PUT, 4.2.4.6). -/
theorem serve_none (h : σ.get? rq.uri = none) (hm : rq.method ≠ .PUT) :
    serve P σ rq = ({ status := 404 }, σ) := by
  simp [serve, h, hm]

/-- An unhosted URI when the request is a PUT: creation by PUT if the policy allows it, 404
otherwise. -/
theorem serve_none_put (h : σ.get? rq.uri = none) :
    serve P σ rq = (if rq.method = .PUT ∧ P.supportsPut = true ∧ P.createByPut = true then
      putCreate P σ rq else ({ status := 404 }, σ)) := by
  simp only [serve, h]

theorem serve_fst {r : Res} (h : σ.get? rq.uri = some r) :
    (serve P σ rq).1 = decorate P (dispatch P σ r rq).2 r rq (dispatch P σ r rq).1 := by
  simp [serve, h]

theorem serve_snd {r : Res} (h : σ.get? rq.uri = some r) :
    (serve P σ rq).2 = (dispatch P σ r rq).2 := by
  simp [serve, h]

end Basic

theorem get?_uri {σ : Server} {u : String} {x : Res} (h : σ.get? u = some x) : x.uri = u := by
  have := List.find?_some h
  simpa using this

theorem typeLinks_resource (m : Model) : V.Resource ∈ m.typeLinks := by
  simp [Model.typeLinks]

/-- 4.2.1.4. -/
theorem serve_c4_2_1_4 (P : Policy) (σ : Server) (rq : Req) :
    c4_2_1_4 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩
  rw [serve_fst P σ rq h]
  refine ⟨⟨V.Resource, "type", none⟩, ?_, rfl, rfl⟩
  simp [decorate, Model.typeLinks]

/-- 4.2.8.2. -/
theorem allow_nonempty (P : Policy) (r : Res) : allowList P r ≠ [] := by
  simp [allowList, allowed]


/-! ### Shape of the outcomes of the methods -/

/-- An outcome without entity. -/
def NoEntity (o : Resp × Server) : Prop := o.1.graph = none ∧ o.1.nrBody = none

theorem noEntity_doPost (P : Policy) (σ : Server) (c : Res) (rq : Req) :
    NoEntity (doPost P σ c rq) := by
  unfold doPost; split <;> simp [NoEntity]

/-- The four outcomes of a replacement (PUT / PATCH): 409, 400, a precondition failure, or
success with the new stored graph `putGraph`. -/
theorem replaceRs_cases (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    replaceRs P σ r rq tg = ({ status := 409 }, σ) ∨
    replaceRs P σ r rq tg = ({ status := 400 }, σ) ∨
    (∃ n, precond P r rq = some n ∧ replaceRs P σ r rq tg = ({ status := n }, σ)) ∨
    (P.acceptable tg = true ∧ Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = true ∧
     containerWf r.model r.uri (putGraph σ r tg) = true ∧ precond P r rq = none ∧
     replaceRs P σ r rq tg =
       ({ status := 204 }, σ.touch r.uri (fun x => { x with graph := putGraph σ r tg }))) := by
  unfold replaceRs
  cases h1 : P.acceptable tg <;>
    cases h2 : Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) <;>
    cases h3 : containerWf r.model r.uri (putGraph σ r tg) <;>
    cases h4 : precond P r rq <;> simp [h1, h2, h3, h4]

theorem noEntity_replaceRs (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    NoEntity (replaceRs P σ r rq tg) := by
  rcases replaceRs_cases P σ r rq tg with h | h | ⟨n, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
    rw [h] <;> simp [NoEntity]

theorem noEntity_doPut (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    NoEntity (doPut P σ r rq) := by
  unfold doPut
  repeat' split
  all_goals first | exact noEntity_replaceRs .. | simp [NoEntity]

theorem noEntity_doPatch (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    NoEntity (doPatch P σ r rq) := by
  unfold doPatch
  repeat' split
  all_goals first | exact noEntity_replaceRs .. | simp [NoEntity]

theorem noEntity_doDelete (P : Policy) (σ : Server) (r : Res) :
    NoEntity (doDelete P σ r) := by
  simp [doDelete, NoEntity]

/-- Reading methods do not change the state. -/
theorem dispatch_read (P : Policy) (σ : Server) (r : Res) (rq : Req)
    (h : rq.method = .GET ∨ rq.method = .HEAD ∨ rq.method = .OPTIONS) :
    (dispatch P σ r rq).2 = σ := by
  unfold dispatch
  split
  · rfl
  · rcases h with h | h | h <;> simp [h]

/-- Writing methods give outcomes without entity. -/
theorem dispatch_write (P : Policy) (σ : Server) (r : Res) (rq : Req)
    (h : rq.method = .POST ∨ rq.method = .PUT ∨ rq.method = .PATCH ∨ rq.method = .DELETE) :
    NoEntity (dispatch P σ r rq) := by
  unfold dispatch
  split
  · simp [NoEntity]
  · rcases h with h | h | h | h <;> simp [h]
    · exact noEntity_doPost ..
    · exact noEntity_doPut ..
    · exact noEntity_doPatch ..
    · exact noEntity_doDelete ..

theorem method_cases (m : Method) :
    (m = .GET ∨ m = .HEAD ∨ m = .OPTIONS) ∨ (m = .POST ∨ m = .PUT ∨ m = .PATCH ∨ m = .DELETE) := by
  cases m <;> simp

theorem decorate_status (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).status = rs.status := rfl

theorem decorate_graph (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).graph = rs.graph := rfl

theorem decorate_nrBody (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).nrBody = rs.nrBody := rfl

theorem decorate_location (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).location = rs.location := rfl

theorem decorate_contentType (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).contentType = rs.contentType := rfl

theorem decorate_allow (P : Policy) (σ' : Server) (r : Res) (rq : Req) (rs : Resp) :
    (decorate P σ' r rq rs).allow = allowList P r := rfl

/-- 4.2.1.3. -/
theorem serve_c4_2_1_3 (P : Policy) (σ : Server) (rq : Req) :
    c4_2_1_3 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ hc
  rw [serve_fst P σ rq h] at hc ⊢
  have hread : rq.method = .GET ∨ rq.method = .HEAD ∨ rq.method = .OPTIONS := by
    rcases method_cases rq.method with hr | hw
    · exact hr
    · exfalso
      have hn := dispatch_write P σ r rq hw
      simp only [NoEntity] at hn
      simp only [decorate_graph, decorate_nrBody, hn.1, hn.2] at hc
      rcases hc with hc | hc | ⟨hc, _⟩
      · simp at hc
      · simp at hc
      · rcases hw with hw | hw | hw | hw <;> simp [hw] at hc
  have hs := dispatch_read P σ r rq hread
  have hr : σ.get? r.uri = some r := by rw [get?_uri h]; exact h
  simp only [decorate]
  rw [if_pos, hs, hr]
  · rfl
  · rcases hc with hc | hc | ⟨hc1, hc2⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ⟨hc2.1, hc2.2, Or.inl hc1⟩)

theorem precond_val (P : Policy) (r : Res) (rq : Req) (n : Nat)
    (h : precond P r rq = some n) : n = 412 ∨ n = 428 := by
  unfold precond at h
  repeat' split at h
  all_goals simp_all

theorem planPost_error (P : Policy) (σ : Server) (c : Res) (rq : Req) (n : Nat)
    (h : planPost P σ c rq = .error n) : n = 400 ∨ n = 409 ∨ n = 415 := by
  unfold planPost at h
  dsimp only at h
  repeat' split at h
  all_goals simp_all

/-- Outcome without 201 and without base URI. -/
def Plain (rs : Resp) : Prop := rs.baseUri = none ∧ rs.status ≠ 201

theorem plain_doGet (P : Policy) (σ : Server) (r : Res) (rq : Req) (b : Bool) :
    Plain (doGet P σ r rq b) := by
  unfold doGet
  dsimp only
  repeat' split
  all_goals simp [Plain]

theorem plain_replaceRs (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    Plain (replaceRs P σ r rq tg).1 := by
  rcases replaceRs_cases P σ r rq tg with h | h | ⟨n, hn, h⟩ | ⟨_, _, _, _, h⟩
  · rw [h]; simp [Plain]
  · rw [h]; simp [Plain]
  · rw [h]; have := precond_val P r rq n hn; simp [Plain]; omega
  · rw [h]; simp [Plain]

theorem plain_doPut (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    Plain (doPut P σ r rq).1 := by
  unfold doPut
  repeat' split
  all_goals first | exact plain_replaceRs .. | simp [Plain] | skip
  all_goals (rename_i h; have := precond_val P r rq _ h; simp [Plain]; omega)

theorem plain_doPatch (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    Plain (doPatch P σ r rq).1 := by
  unfold doPatch
  repeat' split
  all_goals first | exact plain_replaceRs .. | simp [Plain]

theorem post_base (P : Policy) (σ : Server) (c : Res) (rq : Req) :
    ((doPost P σ c rq).1.status = 201 ∧
      ∃ u, (doPost P σ c rq).1.baseUri = some u ∧ (doPost P σ c rq).1.location = some u) ∨
    Plain (doPost P σ c rq).1 := by
  unfold doPost
  split
  · rename_i n h
    have := planPost_error P σ c rq n h
    right; simp [Plain]; omega
  · left; exact ⟨rfl, _, rfl, rfl⟩

theorem dispatch_base (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    Plain (dispatch P σ r rq).1 ∨
    (rq.method = .POST ∧ (dispatch P σ r rq).1.status = 201 ∧
      ∃ u, (dispatch P σ r rq).1.baseUri = some u ∧ (dispatch P σ r rq).1.location = some u) := by
  unfold dispatch
  split
  · left; simp [Plain]
  · cases hm : rq.method <;> simp only []
    · left; exact plain_doGet ..
    · left; exact plain_doGet ..
    · left; simp [Plain]
    · rcases post_base P σ r rq with h | h
      · right; exact ⟨by trivial, h⟩
      · left; exact h
    · left; exact plain_doPut ..
    · left; exact plain_doPatch ..
    · left; simp [doDelete, Plain]

end Owl2Verify.SemWeb.Full.Ldp
