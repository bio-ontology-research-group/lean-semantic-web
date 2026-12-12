import Owl2Verify.SemWeb.Full.SolidWac.Proofs2
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Proofs3

  Clauses about the outcome of authorized operations of the reference server.
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.SolidWac

variable (pol : Policy) (st : St) (rq : Req)

/-- With the pre-checks passed and the evaluation successful, `core` is `act`. -/
theorem core_act (hp : pre pol st rq = none)
    (ha : authorized pol.env st.aclStore rq.ctx (needsOf pol st rq) = true) :
    core pol st rq = act pol st rq := by
  unfold core; rw [hp]; simp only [Req.ctx] at ha; simp [ha]

/-- The ACL resource of the subject of an ACL resource is itself. -/
theorem acl_subject (u : Uri) (h : u.aux = some .acl) : u.subject.acl = u := by
  cases u; simp_all [Uri.subject, Uri.acl]

/-- Pre-checks of GET and HEAD on an auxiliary resource. -/
theorem pre_none_get_aux (hs : InScope st rq) (hm : rq.method = .GET ∨ rq.method = .HEAD)
    (ha : rq.uri.aux.isSome = true) : pre pol st rq = none := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  have ha' : rq.uri.aux.isNone = false := by cases h : rq.uri.aux <;> simp_all
  unfold pre preStorage prePatch
  rcases hm with hm | hm <;> simp [hs.1, hm, hr, ha']

theorem serve_wac_server_get_acl_without_representation :
    wac_server_get_acl_without_representation pol.env st rq (serve pol st rq).1 := by
  intro hs hm ha hn hauth
  have hp := pre_none_get_aux pol st rq hs hm (by simp [ha])
  have hneeds : needsOf pol st rq = opNeeds (.control rq.uri.subject) := by
    unfold needsOf reqNeeds; rcases hm with hm | hm <;> simp [ha, hm]
  rw [serve_fst, decorate_status, core_act pol st rq hp (by rw [hneeds]; exact hauth)]
  unfold act actGet; rcases hm with hm | hm <;> simp [hm, ha, hn, Resp.mk0]

theorem serve_wac_server_root_container_acl
    (hinv : wac_server_root_container_acl_authorization_control st) :
    wac_server_root_container_acl pol.env st rq (serve pol st rq).1 := by
  intro hs hm ha hst hacc hauth
  have hp := pre_none_get_aux pol st rq hs hm (by simp [ha])
  have hneeds : needsOf pol st rq = opNeeds (.control rq.uri.subject) := by
    unfold needsOf reqNeeds; rcases hm with hm | hm <;> simp [ha, hm]
  obtain ⟨a, g, h1, h2, _⟩ := hinv _ hst
  have hsub : rq.uri.subject.aux = none := by simp [Uri.subject]
  have ha1 : a = rq.uri := by
    simp [St.aclStore, hsub] at h1; rw [← h1, acl_subject _ ha]
  subst ha1
  have hg : st.auxGet? rq.uri = some g := h2
  rw [serve_fst, decorate_status, decorate_graph, core_act pol st rq hp (by rw [hneeds]; exact hauth)]
  unfold act actGet; rcases hm with hm | hm <;> simp [hm, ha, hg, hacc, negotiate, Resp.mk0]

/-- Pre-checks of an in-scope request without a body-type problem, outside the slash-redirect
and PATCH cases. -/
theorem pre_none_of (hs : InScope st rq)
    (h1 : ¬((rq.method = .PUT ∨ rq.method = .POST ∨ rq.method = .PATCH) ∧ rq.body.isSome = true ∧
      rq.contentType.isNone = true))
    (h2 : rq.method = .DELETE → Method.DELETE ∈ allowedMethods st rq.uri)
    (h3 : rq.uri.aux.isNone = true → (st.get? rq.uri).isNone = true → (st.get? rq.uri.twin).isSome = true →
      rq.method = .DELETE ∨ rq.method = .POST)
    (h4 : rq.method ≠ .PATCH) : pre pol st rq = none := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  unfold pre
  rw [if_neg (by simp [hs.1]), if_neg h1, hr]
  unfold preStorage
  dsimp only
  rw [if_neg (by intro ⟨hd, hn⟩; have := h2 hd; simp [List.elem_iff] at hn; exact hn this)]
  rw [if_neg (by
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨ha, hg⟩, ht⟩, hd⟩, hpo⟩ := hc
    rcases h3 ha hg ht with h | h <;> contradiction)]
  unfold prePatch
  split
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h4
  · rfl

theorem serve_sp_server_delete_protect_nonempty_container :
    sp_server_delete_protect_nonempty_container pol.env (needsOf pol st rq) st rq (serve pol st rq).1 (serve pol st rq).2 := by
  intro hs hm ha hst he hch hauth
  have hp : pre pol st rq = none := by
    apply pre_none_of pol st rq hs
    · simp [hm]
    · intro _; unfold allowedMethods; simp [List.elem_iff, hst]
    · intro _ _ _; exact Or.inl hm
    · simp [hm]
  have hc := core_act pol st rq hp hauth
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp he
  have hne : (st.children rq.uri).isEmpty = false := by
    cases h : st.children rq.uri <;> simp_all
  rw [serve_fst, serve_snd, decorate_status, decorate_bytes, hc]
  unfold act actDelete; simp [hm, ha, hr, hne, Resp.mk0]

theorem serve_sp_server_post_target_not_found :
    sp_server_post_target_not_found pol.env (needsOf pol st rq) st rq (serve pol st rq).1 := by
  intro hs hm ha hn hct hauth
  have hp : pre pol st rq = none := by
    apply pre_none_of pol st rq hs
    · simp [hm]; cases h : rq.contentType <;> simp_all
    · simp [hm]
    · intro _ _ _; exact Or.inr hm
    · simp [hm]
  have hn' : st.get? rq.uri = none := Option.isNone_iff_eq_none.mp hn
  rw [serve_fst, decorate_status, core_act pol st rq hp hauth]
  unfold act actPost; simp [hm, ha, hn', Resp.mk0]

/-- A PUT body triple of protected shape makes the reference server answer 409. -/
theorem serve_put_protected (hs : InScope st rq) (hm : rq.method = .PUT) (hc : rq.uri.isContainer = true)
    (he : (st.get? rq.uri).isSome = true) (hct : rq.contentType.isSome = true)
    (g : Graph) (hb : rq.body = some (.rdf g)) (t : Triple) (ht : t ∈ g) (hpt : protectedShape rq.uri t = true)
    (hauth : authorized pol.env st.aclStore rq.ctx (needsOf pol st rq) = true) :
    (serve pol st rq).1.status = 409 := by
  have ha : rq.uri.aux = none := by unfold Uri.isContainer at hc; simp at hc; exact hc.2
  have hp : pre pol st rq = none := by
    apply pre_none_of pol st rq hs
    · simp [hm, hb]; cases h : rq.contentType <;> simp_all
    · simp [hm]
    · intro _ hg _; simp_all
    · simp [hm]
  rw [serve_fst, decorate_status, core_act pol st rq hp hauth]
  have hany : g.any (protectedShape rq.uri) = true := List.any_eq_true.mpr ⟨t, ht, hpt⟩
  unfold act actPut bodyRes; simp [hm, ha, hb, hc, hany, Resp.mk0]

theorem serve_sp_server_protect_containment :
    sp_server_protect_containment pol.env (needsOf pol st rq) st rq (serve pol st rq).1 := by
  intro hs hm hc he hct ⟨g, hb, t, ht, h1, h2⟩ hauth
  apply serve_put_protected pol st rq hs hm hc he hct g hb t ht _ hauth
  unfold protectedShape; simp [h1, h2]

theorem serve_sp_server_protect_contained_resource_metadata :
    sp_server_protect_contained_resource_metadata pol.env (needsOf pol st rq) st rq (serve pol st rq).1 := by
  intro hs hm hc he hct ⟨g, hb, t, ht, hpt⟩ hauth
  exact serve_put_protected pol st rq hs hm hc he hct g hb t ht hpt hauth

/-! ## DELETE -/

/-- A successful DELETE of a subject resource leaves the state `st.del u`. -/
theorem serve_delete_state (hm : rq.method = .DELETE) (ha : rq.uri.aux = none)
    (h2 : Is2xx (serve pol st rq).1) : (serve pol st rq).2 = st.del rq.uri := by
  obtain ⟨hp, hauth⟩ := serve_2xx_authorized pol st rq h2
  have hc := core_act pol st rq hp hauth
  simp only [Is2xx, serve_fst, decorate_status, hc] at h2
  rw [serve_snd, hc]
  unfold act actDelete at *
  simp only [hm, ha] at *
  cases hg : st.get? rq.uri with
  | none => simp [hg, Resp.mk0] at h2
  | some r =>
    simp only [hg] at *
    by_cases hch : (st.children rq.uri).isEmpty = true
    · simp [hch]
    · simp [hch, Resp.mk0] at h2

theorem serve_sp_server_auxiliary_resources_management :
    sp_server_auxiliary_resources_management st rq (serve pol st rq).1 (serve pol st rq).2 := by
  intro hm ha h2
  rw [serve_delete_state pol st rq hm ha h2]
  constructor <;> simp [St.auxGet?, St.del, List.find?_filter] <;> intro a b _ h1 h2 <;> first | exact h1 | exact h2

theorem serve_sp_server_delete_remove_containment :
    sp_server_delete_remove_containment st rq (serve pol st rq).1 (serve pol st rq).2 := by
  intro hm ha h2 c
  rw [serve_delete_state pol st rq hm ha h2]
  simp [St.children, St.del]

/-! ## PUT and PATCH on auxiliary resources -/

/-- After `putAux u g`, `u` has representation `g`. -/
theorem putAux_get (u : Uri) (g : Graph) : (st.putAux u g).auxGet? u = some g := by
  unfold St.putAux St.auxGet?
  rw [List.find?_append]
  have : (st.aux.filter (fun p => p.1 != u)).find? (fun p => p.1 == u) = none := by
    rw [List.find?_eq_none]; intro x hx; simp at hx; simp [hx.2]
  simp [this]

/-- The error statuses of the patch algorithm. -/
theorem applyPatch_err (D : Option Graph) (p : Patch) (s : Nat) (h : applyPatch D p = .err s) :
    s = 409 ∨ s = 422 := by
  unfold applyPatch at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; simp) | simp at h

theorem serve_sp_server_put_patch_auxiliary_resource :
    sp_server_put_patch_auxiliary_resource rq (serve pol st rq).1 (serve pol st rq).2 := by
  intro hm ha h2
  obtain ⟨hp, hauth⟩ := serve_2xx_authorized pol st rq h2
  have hc := core_act pol st rq hp hauth
  simp only [Is2xx, serve_fst, decorate_status, hc] at h2
  rw [serve_snd, hc]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ha
  rcases hm with hm | hm
  · unfold act actPut at *
    simp only [hm, hk] at *
    split at h2
    · split at h2
      · simp [Is2xx, Resp.mk0] at h2
      · rename_i g _ _
        simp only [*] at *
        simp [putAux_get]
    · simp [Is2xx, Resp.mk0] at h2
  · unfold act actPatch at *
    simp only [hm, hk] at *
    split at h2
    · split at h2
      · rename_i s hs
        rcases applyPatch_err _ _ _ hs with h | h <;> simp [Is2xx, Resp.mk0, h] at h2
      · split at h2
        · simp [Is2xx, Resp.mk0] at h2
        · rename_i g hg _
          simp only [*] at *
          simp [putAux_get]
    · simp [Is2xx, Resp.mk0] at h2

end Owl2Verify.SemWeb.Full.SolidWac
