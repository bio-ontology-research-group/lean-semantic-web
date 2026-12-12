import Owl2Verify.SemWeb.Full.SolidWac.Clauses
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Proofs

  The reference server `serve` satisfies the header clauses (Link, Allow, Accept-*, WAC-Allow,
  CORS), the clauses decided before authorization (https redirect, 400, 405 for the root, 422),
  and the WAC authorization gate: every 2xx response and every change of state follows a
  successful WAC evaluation of the request's requirements, which include the normative
  requirements of WAC 5.3.1.
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.SolidWac

variable (pol : Policy) (st : St) (rq : Req)

/-! ## Structure of `serve` -/

theorem serve_fst : (serve pol st rq).1 = decorate pol st rq (core pol st rq).1 := rfl
theorem serve_snd : (serve pol st rq).2 = (core pol st rq).2 := rfl

theorem withCors_status (rs : Resp) : (withCors rq rs).status = rs.status := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_links (rs : Resp) : (withCors rq rs).links = rs.links := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_allow (rs : Resp) : (withCors rq rs).allow = rs.allow := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_location (rs : Resp) : (withCors rq rs).location = rs.location := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_graph (rs : Resp) : (withCors rq rs).graph = rs.graph := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_bytes (rs : Resp) : (withCors rq rs).bytes = rs.bytes := by
  unfold withCors; cases rq.origin <;> rfl
theorem withCors_contentType (rs : Resp) : (withCors rq rs).contentType = rs.contentType := by
  unfold withCors; cases rq.origin <;> rfl

theorem decorate_status (rs : Resp) : (decorate pol st rq rs).status = rs.status := by
  unfold decorate; rw [withCors_status]
theorem decorate_location (rs : Resp) : (decorate pol st rq rs).location = rs.location := by
  unfold decorate; rw [withCors_location]
theorem decorate_graph (rs : Resp) : (decorate pol st rq rs).graph = rs.graph := by
  unfold decorate; rw [withCors_graph]
theorem decorate_bytes (rs : Resp) : (decorate pol st rq rs).bytes = rs.bytes := by
  unfold decorate; rw [withCors_bytes]
theorem decorate_contentType (rs : Resp) : (decorate pol st rq rs).contentType = rs.contentType := by
  unfold decorate; rw [withCors_contentType]

/-- The in-scope flag of `decorate`. -/
theorem ins_true (h : InScope st rq) : (!rq.insecure && (st.storageOf rq.uri).isSome) = true := by
  rw [h.1, h.2]; rfl

/-- Links of any response. -/
theorem decorate_links (rs : Resp) :
    (decorate pol st rq rs).links =
      (if (!rq.insecure && (st.storageOf rq.uri).isSome) then linksFor pol st rq.uri else []) := by
  unfold decorate; rw [withCors_links]

/-- Allow of any response. -/
theorem decorate_allow (rs : Resp) :
    (decorate pol st rq rs).allow =
      (if (!rq.insecure && (st.storageOf rq.uri).isSome) then allowedMethods st rq.uri else []) := by
  unfold decorate; rw [withCors_allow]

/-- Headers of an in-scope response. -/
theorem decorate_inscope (rs : Resp) (h : InScope st rq) :
    (decorate pol st rq rs).links = linksFor pol st rq.uri ∧
    (decorate pol st rq rs).allow = allowedMethods st rq.uri ∧
    (decorate pol st rq rs).acceptPatch =
      (if (allowedMethods st rq.uri).contains .PATCH then [n3MediaType] else []) ∧
    (decorate pol st rq rs).acceptPost =
      (if (allowedMethods st rq.uri).contains .POST then rdfMediaTypes ++ ["*/*"] else []) ∧
    (decorate pol st rq rs).acceptPut =
      (if (allowedMethods st rq.uri).contains .PUT then rdfMediaTypes ++ ["*/*"] else []) ∧
    ((rq.method = .GET ∨ rq.method = .HEAD) → (decorate pol st rq rs).wacAllow.isSome = true) := by
  have hi := ins_true st rq h
  unfold decorate
  simp only [hi, ite_true]
  unfold withCors
  cases rq.origin <;> simp <;> intro hm <;> rcases hm with hm | hm <;> simp [hm]

/-- Accept-* headers follow Allow in every response. -/
theorem decorate_accepts (rs : Resp) :
    (decorate pol st rq rs).acceptPatch =
      (if (decorate pol st rq rs).allow.contains .PATCH then [n3MediaType] else []) ∧
    (decorate pol st rq rs).acceptPost =
      (if (decorate pol st rq rs).allow.contains .POST then rdfMediaTypes ++ ["*/*"] else []) ∧
    (decorate pol st rq rs).acceptPut =
      (if (decorate pol st rq rs).allow.contains .PUT then rdfMediaTypes ++ ["*/*"] else []) := by
  unfold decorate withCors
  cases rq.origin <;> simp

/-- CORS headers. -/
theorem decorate_cors (rs : Resp) (o : String) (h : rq.origin = some o) :
    (decorate pol st rq rs).acao = some o ∧ "Origin" ∈ (decorate pol st rq rs).vary ∧
    (decorate pol st rq rs).aceh = usedHeaders ∧
    (decorate pol st rq rs).acah = rq.acrh ++ ["Accept", "Authorization", "Content-Type"] := by
  unfold decorate withCors
  simp [h]

/-! ## Answers before authorization -/

/-- The statuses `prePatch` answers with. -/
theorem prePatch_status (r : Resp) (h : prePatch rq = some r) : r.status = 422 ∨ r.status = 415 := by
  unfold prePatch at h
  split at h
  · split at h
    · cases h; simp [Resp.mk0]
    · simp at h
  · cases h; simp [Resp.mk0]
  · simp at h

/-- The statuses of a refusal. -/
theorem denyStatus_vals : denyStatus pol rq = 404 ∨ denyStatus pol rq = 401 ∨ denyStatus pol rq = 403 := by
  unfold denyStatus; split
  · simp
  · split <;> simp

/-- The statuses `preStorage` answers with. -/
theorem preStorage_status (r : Resp) (h : preStorage pol st rq = some r) :
    r.status = 405 ∨ r.status = 301 ∨ r.status = 404 ∨ r.status = 401 ∨ r.status = 403 ∨
    r.status = 422 ∨ r.status = 415 := by
  unfold preStorage at h
  dsimp only at h
  split at h
  · cases h; simp [Resp.mk0]
  · split at h
    · split at h
      · cases h; simp [Resp.mk0]
      · cases h; simp only [Resp.mk0]; rcases denyStatus_vals pol rq with h | h | h <;> simp [h]
    · rcases prePatch_status rq r h with h | h <;> simp [h]

/-- `pre` never answers with a 2xx status. -/
theorem pre_not2xx (r : Resp) (h : pre pol st rq = some r) : ¬ Is2xx r := by
  unfold pre at h
  dsimp only at h
  simp only [Is2xx]
  split at h
  · cases h; simp [Resp.mk0]
  · split at h
    · cases h; simp [Resp.mk0]
    · split at h
      · cases h; simp [Resp.mk0]
      · rcases preStorage_status pol st rq r h with h | h | h | h | h | h | h <;> omega

/-- The authorization gate: a 2xx answer of `core` passed the pre-checks and a successful WAC
evaluation of `needsOf`. -/
theorem core_2xx_authorized (h : Is2xx (core pol st rq).1) :
    pre pol st rq = none ∧ authorized pol.env st.aclStore rq.ctx (needsOf pol st rq) = true := by
  unfold core at h
  split at h
  · rename_i r hr
    exact absurd h (pre_not2xx pol st rq r hr)
  · rename_i hn
    refine ⟨hn, ?_⟩
    split at h
    · assumption
    · exfalso
      simp only [Is2xx, Resp.mk0, denyStatus] at h
      split at h <;> (try split at h) <;> omega

/-- The authorization gate for state changes: a request that changes the state passed a
successful WAC evaluation. -/
theorem core_change_authorized (h : (core pol st rq).2 ≠ st) :
    pre pol st rq = none ∧ authorized pol.env st.aclStore rq.ctx (needsOf pol st rq) = true := by
  unfold core at h
  split at h
  · exact absurd rfl h
  · rename_i hn
    refine ⟨hn, ?_⟩
    split at h
    · assumption
    · exact absurd rfl h

/-- The gate for `serve`. -/
theorem serve_2xx_authorized (h : Is2xx (serve pol st rq).1) :
    pre pol st rq = none ∧ authorized pol.env st.aclStore rq.ctx (needsOf pol st rq) = true := by
  apply core_2xx_authorized
  simpa [serve_fst, Is2xx, decorate_status] using h

/-- Every requirement of a successful evaluation is granted. -/
theorem authorized_mem (env : Env) (S : AclStore) (ctx : Ctx) (ns : List Need) (n : Need)
    (h : authorized env S ctx ns = true) (hn : n ∈ ns) : needGranted env S ctx n = true := by
  unfold authorized at h
  rw [List.all_eq_true] at h
  exact h n hn

/-- A granted Write requirement grants an Append-or-Write requirement. -/
theorem granted_write_appendWrite (env : Env) (S : AclStore) (ctx : Ctx) (u : Uri)
    (h : needGranted env S ctx ⟨u, [.write]⟩ = true) :
    needGranted env S ctx ⟨u, [.append, .write]⟩ = true := by
  unfold needGranted at *
  split at h
  · simp at h
  · rename_i auths heq
    simp only [heq]
    simp at h ⊢
    exact Or.inr h


/-! ## WAC header clauses -/

theorem serve_wac_server_link_acl : wac_server_link_acl st rq (serve pol st rq).1 := by
  intro hs ha
  refine ⟨rq.uri.acl, by simp [St.aclStore, ha], ?_⟩
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  unfold linksFor; simp [ha]

/-- The `acl` links of `linksFor`. -/
theorem linksFor_acl (u : Uri) :
    (linksFor pol st u).filter (fun l => l.1 == "acl") = (if u.aux = none then [("acl", u.acl.str)] else []) := by
  unfold linksFor
  rcases h : st.storageOf u with _ | r <;> rcases ha : u.aux with _ | k
  all_goals (try cases k)
  all_goals simp [List.filter_append, V.solidStorageDescription, V.solidOwner, solidNs, List.filter_map]
  all_goals (repeat' split)
  all_goals (try simp [Function.comp_def])
  all_goals refine ⟨?_, ?_⟩
  all_goals intro a b
  · intro _ h1; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> subst h1 <;> decide
  · intro _ _ _ _ _ _ h1 _; subst h1; decide
  · intro _ h1; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> subst h1 <;> decide
  · intro _ _ _ _ _ _ h1 _; subst h1; decide

theorem serve_wac_server_resource_acl_max : wac_server_resource_acl_max (serve pol st rq).1 := by
  unfold wac_server_resource_acl_max
  rw [serve_fst, decorate_links]
  split
  · rw [linksFor_acl]; split <;> simp
  · simp

theorem serve_wac_server_wac_allow : wac_server_wac_allow st rq (serve pol st rq).1 := by
  intro hs hm
  rw [serve_fst]; exact (decorate_inscope pol st rq _ hs).2.2.2.2.2 hm

theorem serve_wac_server_cors_acao_acah : wac_server_cors_acao_acah rq (serve pol st rq).1 := by
  intro ho _
  obtain ⟨o, hoo⟩ := Option.isSome_iff_exists.mp ho
  have := decorate_cors pol st rq (core pol st rq).1 o hoo
  rw [serve_fst, this.1, this.2.2.2]
  simp

theorem serve_wac_server_cors_aceh_wac_allow : wac_server_cors_aceh_wac_allow rq (serve pol st rq).1 := by
  intro ho
  obtain ⟨o, hoo⟩ := Option.isSome_iff_exists.mp ho
  rw [serve_fst, (decorate_cors pol st rq _ o hoo).2.2.1]
  simp [usedHeaders]

/-! ## Solid header clauses -/

theorem serve_sp_server_link_storage (hinv : sp_server_storage_nonoverlapping st) :
    sp_server_link_storage st rq (serve pol st rq).1 := by
  intro hs hm
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  have ha : rq.uri.aux = none := (hinv.1 _ hm).2
  unfold linksFor; simp [ha, hm]

theorem serve_sp_server_storage_description : sp_server_storage_description st rq (serve pol st rq).1 := by
  intro hs _
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  exact ⟨pol.storageDescription r, by unfold linksFor; simp [hr]⟩

theorem serve_sp_server_storage_link_owner (hinv : sp_server_storage_nonoverlapping st) :
    sp_server_storage_link_owner pol.advertiseOwner st rq (serve pol st rq).1 := by
  intro hadv hs _ hm w hw
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  have ha : rq.uri.aux = none := (hinv.1 _ hm).2
  unfold linksFor
  simp only [ha, List.mem_append]
  right
  simp [hm, hadv]
  exact Or.inr hw

theorem serve_sp_server_basic_container : sp_server_basic_container st rq (serve pol st rq).1 := by
  intro hs hc
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  have ha : rq.uri.aux = none := by
    unfold Uri.isContainer at hc; simp at hc; exact hc.2
  unfold linksFor; simp [ha, hc]

theorem serve_sp_server_link_auxiliary_type : sp_server_link_auxiliary_type st rq (serve pol st rq).1 := by
  intro hs _ ha
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  unfold linksFor; simp [ha]

theorem serve_sp_server_allow_methods : sp_server_allow_methods st rq (serve pol st rq).1 := by
  intro hs _
  rw [serve_fst, (decorate_inscope pol st rq _ hs).2.1]

theorem serve_sp_server_accept_headers : sp_server_accept_headers st rq (serve pol st rq).1 := by
  intro _ _
  have h := decorate_accepts pol st rq (core pol st rq).1
  rw [serve_fst]
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [h.1]; simp [List.elem_iff, hp, n3MediaType]
  · rw [h.2.1]; simp [List.elem_iff, hp, rdfMediaTypes]
  · rw [h.2.2]; simp [List.elem_iff, hp, rdfMediaTypes]

theorem serve_sp_server_patch_n3_advertise : sp_server_patch_n3_advertise st rq (serve pol st rq).1 := by
  intro _ hp
  have h := decorate_accepts pol st rq (core pol st rq).1
  rw [serve_fst] at hp ⊢
  rw [h.1]; simp [List.elem_iff, hp, n3MediaType]

theorem serve_sp_accept_put_implies_put : sp_accept_put_implies_put (serve pol st rq).1 := by
  intro hp
  have h := decorate_accepts pol st rq (core pol st rq).1
  rw [serve_fst] at hp ⊢
  rw [h.2.2] at hp
  split at hp
  · rename_i hc; simpa [List.elem_iff] using hc
  · exact absurd rfl hp

theorem serve_sp_server_disallow_delete : sp_server_disallow_delete st rq (serve pol st rq).1 := by
  intro hs hm hseg ha
  rw [serve_fst, (decorate_inscope pol st rq _ hs).2.1]
  unfold allowedMethods
  rcases ha with ha | ha <;> simp [ha, hm, hseg, List.elem_iff]

theorem serve_sp_server_cors_acao_vary : sp_server_cors_acao_vary rq (serve pol st rq).1 := by
  intro o ho
  have := decorate_cors pol st rq (core pol st rq).1 o ho
  rw [serve_fst]; exact ⟨this.1, this.2.1⟩

theorem serve_sp_server_cors_aceh : sp_server_cors_aceh rq (serve pol st rq).1 := by
  intro ho
  obtain ⟨o, hoo⟩ := Option.isSome_iff_exists.mp ho
  rw [serve_fst, (decorate_cors pol st rq _ o hoo).2.2.1]
  exact ⟨fun _ h => h, by decide⟩

theorem serve_sp_server_cors_accept_acah : sp_server_cors_accept_acah rq (serve pol st rq).1 := by
  intro ho
  obtain ⟨o, hoo⟩ := Option.isSome_iff_exists.mp ho
  rw [serve_fst, (decorate_cors pol st rq _ o hoo).2.2.2]
  simp

/-! ## Clauses decided before authorization -/

theorem serve_sp_server_tls_https_redirect : sp_server_tls_https_redirect rq (serve pol st rq).1 := by
  intro hi
  rw [serve_fst, decorate_status, decorate_location]
  unfold core pre
  simp [hi, Resp.mk0]

theorem serve_sp_server_content_type_missing : sp_server_content_type_missing rq (serve pol st rq).1 := by
  intro hi hm hb hc
  rw [serve_fst, decorate_status]
  unfold core pre
  simp [hi, hb, hc]
  rcases hm with hm | hm | hm <;> simp [hm, Resp.mk0]

theorem serve_sp_server_delete_protect_root_container :
    sp_server_delete_protect_root_container st rq (serve pol st rq).1 := by
  intro hs hm hst hseg ha
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  have hnd : Method.DELETE ∉ allowedMethods st rq.uri := by
    unfold allowedMethods; rcases ha with ha | ha <;> simp [ha, hst, hseg, List.elem_iff]
  rw [serve_fst, decorate_status]
  unfold core pre preStorage
  simp [hs.1, hm, hr, hnd, Resp.mk0]

theorem serve_sp_server_patch_n3_invalid : sp_server_patch_n3_invalid st rq (serve pol st rq).1 := by
  intro hs hm hc hd htw
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  obtain ⟨d, hb, hp⟩ := hd
  have hc' : rq.contentType.isNone = false := by cases h : rq.contentType <;> simp_all
  have hpre : pre pol st rq = some (Resp.mk0 422) := by
    unfold pre preStorage prePatch
    simp only [hs.1, hm, hb, hr, hp, hc']
    by_cases ha : rq.uri.aux.isNone = true
    · by_cases hg : (st.get? rq.uri).isNone = true
      · have h3 : st.get? rq.uri.twin = none := Option.isNone_iff_eq_none.mp (htw ha hg)
        simp [ha, hg, h3]
      · simp [ha, hg]
    · simp [ha]
  rw [serve_fst, decorate_status]
  unfold core; rw [hpre]; rfl

end Owl2Verify.SemWeb.Full.SolidWac
