import Owl2Verify.SemWeb.Full.SolidWac.Proofs3
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Proofs4

  Statuses and content of every answer of the reference server (401 rather than 403 for
  unauthenticated requests, Content-Type on content, the slash redirect only after
  authorization), state invariants (storages and owners), and the clauses that are properties
  of the server's definitions (methods supported, containment correspondence, URI of POST,
  N3 Patch step 3, content negotiation).
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.SolidWac

variable (pol : Policy) (st : St) (rq : Req)

/-! ## Statuses and content of `act` -/

/-- The statuses `act` answers with. -/
theorem act_status : (act pol st rq).1.status ∈ [200, 201, 204, 404, 405, 406, 409, 415, 422] := by
  unfold act
  split
  all_goals first
    | (unfold actGet; dsimp only; repeat' split)
    | (unfold actPost; dsimp only; repeat' split)
    | (unfold actPut; dsimp only; repeat' split)
    | (unfold actPatch; dsimp only; repeat' split)
    | (unfold actDelete; dsimp only; repeat' split)
    | skip
  all_goals (try simp [Resp.mk0])
  all_goals (rcases applyPatch_err _ _ _ (by assumption) with h | h <;> simp [h])

/-- `act` sets a Content-Type whenever it sends content. -/
theorem act_contentType :
    ((act pol st rq).1.graph.isSome = true ∨ (act pol st rq).1.bytes.isSome = true) →
    (act pol st rq).1.contentType.isSome = true := by
  unfold act
  split
  all_goals first
    | (unfold actGet; dsimp only; repeat' split)
    | (unfold actPost; dsimp only; repeat' split)
    | (unfold actPut; dsimp only; repeat' split)
    | (unfold actPatch; dsimp only; repeat' split)
    | (unfold actDelete; dsimp only; repeat' split)
    | skip
  all_goals simp [Resp.mk0]

/-- `pre` answers carry no content. -/
theorem pre_noContent (r : Resp) (h : pre pol st rq = some r) : r.graph = none ∧ r.bytes = none := by
  unfold pre at h; dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; simp [Resp.mk0])
    | (unfold preStorage at h; dsimp only at h; repeat' split at h)
    | simp at h
  all_goals first
    | (cases h; simp [Resp.mk0])
    | (unfold prePatch at h; repeat' split at h)
    | simp at h
  all_goals first
    | (cases h; simp [Resp.mk0])
    | simp at h

/-- A 403 or a 301 to the slash twin from `pre`: the former is a refusal, the latter follows a
successful read evaluation of the twin. -/
theorem pre_403_301 (r : Resp) (hi : rq.insecure = false) (h : pre pol st rq = some r) :
    (r.status = 403 → denyStatus pol rq = 403) ∧
    (r.status = 301 → authorized pol.env st.aclStore rq.ctx (opNeeds (.read rq.uri.twin)) = true) := by
  unfold pre at h; simp only [hi, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h; simp [Resp.mk0]
  · split at h
    · cases h; simp [Resp.mk0]
    · unfold preStorage at h; dsimp only at h
      split at h
      · cases h; simp [Resp.mk0]
      · split at h
        · split at h
          · rename_i hau; cases h; simp [Resp.mk0, Req.ctx]; exact hau
          · cases h; simp only [Resp.mk0]
            rcases denyStatus_vals pol rq with h | h | h <;> simp [h]
        · unfold prePatch at h
          repeat' split at h
          all_goals first | (cases h; simp [Resp.mk0]) | simp at h

theorem serve_sp_server_unauthenticated : sp_server_unauthenticated rq (serve pol st rq).1 := by
  intro hag h403
  have hd : denyStatus pol rq ≠ 403 := by unfold denyStatus; simp [hag]; split <;> simp
  rw [serve_fst, decorate_status] at h403
  unfold core at h403
  split at h403
  · rename_i r hr
    by_cases hi : rq.insecure = true
    · unfold pre at hr; simp [hi] at hr; cases hr; simp [Resp.mk0] at h403
    · exact hd ((pre_403_301 pol st rq r (by simpa using hi) hr).1 h403)
  · split at h403
    · have := act_status pol st rq; rw [h403] at this; simp at this
    · exact hd h403

theorem serve_sp_server_content_type_includes : sp_server_content_type_includes (serve pol st rq).1 := by
  intro hc
  rw [serve_fst, decorate_contentType]
  rw [serve_fst, decorate_graph, decorate_bytes] at hc
  unfold core at *
  split at hc
  · rename_i r hr
    have := pre_noContent pol st rq r hr
    simp [this.1, this.2] at hc
  · rename_i hn
    simp only [hn] at *
    split at hc
    · rename_i ha; simp only [ha, ite_true]; exact act_contentType pol st rq hc
    · simp [Resp.mk0] at hc

theorem serve_sp_server_authorization_redirect :
    sp_server_authorization_redirect pol.env st rq (serve pol st rq).1 := by
  intro hi h301 _
  rw [serve_fst, decorate_status] at h301
  unfold Authorized
  unfold core at h301
  split at h301
  · rename_i r hr; exact (pre_403_301 pol st rq r hi hr).2 h301
  · split at h301
    · have := act_status pol st rq; rw [h301] at this; simp at this
    · simp only [Resp.mk0] at h301; rcases denyStatus_vals pol rq with h | h | h <;> simp [h] at h301

/-! ## State invariants -/

theorem mkIntermediates_storages (u : Uri) :
    (st.mkIntermediates u).storages = st.storages ∧ (st.mkIntermediates u).owners = st.owners := by
  unfold St.mkIntermediates
  generalize newResources st u = l
  suffices ∀ s : St, (l.foldl (fun s x => if (x == u) = true then s else
      s.put x ⟨some [], "", "text/turtle", st.clock⟩) s).storages = s.storages ∧
      (l.foldl (fun s x => if (x == u) = true then s else
      s.put x ⟨some [], "", "text/turtle", st.clock⟩) s).owners = s.owners from this st
  induction l with
  | nil => intro s; simp
  | cons x xs ih =>
    intro s
    simp only [List.foldl_cons]
    refine ⟨(ih _).1.trans ?_, (ih _).2.trans ?_⟩ <;> split <;> rfl

/-- `act` keeps the storages and their owners. -/
theorem act_storages : (act pol st rq).2.storages = st.storages ∧ (act pol st rq).2.owners = st.owners := by
  have hm := mkIntermediates_storages st rq.uri
  unfold act
  split
  all_goals first
    | (unfold actGet; dsimp only; repeat' split)
    | (unfold actPost; dsimp only; repeat' split)
    | (unfold actPut; dsimp only; repeat' split)
    | (unfold actPatch; dsimp only; repeat' split)
    | (unfold actDelete; dsimp only; repeat' split)
    | skip
  all_goals simp [St.put, St.putAux, St.del, St.delAux, hm]

/-- `serve` keeps the storages and their owners. -/
theorem serve_storages : (serve pol st rq).2.storages = st.storages ∧ (serve pol st rq).2.owners = st.owners := by
  rw [serve_snd]; unfold core
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact act_storages pol st rq
    · exact ⟨rfl, rfl⟩

theorem serve_preserves_storage (h : sp_server_storage st) : sp_server_storage (serve pol st rq).2 := by
  unfold sp_server_storage; rw [(serve_storages pol st rq).1]; exact h

theorem serve_preserves_nonoverlapping (h : sp_server_storage_nonoverlapping st) :
    sp_server_storage_nonoverlapping (serve pol st rq).2 := by
  unfold sp_server_storage_nonoverlapping; rw [(serve_storages pol st rq).1]; exact h

theorem serve_preserves_track_owner (h : sp_server_storage_track_owner st) :
    sp_server_storage_track_owner (serve pol st rq).2 := by
  unfold sp_server_storage_track_owner; rw [(serve_storages pol st rq).1, (serve_storages pol st rq).2]; exact h

/-! ## Properties of the definitions -/

theorem sp_server_safe_methods_holds : sp_server_safe_methods st := by
  intro u; unfold allowedMethods; simp

theorem sp_server_post_container_holds : sp_server_post_container st := by
  intro u hu; unfold allowedMethods; simp [hu]

theorem sp_containment_correspondence_holds : sp_containment_correspondence st := by
  intro c x
  unfold St.containment tri
  simp [List.mem_map]

theorem wac_server_acl_without_representation_holds : wac_server_acl_without_representation st := by
  intro r a hinh ha
  simp only [St.aclStore] at ha ⊢
  split at ha
  · cases ha; exact Option.isNone_iff_eq_none.mp hinh
  · simp at ha

theorem sp_server_post_container_create_resource_holds :
    sp_server_post_container_create_resource (childOf pol st) := by
  intro rq c h
  unfold childOf at h
  split at h
  · cases h; unfold postChild; dsimp only; split <;> simp
  · simp at h

theorem sp_server_patch_n3_semantics_no_mapping_holds :
    sp_server_patch_n3_semantics_no_mapping applyPatch := by
  intro D p h
  unfold applyPatch; dsimp only
  split
  · rename_i μ hμ; rw [hμ] at h; simp at h
  · rfl

theorem sp_server_representation_turtle_jsonld_holds (accept : List String) :
    sp_server_representation_turtle_jsonld accept := by
  intro h
  unfold negotiate
  split
  · rfl
  · rw [List.find?_isSome]
    rcases h with h | h
    · exact ⟨"text/turtle", by simp [rdfMediaTypes], by simp [List.elem_iff, h]⟩
    · exact ⟨"application/ld+json", by simp [rdfMediaTypes], by simp [List.elem_iff, h]⟩

/-- WAC 3.1: the client discovery function returns the server's association. -/
theorem client_discovers_acl (hs : InScope st rq) (ha : rq.uri.aux = none) :
    clientDiscoverAcl (serve pol st rq).1 = some rq.uri.acl.str := by
  unfold clientDiscoverAcl
  rw [serve_fst, (decorate_inscope pol st rq _ hs).1]
  unfold linksFor
  cases h : st.storageOf rq.uri <;> simp [ha, V.solidStorageDescription, solidNs]

/-- WAC 3.2 #server-get-acl-turtle for in-scope requests. -/
theorem serve_wac_server_get_acl_turtle (hs : InScope st rq) :
    wac_server_get_acl_turtle st rq (serve pol st rq).1 := by
  intro hm ha hacc
  have hp := pre_none_get_aux pol st rq hs hm (by simp [ha])
  have hneg : (negotiate rq.accept).isSome = true :=
    sp_server_representation_turtle_jsonld_holds rq.accept (Or.inl hacc)
  obtain ⟨m, hmm⟩ := Option.isSome_iff_exists.mp hneg
  rw [serve_fst, decorate_status]
  unfold core; rw [hp]; dsimp only
  split
  · unfold act actGet
    rcases hm with hm | hm <;> simp only [hm, ha] <;> (cases st.auxGet? rq.uri) <;> simp [hmm, Resp.mk0]
  · simp only [Resp.mk0]; rcases denyStatus_vals pol rq with h | h | h <;> simp [h]

theorem linkClient_acl_uri : wac_client_acl_uri linkClient := fun _ _ _ => rfl

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (hxy ▸ List.mem_map_of_mem hx') h.1
    · exact nodup_map_inj f l h.2 x hx' y hy' hxy

/-- The old origin-root formulation implies the URI-space formulation. -/
theorem nonoverlapping_space (h : sp_server_storage_nonoverlapping st) :
    sp_server_storage_nonoverlapping_space st := by
  intro r hr s hs hne u ⟨⟨ho1, hp1⟩, ⟨ho2, hp2⟩⟩
  apply hne
  exact nodup_map_inj _ _ h.2 r hr s hs (ho1.symm.trans ho2)

theorem serve_preserves_nonoverlapping_space (h : sp_server_storage_nonoverlapping_space st) :
    sp_server_storage_nonoverlapping_space (serve pol st rq).2 := by
  unfold sp_server_storage_nonoverlapping_space; rw [(serve_storages pol st rq).1]; exact h

/-- The reference server has no representation URL distinct from the resource URL. -/
theorem serve_representation_write_redirect :
    sp_server_representation_write_redirect (fun u => some u) st rq rs := by
  intro _ _ u hu hne
  exact absurd (Option.some.inj hu).symm hne

theorem sp_client_wac_linkClient : sp_client_wac linkClient := linkClient_acl_uri

theorem applyPatch_status (t : Option Graph) (p : Patch) (s : Nat) (h : applyPatch t p = .err s) :
    s = 409 ∨ s = 422 := by
  unfold applyPatch at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h; simp
      · cases h
    · cases h; simp
  · cases h; simp

theorem actPatch_status (st : St) (rq : Req) (p : Patch) (hpo : patchOf rq = some p) :
    (actPatch st rq).1.status ≠ 405 ∧ (actPatch st rq).1.status ≠ 415 := by
  have key : ∀ t p s, applyPatch t p = .err s → s ≠ 405 ∧ s ≠ 415 := by
    intro t p s h; have := applyPatch_status t p s h; omega
  unfold actPatch
  rw [hpo]
  dsimp only
  repeat' split
  all_goals first | (simp [Resp.mk0]; done) | skip
  all_goals (rename_i s hh; simp only [Resp.mk0]; exact key _ _ _ hh)

theorem serve_sp_server_patch_n3_accept (pol : Policy) (st : St) (rq : Req) :
    sp_server_patch_n3_accept st rq (serve pol st rq).1 := by
  intro hs hm hc ⟨d, hb, hp⟩
  obtain ⟨p, hpp⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs.2
  rw [serve_fst, decorate_status]
  have hpo : patchOf rq = some p := by simp [patchOf, hm, hb, hpp]
  have hc' : rq.contentType.isNone = false := by cases h : rq.contentType <;> simp_all
  have hact := actPatch_status st rq p hpo
  have hpre : ∀ r', pre pol st rq = some r' → r'.status ≠ 405 ∧ r'.status ≠ 415 := by
    intro r' h
    unfold pre preStorage prePatch at h
    simp [hs.1, hm, hb, hpp, hr, hc'] at h
    obtain ⟨-, h⟩ := h
    split at h
    · cases h; simp [Resp.mk0]
    · cases h; simp only [Resp.mk0, denyStatus]; split <;> (try split) <;> simp
  unfold core
  cases hp : pre pol st rq with
  | some r' => exact hpre r' hp
  | none =>
    simp only []
    split
    · unfold act; simp only [hm]; exact hact
    · simp only [Resp.mk0, denyStatus]; split <;> (try split) <;> simp

end Owl2Verify.SemWeb.Full.SolidWac
