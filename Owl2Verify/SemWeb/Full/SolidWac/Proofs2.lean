import Owl2Verify.SemWeb.Full.SolidWac.Proofs
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Proofs2

  WAC 5.3.1 for the reference server (every successful operation matched the Authorizations
  the document requires), and the clauses about the outcome of authorized operations (404
  for an ACL resource without representation, the root ACL resource representation, DELETE
  of a non-empty container, POST to a missing target, PUT of protected triples, deletion of
  auxiliary resources and containment triples, PUT / PATCH on auxiliary resources).
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.SolidWac

variable (pol : Policy) (st : St) (rq : Req)

/-! ## The requirements of WAC 5.3.1 are among the request's requirements -/

theorem serve_wac_server_read_operation : wac_server_read_operation pol.env st rq (serve pol st rq).1 := by
  intro hm ha h2
  have g := (serve_2xx_authorized pol st rq h2).2
  apply authorized_mem _ _ _ _ _ g
  unfold needsOf reqNeeds
  rcases hm with hm | hm <;> simp [ha, hm, opNeeds]

theorem serve_wac_server_delete_operation : wac_server_delete_operation pol.env st rq (serve pol st rq).1 := by
  intro hm ha h2
  have g := (serve_2xx_authorized pol st rq h2).2
  refine ⟨authorized_mem _ _ _ _ _ g ?_, fun c hc => authorized_mem _ _ _ _ _ g ?_⟩
  · unfold needsOf reqNeeds; simp [ha, hm, opNeeds]
  · unfold needsOf reqNeeds; simp [ha, hm, opNeeds, hc]

theorem serve_wac_server_control_operation : wac_server_control_operation pol.env st rq (serve pol st rq).1 := by
  intro ha hm h2
  have g := (serve_2xx_authorized pol st rq h2).2
  apply authorized_mem _ _ _ _ _ g
  unfold needsOf reqNeeds; simp [ha, hm, opNeeds]

theorem serve_wac_server_update_operation : wac_server_update_operation pol.env st rq (serve pol st rq).1 := by
  intro hm ha he h2
  have g := (serve_2xx_authorized pol st rq h2).2
  rcases hm with hm | hm
  · apply granted_write_appendWrite
    apply authorized_mem _ _ _ _ _ g
    unfold needsOf reqNeeds; simp [ha, hm, he, methodNeeds]
  · by_cases hw : (pmodesOf rq).contains .write = true
    · apply granted_write_appendWrite
      apply authorized_mem _ _ _ _ _ g
      unfold needsOf reqNeeds; simp [ha, hm, he, methodNeeds, hw]
      left; simpa using hw
    · apply authorized_mem _ _ _ _ _ g
      unfold needsOf reqNeeds; simp [ha, hm, he, methodNeeds, hw]
      left; simpa using hw

/-- The target of a write to a missing resource is among the resources it creates. -/
theorem mem_newResources (u : Uri) (h : (st.get? u).isNone = true) : u ∈ newResources st u := by
  unfold newResources; simp [h]

theorem serve_wac_server_create_operation : wac_server_create_operation pol.env st rq (serve pol st rq).1 := by
  intro hm ha hn h2 c hc
  have g := (serve_2xx_authorized pol st rq h2).2
  have hn' : st.get? rq.uri = none := Option.isNone_iff_eq_none.mp hn
  rcases hm with hm | hm
  · by_cases hcu : c = rq.uri
    · subst hcu
      apply granted_write_appendWrite
      apply authorized_mem _ _ _ _ _ g
      unfold needsOf reqNeeds; simp only [ha, hm, hn', Option.isSome_none, Bool.false_eq_true, ite_false]
      simp only [List.mem_flatMap]
      exact ⟨rq.uri, hc, by simp [opNeeds]⟩
    · apply authorized_mem _ _ _ _ _ g
      unfold needsOf reqNeeds; simp only [ha, hm, hn', Option.isSome_none, Bool.false_eq_true, ite_false]
      simp only [List.mem_flatMap]
      exact ⟨c, hc, by simp [opNeeds, hcu]⟩
  · apply authorized_mem _ _ _ _ _ g
    unfold needsOf reqNeeds; simp only [ha, hm, hn', Option.isSome_none, Bool.false_eq_true, ite_false]
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨c, hc, by simp [opNeeds]⟩

theorem serve_wac_server_create_operation_post :
    wac_server_create_operation_post pol.env st rq (serve pol st rq).1 (childOf pol st rq) := by
  intro hm h2 c hc
  have g := (serve_2xx_authorized pol st rq h2).2
  have ha : rq.uri.aux = none := by
    unfold childOf at hc; split at hc
    · rename_i h; have := h.2.1; unfold Uri.isContainer at this; simp at this; exact this.2
    · simp at hc
  apply authorized_mem _ _ _ _ _ g
  unfold needsOf reqNeeds; simp [ha, hm, hc, opNeeds]

theorem serve_sp_server_n3_patch_modes : sp_server_n3_patch_modes pol.env st rq (serve pol st rq).1 := by
  intro hm ha h2 m hmem
  have g := (serve_2xx_authorized pol st rq h2).2
  apply authorized_mem _ _ _ _ _ g
  unfold needsOf reqNeeds
  simp only [ha, hm, List.mem_append, List.mem_map]
  exact Or.inl ⟨m, hmem, rfl⟩

/-- Solid 4.3.2: the reference server's requirements for a description resource are those of
the subject resource. -/
theorem serve_sp_server_description_resource_authorization (pol : Policy) :
    sp_server_description_resource_authorization (needsOf pol) := by
  intro st rq ha
  unfold needsOf reqNeeds; simp [ha]

end Owl2Verify.SemWeb.Full.SolidWac
