import Owl2Verify.SemWeb.Full.Ldp.Proofs5
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs6

  Completion pass (December 2026): the reference server satisfies the clauses added to
  `Ldp.Clauses` in that pass: creation by PUT (4.2.1.5, 5.2.4.2), the response bodies of
  4.2.4.3 and 4.2.4.4, the If-Match requirement (4.2.4.5), every non-conflicting `Prefer`
  hint (5.2.1.5), the use of `Content-Type` (5.2.3.6), the fixed interaction model (5.2.3.4
  note) and the RDF-only creation in Indirect Containers (5.5.1.2).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ### Creation by PUT -/

/-- A failed PUT creation answers 409, 400 or 415. -/
theorem planPut_error (P : Policy) (σ : Server) (rq : Req) (n : Nat)
    (h : planPut P σ rq = .error n) : n = 409 ∨ n = 400 ∨ n = 415 := by
  by_cases hu : rq.uri ∈ σ.used
  · simp [planPut, hu] at h; omega
  · simp only [planPut, hu, if_false] at h
    repeat' split at h
    all_goals first
      | (simp at h; omega)
      | (simp at h)

/-- 4.2.1.5 for creation by PUT. -/
theorem serve_c4_2_1_5_put (P : Policy) (σ : Server) (rq : Req) :
    c4_2_1_5_put σ rq (serve P σ rq).1 := by
  intro hm hh h201
  rw [serve_none_put P σ rq hh] at h201 ⊢
  by_cases hc : rq.method = .PUT ∧ P.supportsPut = true ∧ P.createByPut = true
  · rw [if_pos hc] at h201 ⊢
    unfold putCreate at h201 ⊢
    cases hp : planPut P σ rq with
    | error n =>
      rw [hp] at h201
      have := planPut_error P σ rq n hp
      simp at h201; omega
    | ok p =>
      have hu := (planPut_ok P σ rq p hp).1
      simp [hu]
  · rw [if_neg hc] at h201; simp at h201

/-! ### Response bodies of 4.2.4.3 and 4.2.4.4 -/

theorem replaceRs_409 (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph)
    (h : (replaceRs P σ r rq tg).1.status = 409) : (replaceRs P σ r rq tg).2 = σ := by
  rcases replaceRs_cases P σ r rq tg with he | he | ⟨n, _, he⟩ | ⟨_, _, _, _, he⟩ <;>
    rw [he] at h ⊢ <;> simp_all

theorem doPut_409 (P : Policy) (σ : Server) (r : Res) (rq : Req)
    (h : (doPut P σ r rq).1.status = 409) : (doPut P σ r rq).2 = σ := by
  revert h
  unfold doPut
  repeat' split
  all_goals first
    | (intro _; rfl)
    | (intro h; simp at h; done)
    | exact replaceRs_409 P σ r rq _

/-- The body of a 409 answer to a PUT with an RDF entity on an LDPR. -/
theorem serve_put_problem (P : Policy) (σ : Server) (rq : Req) (r : Res) (g : List RTriple)
    (hh : σ.get? rq.uri = some r) (hm : rq.method = .PUT) (hb : rq.body = .rdf g)
    (h409 : (serve P σ rq).1.status = 409) :
    (serve P σ rq).1.problem =
      (if P.acceptable (g.map (resolveTriple P r.uri)) then [] else g.map (resolveTriple P r.uri))
        ++ offending σ r (g.map (resolveTriple P r.uri)) := by
  have h1 := serve_fst P σ rq hh
  have hd : (dispatch P σ r rq).1.status = 409 := by
    rw [h1] at h409; simpa [decorate_status] using h409
  have hs : (dispatch P σ r rq).2 = σ := by
    unfold dispatch at hd ⊢
    by_cases ha : allowed P r rq.method = true
    · have ha' : allowed P r .PUT = true := hm ▸ ha
      simp only [ha', hm, Bool.not_true, Bool.false_eq_true, if_false] at hd ⊢
      exact doPut_409 P σ r rq hd
    · simp [ha]
  rw [h1, hs]
  simp [decorate, problemOf, putEntity, hm, hb, hd]

/-- 4.2.4.3, the SHOULD on the response body. -/
theorem serve_c4_2_4_3_body (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_3_body P σ rq (serve P σ rq).1 := by
  intro r g hh hm hb h409
  dsimp only
  intro t ht
  rw [serve_put_problem P σ rq r g hh hm hb h409]
  apply List.mem_append.2; right
  unfold offending
  rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨h1, by simp [h2, h3]⟩))
  · exact List.mem_append.2 (Or.inr (List.mem_filter.2 ⟨h1, by simp [h2]⟩))

/-- 4.2.4.4, the SHOULD on the response body. -/
theorem serve_c4_2_4_4_body (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_4_body P σ rq (serve P σ rq).1 := by
  intro r g hh hm hb h409 hacc t ht
  rw [serve_put_problem P σ rq r g hh hm hb h409]
  simp [hacc, ht]

/-! ### 4.2.4.5: requiring If-Match -/

theorem replaceRs_req (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph)
    (hp : precond P r rq = some 428) :
    ¬ Is2xx (replaceRs P σ r rq tg).1 ∧ (replaceRs P σ r rq tg).2 = σ := by
  rcases replaceRs_cases P σ r rq tg with he | he | ⟨m, hm, he⟩ | ⟨_, _, _, h4, he⟩
  · rw [he]; simp [Is2xx]
  · rw [he]; simp [Is2xx]
  · rw [he]; rw [hp] at hm; cases hm; simp [Is2xx]
  · rw [hp] at h4; cases h4

theorem doPut_req (P : Policy) (σ : Server) (r : Res) (rq : Req)
    (hp : precond P r rq = some 428) :
    ¬ Is2xx (doPut P σ r rq).1 ∧ (doPut P σ r rq).2 = σ := by
  unfold doPut
  repeat' split
  all_goals first
    | (simp [Is2xx]; done)
    | exact replaceRs_req P σ r rq _ hp
    | (simp_all [Is2xx]; done)

theorem doPatch_req (P : Policy) (σ : Server) (r : Res) (rq : Req)
    (hp : precond P r rq = some 428) :
    ¬ Is2xx (doPatch P σ r rq).1 ∧ (doPatch P σ r rq).2 = σ := by
  unfold doPatch
  repeat' split
  all_goals first
    | (simp [Is2xx]; done)
    | exact replaceRs_req P σ r rq _ hp

/-- 4.2.4.5, "LDP servers SHOULD require the HTTP If-Match header". -/
theorem serve_c4_2_4_5_require (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_5_require P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hreq ⟨r, hh⟩ hm hno
  have hp : precond P r rq = some 428 := by simp [precond, hno, hreq]
  rw [serve_fst P σ rq hh, serve_snd P σ rq hh]
  simp only [Is2xx, decorate_status]
  unfold dispatch
  by_cases ha : allowed P r rq.method = true
  · rcases hm with hm | hm
    · have ha' : allowed P r .PUT = true := hm ▸ ha
      have := doPut_req P σ r rq hp
      simp only [Is2xx] at this
      simpa [ha', hm] using this
    · have ha' : allowed P r .PATCH = true := hm ▸ ha
      have := doPatch_req P σ r rq hp
      simp only [Is2xx] at this
      simpa [ha', hm] using this
  · simp [ha]

/-! ### 5.2.1.5: every non-conflicting hint -/

theorem select_keep (pt : Parts) (h : Hints) (keep : Portion → Bool)
    (hk : HintKeep h = some keep) : select (some h) pt = (pt.sel keep, true) := by
  unfold HintKeep at hk
  unfold select
  cases hr : h.retRep
  · simp [hr] at hk
  · simp only [hr, Bool.true_eq_false, if_false] at hk ⊢
    split at hk
    · rename_i i hi he
      simp only [hi, he]
      split at hk
      · cases hk
      · cases hk; rename_i hne; simp [hne]
    · rename_i o hi he
      simp only [hi, he]
      split at hk
      · cases hk
      · cases hk; rename_i hne; simp [hne]
    · cases hk

/-- 5.2.1.5 for every non-conflicting hint naming a defined portion. -/
theorem serve_c5_2_1_5_all (P : Policy) (σ : Server) (rq : Req) :
    c5_2_1_5_all σ rq (serve P σ rq).1 := by
  intro r h keep g hh hc hm hp hk hg
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isContainer hc
  rw [h1] at hg
  simp only [decorate_graph] at hg
  unfold doGet at hg
  simp only [hne, if_false] at hg
  split at hg
  · simp at hg
  · simp only [hc, if_true, hp, select_keep _ h keep hk] at hg
    simp at hg
    subst hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk1 t ht hct; simp [Parts.sel, parts, hk1, ht, hct]
    · intro hk2 t ht hct; simp [Parts.sel, parts, hk2, ht, hct]
    · intro hk3 t ht; simp [Parts.sel, parts, hk3, ht]
    · intro t ht
      cases hk1 : keep .containment <;> cases hk2 : keep .minimal <;>
        cases hk3 : keep .membership <;> simp [Parts.sel, parts, hk1, hk2, hk3] at ht ⊢ <;>
        simp_all

/-! ### 5.2.3.6 -/

theorem planPost_ok_raw (P : Policy) (σ : Server) (c : Res) (rq : Req) (p : Plan) (d : String)
    (hb : rq.body = .raw d) (h : planPost P σ c rq = .ok p) :
    ∃ ct, rq.contentType = some ct ∧ ct ∈ P.acceptNr := by
  unfold planPost at h
  dsimp only at h
  rw [hb] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp_all; done)

/-- 5.2.3.6. -/
theorem serve_c5_2_3_6 (P : Policy) (σ : Server) (rq : Req) : c5_2_3_6 P σ rq (serve P σ rq).1 := by
  intro hm ⟨c, hh⟩ h201
  rcases serve_post_cases P σ rq c hh hm with hno | ⟨p, hp, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq c hh hm hno)
  · refine ⟨?_, ?_⟩
    · intro g ct hb hct
      have := (planPost_ok_rdf P σ c rq p g hb hp).2.2
      simpa [hct] using this
    · intro d hb
      exact planPost_ok_raw P σ c rq p d hb hp

/-! ### 5.2.3.4 note: the interaction model is fixed -/

theorem get?_append_of_some (l extra : List Res) (u : String) (r : Res)
    (h : l.find? (fun x => decide (x.uri = u)) = some r) :
    (l ++ extra).find? (fun x => decide (x.uri = u)) = some r := by
  rw [List.find?_append, h]; rfl

/-- If every change of a resource keeps its URI and model, a lookup that succeeds before
gives a resource of the same model after a `map`. -/
theorem model_map (f : Res → Res) (hf : ∀ x, (f x).uri = x.uri) (hfm : ∀ x, (f x).model = x.model)
    (l : List Res) (u : String) (r r' : Res)
    (h1 : l.find? (fun x => decide (x.uri = u)) = some r)
    (h2 : (l.map f).find? (fun x => decide (x.uri = u)) = some r') : r'.model = r.model := by
  rw [find?_map_uri hf, h1] at h2
  cases h2; exact hfm r

theorem commit_model (σ : Server) (c : Res) (p : Plan) (u : String) (r r' : Res)
    (h1 : σ.get? u = some r) (h2 : (commit σ c p).get? u = some r') : r'.model = r.model := by
  unfold Server.get? at h1 h2
  simp only [commit, List.append_assoc] at h2
  have hf : ∀ x, (commitUpd c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1) x).uri = x.uri :=
    commitUpd_uri _ _ _ _ _
  have hfm : ∀ x, (commitUpd c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1) x).model =
      x.model := by
    intro x; unfold commitUpd; repeat' split
    all_goals rfl
  have hm : ((σ.res.map (commitUpd c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1))).find?
      (fun x => decide (x.uri = u))) =
      some (commitUpd c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1) r) := by
    rw [find?_map_uri hf, h1]; rfl
  rw [get?_append_of_some _ _ u _ hm] at h2
  cases h2; exact hfm r

theorem touch_model (σ : Server) (v : String) (f : Res → Res) (hf : ∀ x, (f x).uri = x.uri)
    (hfm : ∀ x, (f x).model = x.model) (u : String) (r r' : Res)
    (h1 : σ.get? u = some r) (h2 : (σ.touch v f).get? u = some r') : r'.model = r.model := by
  unfold Server.get? Server.touch at *
  apply model_map _ _ _ σ.res u r r' h1 h2
  · intro x; split <;> simp [hf]
  · intro x; split <;> simp [hfm]

theorem deleteState_model (σ : Server) (d : Res) (u : String) (r r' : Res)
    (h1 : σ.get? u = some r) (h2 : (deleteState σ d).get? u = some r') : r'.model = r.model := by
  unfold Server.get? at h1 h2
  have hf : ∀ pc ct x, (deleteUpd d pc ct x).uri = x.uri := by
    intro pc ct x; unfold deleteUpd; split <;> rfl
  have hfm : ∀ pc ct x, (deleteUpd d pc ct x).model = x.model := by
    intro pc ct x; unfold deleteUpd; split <;> rfl
  simp only [deleteState] at h2
  split at h2
  · rw [find?_filter_uri] at h2
    split at h2
    · cases h2
    · rw [h1] at h2; cases h2; rfl
  · rw [find?_map_uri (hf _ _), find?_filter_uri] at h2
    split at h2
    · cases h2
    · rw [h1] at h2; cases h2; exact hfm _ _ r

theorem putCreate_model (P : Policy) (σ : Server) (rq : Req) (u : String) (r r' : Res)
    (h1 : σ.get? u = some r) (h2 : (putCreate P σ rq).2.get? u = some r') : r'.model = r.model := by
  rcases putCreate_state P σ rq with hs | ⟨p, _, hs⟩
  · rw [hs, h1] at h2; cases h2; rfl
  · rw [hs] at h2
    unfold Server.get? at h1 h2
    rw [get?_append_of_some _ _ u r h1] at h2
    cases h2; rfl

theorem replaceRs_state' (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    (replaceRs P σ r rq tg).2 = σ ∨
    ∃ f : Res → Res, (∀ x, (f x).uri = x.uri) ∧ (∀ x, (f x).model = x.model) ∧
      (replaceRs P σ r rq tg).2 = σ.touch r.uri f := by
  rcases replaceRs_cases P σ r rq tg with he | he | ⟨n, _, he⟩ | ⟨_, _, _, _, he⟩
  · left; rw [he]
  · left; rw [he]
  · left; rw [he]
  · right
    exact ⟨fun x => { x with graph := putGraph σ r tg }, fun _ => rfl, fun _ => rfl,
      congrArg Prod.snd he⟩

theorem doPut_state' (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    (doPut P σ r rq).2 = σ ∨
    ∃ f : Res → Res, (∀ x, (f x).uri = x.uri) ∧ (∀ x, (f x).model = x.model) ∧
      (doPut P σ r rq).2 = σ.touch r.uri f := by
  unfold doPut
  repeat' split
  all_goals first
    | (left; rfl)
    | exact replaceRs_state' ..
    | (right; refine ⟨_, ?_, ?_, rfl⟩ <;> intro x <;> rfl)

theorem doPatch_state' (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    (doPatch P σ r rq).2 = σ ∨
    ∃ f : Res → Res, (∀ x, (f x).uri = x.uri) ∧ (∀ x, (f x).model = x.model) ∧
      (doPatch P σ r rq).2 = σ.touch r.uri f := by
  unfold doPatch
  repeat' split
  all_goals first
    | (left; rfl)
    | exact replaceRs_state' ..

/-- 5.2.3.4 (note): no request changes the interaction model of a hosted resource. -/
theorem serve_c5_2_3_4_fixed (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_4_fixed σ (serve P σ rq).2 := by
  intro u r r' h1 h2
  cases hh : σ.get? rq.uri with
  | none =>
    rw [serve_none_put P σ rq hh] at h2
    split at h2
    · exact putCreate_model P σ rq u r r' h1 h2
    · rw [h1] at h2; cases h2; rfl
  | some x =>
    rw [serve_snd P σ rq hh] at h2
    unfold dispatch at h2
    split at h2
    · rw [h1] at h2; cases h2; rfl
    · split at h2
      · rw [h1] at h2; cases h2; rfl
      · rw [h1] at h2; cases h2; rfl
      · rw [h1] at h2; cases h2; rfl
      · unfold doPost at h2
        split at h2
        · rw [h1] at h2; cases h2; rfl
        · exact commit_model σ x _ u r r' h1 h2
      · rcases doPut_state' P σ x rq with hs | ⟨f, hf, hfm, hs⟩
        · rw [hs, h1] at h2; cases h2; rfl
        · rw [hs] at h2; exact touch_model σ x.uri f hf hfm u r r' h1 h2
      · rcases doPatch_state' P σ x rq with hs | ⟨f, hf, hfm, hs⟩
        · rw [hs, h1] at h2; cases h2; rfl
        · rw [hs] at h2; exact touch_model σ x.uri f hf hfm u r r' h1 h2
      · exact deleteState_model σ x u r r' h1 h2

/-! ### 5.5.1.2: creation in an Indirect Container needs an RDF entity -/

theorem memberBad_raw (c : Res) (cf : Config) (u : String) (hc : c.cfg = some cf)
    (hi : cf.icr ≠ V.MemberSubject) : memberBad c u [] = true := by
  simp [memberBad, hc, memberDerived, hi]

/-- 5.5.1.2. -/
theorem serve_c5_5_1_2_rdfOnly (P : Policy) (σ : Server) (rq : Req) :
    c5_5_1_2_rdfOnly σ rq (serve P σ rq).1 := by
  intro hm c cf d hh hc hi hb
  rcases serve_post_cases P σ rq c hh hm with hno | ⟨p, hp, _, _⟩
  · exact serve_post_not201 P σ rq c hh hm hno
  · exfalso
    unfold planPost at hp
    dsimp only at hp
    rw [hb] at hp
    have hbad := memberBad_raw c cf (P.mint σ.next c.uri rq.slug) hc hi
    repeat' split at hp
    all_goals simp_all

end Owl2Verify.SemWeb.Full.Ldp
