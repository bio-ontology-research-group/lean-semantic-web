import Owl2Verify.SemWeb.Full.Ldp.Proofs3
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs4

  DELETE, PUT, PATCH, HEAD, negotiation, hints: the clauses 4.2.1.x (PUT), 4.2.4.x, 4.2.6.1,
  4.3.1.x, 4.3.2.x, 5.2.1.5, 5.2.4.2, 5.2.5.1, 5.2.5.2, 5.4.1.x, 5.4.3.1, 5.5.2.1 and the
  derived statements (6.2.3: after DELETE the resource is gone).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ### DELETE -/

theorem descendants_mono (rs : List Res) (n : Nat) :
    ∀ (gone : List String) (x : String), x ∈ gone → x ∈ descendants rs gone n := by
  induction n with
  | zero => intro gone x hx; simpa [descendants] using hx
  | succ n ih =>
    intro gone x hx
    simp only [descendants]
    exact ih _ x (List.mem_append.2 (Or.inl hx))

theorem self_mem_goneSet (σ : Server) (r : Res) : r.uri ∈ goneSet σ r := by
  unfold goneSet
  apply List.mem_append.2; left
  exact descendants_mono _ _ _ _ (by simp)

theorem desc_mem_goneSet (σ : Server) (r : Res) (a : String) (hr : r ∈ σ.res)
    (hd : r.describedBy = some a) : a ∈ goneSet σ r := by
  unfold goneSet
  apply List.mem_append.2; right
  apply List.mem_filterMap.2
  refine ⟨r, ?_, hd⟩
  apply List.mem_filter.2
  exact ⟨hr, by simpa using descendants_mono σ.res σ.res.length [r.uri] r.uri (by simp)⟩

/-- Elements of the state after deletion. -/
theorem mem_deleteState (σ : Server) (r : Res) (x : Res) (hx : x ∈ (deleteState σ r).res) :
    ∃ y ∈ σ.res, y.uri ∉ goneSet σ r ∧ x.uri = y.uri ∧
      ((x = y ∧ ∀ pc, r.parent = some pc → y.uri ≠ pc) ∨
        ∃ pc, r.parent = some pc ∧ y.uri = pc ∧ x = deleteUpd r pc (σ.clock + 1) y) := by
  simp only [deleteState] at hx
  cases hp : r.parent with
  | none =>
    rw [hp] at hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨x, hx.1, hx.2, rfl, Or.inl ⟨rfl, by intro pc h; cases h⟩⟩
  | some pc =>
    rw [hp] at hx
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨y, ⟨hy, hyg⟩, rfl⟩ := hx
    refine ⟨y, hy, hyg, ?_, ?_⟩
    · unfold deleteUpd; split <;> rfl
    · by_cases h : y.uri = pc
      · exact Or.inr ⟨pc, rfl, h, rfl⟩
      · left; refine ⟨by simp [deleteUpd, h], ?_⟩
        intro pc' h'; cases h'; exact h

theorem deleteState_gone (σ : Server) (r : Res) (u : String) (hu : u ∈ goneSet σ r) :
    (deleteState σ r).get? u = none := by
  rw [get?_eq_none_iff]
  intro x hx hxu
  obtain ⟨y, _, hyg, hxy, _⟩ := mem_deleteState σ r x hx
  apply hyg
  rw [← hxy, hxu]; exact hu

theorem serve_delete (P : Policy) (σ : Server) (rq : Req) (r : Res) (hh : σ.get? rq.uri = some r)
    (hm : rq.method = .DELETE) :
    ((serve P σ rq).2 = σ ∧ (serve P σ rq).1.status = 405) ∨
    ((serve P σ rq).2 = deleteState σ r ∧ (serve P σ rq).1.status = 204) := by
  have h1 := serve_fst P σ rq hh
  have h2 := serve_snd P σ rq hh
  by_cases ha : allowed P r rq.method = true
  · have hd : dispatch P σ r rq = doDelete P σ r := by
      have ha' : allowed P r .DELETE = true := by rw [← hm]; exact ha
      simp [dispatch, ha', hm]
    rw [hd] at h1 h2
    right
    refine ⟨by rw [h2]; rfl, by rw [h1]; rfl⟩
  · left
    have hd : dispatch P σ r rq = ({ status := 405 }, σ) := by simp [dispatch, ha]
    rw [hd] at h1 h2
    exact ⟨h2, by rw [h1]; rfl⟩

/-- 5.2.5.1. -/
theorem serve_c5_2_5_1 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_5_1 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm h2 r pc hh hpar c' hc'
  rcases serve_delete P σ rq r hh hm with ⟨_, h405⟩ | ⟨hs, _⟩
  · simp [Is2xx, h405] at h2
  · rw [hs] at hc'
    obtain ⟨hmem, hu⟩ := get?_some hc'
    obtain ⟨y, hy, _, hxy, hcase⟩ := mem_deleteState σ r c' hmem
    have hru : r.uri = rq.uri := (get?_some hh).2
    rcases hcase with ⟨_, hne⟩ | ⟨pc', hp', hy', rfl⟩
    · exact absurd (by rw [← hxy]; exact hu) (hne pc hpar)
    · have : pc' = pc := by rw [hpar] at hp'; exact (Option.some.inj hp').symm
      subst this
      simp [deleteUpd, hy', ← hru]

/-- 5.2.5.2. -/
theorem serve_c5_2_5_2 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_5_2 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm h2 r a hh hd
  rcases serve_delete P σ rq r hh hm with ⟨_, h405⟩ | ⟨hs, _⟩
  · simp [Is2xx, h405] at h2
  · rw [hs]
    exact deleteState_gone σ r a (desc_mem_goneSet σ r a (get?_some hh).1 hd)

/-- 6.2.3: after a successful DELETE the resource is gone (a GET answers 404). -/
theorem delete_then_404 (P : Policy) (σ : Server) (rq : Req) (r : Res)
    (hh : σ.get? rq.uri = some r) (hm : rq.method = .DELETE)
    (h : (serve P σ rq).1.status = 204) :
    (serve P (serve P σ rq).2 { method := .GET, uri := rq.uri }).1.status = 404 := by
  rcases serve_delete P σ rq r hh hm with ⟨_, h405⟩ | ⟨hs, _⟩
  · omega
  · rw [serve_none _ _ _ _ (by simp)]
    rw [hs]
    exact deleteState_gone σ r rq.uri (by rw [← (get?_some hh).2]; exact self_mem_goneSet σ r)

/-- 5.2.4.2 (the server does not create by PUT): a PUT neither adds nor removes resources
and keeps the record of assigned URIs. -/
theorem touch_uris (σ : Server) (u : String) (f : Res → Res) (hf : ∀ r, (f r).uri = r.uri) :
    SameUris σ (σ.touch u f) := by
  unfold SameUris Server.touch
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  split <;> simp [hf]

/-! ### PUT -/

theorem replaceRs_invalid (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph)
    (h : P.acceptable tg = false ∨
      Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = false) :
    replaceRs P σ r rq tg = ({ status := 409 }, σ) := by
  rcases h with h | h <;> simp [replaceRs, h]

/-- A replacement with valid content and a failing precondition answers the precondition
status. -/
theorem replaceRs_pre (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph)
    (h1 : P.acceptable tg = true)
    (h2 : Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = true)
    (h3 : containerWf r.model r.uri (putGraph σ r tg) = true) (n : Nat)
    (h4 : precond P r rq = some n) :
    replaceRs P σ r rq tg = ({ status := n }, σ) := by
  unfold replaceRs
  simp [h1, h2, h3, h4]

theorem replaceRs_ok (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph)
    (h : Is2xx (replaceRs P σ r rq tg).1) :
    (replaceRs P σ r rq tg).2 = σ.touch r.uri (fun x => { x with graph := putGraph σ r tg }) ∧
    P.acceptable tg = true ∧
    Graph.eqvB (tg.filter (managedShape σ r)) (managedNow σ r) = true := by
  rcases replaceRs_cases P σ r rq tg with he | he | ⟨n, hn, he⟩ | ⟨h1, h2, _, _, he⟩
  · rw [he] at h; simp [Is2xx] at h
  · rw [he] at h; simp [Is2xx] at h
  · rw [he] at h; have := precond_val P r rq n hn; simp [Is2xx] at h; omega
  · exact ⟨congrArg Prod.snd he, h1, h2⟩

theorem doPut_rdf (P : Policy) (σ : Server) (r : Res) (rq : Req) (g : List RTriple)
    (hb : rq.body = .rdf g) (hnr : r.model ≠ .nonRdfSource)
    (hct : (rq.contentType.getD turtle) ∈ [turtle, jsonld]) :
    doPut P σ r rq = replaceRs P σ r rq (g.map (resolveTriple P r.uri)) := by
  unfold doPut
  rw [hb]
  cases hm : r.model <;> simp_all

/-- The result of a PUT: refused (405), or the outcome of `doPut`. -/
theorem serve_put (P : Policy) (σ : Server) (rq : Req) (r : Res) (hh : σ.get? rq.uri = some r)
    (hm : rq.method = .PUT) :
    ((serve P σ rq).2 = σ ∧ (serve P σ rq).1.status = 405) ∨
    ((serve P σ rq).2 = (doPut P σ r rq).2 ∧ (serve P σ rq).1.status = (doPut P σ r rq).1.status) := by
  have h1 := serve_fst P σ rq hh
  have h2 := serve_snd P σ rq hh
  by_cases ha : allowed P r rq.method = true
  · have hd : dispatch P σ r rq = doPut P σ r rq := by
      have ha' : allowed P r .PUT = true := by rw [← hm]; exact ha
      simp [dispatch, ha', hm]
    rw [hd] at h1 h2
    right
    exact ⟨h2, by rw [h1]; rfl⟩
  · left
    have hd : dispatch P σ r rq = ({ status := 405 }, σ) := by simp [dispatch, ha]
    rw [hd] at h1 h2
    exact ⟨h2, by rw [h1]; rfl⟩

/-- 4.2.4.3. -/
theorem serve_c4_2_4_3 (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_3 P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro r hh hm g hb hnr hct ⟨t, ht, hcase⟩
  have hbad : Graph.eqvB ((g.map (resolveTriple P r.uri)).filter (managedShape σ r)) (managedNow σ r)
      = false := by
    unfold Graph.eqvB
    rcases hcase with ⟨hs, hn⟩ | ⟨hn, hnt⟩
    · have : Graph.subB ((g.map (resolveTriple P r.uri)).filter (managedShape σ r)) (managedNow σ r) = false := by
        unfold Graph.subB
        rw [Bool.eq_false_iff]
        intro hall
        rw [List.all_eq_true] at hall
        exact hn (of_decide_eq_true (hall t (List.mem_filter.2 ⟨ht, hs⟩)))
      simp [this]
    · have : Graph.subB (managedNow σ r) ((g.map (resolveTriple P r.uri)).filter (managedShape σ r)) = false := by
        unfold Graph.subB
        rw [Bool.eq_false_iff]
        intro hall
        rw [List.all_eq_true] at hall
        exact hnt (List.mem_filter.1 (of_decide_eq_true (hall t hn))).1
      simp [this]
  have hput := serve_put P σ rq r hh hm
  rcases hput with ⟨hs, h405⟩ | ⟨hs, hst⟩
  · exact ⟨by simp [Is4xx, h405], hs⟩
  · rw [doPut_rdf P σ r rq g hb hnr hct, replaceRs_invalid P σ r rq _ (Or.inr hbad)] at hs hst
    exact ⟨by simp [Is4xx, hst], hs⟩

/-- 4.2.4.4. -/
theorem serve_c4_2_4_4 (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_4 P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro r hh hm g hb hnr hct hacc
  rcases serve_put P σ rq r hh hm with ⟨hs, h405⟩ | ⟨hs, hst⟩
  · exact ⟨by simp [Is4xx, h405], hs⟩
  · rw [doPut_rdf P σ r rq g hb hnr hct, replaceRs_invalid P σ r rq _ (Or.inl hacc)] at hs hst
    exact ⟨by simp [Is4xx, hst], hs⟩

/-- 4.2.4.5, 412. -/
theorem serve_c4_2_4_5a (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_5a P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro r hh hm g hb hnr hct hne hsome ⟨h1, h2, h3⟩ hn405
  rcases serve_put P σ rq r hh hm with ⟨hs, h405⟩ | ⟨hs, hst⟩
  · exact absurd h405 hn405
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hsome
    have hp : precond P r rq = some 412 := by
      have := hne e he
      simp [precond, he, this]
    rw [doPut_rdf P σ r rq g hb hnr hct, replaceRs_pre P σ r rq _ h1 h2 h3 412 hp] at hs hst
    exact ⟨hst, hs⟩

/-- 4.2.4.5, 428. -/
theorem serve_c4_2_4_5b (P : Policy) (σ : Server) (rq : Req) :
    c4_2_4_5b P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro r hh hm g hb hnr hct hreq hno ⟨h1, h2, h3⟩ hn405
  rcases serve_put P σ rq r hh hm with ⟨hs, h405⟩ | ⟨hs, hst⟩
  · exact absurd h405 hn405
  · have hp : precond P r rq = some 428 := by simp [precond, hno, hreq]
    rw [doPut_rdf P σ r rq g hb hnr hct, replaceRs_pre P σ r rq _ h1 h2 h3 428 hp] at hs hst
    exact ⟨hst, hs⟩

theorem touch_get (σ : Server) (u : String) (f : Res → Res) (hf : ∀ r, (f r).uri = r.uri) :
    (σ.touch u f).get? u = (σ.get? u).map (fun r => { f r with etag := σ.clock + 1 }) := by
  unfold Server.get? Server.touch
  rw [find?_map_uri (f := fun r => if r.uri = u then { f r with etag := σ.clock + 1 } else r)
    (by intro r; split <;> simp [hf]) σ.res u]
  cases h : σ.res.find? (fun r => decide (r.uri = u)) with
  | none => rfl
  | some r0 =>
    have := List.find?_some h
    simp at this
    simp [this]

theorem replaceRs_state (P : Policy) (σ : Server) (r : Res) (rq : Req) (tg : Graph) :
    (replaceRs P σ r rq tg).2 = σ ∨
    ∃ f : Res → Res, (∀ x, (f x).uri = x.uri) ∧ (replaceRs P σ r rq tg).2 = σ.touch r.uri f := by
  rcases replaceRs_cases P σ r rq tg with he | he | ⟨n, _, he⟩ | ⟨_, _, _, _, he⟩
  · left; rw [he]
  · left; rw [he]
  · left; rw [he]
  · right; exact ⟨fun x => { x with graph := putGraph σ r tg }, fun _ => rfl, congrArg Prod.snd he⟩

theorem doPut_state (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    (doPut P σ r rq).2 = σ ∨
    ∃ f : Res → Res, (∀ x, (f x).uri = x.uri) ∧ (doPut P σ r rq).2 = σ.touch r.uri f := by
  unfold doPut
  repeat' split
  all_goals first
    | (left; rfl)
    | exact replaceRs_state ..
    | (right; refine ⟨_, ?_, rfl⟩; intro x; rfl)

/-- 4.2.4.1 (the stored triples that are not LDP-server-managed are replaced). -/
theorem serve_putReplace (P : Policy) (σ : Server) (rq : Req) :
    c4_2_1_PutReplace P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro r r' hh hr' hm h2 g hb hnr t ht
  rcases serve_put P σ rq r hh hm with ⟨hs, h405⟩ | ⟨hs, hst⟩
  · simp [Is2xx, h405] at h2
  · have hct : (rq.contentType.getD turtle) ∈ [turtle, jsonld] := by
      by_cases hc : (rq.contentType.getD turtle) ∈ [turtle, jsonld]
      · exact hc
      · exfalso
        have : (doPut P σ r rq).1.status = 415 := by
          unfold doPut; rw [hb]; cases hmd : r.model <;> simp_all
        simp [Is2xx, hst, this] at h2
    rw [doPut_rdf P σ r rq g hb hnr hct] at hs hst
    have hok : Is2xx (replaceRs P σ r rq (g.map (resolveTriple P r.uri))).1 := by
      simpa [Is2xx, hst] using h2
    obtain ⟨hst', _, _⟩ := replaceRs_ok P σ r rq _ hok
    rw [hs, hst'] at hr'
    have hru : r.uri = rq.uri := (get?_some hh).2
    rw [← hru, touch_get σ r.uri
      (fun x => { x with graph := putGraph σ r (g.map (resolveTriple P r.uri)) }) (fun _ => rfl),
      show σ.get? r.uri = some r by rw [hru]; exact hh] at hr'
    simp only [Option.map_some, Option.some.injEq] at hr'
    subst hr'
    show t ∈ putGraph σ r (g.map (resolveTriple P r.uri)) ↔ _
    unfold putGraph
    rw [List.mem_append, List.mem_filter]
    by_cases hc : r.model.isContainer = true
    · simp only [hc, if_true, List.mem_filter]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exfalso
          simp [managedShape, hc, h2] at ht
        · exact h1
      · intro h1; exact Or.inr ⟨h1, by simp [ht]⟩
    · simp [hc, ht]

/-- A creation plan for PUT uses the request URI, which was never assigned before. -/
theorem planPut_ok (P : Policy) (σ : Server) (rq : Req) (p : Plan)
    (h : planPut P σ rq = .ok p) : p.uri = rq.uri ∧ rq.uri ∉ σ.used := by
  by_cases hu : rq.uri ∈ σ.used
  · simp [planPut, hu] at h
  · refine ⟨?_, hu⟩
    simp only [planPut, hu, if_false] at h
    repeat' split at h
    all_goals first
      | (simp at h; subst h; rfl)
      | (simp at h)

/-- The state after a creation by PUT. -/
theorem putCreate_state (P : Policy) (σ : Server) (rq : Req) :
    (putCreate P σ rq).2 = σ ∨
    ∃ p, planPut P σ rq = .ok p ∧ (putCreate P σ rq).2 =
      { σ with res := σ.res ++ [p.toRes (σ.clock + 1)], used := p.uri :: σ.used,
               clock := σ.clock + 1 } := by
  unfold putCreate
  cases hp : planPut P σ rq with
  | error n => left; rfl
  | ok p => right; exact ⟨p, rfl, rfl⟩

/-- 5.2.4.2 and 4.2.4.6: a PUT that creates uses a URI never assigned before; `used` only
grows; a PUT to an existing resource neither adds nor removes resources. -/
theorem serve_c5_2_4_2 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_4_2 σ (serve P σ rq).2 rq := by
  intro hm
  cases hh : σ.get? rq.uri with
  | none =>
    rw [serve_none_put P σ rq hh]
    by_cases hc : rq.method = .PUT ∧ P.supportsPut = true ∧ P.createByPut = true
    · rw [if_pos hc]
      rcases putCreate_state P σ rq with hs | ⟨p, hp, hs⟩
      · rw [hs, hh]; simp
      · rw [hs]
        refine ⟨fun _ _ => (planPut_ok P σ rq p hp).2, fun v hv => List.mem_cons_of_mem _ hv, ?_⟩
        simp
    · rw [if_neg hc, hh]; simp
  | some r =>
    have hsame : SameUris σ (serve P σ rq).2 ∧ (serve P σ rq).2.used = σ.used := by
      rcases serve_put P σ rq r hh hm with ⟨hs, _⟩ | ⟨hs, _⟩
      · rw [hs]; exact ⟨rfl, rfl⟩
      · rw [hs]
        rcases doPut_state P σ r rq with h | ⟨f, hf, h⟩
        · rw [h]; exact ⟨rfl, rfl⟩
        · rw [h]; exact ⟨touch_uris σ r.uri f hf, rfl⟩
    refine ⟨fun h => by simp at h, fun v hv => by rw [hsame.2]; exact hv, fun _ => hsame⟩

end Owl2Verify.SemWeb.Full.Ldp
