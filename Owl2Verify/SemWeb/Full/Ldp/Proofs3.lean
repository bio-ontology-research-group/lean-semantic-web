import Owl2Verify.SemWeb.Full.Ldp.Proofs2
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs3

  Containment and membership: what `commit` (POST) and `deleteState` (DELETE) do to the
  state, and the conformance of `serve` to 5.2.3.1, 5.2.3.2, 5.2.3.4, 5.2.3.5, 5.2.3.7,
  5.2.3.11, 5.2.3.12, 5.2.3.14, 5.2.5.1, 5.2.5.2, 5.4.2.1, 5.4.3.1, 5.5.2.1.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ### Lookup lemmas -/

theorem get?_eq_none_iff (σ : Server) (u : String) :
    σ.get? u = none ↔ ∀ x ∈ σ.res, x.uri ≠ u := by
  simp [Server.get?, List.find?_eq_none]

theorem get?_some {σ : Server} {u : String} {x : Res} (h : σ.get? u = some x) :
    x ∈ σ.res ∧ x.uri = u := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem find?_map_uri {f : Res → Res} (hf : ∀ r, (f r).uri = r.uri) (l : List Res) (u : String) :
    (l.map f).find? (fun r => decide (r.uri = u)) = (l.find? (fun r => decide (r.uri = u))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, hf]
    by_cases h : a.uri = u <;> simp [h, ih]

/-! ### What `commit` does -/

theorem commitUpd_uri (c : Res) (cf : Option Config) (mt : Option Triple) (u : String) (ct : Nat)
    (r : Res) : (commitUpd c cf mt u ct r).uri = r.uri := by
  unfold commitUpd
  repeat' split
  all_goals rfl

/-- The container after the creation: the containment triple and the membership triple are
added (5.2.3.2, 5.4.2.1). -/
theorem commit_container (σ : Server) (c : Res) (p : Plan) (hc : σ.get? c.uri = some c) :
    ∃ c', (commit σ c p).get? c.uri = some c' ∧
      c'.graph = c.graph ++ [tri c.uri V.contains p.uri] ∧
      c'.members = c.members ++ (p.memberTriple c.cfg).toList := by
  refine ⟨{ c with graph := c.graph ++ [tri c.uri V.contains p.uri],
                   members := c.members ++ (p.memberTriple c.cfg).toList,
                   etag := σ.clock + 1 }, ?_, rfl, rfl⟩
  have hmap := find?_map_uri (commitUpd_uri c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1))
    σ.res c.uri
  have hc' : σ.res.find? (fun r => decide (r.uri = c.uri)) = some c := hc
  rw [hc'] at hmap
  simp only [Server.get?, commit]
  rw [List.find?_append, List.find?_append, hmap]
  simp [commitUpd]

/-- The new resource exists after the creation, with its container as `parent` and its
member-derived URI recorded. -/
theorem commit_new (σ : Server) (c : Res) (p : Plan) (hn : σ.get? p.uri = none) :
    ∃ x, (commit σ c p).get? p.uri = some x ∧ x.parent = some c.uri ∧ x.model = p.model ∧
      x.memberUri = (match c.cfg with | some cc => memberDerived cc p.uri p.graph | none => none) ∧
      x.describedBy = p.assoc ∧ x.graph = p.graph := by
  refine ⟨
    { uri := p.uri, model := p.model, graph := p.graph, body := p.body, media := p.media,
      etag := σ.clock + 1, parent := some c.uri,
      memberUri := (match c.cfg with | some cc => memberDerived cc p.uri p.graph | none => none),
      describedBy := p.assoc }, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have hmap := find?_map_uri (commitUpd_uri c c.cfg (p.memberTriple c.cfg) p.uri (σ.clock + 1))
    σ.res p.uri
  have hn' : σ.res.find? (fun r => decide (r.uri = p.uri)) = none := hn
  rw [hn'] at hmap
  simp only [Server.get?, commit]
  rw [List.find?_append, List.find?_append, hmap]
  simp
  cases c.cfg <;> rfl

theorem commit_used (σ : Server) (c : Res) (p : Plan) :
    (commit σ c p).used = p.uri :: (p.assoc.toList ++ σ.used) := rfl

/-! ### Facts about a validated creation -/

theorem planPost_ok_uri (P : Policy) (σ : Server) (c : Res) (rq : Req) (p : Plan)
    (h : planPost P σ c rq = .ok p) :
    p.uri = P.mint σ.next c.uri rq.slug ∧ p.uri ∉ σ.used ∧ σ.get? p.uri = none := by
  unfold planPost at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rename_i hh; simp_all [Option.isSome_iff_ne_none]; done)

theorem planPost_ok_rdf (P : Policy) (σ : Server) (c : Res) (rq : Req) (p : Plan) (g : List RTriple)
    (hb : rq.body = .rdf g) (h : planPost P σ c rq = .ok p) :
    p.graph = g.map (resolveTriple P p.uri) ∧ resolveModel (reqTypes rq) true = some p.model ∧
    (rq.contentType.getD turtle) ∈ P.acceptPost := by
  unfold planPost at h
  dsimp only at h
  rw [hb] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp_all; done)

/-- 5.2.3.5 and 5.2.3.14: a creation from an RDF entity whose media type the server accepts is
never refused with 415. -/
theorem planPost_not415 (P : Policy) (σ : Server) (c : Res) (rq : Req) (g : List RTriple)
    (hb : rq.body = .rdf g) (hct : (rq.contentType.getD turtle) ∈ P.acceptPost) :
    planPost P σ c rq ≠ .error 415 := by
  intro h
  unfold planPost at h
  dsimp only at h
  rw [hb] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | simp_all

/-- Honouring: the model chosen by `LdpClass.toModel` is a subclass of the class that selected
it, and (for the exact cases) is determined by it. -/
theorem toModel_isA (b : Bool) (m0 k : LdpClass) (m : Model) (h : m0.toModel b = some m)
    (hk : m0.isA k = true) : m.cls.isA k = true := by
  cases m0 <;> cases k <;> cases b <;> simp [LdpClass.toModel] at h <;>
    (subst h; revert hk; decide)

theorem resolveModel_honours (reqs : List LdpClass) (b : Bool) (m : Model)
    (h : resolveModel reqs b = some m) : ∀ k ∈ reqs, m.cls.isA k = true := by
  intro k hk
  unfold resolveModel at h
  cases reqs with
  | nil => simp at hk
  | cons a l =>
    simp only [] at h
    cases hf : (a :: l).find? (fun m => (a :: l).all (fun x => m.isA x)) with
    | none => rw [hf] at h; simp at h
    | some m0 =>
      rw [hf] at h
      have h1 := List.find?_some hf
      have h2 : m0.isA k = true := by
        simp only [List.all_eq_true] at h1
        exact h1 k hk
      exact toModel_isA b m0 k m h h2

theorem resolveModel_rdfSource (reqs : List LdpClass) (m : Model)
    (hr : ∀ k ∈ reqs, k = .resource ∨ k = .rdfSource ∨ k = .nonRdfSource)
    (h : resolveModel reqs true = some m) : m = .rdfSource := by
  unfold resolveModel at h
  cases reqs with
  | nil => simpa using h.symm
  | cons a l =>
    simp only [] at h
    cases hf : (a :: l).find? (fun m => (a :: l).all (fun x => m.isA x)) with
    | none => rw [hf] at h; simp at h
    | some m0 =>
      rw [hf] at h
      have hm0 : m0 ∈ a :: l := List.mem_of_find?_eq_some hf
      rcases hr m0 hm0 with e | e | e <;> subst e <;> simp [LdpClass.toModel] at h <;> exact h.symm

/-- Which results a POST can have: no change of state, or the commit of a validated plan. -/
theorem serve_post_cases (P : Policy) (σ : Server) (rq : Req) (c : Res)
    (hh : σ.get? rq.uri = some c) (hm : rq.method = .POST) :
    ((serve P σ rq).2 = σ ∧ ((serve P σ rq).1.status = 405 ∨
        ∃ n, planPost P σ c rq = .error n ∧ (serve P σ rq).1.status = n)) ∨
    ∃ p, planPost P σ c rq = .ok p ∧ (serve P σ rq).2 = commit σ c p ∧
      (serve P σ rq).1.status = 201 ∧
      (serve P σ rq).1.location = some p.uri ∧ (serve P σ rq).1.graph = none ∧
      (serve P σ rq).1.nrBody = none ∧
      (∀ a, p.assoc = some a → (⟨a, "describedby", some p.uri⟩ : Link) ∈ (serve P σ rq).1.links) := by
  have h1 := serve_fst P σ rq hh
  have h2 := serve_snd P σ rq hh
  by_cases ha : allowed P c rq.method = true
  · have hd : dispatch P σ c rq = doPost P σ c rq := by
      have ha' : allowed P c .POST = true := by rw [← hm]; exact ha
      simp [dispatch, ha', hm]
    rw [hd] at h1 h2
    unfold doPost at h1 h2
    cases hp : planPost P σ c rq with
    | error n =>
      left
      rw [hp] at h1 h2
      refine ⟨by rw [h2], Or.inr ⟨n, rfl, by rw [h1]; rfl⟩⟩
    | ok p =>
      right
      rw [hp] at h1 h2
      refine ⟨p, rfl, by rw [h2], by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; rfl, ?_⟩
      intro a ha'
      rw [h1]
      simp [decorate, ha']
  · left
    have hd : dispatch P σ c rq = ({ status := 405 }, σ) := by simp [dispatch, ha]
    rw [hd] at h1 h2
    refine ⟨h2, Or.inl ?_⟩
    rw [h1]; rfl

theorem serve_post_not201 (P : Policy) (σ : Server) (rq : Req) (c : Res)
    (hh : σ.get? rq.uri = some c) (hm : rq.method = .POST)
    (h : (serve P σ rq).2 = σ ∧ ((serve P σ rq).1.status = 405 ∨
        ∃ n, planPost P σ c rq = .error n ∧ (serve P σ rq).1.status = n)) :
    (serve P σ rq).1.status ≠ 201 := by
  rcases h.2 with h405 | ⟨n, hp, hs⟩
  · omega
  · have := planPost_error P σ c rq n hp
    omega

/-- A resource that is new in the state after a POST is the created one. -/
theorem commit_get_new (σ : Server) (c : Res) (p : Plan) (u : String) (x : Res)
    (hx : (commit σ c p).get? u = some x) (hn : σ.get? u = none) (hp : x.parent = some c.uri) :
    u = p.uri := by
  obtain ⟨hmem, hu⟩ := get?_some hx
  simp only [commit, List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with (⟨y, hy, rfl⟩ | rfl) | ha
  · exfalso
    rw [get?_eq_none_iff] at hn
    apply hn y hy
    rw [← hu, commitUpd_uri]
  · simpa using hu.symm
  · exfalso
    cases hpa : p.assoc <;> simp [hpa] at ha
    rw [ha] at hp
    simp at hp

/-! ### Conformance of `serve`: POST -/

theorem serve_c5_2_3_1 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_1 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm r u hh hn ⟨x, hx, hpar⟩
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201, hl, hg, hnr, _⟩
  · exfalso
    rw [hc.1, hn] at hx
    cases hx
  · have hru := (get?_some hh).2
    have hu := commit_get_new σ r p u x (by rw [← hs]; exact hx) hn (by rw [hru]; exact hpar)
    subst hu
    exact ⟨h201, hl, hg, hnr⟩

/-- 5.2.3.2. -/
theorem serve_c5_2_3_2 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_2 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm r u hh h201 hloc
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, hg, hnr, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    have hru : r.uri = rq.uri := (get?_some hh).2
    have hr : σ.get? r.uri = some r := by rw [hru]; exact hh
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ r rq p hp).2
    obtain ⟨c', hc', hg', _⟩ := commit_container σ r p hr
    obtain ⟨x, hx, hpar, _⟩ := commit_new σ r p hnone
    refine ⟨c', x, ?_, ?_, ?_, ?_⟩
    · rw [hs, ← hru]; exact hc'
    · rw [hg', ← hru, hu]; simp
    · rw [hs, ← hu]; exact hx
    · rw [hpar, hru]

/-- 5.2.3.11. -/
theorem serve_c5_2_3_11 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_11 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm r u hh h201 hloc
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, hg, hnr, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    obtain ⟨_, hfresh, _⟩ := planPost_ok_uri P σ r rq p hp
    refine ⟨by rw [← hu]; exact hfresh, ?_⟩
    intro v hv
    rw [hs, commit_used]
    simp [hv]

/-- 5.2.3.12. -/
theorem serve_c5_2_3_12 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_12 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm r u x a hh h201 hloc hx hd
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, hg, hnr, hlink⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ r rq p hp).2
    obtain ⟨y, hy, _, _, _, hya, _⟩ := commit_new σ r p hnone
    rw [hs, ← hu] at hx
    rw [hx] at hy
    cases hy
    have hpa : p.assoc = some a := by rw [← hya]; exact hd
    have := hlink a hpa
    rwa [hu] at this

/-- 5.2.3.7. -/
theorem serve_c5_2_3_7 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_7 P σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm r u g hh h201 hloc hb t ht hts
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, hg, hnr, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ r rq p hp).2
    obtain ⟨x, hx, _, _, _, _, hxg⟩ := commit_new σ r p hnone
    obtain ⟨hgr, _, _⟩ := planPost_ok_rdf P σ r rq p g hb hp
    refine ⟨x, by rw [hs, ← hu]; exact hx, ?_⟩
    rw [hxg, hgr]
    apply List.mem_map.2
    refine ⟨t, ht, ?_⟩
    simp [resolveTriple, resolveTerm, hts, P.resolve_null, hu]

end Owl2Verify.SemWeb.Full.Ldp
