import Owl2Verify.SemWeb.Full.Ldp.Proofs4
/-!
  Owl2Verify.SemWeb.Full.Ldp.Proofs5

  GET, HEAD, negotiation, hints; membership on POST and DELETE; the container representation
  clauses (5.4.1.x, 5.5.1.2) as properties of `readConfig`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ### GET -/

theorem serve_get (P : Policy) (σ : Server) (rq : Req) (r : Res) (hh : σ.get? rq.uri = some r)
    (hm : rq.method = .GET) :
    (serve P σ rq).1 = decorate P σ r rq (doGet P σ r rq false) ∧ (serve P σ rq).2 = σ := by
  have h1 := serve_fst P σ rq hh
  have h2 := serve_snd P σ rq hh
  have hd : dispatch P σ r rq = (doGet P σ r rq false, σ) := by simp [dispatch, allowed, hm]
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩

theorem serve_head (P : Policy) (σ : Server) (rq : Req) (r : Res) (hh : σ.get? rq.uri = some r)
    (hm : rq.method = .HEAD) :
    (serve P σ rq).1 = decorate P σ r rq (doGet P σ r rq true) ∧ (serve P σ rq).2 = σ := by
  have h1 := serve_fst P σ rq hh
  have h2 := serve_snd P σ rq hh
  have hd : dispatch P σ r rq = (doGet P σ r rq true, σ) := by simp [dispatch, allowed, hm]
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩

theorem ne_nr_of_isRS {m : Model} (h : m.isRS = true) : m ≠ .nonRdfSource := by
  intro e; simp [Model.isRS, e] at h

theorem ne_nr_of_isContainer {m : Model} (h : m.isContainer = true) : m ≠ .nonRdfSource := by
  intro e; simp [Model.isContainer, e] at h

/-- 4.3.1.4. -/
theorem serve_c4_3_1_4 (P : Policy) (σ : Server) (rq : Req) : c4_3_1_4 σ rq (serve P σ rq).1 := by
  intro r hh hrs hm hacc
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isRS hrs
  rw [h1]
  simp [decorate_status, decorate_graph, doGet, hne, negotiate, hacc]

/-- 4.3.2.1. -/
theorem serve_c4_3_2_1 (P : Policy) (σ : Server) (rq : Req) : c4_3_2_1 σ rq (serve P σ rq).1 := by
  intro r a hh hrs hm hacc hq1 hq2
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isRS hrs
  rw [h1]
  simp [decorate_contentType, doGet, hne, negotiate, hacc, hq1, hq2]

/-- 4.3.2.2. -/
theorem serve_c4_3_2_2 (P : Policy) (σ : Server) (rq : Req) : c4_3_2_2 σ rq (serve P σ rq).1 := by
  intro r hh hrs hm hacc
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isRS hrs
  rw [h1]
  simp [decorate_contentType, doGet, hne, negotiate, hacc]

/-- 4.3.2.3. -/
theorem serve_c4_3_2_3 (P : Policy) (σ : Server) (rq : Req) : c4_3_2_3 σ rq (serve P σ rq).1 := by
  intro r a hh hrs hm hacc hq
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isRS hrs
  have hnot : ¬ (qOf a turtle > 0 ∧ qOf a turtle ≥ qOf a jsonld) := by omega
  have hpos : qOf a jsonld > 0 := by omega
  rw [h1]
  simp [decorate_contentType, doGet, hne, negotiate, hacc, hnot, hpos]

/-- 4.3.1.10: stored triples (containment triples included) and the membership triples in
which the resource is the membership resource are explicit in the unhinted representation; a
container's own membership triples too when the policy counts them as its state. -/
theorem serve_c4_3_1_10 (P : Policy) (σ : Server) (rq : Req) :
    c4_3_1_10 P σ rq (serve P σ rq).1 := by
  intro r hh hrs hm hp g hg
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isRS hrs
  rw [h1] at hg
  simp only [decorate_graph] at hg
  unfold doGet at hg
  simp only [hne, if_false] at hg
  split at hg
  · simp at hg
  · by_cases hc : r.model.isContainer = true
    · cases hu : P.membersInContainer
      · simp [hc, hp, select, parts, hu] at hg
        subst hg
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          by_cases hct : containmentShape r.uri t = true <;> simp [hct, ht]
        · intro t ht; simp [ht]
        · intro _ h; simp at h
      · simp [hc, hp, select, parts, hu] at hg
        subst hg
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          by_cases hct : containmentShape r.uri t = true <;> simp [hct, ht]
        · intro t ht; simp [ht]
        · intro _ _ t ht; simp [ht]
    · simp [hc] at hg
      subst hg
      refine ⟨?_, ?_, ?_⟩
      · intro t ht; simp [effGraph, ht]
      · intro t ht; simp [effGraph, ht]
      · intro h; simp [hc] at h

/-- The selection for an `include` hint naming only the minimal-container portion. -/
theorem select_minimal (pt : Parts) (h : Hints) (hr : h.retRep = true)
    (hi : h.inc = some [V.PreferMinimalContainer]) (he : h.exc = none) :
    select (some h) pt = (pt.minimal, true) := by
  have hp : [V.PreferMinimalContainer].filterMap Portion.ofIri = [Portion.minimal] := by decide
  simp [select, hr, hi, he, hp, Parts.sel]

/-- 5.2.1.5 (the hint `include` of the minimal-container portion is respected). -/
theorem serve_c5_2_1_5 (P : Policy) (σ : Server) (rq : Req) : c5_2_1_5 σ rq (serve P σ rq).1 := by
  intro r h hh hc hm hp hr hinc hexc hst
  obtain ⟨h1, _⟩ := serve_get P σ rq r hh hm
  have hne := ne_nr_of_isContainer hc
  rw [h1] at hst ⊢
  simp only [decorate_status, decorate_graph] at hst ⊢
  have hsel := select_minimal (parts P σ r) h hr hinc hexc
  cases hn : negotiate rq.accept with
  | none => simp [doGet, hne, hn] at hst
  | some mt => simp [doGet, hne, hn, hc, hp, hsel] <;> rfl

/-- A HEAD answer is the GET answer without entity. -/
theorem doGet_head (P : Policy) (σ : Server) (r : Res) (rq : Req) :
    doGet P σ r rq true = { doGet P σ r rq false with graph := none, nrBody := none } := by
  unfold doGet
  dsimp only
  simp only [eq_self_iff_true, Bool.false_eq_true, if_true, if_false]
  repeat' split
  all_goals first | rfl | (exfalso; contradiction)

set_option maxHeartbeats 1000000 in
/-- The notes of 4.2.6 and 5.2.6 (RFC 7231 SHOULD): HEAD answers with the headers of GET and
no entity.  (Before the completion pass this theorem was `serve_c4_2_6_1`.) -/
theorem serve_head_same_headers (P : Policy) (σ : Server) (rqGet rqHead : Req) :
    c4_2_6_sameHeaders σ rqGet rqHead (serve P σ rqGet).1 (serve P σ rqHead).1 := by
  intro hg hh
  subst hh
  cases hu : σ.get? rqGet.uri with
  | none =>
    rw [serve_none P σ rqGet hu (by simp [hg]), serve_none P σ { rqGet with method := .HEAD } hu (by simp)]
  | some r =>
    obtain ⟨h1, _⟩ := serve_get P σ rqGet r hu hg
    obtain ⟨h2, _⟩ := serve_head P σ { rqGet with method := .HEAD } r hu rfl
    rw [h1, h2, doGet_head]
    have e : doGet P σ r { rqGet with method := .HEAD } false = doGet P σ r rqGet false := rfl
    rw [e]
    unfold doGet
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    repeat' split
    all_goals first | (exfalso; contradiction) | simp [decorate, hg, problemOf]

/-- 4.2.6.1: HEAD is supported on every LDPR (200 or 406, never 405). -/
theorem serve_c4_2_6_1 (P : Policy) (σ : Server) (rq : Req) : c4_2_6_1 σ rq (serve P σ rq).1 := by
  rintro ⟨r, h⟩ hm
  rw [serve_fst P σ rq h]
  simp only [decorate_status]
  simp [dispatch, allowed, hm, doGet]
  repeat' split
  all_goals simp

/-! ### Membership: POST and DELETE -/

theorem Config.shape_triple (cf : Config) (m : String) : cf.shape (cf.triple m) = true := by
  unfold Config.shape Config.triple
  cases cf.memberOf <;> simp [tri]

/-- 5.4.2.1. -/
theorem serve_c5_4_2_1 (P : Policy) (σ : Server) (rq : Req) :
    c5_4_2_1 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm c u x cf m hh h201 hloc hx hcfg hmem
  rcases serve_post_cases P σ rq c hh hm with hc | ⟨p, hp, hs, h201', hl, hg, hnr, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq c hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    have hru : c.uri = rq.uri := (get?_some hh).2
    have hr : σ.get? c.uri = some c := by rw [hru]; exact hh
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ c rq p hp).2
    obtain ⟨c', hc', _, hmem'⟩ := commit_container σ c p hr
    obtain ⟨y, hy, _, _, hym, _, _⟩ := commit_new σ c p hnone
    rw [hs, ← hu] at hx
    rw [hx] at hy
    cases hy
    rw [hcfg] at hym
    simp only [] at hym
    have hmt : p.memberTriple c.cfg = some (cf.triple m) := by
      rw [hcfg]; simp [Plan.memberTriple, ← hym, hmem]
    refine ⟨c', by rw [hs, ← hru]; exact hc', ?_, Config.shape_triple cf m⟩
    rw [hmem', hmt]; simp

/-- 5.5.2.1. -/
theorem serve_c5_5_2_1 (P : Policy) (σ : Server) (rq : Req) :
    c5_5_2_1 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm c u cf hh h201 hloc _ _
  obtain ⟨c', x, hc', hg, _⟩ := serve_c5_2_3_2 P σ rq hm c u hh h201 hloc
  exact ⟨c', hc', hg⟩

theorem find?_filter_uri (l : List Res) (gone : List String) (c : String) :
    (l.filter (fun x => decide (x.uri ∉ gone))).find? (fun a => decide (a.uri = c)) =
      if c ∈ gone then none else l.find? (fun a => decide (a.uri = c)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hg : a.uri ∈ gone
    · have hfc : (a :: l).filter (fun x => decide (x.uri ∉ gone)) =
          l.filter (fun x => decide (x.uri ∉ gone)) := by
        simp [List.filter_cons, hg]
      rw [hfc, ih]
      by_cases hc : c ∈ gone
      · rw [if_pos hc, if_pos hc]
      · have hac : a.uri ≠ c := fun e => hc (e ▸ hg)
        rw [if_neg hc, if_neg hc, List.find?_cons]
        simp [hac]
    · have hfc : (a :: l).filter (fun x => decide (x.uri ∉ gone)) =
          a :: l.filter (fun x => decide (x.uri ∉ gone)) := by
        simp [List.filter_cons, hg]
      rw [hfc, List.find?_cons, List.find?_cons, ih]
      by_cases ha : a.uri = c
      · subst ha; simp [hg]
      · simp [ha]

theorem get?_deleteState_parent (σ : Server) (r : Res) (c : String) (c' : Res)
    (hpar : r.parent = some c) (hc : σ.get? c = some c') :
    (deleteState σ r).get? c =
      if c ∈ goneSet σ r then none else some (deleteUpd r c (σ.clock + 1) c') := by
  have hf : ∀ x, (deleteUpd r c (σ.clock + 1) x).uri = x.uri := by
    intro x; unfold deleteUpd; split <;> rfl
  unfold Server.get? at hc ⊢
  simp only [deleteState, hpar]
  rw [find?_map_uri hf, find?_filter_uri]
  by_cases hg : c ∈ goneSet σ r
  · rw [if_pos hg, if_pos hg]; rfl
  · rw [if_neg hg, if_neg hg, hc]; rfl

/-- 5.4.3.1. -/
theorem serve_c5_4_3_1 (P : Policy) (σ : Server) (rq : Req) :
    c5_4_3_1 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm h2 r c cf hh hpar hmem c' hc' hcfg hmodel c'' hc''
  rcases serve_delete P σ rq r hh hm with ⟨_, h405⟩ | ⟨hs, _⟩
  · simp [Is2xx, h405] at h2
  · rw [hs, get?_deleteState_parent σ r c c' hpar hc'] at hc''
    have hcu : c'.uri = c := (get?_some hc').2
    by_cases hg : c ∈ goneSet σ r
    · rw [if_pos hg] at hc''; cases hc''
    · rw [if_neg hg] at hc''
      cases hc''
      simp [deleteUpd, hcu, hcfg, hmem]

/-! ### The container clauses as properties of `readConfig` -/

theorem single?_eq {l : List Term} {x : String} (h : single? l = some x) : l = [.iri x] := by
  unfold single? at h
  split at h
  · cases h; rfl
  · cases h

theorem relOf_some {l1 l2 : List Term} {p : String × Bool} (h : relOf l1 l2 = some p) :
    (l1 = [.iri p.1] ∧ l2 = [] ∧ p.2 = false) ∨ (l1 = [] ∧ l2 = [.iri p.1] ∧ p.2 = true) := by
  unfold relOf at h
  split at h
  · cases h; left; exact ⟨rfl, rfl, rfl⟩
  · cases h; right; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem bind_some_iff {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o <;> simp

theorem finishCfg_fields {m : Model} {c : String} {g : Graph} {mr r : String} {mo : Bool}
    {cf : Config} (h : finishCfg m c g mr r mo = some cf) :
    cf.mr = mr ∧ cf.rel = r ∧ cf.memberOf = mo := by
  cases m <;> simp only [finishCfg] at h <;>
    first
    | (cases h; done)
    | (split at h <;> first | (cases h; exact ⟨rfl, rfl, rfl⟩) | (cases h; done))

theorem finishCfg_direct {c : String} {g : Graph} {mr r : String} {mo : Bool} {cf : Config}
    (h : finishCfg .direct c g mr r mo = some cf) :
    cf = ⟨mr, r, mo, V.MemberSubject⟩ ∧
      ∀ o ∈ objs g c V.insertedContentRelation, o = .iri V.MemberSubject := by
  simp only [finishCfg] at h
  split at h
  · rename_i ha
    cases h
    refine ⟨rfl, fun o ho => ?_⟩
    have := List.all_eq_true.1 ha o ho
    simpa using this
  · cases h

theorem finishCfg_indirect {c : String} {g : Graph} {mr r : String} {mo : Bool} {cf : Config}
    (h : finishCfg .indirect c g mr r mo = some cf) :
    objs g c V.insertedContentRelation = [.iri cf.icr] := by
  simp only [finishCfg] at h
  cases hs : single? (objs g c V.insertedContentRelation) with
  | none => simp [hs] at h
  | some i => simp only [hs] at h; cases h; exact single?_eq hs

/-- 5.4.1.3, 5.4.1.4, 5.4.1.4.1, 5.4.1.4.2, 5.4.1.5, 5.5.1.2: a configuration read from a
container's graph witnesses the representation clauses. -/
theorem readConfig_sound (m : Model) (c : String) (g : Graph) (cf : Config)
    (h : readConfig m c g = some cf) :
    (m = .direct ∨ m = .indirect) ∧ c5_4_1_3 g c ∧ c5_4_1_4 g c ∧
    (cf.memberOf = false → c5_4_1_4_1 g c cf.rel) ∧ (cf.memberOf = true → c5_4_1_4_2 g c cf.rel) ∧
    (m = .direct → cf.icr = V.MemberSubject ∧
        ∀ o ∈ objs g c V.insertedContentRelation, o = .iri V.MemberSubject) ∧
    (m = .indirect → c5_5_1_2 g c ∧ objs g c V.insertedContentRelation = [.iri cf.icr]) := by
  have hm : m = .direct ∨ m = .indirect := by
    cases m <;> simp_all [readConfig]
  have h' : (single? (objs g c V.membershipResource)).bind (fun mr =>
      (relOf (objs g c V.hasMemberRelation) (objs g c V.isMemberOfRelation)).bind fun p =>
        finishCfg m c g mr p.1 p.2) = some cf := by
    rcases hm with rfl | rfl <;> exact h
  obtain ⟨mr, hmr, h2⟩ := bind_some_iff.1 h'
  obtain ⟨p, hp, hf⟩ := bind_some_iff.1 h2
  obtain ⟨_, e2, e3⟩ := finishCfg_fields hf
  refine ⟨hm, ⟨mr, single?_eq hmr⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases relOf_some hp with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · exact ⟨p.1, Or.inl ⟨a, b⟩⟩
    · exact ⟨p.1, Or.inr ⟨a, b⟩⟩
  · intro hmo
    rcases relOf_some hp with ⟨a, _, _⟩ | ⟨_, _, hpt⟩
    · show objs g c V.hasMemberRelation = [.iri cf.rel]
      rw [e2]; exact a
    · rw [e3] at hmo; rw [hmo] at hpt; cases hpt
  · intro hmo
    rcases relOf_some hp with ⟨_, _, hpf⟩ | ⟨_, b, _⟩
    · rw [e3] at hmo; rw [hmo] at hpf; cases hpf
    · show objs g c V.isMemberOfRelation = [.iri cf.rel]
      rw [e2]; exact b
  · intro hd
    subst hd
    obtain ⟨hcf, hall⟩ := finishCfg_direct hf
    exact ⟨by rw [hcf], hall⟩
  · intro hi
    subst hi
    have hob := finishCfg_indirect hf
    exact ⟨⟨cf.icr, hob⟩, hob⟩

/-- 5.4.1.5: a Direct Container's member-derived URI is the new URI. -/
theorem memberDerived_subject (cf : Config) (u : String) (g : Graph) (h : cf.icr = V.MemberSubject) :
    memberDerived cf u g = some u := by
  simp [memberDerived, h]

/-! ### Interaction models and media types on POST -/

theorem model_of_isA (m : Model) :
    (m.cls.isA .basic = true → m = .basic) ∧
    (m.cls.isA .direct = true → m = .direct ∨ m = .indirect) ∧
    (m.cls.isA .indirect = true → m = .indirect) ∧
    (m.cls.isA .container = true → m.isContainer = true) := by
  cases m <;> decide

/-- 5.2.3.4 (honouring). -/
theorem serve_c5_2_3_4 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_4 σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm ⟨g, hb⟩ r u hh h201 hloc
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ r rq p hp).2
    obtain ⟨x, hx, _, hxm, _⟩ := commit_new σ r p hnone
    obtain ⟨_, hrm, _⟩ := planPost_ok_rdf P σ r rq p g hb hp
    refine ⟨x, by rw [hs, ← hu]; exact hx, ?_⟩
    intro k hk
    rw [hxm]
    exact resolveModel_honours _ _ _ hrm k hk

/-- 5.2.3.4 (failure). -/
theorem serve_c5_2_3_4' (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_4' σ rq (serve P σ rq).1 := by
  intro hm ⟨g, hb⟩ ⟨r, hh⟩ hnone
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, _⟩
  · exact serve_post_not201 P σ rq r hh hm hc
  · obtain ⟨_, hrm, _⟩ := planPost_ok_rdf P σ r rq p g hb hp
    rw [hnone] at hrm
    cases hrm

/-- 5.2.3.4 (the model of the created resource). -/
theorem serve_c5_2_3_4'' (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_4'' σ (serve P σ rq).2 rq (serve P σ rq).1 := by
  intro hm ⟨g, hb⟩ r u hh h201 hloc
  rcases serve_post_cases P σ rq r hh hm with hc | ⟨p, hp, hs, h201', hl, _⟩
  · exact absurd h201 (serve_post_not201 P σ rq r hh hm hc)
  · have hu : p.uri = u := by rw [hl] at hloc; exact Option.some.inj hloc
    obtain ⟨_, hnone⟩ := (planPost_ok_uri P σ r rq p hp).2
    obtain ⟨x, hx, _, hxm, _⟩ := commit_new σ r p hnone
    obtain ⟨_, hrm, _⟩ := planPost_ok_rdf P σ r rq p g hb hp
    have hho := resolveModel_honours _ _ _ hrm
    refine ⟨x, by rw [hs, ← hu]; exact hx, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ hr
      rw [hxm]; exact resolveModel_rdfSource _ _ hr hrm
    · rintro ⟨k, hk, hkc⟩
      rw [hxm]
      have := hho k hk
      rcases hkc with rfl | rfl | rfl | rfl
      · exact (model_of_isA p.model).2.2.2 this
      · exact (model_of_isA p.model).2.2.2 (by
          revert this; cases p.model <;> decide)
      · exact (model_of_isA p.model).2.2.2 (by
          revert this; cases p.model <;> decide)
      · exact (model_of_isA p.model).2.2.2 (by
          revert this; cases p.model <;> decide)
    · intro hk; rw [hxm]; exact (model_of_isA p.model).1 (hho _ hk)
    · intro hk; rw [hxm]; exact (model_of_isA p.model).2.1 (hho _ hk)
    · intro hk; rw [hxm]; exact (model_of_isA p.model).2.2.1 (hho _ hk)

theorem serve_post_not415 (P : Policy) (σ : Server) (rq : Req) (g : List RTriple)
    (hm : rq.method = .POST) (hb : rq.body = .rdf g) (hct : (rq.contentType.getD turtle) ∈ P.acceptPost) :
    (serve P σ rq).1.status ≠ 415 := by
  cases hh : σ.get? rq.uri with
  | none => rw [serve_none P σ rq hh (by simp [hm])]; simp
  | some r =>
    rcases serve_post_cases P σ rq r hh hm with ⟨_, h405 | ⟨n, hp, hs⟩⟩ | ⟨p, _, _, h201, _⟩
    · omega
    · intro h415
      apply planPost_not415 P σ r rq g hb hct
      rw [hp, ← hs, h415]
    · omega

/-- 5.2.3.5. -/
theorem serve_c5_2_3_5 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_5 P σ rq (serve P σ rq).1 := by
  intro hacc hm ⟨g, hb⟩ hct
  exact serve_post_not415 P σ rq g hm hb (by simp [hct, hacc])

/-- 5.2.3.14. -/
theorem serve_c5_2_3_14 (P : Policy) (σ : Server) (rq : Req) :
    c5_2_3_14 P σ rq (serve P σ rq).1 := by
  intro hacc hm ⟨g, hb⟩ hct
  exact serve_post_not415 P σ rq g hm hb (by simp [hct, hacc])

end Owl2Verify.SemWeb.Full.Ldp
