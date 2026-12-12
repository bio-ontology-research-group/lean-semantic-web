import Owl2Verify.SemWeb.Full.ActivityPub.Lemmas
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.ProofsOut

  The reference server meets the client-to-server clauses (6, 6.1-6.10) and the
  delivery-side clauses that concern outbox POSTs.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

theorem coll?_id {s : Server} {i : IRI} {c : Coll} (h : s.coll? i = some c) : c.id = i := by
  unfold Server.coll? at h
  have := List.find?_some h
  simpa using this

theorem handle_outbox {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll}
    (h : IsOutboxPost s r c) : handle E C s r = postOutbox E C s r := by
  obtain ⟨hm, hc, hk⟩ := h
  simp only [handle, hm, hc, hk, ite_true]

theorem postOutbox_cases (E : Env) (C : Config) (s : Server) (r : Request) :
    (C.c2s = false ∧ postOutbox E C s r = (resp 405, [])) ∨
    (∃ f : Fail, postOutbox E C s r = (resp f.code, [])) ∨
    (C.c2s = true ∧ ∃ c : OutCtx E C s r, postOutbox E C s r = outboxSuccess E C s r c) := by
  unfold postOutbox
  by_cases hc : C.c2s = true
  · simp only [hc, ite_true]
    cases outboxCheck E C s r with
    | error f => exact Or.inr (Or.inl ⟨f, rfl⟩)
    | ok c => exact Or.inr (Or.inr ⟨by simp [hc], c, rfl⟩)
  · have hc' : C.c2s = false := by simpa using hc
    exact Or.inl ⟨hc', by simp [hc']⟩

theorem outboxSuccess_fst (E C s r) (c : OutCtx E C s r) :
    (outboxSuccess E C s r c).1 =
      if C.isTransient c.body then resp 201 else ⟨201, [("Location", E.mint s.counter)], none⟩ := rfl

theorem outboxSuccess_snd (E C s r) (c : OutCtx E C s r) :
    (outboxSuccess E C s r c).2 =
      [Edit.tick, Edit.tick] ++
      (if C.isTransient c.body then [] else [Edit.put (outboxActivity E C s.counter c.coll.owner c.body)]) ++
      [Edit.push c.coll.id (itemOf (outboxActivity E C s.counter c.coll.owner c.body))] ++
      outEffects E C s c.coll.owner (outboxActivity E C s.counter c.coll.owner c.body) ++
      (if C.s2s then deliverEdits E C s (outboxActivity E C s.counter c.coll.owner c.body)
          (deliveredForm s (outboxActivity E C s.counter c.coll.owner c.body)).stripBlind audienceProps
          (blockExclude (outboxActivity E C s.counter c.coll.owner c.body)) else []) := rfl

theorem outboxSuccess_status (E C s r) (c : OutCtx E C s r) : (outboxSuccess E C s r c).1.status = 201 := by
  rw [outboxSuccess_fst]; split <;> rfl

/-- The ok-path of an accepted outbox POST. -/
theorem outbox_201 {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll} (h : IsOutboxPost s r c)
    (h201 : (handle E C s r).1.status = 201) :
    ∃ c0 : OutCtx E C s r, c0.coll = c ∧ handle E C s r = outboxSuccess E C s r c0 := by
  rw [handle_outbox h] at h201 ⊢
  rcases postOutbox_cases E C s r with ⟨_, he⟩ | ⟨f, he⟩ | ⟨_, c0, he⟩
  · rw [he] at h201; simp [resp] at h201
  · rw [he] at h201; have := f.h; simp [resp] at h201; omega
  · refine ⟨c0, ?_, he⟩
    have := c0.hColl; rw [h.2.1] at this; cases this; rfl

/-- An edit that is not a delivery. -/
def Edit.isSend : Edit → Bool
  | .send _ => true
  | _ => false

theorem pushIf_noSend (s : Server) (c : IRI) (k : Kind) (x : Json) : ∀ e ∈ pushIf s c k x, e.isSend = false := by
  intro e he; obtain ⟨_, rfl, _⟩ := pushIf_mem he; rfl

theorem dropIf_noSend (s : Server) (c : IRI) (k : Kind) (i : IRI) : ∀ e ∈ dropIf s c k i, e.isSend = false := by
  intro e he; rw [dropIf_mem he]; rfl

theorem outEffects_noSend' (E C s owner act) : ∀ e ∈ outEffects E C s owner act, e.isSend = false := by
  unfold outEffects
  repeat' split
  all_goals first
    | (intro e he; simp at he; done)
    | (unfold effCreate; split <;> simp [Edit.isSend])
    | (unfold effUpdate; split <;> simp [Edit.isSend])
    | (unfold effDelete; repeat' split
       all_goals simp [Edit.isSend])
    | (unfold effAdd; repeat' split
       all_goals simp [Edit.isSend])
    | (unfold effRemove; repeat' split
       all_goals simp [Edit.isSend])
    | (unfold effLike; split
       · exact pushIf_noSend _ _ _ _
       · simp)
    | (unfold effBlock; split <;> simp [Edit.isSend])
    | (unfold effUndoOut; repeat' split
       all_goals first | exact dropIf_noSend _ _ _ _ | simp [Edit.isSend])

theorem outEffects_noSend (E C s owner act) : ∀ e ∈ outEffects E C s owner act, ∀ q, e ≠ .send q := by
  intro e he q h; subst h
  have := outEffects_noSend' E C s owner act _ he
  simp [Edit.isSend] at this

/-! ## Clauses of 6 -/

theorem ref_createdOrError (E : Env) (C : Config) : S6_CreatedOrError (handle E C) := by
  intro s r c h
  rw [handle_outbox h]
  rcases postOutbox_cases E C s r with ⟨_, he⟩ | ⟨f, he⟩ | ⟨_, c0, he⟩
  · rw [he]; right; simp [resp]
  · rw [he]; right; exact f.h
  · rw [he]; left; exact outboxSuccess_status _ _ _ _ _

theorem ref_authenticated (E : Env) (C : Config) : S6_Authenticated E (handle E C) := by
  intro s r c h h201
  obtain ⟨c0, rfl, _⟩ := outbox_201 h h201
  exact c0.hAuth

theorem ref_requiredProps (E : Env) (C : Config) : S6_1_RequiredProps (handle E C) := by
  intro s r c h h201
  obtain ⟨c0, rfl, _⟩ := outbox_201 h h201
  exact ⟨c0.body, c0.hBody, c0.hReq⟩

theorem ref_noC2S405 (E : Env) (C : Config) : S6_NoC2S405 C (handle E C) := by
  intro hc s r c h
  rw [handle_outbox h]; simp [postOutbox, hc, resp]

/-! ## The stored activity -/

theorem mergeAud_get_notin : ∀ (ks : List String) (a o : Json) (k : String), k ∉ ks →
    (mergeAud ks a o).1.get? k = a.get? k ∧ (mergeAud ks a o).2.get? k = o.get? k
  | [], a, o, k, _ => ⟨rfl, rfl⟩
  | k' :: ks, a, o, k, hk => by
    have hne : k' ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    have hk' : k ∉ ks := fun h => hk (List.mem_cons_of_mem _ h)
    unfold mergeAud; dsimp only
    split
    · exact mergeAud_get_notin ks a o k hk'
    · obtain ⟨h1, h2⟩ := mergeAud_get_notin ks (a.set k' (jas _)) (o.set k' (jas _)) k hk'
      rw [h1, h2, Json.get?_set_ne _ _ hne, Json.get?_set_ne _ _ hne]
      exact ⟨rfl, rfl⟩

theorem mergeAud_isObj : ∀ (ks : List String) (a o : Json), a.isObj = true → o.isObj = true →
    (mergeAud ks a o).1.isObj = true ∧ (mergeAud ks a o).2.isObj = true
  | [], a, o, ha, ho => ⟨ha, ho⟩
  | k :: ks, a, o, ha, ho => by
    unfold mergeAud; dsimp only
    split
    · exact mergeAud_isObj ks a o ha ho
    · exact mergeAud_isObj ks _ _ (by rw [Json.isObj_set]; exact ha) (by rw [Json.isObj_set]; exact ho)

theorem dedupStr_nil_empty {l : List IRI} (h : (dedupStr [] l).isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have := dedupStr_mem [] (x :: xs) x List.mem_cons_self (by simp)
    simp only [List.isEmpty_iff] at h; rw [h] at this; simp at this

theorem mergeAud_sup : ∀ (ks : List String) (a o : Json), ks.Nodup → a.isObj = true → o.isObj = true →
    ∀ k ∈ ks, ∀ t ∈ a.refsOf k ++ o.refsOf k, t ∈ (mergeAud ks a o).1.refsOf k
  | [], _, _, _, _, _, k, hk, _, _ => by simp at hk
  | k' :: ks, a, o, hnd, ha, ho, k, hk, t, ht => by
    have hnd' := (List.nodup_cons.mp hnd)
    unfold mergeAud; dsimp only
    split
    · rename_i he
      have hnil := dedupStr_nil_empty he
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · rw [hnil] at ht; simp at ht
      · exact mergeAud_sup ks a o hnd'.2 ha ho k hk t ht
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · have hg := (mergeAud_get_notin ks (a.set k (jas (dedupStr [] (a.refsOf k ++ o.refsOf k))))
            (o.set k (jas (dedupStr [] (a.refsOf k ++ o.refsOf k)))) k hnd'.1).1
        rw [Json.refsOf_congr hg, refsOf_set_same _ _ _ ha]
        exact dedupStr_mem _ _ _ ht (by simp)
      · have hne : k' ≠ k := fun h => hnd'.1 (h ▸ hk)
        apply mergeAud_sup ks _ _ hnd'.2 (by rw [Json.isObj_set]; exact ha) (by rw [Json.isObj_set]; exact ho) k hk
        rw [Json.refsOf_congr (Json.get?_set_ne a _ hne), Json.refsOf_congr (Json.get?_set_ne o _ hne)]
        exact ht

/-- For an activity other than Create, the stored activity agrees with the submitted one on
every member except `id` and `actor`. -/
theorem outboxActivity_get (E : Env) (C : Config) (n : Nat) (owner : IRI) (b : Json)
    (hact : b.isActivity = true) (hcr : b.hasType "Create" = false) (k : String)
    (h1 : k ≠ "id") (h2 : k ≠ "actor") :
    (outboxActivity E C n owner b).get? k = b.get? k := by
  simp only [outboxActivity, hact, hcr, ite_true, Bool.false_eq_true, ite_false]
  by_cases ht : C.isTransient b = true
  · simp only [ht, ite_true]
    rw [Json.get?_erase_ne _ (Ne.symm h1)]
    split
    · rw [Json.get?_set_ne _ _ (Ne.symm h2)]
    · rfl
  · simp only [ht, Bool.false_eq_true, ite_false]
    rw [Json.get?_set_ne _ _ (Ne.symm h1)]
    split
    · rw [Json.get?_set_ne _ _ (Ne.symm h2)]
    · rfl

theorem isObj_actorFill (b : Json) (owner : IRI) (hb : b.isObj = true) :
    (if b.actorOf.isNone = true then b.set "actor" (js owner) else b).isObj = true := by
  split
  · rw [Json.isObj_set]; exact hb
  · exact hb

theorem isObj_withId (C : Config) (b o : Json) (i : IRI) (ho : o.isObj = true) :
    (if C.isTransient b = true then o.erase "id" else o.set "id" (js i)).isObj = true := by
  split
  · rw [Json.isObj_erase]; exact ho
  · rw [Json.isObj_set]; exact ho

theorem prepCreate_isObj (owner : IRI) (a o : Json) (ha : a.isObj = true) (ho : o.isObj = true) :
    (prepCreate owner a o).isObj = true := by
  unfold prepCreate; dsimp only
  rw [Json.isObj_set]
  exact (mergeAud_isObj _ _ _ ha (by rw [Json.isObj_set]; exact ho)).1

theorem outboxActivity_isObj (E : Env) (C : Config) (n : Nat) (owner : IRI) (b : Json) (hb : b.isObj = true) :
    (outboxActivity E C n owner b).isObj = true := by
  unfold outboxActivity; dsimp only
  split
  · split
    · split
      · exact prepCreate_isObj _ _ _ (isObj_withId _ _ _ _ (isObj_actorFill _ _ hb)) (isObj_withId _ _ _ _ rfl)
      · exact isObj_withId _ _ _ _ (isObj_actorFill _ _ hb)
    · exact isObj_withId _ _ _ _ (isObj_actorFill _ _ hb)
  · exact isObj_withId _ _ _ _ (prepCreate_isObj _ _ _ rfl (isObj_withId _ _ _ _ hb))

theorem audienceProps_nodup : audienceProps.Nodup := by decide

theorem not_id_aud : "id" ∉ audienceProps := by decide
theorem not_object_aud : "object" ∉ audienceProps := by decide
theorem not_type_aud : "type" ∉ audienceProps := by decide

theorem prepCreate_idOf (owner : IRI) (a o : Json) (ha : a.isObj = true) (ho : o.isObj = true) :
    (prepCreate owner a o).idOf = a.idOf := by
  unfold prepCreate; dsimp only
  have hm := mergeAud_isObj audienceProps a (o.set "attributedTo" (js owner)) ha (by rw [Json.isObj_set]; exact ho)
  rw [Json.idOf_set_ne _ _ (by decide) hm.1, Json.idOf_of_get _ hm.1, Json.idOf_of_get _ ha,
      (mergeAud_get_notin _ _ _ _ not_id_aud).1]

/-- The identifier of the stored activity is the next minted one (6: "generate a new id"). -/
theorem outboxActivity_id (E : Env) (C : Config) (n : Nat) (owner : IRI) (b : Json) (hb : b.isObj = true)
    (ht : C.isTransient b = false) : (outboxActivity E C n owner b).idOf = some (E.mint n) := by
  have hb1 := isObj_actorFill b owner hb
  unfold outboxActivity; dsimp only
  simp only [ht, Bool.false_eq_true, ite_false]
  split
  · split
    · split
      · rw [prepCreate_idOf _ _ _ (by rw [Json.isObj_set]; exact hb1) (by rw [Json.isObj_set]; rfl)]
        exact Json.idOf_set_id _ _ hb1
      · exact Json.idOf_set_id _ _ hb1
    · exact Json.idOf_set_id _ _ hb1
  · apply Json.idOf_set_id
    exact prepCreate_isObj _ _ _ rfl (by rw [Json.isObj_set]; exact hb)

/-- 6: the new id, the Location header and the outbox push. -/
theorem ref_newIdLocation (E : Env) (C : Config) : S6_NewIdLocation C (handle E C) (FreshIds E) := by
  intro s r c b hinv h h201 hb ht
  obtain ⟨c0, rfl, he⟩ := outbox_201 h h201
  have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
  subst hbody
  have hobj := Json.isObj_of_types c0.hTyped
  have hid := outboxActivity_id E C s.counter c0.coll.owner c0.body hobj ht
  refine ⟨E.mint s.counter, ?_, ?_, ?_, ?_⟩
  · rw [he, outboxSuccess_fst]; simp [ht, Response.location, header?, lower, lowerL]
  · intro o ho; exact hinv o ho s.counter (Nat.le_refl _)
  · refine ⟨outboxActivity E C s.counter c0.coll.owner c0.body, ?_, hid⟩
    rw [he, outboxSuccess_snd]; simp [ht]
  · rw [he, outboxSuccess_snd]
    have : itemOf (outboxActivity E C s.counter c0.coll.owner c0.body) = js (E.mint s.counter) := by
      simp [itemOf, hid]
    rw [this]; simp

theorem deliveredForm_isObj (s : Server) (a : Json) (h : a.isObj = true) : (deliveredForm s a).isObj = true := by
  unfold deliveredForm; split
  · split <;> simp [Json.isObj_set, h]
  · exact h

theorem deliveredForm_idOf (s : Server) (a : Json) (h : a.isObj = true) : (deliveredForm s a).idOf = a.idOf := by
  unfold deliveredForm; split
  · split
    · exact Json.idOf_set_ne _ _ (by decide) h
    · rfl
  · rfl

theorem outbox_edits_mem {E : Env} {C : Config} {s : Server} {r : Request} (c0 : OutCtx E C s r) {e : Edit}
    (he : e ∈ (outboxSuccess E C s r c0).2) :
    e = .tick ∨ (∃ a, e = .put a) ∨ e = .push c0.coll.id (itemOf (outboxActivity E C s.counter c0.coll.owner c0.body)) ∨
    e ∈ outEffects E C s c0.coll.owner (outboxActivity E C s.counter c0.coll.owner c0.body) ∨
    DeliveryEdit s (deliveredForm s (outboxActivity E C s.counter c0.coll.owner c0.body)).stripBlind e := by
  rw [outboxSuccess_snd] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
  rcases he with h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inl h1
  · split at h1
    · simp at h1
    · simp only [List.mem_singleton] at h1; exact Or.inr (Or.inl ⟨_, h1⟩)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · split at h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (deliverEdits_mem h1))))
    · simp at h1

/-- The sends of an outbox POST are delivery POSTs whose body is the stripped delivered form. -/
theorem outbox_sends {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll} {q : Request}
    (h : IsOutboxPost s r c) (hq : .send q ∈ (handle E C s r).2) :
    ∃ c0 : OutCtx E C s r, SendOk q ∧
      q.body = some (deliveredForm s (outboxActivity E C s.counter c0.coll.owner c0.body)).stripBlind := by
  rw [handle_outbox h] at hq
  rcases postOutbox_cases E C s r with ⟨_, he⟩ | ⟨f, he⟩ | ⟨_, c0, he⟩
  · rw [he] at hq; simp at hq
  · rw [he] at hq; simp at hq
  · rw [he] at hq
    refine ⟨c0, ?_⟩
    rcases outbox_edits_mem c0 hq with h1 | ⟨_, h1⟩ | h1 | h1 | h1
    · cases h1
    · cases h1
    · cases h1
    · exact absurd rfl (outEffects_noSend E C s _ _ _ h1 q)
    · rcases h1 with ⟨_, _, _, he', _⟩ | ⟨q', he', hok, hb⟩
      · cases he'
      · cases he'; exact ⟨hok, hb⟩

/-- 6: "The server MUST remove the bto and/or bcc properties ... before delivery". -/
theorem ref_stripBlind (E : Env) (C : Config) : S6_StripBlind (handle E C) := by
  intro s r c q h hq b hb
  obtain ⟨_, _, hqb⟩ := outbox_sends h hq
  rw [hqb] at hb; cases hb
  exact ⟨stripBlind_bto _, stripBlind_bcc _⟩

/-- 3.1 / 7: delivered activities carry an identifier unless transient. -/
theorem ref_deliveredHaveIds (E : Env) (C : Config) : S3_1_DeliveredHaveIds C (handle E C) := by
  intro s r c b0 q h hb0 ht hq b hb
  obtain ⟨c0, _, hqb⟩ := outbox_sends h hq
  rw [hqb] at hb; cases hb
  have hbody : c0.body = b0 := by have := c0.hBody; rw [hb0] at this; cases this; rfl
  have hobj := Json.isObj_of_types c0.hTyped
  have haobj := outboxActivity_isObj E C s.counter c0.coll.owner c0.body hobj
  rw [stripBlind_idOf _ (deliveredForm_isObj _ _ haobj), deliveredForm_idOf _ _ haobj,
      outboxActivity_id E C _ _ _ hobj (hbody ▸ ht)]
  rfl

/-- 6.2.1: the Create wrapper of a non-activity object. -/
theorem ref_wrap (E : Env) (C : Config) : S6_2_1_Wrap C (handle E C) := by
  intro s r c b h h201 hb hna ht
  obtain ⟨c0, rfl, he⟩ := outbox_201 h h201
  have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
  subst hbody
  have hobj := Json.isObj_of_types c0.hTyped
  -- the shape of the stored activity
  let base : Json := jo [("@context", js asContext), ("type", js "Create"), ("actor", js c0.coll.owner)]
  let obj : Json := ((c0.body.set "id" (js (E.mint (s.counter + 1)))).set "attributedTo" (js c0.coll.owner))
  let p := mergeAud audienceProps base obj
  have hact : outboxActivity E C s.counter c0.coll.owner c0.body = (p.1.set "object" p.2).set "id" (js (E.mint s.counter)) := by
    simp [outboxActivity, hna, ht, wrapCreate, prepCreate, p, base, obj]
  have hbase : base.isObj = true := rfl
  have hobj' : obj.isObj = true := by simp only [obj]; rw [Json.isObj_set, Json.isObj_set]; exact hobj
  have hp := mergeAud_isObj audienceProps base obj hbase hobj'
  have hp1 : (p.1.set "object" p.2).isObj = true := by rw [Json.isObj_set]; exact hp.1
  refine ⟨outboxActivity E C s.counter c0.coll.owner c0.body, p.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, outboxSuccess_snd]; simp [ht]
  · rw [hact]
    unfold Json.hasType
    rw [Json.types_congr (Json.get?_set_ne _ _ (by decide)), Json.types_congr (Json.get?_set_ne _ _ (by decide)),
        Json.types_congr (mergeAud_get_notin _ _ _ _ not_type_aud).1]
    rfl
  · rw [hact, Json.get?_set_ne _ _ (by decide), Json.get?_set_same _ _ _ hp.1]
  · rw [hact, Json.idOf_set_id _ _ hp1]; rfl
  · rw [Json.idOf_of_get _ hp.2, (mergeAud_get_notin _ _ _ _ not_id_aud).2]
    simp only [obj]
    rw [Json.get?_set_ne _ _ (by decide), Json.get?_set_same _ _ _ hobj]
    rfl
  · intro k hk t ht'
    rw [hact]
    have hk1 : "id" ≠ k := fun e => not_id_aud (e ▸ hk)
    have hk2 : "object" ≠ k := fun e => not_object_aud (e ▸ hk)
    rw [Json.refsOf_congr (Json.get?_set_ne _ _ hk1), Json.refsOf_congr (Json.get?_set_ne _ _ hk2)]
    apply mergeAud_sup audienceProps base obj audienceProps_nodup hbase hobj' k hk
    apply List.mem_append_right
    have hk3 : "attributedTo" ≠ k := by
      intro e; subst e; revert hk; decide
    simp only [obj]
    rw [Json.refsOf_congr (Json.get?_set_ne _ _ hk3), Json.refsOf_congr (Json.get?_set_ne _ _ hk1)]
    exact ht'

/-! ## Side effects of 6.3-6.10 -/

theorem types_single {b : Json} {t : String} (h : b.types = [t]) (u : String) : b.hasType u = decide (u = t) := by
  unfold Json.hasType; rw [h]
  by_cases hu : u = t
  · subst hu; simp
  · simp [hu]

theorem outboxActivity_types (E : Env) (C : Config) (n : Nat) (owner : IRI) (b : Json) (t : String)
    (hb : b.types = [t]) (ht : t ≠ "Create") (hact : activityTypes.contains t = true) :
    (outboxActivity E C n owner b).types = [t] ∧
    (outboxActivity E C n owner b).objectId = b.objectId ∧
    (outboxActivity E C n owner b).first? "object" = b.first? "object" ∧
    (outboxActivity E C n owner b).targetId = b.targetId := by
  have hia : b.isActivity = true := by simp [Json.isActivity, hb]; simpa using hact
  have hcr : b.hasType "Create" = false := by rw [types_single hb]; simp; exact fun h => ht h.symm
  have hobj := outboxActivity_get E C n owner b hia hcr "object" (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Json.types_congr (outboxActivity_get E C n owner b hia hcr "type" (by decide) (by decide)), hb]
  · unfold Json.objectId Json.first?; rw [hobj]
  · unfold Json.first?; rw [hobj]
  · unfold Json.targetId Json.first?
    rw [outboxActivity_get E C n owner b hia hcr "target" (by decide) (by decide)]

/-- 6.3: the partial update is applied to the stored object. -/
theorem ref_update (E : Env) (C : Config) : S6_3_Update (handle E C) := by
  intro s r c b old u i h h201 hb ht hu hi hold
  obtain ⟨c0, rfl, he⟩ := outbox_201 h h201
  have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
  subst hbody
  obtain ⟨hty, hoid, hfo, _⟩ := outboxActivity_types E C s.counter c0.coll.owner c0.body "Update" ht (by decide) (by decide)
  rw [he, outboxSuccess_snd]
  apply List.mem_append_left; apply List.mem_append_right
  unfold outEffects
  simp only [types_single hty]
  simp [effUpdate, hoid, hfo, hi, hold, hu]

/-- 6.5: posting a Follow adds nothing to any following collection. -/
theorem ref_followWaits (E : Env) (C : Config) : S6_5_FollowWaits (handle E C) := by
  intro s r c b h hb ht e he
  rw [handle_outbox h] at he
  rcases postOutbox_cases E C s r with ⟨_, he'⟩ | ⟨f, he'⟩ | ⟨_, c0, he'⟩
  · rw [he'] at he; simp at he
  · rw [he'] at he; simp at he
  · rw [he'] at he
    have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
    obtain ⟨hty, _⟩ := outboxActivity_types E C s.counter c0.coll.owner c0.body "Follow" (hbody ▸ ht) (by decide) (by decide)
    rcases outbox_edits_mem c0 he with h1 | ⟨a, h1⟩ | h1 | h1 | h1
    · subst h1; rintro ⟨_, _, _, h2, _⟩; cases h2
    · subst h1; rintro ⟨_, _, _, h2, _⟩; cases h2
    · subst h1; rintro ⟨cid, x, k, h2, h3, h4⟩
      cases h2
      have hk := c0.hColl
      rw [← coll?_id hk] at hk
      rw [hk] at h3; cases h3
      rw [c0.hKind] at h4; cases h4
    · unfold outEffects at h1; simp only [types_single hty] at h1; simp at h1
    · exact DeliveryEdit.notInto h1 (by decide) (by decide)

/-- 6.8: a Like puts its object into the actor's liked collection. -/
theorem ref_liked (E : Env) (C : Config) : S6_8_Liked (handle E C) := by
  intro s r c b o l lc h h201 hb ht ho hl hlc hk
  obtain ⟨c0, rfl, he⟩ := outbox_201 h h201
  have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
  subst hbody
  obtain ⟨hty, hoid, _⟩ := outboxActivity_types E C s.counter c0.coll.owner c0.body "Like" ht (by decide) (by decide)
  rw [he, outboxSuccess_snd]
  apply List.mem_append_left; apply List.mem_append_right
  unfold outEffects
  simp only [types_single hty]
  simp [effLike, hoid, ho, hl, pushIf, hlc, hk]

/-- 6.10: an accepted Undo undoes an activity of the same actor. -/
theorem ref_undoSameActor (E : Env) (C : Config) : S6_10_UndoSameActor (handle E C) := by
  intro s r c b u h h201 hb ht hu
  obtain ⟨c0, rfl, _⟩ := outbox_201 h h201
  have hbody : c0.body = b := by have := c0.hBody; rw [hb] at this; cases this; rfl
  subst hbody
  have hp := c0.hPerm
  unfold permOk at hp
  simp only [types_single ht] at hp
  simp only [hu] at hp
  simpa using hp

end Owl2Verify.SemWeb.Full.ActivityPub
