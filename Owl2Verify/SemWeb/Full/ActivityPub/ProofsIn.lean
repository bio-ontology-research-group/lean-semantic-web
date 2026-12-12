import Owl2Verify.SemWeb.Full.ActivityPub.ProofsOut
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.ProofsIn

  The reference server meets the server-to-server clauses (5.2, 7, 7.3-7.12), the retrieval
  clauses (3.2, 4.1 `sharedInbox`, 5.1, 5.2) and, collected at the end, the conformance classes
  of 2.1.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

theorem handle_inbox {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll}
    (h : IsInboxPost s r c) : handle E C s r = postInbox E C s r := by
  obtain ⟨hm, hc, hk⟩ := h
  have hno : c.kind ≠ .outbox := by rcases hk with h | h <;> rw [h] <;> decide
  simp only [handle, hm, hc, hno, ite_false, hk, ite_true]

theorem postInbox_cases (E : Env) (C : Config) (s : Server) (r : Request) :
    (C.s2s = false ∧ postInbox E C s r = (resp 405, [])) ∨
    (∃ f : Fail, postInbox E C s r = (resp f.code, [])) ∨
    (∃ c : InCtx E C s r, postInbox E C s r = inboxSuccess E C s r c) := by
  unfold postInbox
  by_cases hc : C.s2s = true
  · simp only [hc, ite_true]
    cases inboxCheck E s r C with
    | error f => exact Or.inr (Or.inl ⟨f, rfl⟩)
    | ok c => exact Or.inr (Or.inr ⟨c, rfl⟩)
  · have hc' : C.s2s = false := by simpa using hc
    exact Or.inl ⟨hc', by simp [hc']⟩

theorem InCtx.coll_eq {E : Env} {C : Config} {s : Server} {r : Request} (c0 : InCtx E C s r) {c : Coll}
    (h : s.coll? r.url = some c) : c0.coll = c := by
  have := c0.hColl; rw [h] at this; cases this; rfl

theorem InCtx.act_eq {E : Env} {C : Config} {s : Server} {r : Request} (c0 : InCtx E C s r) {a : Json}
    (h : r.body = some a) : c0.act = a := by
  have := c0.hBody; rw [h] at this; cases this; rfl

theorem localTargets_mem {s : Server} {c : Coll} {actor : IRI} {a : Json} {e : Edit}
    (h : e ∈ localTargets s c actor a) :
    ∃ ib x k, e = .push ib x ∧ s.coll? ib = some k ∧ (k.kind = .inbox ∨ k.kind = .sharedInbox) := by
  unfold localTargets at h
  split at h
  · rcases List.mem_append.mp h with h1 | h1
    · split at h1
      · obtain ⟨k, h2, h3, h4⟩ := pushInbox_mem h1; exact ⟨_, _, k, h2, h3, h4⟩
      · simp at h1
    · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨k, h3, h4, h5⟩ := pushInbox_mem h2; exact ⟨_, _, k, h3, h4, h5⟩
  · obtain ⟨k, h2, h3, h4⟩ := pushInbox_mem h; exact ⟨_, _, k, h2, h3, h4⟩

theorem inboxPush_notInto {s : Server} {e : Edit} {k : Kind}
    (h : ∃ ib x c, e = .push ib x ∧ s.coll? ib = some c ∧ (c.kind = .inbox ∨ c.kind = .sharedInbox))
    (hk1 : k ≠ .inbox) (hk2 : k ≠ .sharedInbox) : ¬ PushesInto s k e :=
  DeliveryEdit.notInto (body := .null) (Or.inl h) hk1 hk2

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {l : List α} {x : α} (h : x ∈ (if c then l else [])) : x ∈ l := by
  split at h
  · exact h
  · simp at h

/-- The edits of an accepted inbox POST. -/
theorem inbox_edits_mem {E : Env} {C : Config} {s : Server} {r : Request} (c0 : InCtx E C s r) {e : Edit}
    (he : e ∈ (inboxSuccess E C s r c0).2) :
    (∃ ib x k, e = .push ib x ∧ s.coll? ib = some k ∧ (k.kind = .inbox ∨ k.kind = .sharedInbox)) ∨
    e = .put c0.act ∨ e ∈ inboxEffects E C s c0.actor c0.act ∨ DeliveryEdit s c0.act e ∨ (∃ i, e = .seen i) := by
  unfold inboxSuccess at he
  by_cases hb : (c0.coll.kind = .inbox ∧ s.blocks.contains (c0.coll.owner, c0.actor) = true)
  · rw [if_pos hb] at he; simp at he
  · rw [if_neg hb] at he
    dsimp only at he
    simp only [List.mem_append] at he
    rcases he with (((h1 | h1) | h1) | h1) | h1
    · exact Or.inl (localTargets_mem h1)
    · have h2 := mem_ite_nil h1
      split at h2
      · simp only [List.mem_singleton] at h2; exact Or.inr (Or.inl h2)
      · simp at h2
    · exact Or.inr (Or.inr (Or.inl (mem_ite_nil h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (deliverEdits_mem (mem_ite_nil h1)))))
    · split at h1
      · have h2 := mem_ite_nil h1
        simp only [List.mem_singleton] at h2; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, h2⟩)))
      · simp at h1

theorem inboxEffects_update {E : Env} {C : Config} {s : Server} {actor : IRI} {a : Json}
    (h : a.types = ["Update"]) : inboxEffects E C s actor a = inUpdate E actor a := by
  unfold inboxEffects; simp [types_single h]

theorem inboxEffects_delete {E : Env} {C : Config} {s : Server} {actor : IRI} {a : Json}
    (h : a.types = ["Delete"]) : inboxEffects E C s actor a = inDelete E C s actor a := by
  unfold inboxEffects; simp [types_single h]

theorem inboxEffects_follow {E : Env} {C : Config} {s : Server} {actor : IRI} {a : Json}
    (h : a.types = ["Follow"]) : inboxEffects E C s actor a = inFollow E C s actor a := by
  unfold inboxEffects; simp [types_single h]

theorem inboxEffects_reject {E : Env} {C : Config} {s : Server} {actor : IRI} {a : Json}
    (h : a.types = ["Reject"]) : inboxEffects E C s actor a = [] := by
  unfold inboxEffects; simp [types_single h]

theorem inboxEffects_undo {E : Env} {C : Config} {s : Server} {actor : IRI} {a : Json}
    (h : a.types = ["Undo"]) : inboxEffects E C s actor a = inUndo s actor a := by
  unfold inboxEffects; simp [types_single h]

/-! ## 5.2 and 6.9 -/

theorem ref_nonFederated405 (E : Env) (C : Config) : S5_2_NonFederated405 C (handle E C) := by
  intro hc s r c h
  rw [handle_inbox h]; simp [postInbox, hc, resp]

theorem ref_blockEnforced (E : Env) (C : Config) : S6_9_BlockEnforced (handle E C) := by
  intro s r c a actor h hk hb ha hbl
  rw [handle_inbox h]
  rcases postInbox_cases E C s r with ⟨_, he⟩ | ⟨f, he⟩ | ⟨c0, he⟩
  · rw [he]
  · rw [he]
  · rw [he]
    have hc := c0.coll_eq h.2.1
    have hact := c0.act_eq hb
    have hactor : c0.actor = actor := by
      have := c0.hActor; rw [hact, ha] at this; cases this; rfl
    unfold inboxSuccess
    rw [if_pos ⟨by rw [hc]; exact hk, by rw [hc, hactor]; simpa using hbl⟩]

/-! ## 7: delivery requests -/

theorem sendsOk_effAdd (E C s a) : ∀ e ∈ effAdd E C s a, e.isSend = false := by
  unfold effAdd; repeat' split
  all_goals simp [Edit.isSend]

theorem sendsOk_effRemove (E C s a) : ∀ e ∈ effRemove E C s a, e.isSend = false := by
  unfold effRemove; repeat' split
  all_goals simp [Edit.isSend]

theorem sendsOk_effDelete (C s a) : ∀ e ∈ effDelete C s a, e.isSend = false := by
  unfold effDelete; repeat' split
  all_goals simp [Edit.isSend]

/-- Every delivery in the inbox side effects is a well-formed POST. -/
theorem inboxEffects_sends (E C s actor a) : ∀ e ∈ inboxEffects E C s actor a, ∀ q, e = .send q → SendOk q := by
  have noSend : ∀ (l : List Edit), (∀ e ∈ l, e.isSend = false) → ∀ e ∈ l, ∀ q, e = .send q → SendOk q := by
    intro l hl e he q hq; have := hl e he; subst hq; simp [Edit.isSend] at this
  unfold inboxEffects
  repeat' split
  all_goals first
    | (intro e he; simp at he; done)
    | (apply noSend; unfold inCreate; repeat' split
       all_goals simp [Edit.isSend])
    | (apply noSend; unfold inUpdate; repeat' split
       all_goals simp [Edit.isSend])
    | (apply noSend; unfold inDelete; split
       · split
         · exact sendsOk_effDelete _ _ _
         · simp
       · simp)
    | (apply noSend; unfold inAccept; repeat' split
       all_goals first | exact pushIf_noSend _ _ _ _ | simp [Edit.isSend])
    | (apply noSend; exact sendsOk_effAdd _ _ _ _)
    | (apply noSend; exact sendsOk_effRemove _ _ _ _)
    | (apply noSend; unfold inCount; repeat' split
       all_goals first | exact pushIf_noSend _ _ _ _ | simp [Edit.isSend])
    | (apply noSend; unfold inUndo; repeat' split
       all_goals first | exact dropIf_noSend _ _ _ _ | simp [Edit.isSend])
    | (unfold inFollow
       intro e he q hq
       subst hq
       split at he
       · split at he
         · split at he
           · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
             rcases he with h1 | h1 | h1 | h1 | h1
             · cases h1
             · cases h1
             · split at h1
               · exact absurd (pushIf_noSend _ _ _ _ _ h1) (by simp [Edit.isSend])
               · simp at h1
             · split at h1
               · exact absurd (pushIf_noSend _ _ _ _ _ h1) (by simp [Edit.isSend])
               · simp at h1
             · rcases deliverEdits_mem h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, hok, _⟩
               · cases h2
               · cases h2; exact hok
           · split at he
             · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
               rcases he with h1 | h1 | h1 | h1
               · cases h1
               · cases h1
               · split at h1
                 · exact absurd (pushIf_noSend _ _ _ _ _ h1) (by simp [Edit.isSend])
                 · simp at h1
               · rcases deliverEdits_mem h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, hok, _⟩
                 · cases h2
                 · cases h2; exact hok
             · simp at he
           · simp at he
         · simp at he
       · simp at he)

theorem getResource_edits (E : Env) (C : Config) (s : Server) (r : Request) : (getResource E C s r).2 = [] := by
  unfold getResource; dsimp only
  by_cases h1 : (E.origin r.url != E.self) = true
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : (!acceptOk E r) = true
    · rw [if_pos h2]
    · rw [if_neg h2]
      split
      · rfl
      · split
        · rfl
        · repeat' split
          all_goals rfl

/-- 7: "POST requests (eg. to the inbox) MUST be made with a Content-Type of
application/ld+json; profile=...": every delivery the reference server makes. -/
theorem ref_deliveryContentType (E : Env) (C : Config) : S7_DeliveryContentType (handle E C) := by
  intro s r q hq
  unfold handle at hq
  split at hq
  · split at hq
    · rename_i c hc
      by_cases hk : c.kind = .outbox
      · rw [if_pos hk] at hq
        have hpost : IsOutboxPost s r c := ⟨by assumption, hc, hk⟩
        rw [← handle_outbox (E := E) (C := C) hpost] at hq
        obtain ⟨_, hok, _⟩ := outbox_sends hpost hq
        exact hok
      · rw [if_neg hk] at hq
        by_cases hk2 : (c.kind = .inbox ∨ c.kind = .sharedInbox)
        · rw [if_pos hk2] at hq
          rcases postInbox_cases E C s r with ⟨_, he⟩ | ⟨f, he⟩ | ⟨c0, he⟩
          · rw [he] at hq; simp at hq
          · rw [he] at hq; simp at hq
          · rw [he] at hq
            rcases inbox_edits_mem c0 hq with ⟨_, _, _, h1, _⟩ | h1 | h1 | h1 | ⟨_, h1⟩
            · cases h1
            · cases h1
            · exact inboxEffects_sends E C s _ _ _ h1 q rfl
            · rcases h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, hok, _⟩
              · cases h2
              · cases h2; exact hok
            · cases h1
        · rw [if_neg hk2] at hq; simp at hq
    · simp at hq
  · rw [getResource_edits] at hq; simp at hq
  · simp at hq

/-! ## 7.3, 7.4, 7.5, 7.7, 7.12 -/

/-- Shared shape of the inbox theorems: an edit of an accepted inbox POST that is not a push
into an inbox, not the stored activity, not a delivery and not a `seen` mark is a side effect. -/
theorem inbox_edit_cases {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll} {e : Edit}
    (h : IsInboxPost s r c) (he : e ∈ (handle E C s r).2) :
    ∃ c0 : InCtx E C s r, c0.coll = c ∧
      ((∃ ib x k, e = .push ib x ∧ s.coll? ib = some k ∧ (k.kind = .inbox ∨ k.kind = .sharedInbox)) ∨
       e = .put c0.act ∨ e ∈ inboxEffects E C s c0.actor c0.act ∨ DeliveryEdit s c0.act e ∨ (∃ i, e = .seen i)) := by
  rw [handle_inbox h] at he
  rcases postInbox_cases E C s r with ⟨_, he'⟩ | ⟨f, he'⟩ | ⟨c0, he'⟩
  · rw [he'] at he; simp at he
  · rw [he'] at he; simp at he
  · rw [he'] at he
    exact ⟨c0, c0.coll_eq h.2.1, inbox_edits_mem c0 he⟩

/-- 7.3: an Update writes only objects of its own origin. -/
theorem ref_updateAuthorized (E : Env) (C : Config) : S7_3_UpdateAuthorized E (handle E C) := by
  intro s r c a actor h hb ht ha o ho
  obtain ⟨c0, _, hcase⟩ := inbox_edit_cases h ho
  have hact := c0.act_eq hb
  have hactor : c0.actor = actor := by
    have := c0.hActor; rw [hact, ha] at this; cases this; rfl
  rcases hcase with ⟨_, _, _, h1, _⟩ | h1 | h1 | h1 | ⟨_, h1⟩
  · cases h1
  · cases h1; exact Or.inl hact
  · rw [hact, hactor, inboxEffects_update ht] at h1
    unfold inUpdate at h1
    split at h1
    · rename_i kvs _
      split at h1
      · rename_i i hi
        split at h1
        · rename_i horig
          simp only [List.mem_singleton] at h1; cases h1
          exact Or.inr ⟨i, hi, by simpa using horig⟩
        · simp at h1
      · simp at h1
    · simp at h1
  · rcases h1 with ⟨_, _, _, h2, _⟩ | ⟨_, h2, _⟩ <;> cases h2
  · cases h1

/-- 7.4: a Delete removes only objects of the sender's origin. -/
theorem ref_deleteOwned (E : Env) (C : Config) : S7_4_DeleteOwned E (handle E C) := by
  intro s r c a actor h hb ht ha i hi
  obtain ⟨c0, _, hcase⟩ := inbox_edit_cases h hi
  have hact := c0.act_eq hb
  have hactor : c0.actor = actor := by
    have := c0.hActor; rw [hact, ha] at this; cases this; rfl
  rcases hcase with ⟨_, _, _, h1, _⟩ | h1 | h1 | h1 | ⟨_, h1⟩
  · cases h1
  · cases h1
  · rw [hact, hactor, inboxEffects_delete ht] at h1
    unfold inDelete at h1
    split at h1
    · rename_i j hj
      split at h1
      · rename_i horig
        unfold effDelete at h1
        rw [hj] at h1
        dsimp only at h1
        split at h1
        · split at h1
          · simp at h1
          · simp only [List.mem_singleton] at h1; cases h1; simpa using horig
        · simp at h1
      · simp at h1
    · simp at h1
  · rcases h1 with ⟨_, _, _, h2, _⟩ | ⟨_, h2, _⟩ <;> cases h2
  · cases h1

theorem pushIf_into {s : Server} {cid : IRI} {k k' : Kind} {x : Json} {e : Edit}
    (h : e ∈ pushIf s cid k x) (hk : PushesInto s k' e) : k = k' := by
  obtain ⟨c, rfl, hc, hck⟩ := pushIf_mem h
  obtain ⟨cid', x', c', he, hc', hck'⟩ := hk
  cases he
  rw [hc] at hc'; cases hc'
  rw [← hck, ← hck']

theorem mkAnswer_accept (id f : String) (fw : Json) (fl : IRI) :
    (mkAnswer "Accept" id f fw fl).hasType "Reject" = false := rfl

/-- 7.5: a Follow answered with a Reject adds nobody to a followers collection. -/
theorem ref_rejectNoFollower (E : Env) (C : Config) : S7_5_RejectNoFollower (handle E C) := by
  intro s r c a h hb ht ⟨rej, hrej, hrt⟩ e he hpush
  obtain ⟨c0, _, hcase⟩ := inbox_edit_cases h he
  have hact := c0.act_eq hb
  rcases hcase with h1 | h1 | h1 | h1 | ⟨_, h1⟩
  · exact inboxPush_notInto h1 (by decide) (by decide) hpush
  · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2
  · -- the push comes from `inFollow`, hence the answer was an Accept
    rw [hact, inboxEffects_follow ht] at h1
    have hans : C.answerFollow a = some true := by
      unfold inFollow at h1
      split at h1
      · split at h1
        · split at h1
          · rename_i hh; exact hh
          · split at h1
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h1
              rcases h1 with h1 | h1 | h1 | h1
              · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2
              · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2
              · split at h1
                · exact absurd (pushIf_into h1 hpush) (by decide)
                · simp at h1
              · exact absurd hpush (DeliveryEdit.notInto (deliverEdits_mem h1) (by decide) (by decide))
            · simp at h1
          · simp at h1
        · simp at h1
      · simp at h1
    -- now no put of the server carries a Reject
    obtain ⟨c1, _, hcase'⟩ := inbox_edit_cases h hrej
    have hact1 := c1.act_eq hb
    rcases hcase' with ⟨_, _, _, h2, _⟩ | h2 | h2 | h2 | ⟨_, h2⟩
    · cases h2
    · cases h2; rw [hact1, types_single ht] at hrt; simp at hrt
    · rw [hact1, inboxEffects_follow ht] at h2
      unfold inFollow at h2
      split at h2
      · split at h2
        · rw [hans] at h2
          dsimp only at h2
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h2
          rcases h2 with h2 | h2 | h2 | h2 | h2
          · cases h2
          · cases h2; rw [mkAnswer_accept] at hrt; cases hrt
          · split at h2
            · obtain ⟨_, h3, _⟩ := pushIf_mem h2; cases h3
            · simp at h2
          · split at h2
            · obtain ⟨_, h3, _⟩ := pushIf_mem h2; cases h3
            · simp at h2
          · rcases deliverEdits_mem h2 with ⟨_, _, _, h3, _⟩ | ⟨_, h3, _⟩ <;> cases h3
        · simp at h2
      · simp at h2
    · rcases h2 with ⟨_, _, _, h3, _⟩ | ⟨_, h3, _⟩ <;> cases h3
    · cases h2
  · exact DeliveryEdit.notInto h1 (by decide) (by decide) hpush
  · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2

/-- 7.7: a Reject adds nothing to a following collection. -/
theorem ref_rejectNoFollowing (E : Env) (C : Config) : S7_7_RejectNoFollowing (handle E C) := by
  intro s r c a h hb ht e he hpush
  obtain ⟨c0, _, hcase⟩ := inbox_edit_cases h he
  have hact := c0.act_eq hb
  rcases hcase with h1 | h1 | h1 | h1 | ⟨_, h1⟩
  · exact inboxPush_notInto h1 (by decide) (by decide) hpush
  · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2
  · rw [hact, inboxEffects_reject ht] at h1
    simp at h1
  · exact DeliveryEdit.notInto h1 (by decide) (by decide) hpush
  · subst h1; obtain ⟨_, _, _, h2, _⟩ := hpush; cases h2

/-- 7.12 / 6.10: an Undo of another actor's activity removes nothing. -/
theorem ref_undoSameActorIn (E : Env) (C : Config) : S7_12_UndoSameActor (handle E C) := by
  intro s r c a actor u h hb ht ha hu hne cid i hd
  obtain ⟨c0, _, hcase⟩ := inbox_edit_cases h hd
  have hact := c0.act_eq hb
  have hactor : c0.actor = actor := by
    have := c0.hActor; rw [hact, ha] at this; cases this; rfl
  rcases hcase with ⟨_, _, _, h1, _⟩ | h1 | h1 | h1 | ⟨_, h1⟩
  · cases h1
  · cases h1
  · rw [hact, hactor, inboxEffects_undo ht] at h1
    unfold inUndo at h1
    rw [hu] at h1
    dsimp only at h1
    have : (u.actorOf == some actor) = false := by simpa using hne
    rw [this] at h1
    simp at h1
  · rcases h1 with ⟨_, _, _, h2, _⟩ | ⟨_, h2, _⟩ <;> cases h2
  · cases h1

/-! ## Retrieval: 3.2, 4.1, 5.1, 5.2 -/

theorem handle_get {E : Env} {C : Config} {s : Server} {r : Request} (h : r.method = .get) :
    handle E C s r = getResource E C s r := by
  simp only [handle, h]

theorem presented_render (c : Coll) (items : List Json) : presented (c.render items) = items := by
  unfold Coll.render
  by_cases h : c.ordered = true
  · rw [if_pos h]; simp [presented, jo, ja, JObj.ofList, Json.get?, JObj.get?, JList.toList_ofList]
  · rw [if_neg h]; simp [presented, jo, ja, JObj.ofList, Json.get?, JObj.get?, JList.toList_ofList]

/-- The body of a GET on a hosted collection. -/
theorem get_coll_body {E : Env} {C : Config} {s : Server} {r : Request} {c : Coll} {j : Json}
    (hm : r.method = .get) (hc : s.coll? r.url = some c) (hb : (handle E C s r).1.body = some j) :
    j = c.render (presentItems s (E.authUser r) c) := by
  rw [handle_get hm] at hb
  unfold getResource at hb; dsimp only at hb
  by_cases h1 : (E.origin r.url != E.self) = true
  · rw [if_pos h1] at hb; simp [resp] at hb
  · rw [if_neg h1] at hb
    by_cases h2 : (!acceptOk E r) = true
    · rw [if_pos h2] at hb; simp [resp] at hb
    · rw [if_neg h2] at hb
      rw [hc] at hb; dsimp only at hb
      cases hb; rfl

/-- 5.2: the inbox is presented de-duplicated by id. -/
theorem ref_inboxDedup (E : Env) (C : Config) : S5_2_InboxDedup (handle E C) := by
  intro s r c j hm hc hk hb
  rw [get_coll_body hm hc hb, presented_render]
  unfold presentItems; rw [hk]
  exact (dedupById_nodup [] _).1

/-- 4.1: the sharedInbox presents only Public objects. -/
theorem ref_sharedInboxPublic (E : Env) (C : Config) : S4_1_SharedInboxPublic (handle E C) := by
  intro s r c j hm hc hk hb x hx
  rw [get_coll_body hm hc hb, presented_render] at hx
  unfold presentItems at hx; rw [hk] at hx
  have := dedupById_sub [] _ x hx
  exact (List.mem_filter.mp this).2

/-- 5.1: without authorization the outbox presents every Public item. -/
theorem ref_outboxPublic (E : Env) (C : Config) : S5_1_OutboxPublic E (handle E C) := by
  intro s r c j hm hauth hc hk hb x hx hp
  rw [get_coll_body hm hc hb, presented_render]
  unfold presentItems; rw [hk]
  apply List.mem_filter.mpr
  refine ⟨hx, ?_⟩
  simp [visibleTo, hp]

/-- The answer to a GET of a stored object that is not a collection. -/
theorem get_obj {E : Env} {C : Config} {s : Server} {r : Request} {o : Json}
    (hm : r.method = .get) (horig : E.origin r.url = E.self) (hacc : acceptOk E r = true)
    (hc : s.coll? r.url = none) (hl : s.lookup r.url = some o) :
    handle E C s r =
      if o.hasType "Tombstone" then (⟨410, [("Content-Type", asMediaType)], some o⟩, [])
      else if visibleTo s (E.authUser r) o then
        (⟨200, [("Content-Type", asMediaType)], some (presentObj (E.authUser r) o)⟩, [])
      else (resp (if C.hideExistence then 404 else 403), []) := by
  rw [handle_get hm]
  unfold getResource; dsimp only
  have h1 : (E.origin r.url != E.self) = false := by simp [horig]
  rw [if_neg (by simp [h1]), if_neg (by simp [hacc]), hc]
  dsimp only
  rw [hl]

theorem stripBlind_idOf' (j : Json) : j.stripBlind.idOf = j.idOf := by
  cases j with
  | obj kvs => exact stripBlind_idOf _ rfl
  | _ => rfl

theorem presentObj_idOf (v : Option IRI) (o : Json) : (presentObj v o).idOf = o.idOf := by
  unfold presentObj
  split
  · split
    · rfl
    · exact stripBlind_idOf' _
  · exact stripBlind_idOf' _

/-- 3.2: the AS representation for `application/ld+json; profile=...`. -/
theorem ref_presentsAS (E : Env) (C : Config) (hE : E.WF) : S3_2_PresentsAS E (handle E C) := by
  intro s r o hm horig hacc hc hl ht hv
  have hok : acceptOk E r = true := by simp [acceptOk, hacc, hE.acceptLdAs]
  rw [get_obj hm horig hok hc hl, if_neg (by simp [ht]), if_pos hv]
  exact ⟨rfl, _, rfl, presentObj_idOf _ _⟩

/-- 3.2: the AS representation for `application/activity+json`. -/
theorem ref_presentsActJson (E : Env) (C : Config) (hE : E.WF) : S3_2_PresentsActJson E (handle E C) := by
  intro s r o hm horig hacc hc hl ht hv
  have hok : acceptOk E r = true := by simp [acceptOk, hacc, hE.acceptActJson]
  rw [get_obj hm horig hok hc hl, if_neg (by simp [ht]), if_pos hv]

/-- 3.2: unauthorized requests fail with 403 (or 404 when existence is private; 406 when the
request did not ask for the AS representation). -/
theorem ref_failsUnauthorized (E : Env) (C : Config) : S3_2_FailsUnauthorized E (handle E C) := by
  intro s r o hm horig hc hl ht hv
  by_cases hok : acceptOk E r = true
  · rw [get_obj hm horig hok hc hl, if_neg (by simp [ht]), if_neg (by simp [hv])]
    by_cases hh : C.hideExistence = true
    · right; left; simp [hh, resp]
    · left; simp [hh, resp]
  · right; right
    rw [handle_get hm]
    unfold getResource; dsimp only
    rw [if_neg (by simp [horig]), if_pos (by simpa using hok)]
    rfl

/-- 6.4: a Tombstone is served with 410 Gone. -/
theorem ref_tombstone410 (E : Env) (C : Config) (s : Server) (r : Request) (o : Json)
    (hm : r.method = .get) (horig : E.origin r.url = E.self) (hacc : acceptOk E r = true)
    (hc : s.coll? r.url = none) (hl : s.lookup r.url = some o) (ht : o.hasType "Tombstone" = true) :
    (handle E C s r).1.status = 410 := by
  rw [get_obj hm horig hacc hc hl, if_pos ht]

/-- 6.4: an object deleted without Tombstone is answered 404 Not Found. -/
theorem ref_deleted404 (E : Env) (C : Config) (s : Server) (r : Request)
    (hm : r.method = .get) (horig : E.origin r.url = E.self) (hacc : acceptOk E r = true)
    (hc : s.coll? r.url = none) (hl : s.lookup r.url = none) :
    (handle E C s r).1.status = 404 := by
  rw [handle_get hm]
  unfold getResource; dsimp only
  rw [if_neg (by simp [horig]), if_neg (by simp [hacc]), hc]
  dsimp only
  rw [hl]; rfl

/-! ## 2.1 conformance classes -/

/-- The reference server is an "ActivityPub conformant Server" (MUST clauses). -/
theorem ref_serverConforms (E : Env) (C : Config) (hE : E.WF) : ServerConforms E C (handle E C) :=
  ⟨ref_presentsAS E C hE, reverseChronological_any _, ref_inboxDedup E C, ref_sharedInboxPublic E C,
   ref_createdOrError E C, ref_authenticated E C, ref_requiredProps E C, ref_newIdLocation E C,
   ref_stripBlind E C, ref_wrap E C, ref_update E C, ref_undoSameActor E C⟩

/-- The reference server meets the SHOULD clauses with checkable content. -/
theorem ref_serverShould (E : Env) (C : Config) (hE : E.WF) : ServerShould E C (handle E C) :=
  ⟨ref_presentsActJson E C hE, ref_failsUnauthorized E C, ref_outboxPublic E C, ref_noC2S405 E C,
   ref_followWaits E C, ref_liked E C, ref_blockEnforced E C⟩

/-- The reference server is an "ActivityPub conformant Federated Server" (MUST clauses). -/
theorem ref_federatedConforms (E : Env) (C : Config) : FederatedConforms E C (handle E C) :=
  ⟨ref_deliveryContentType E C, recipients_ok E C, stillDeliver E C, ref_updateAuthorized E C,
   ref_rejectNoFollower E C, ref_rejectNoFollowing E C, ref_undoSameActorIn E C, ref_inboxDedup E C⟩

end Owl2Verify.SemWeb.Full.ActivityPub
