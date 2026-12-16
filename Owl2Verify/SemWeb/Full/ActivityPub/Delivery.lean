import Owl2Verify.SemWeb.Full.ActivityPub.ProofsIn
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Delivery

  7: "Servers performing delivery to the inbox or sharedInbox properties of actors on other
  servers MUST provide the object property in the activity: Create, Update, Delete, Follow,
  Add, Remove, Like, Block, Undo. Additionally, servers performing server to server delivery of
  the following activities MUST also provide the target property: Add, Remove."

  Proved for the body of every delivery POST the reference server makes: outbox deliveries
  (6.11, 7.1), forwarded activities (7.1.2) and the Accept / Reject answers to a Follow (7.5).
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-- 7: every delivery POST carries a body with the properties its type requires. -/
def S7_DeliveryRequiredProps (H : Handler) : Prop :=
  ∀ s r q, .send q ∈ (H s r).2 → ∃ b, q.body = some b ∧ hasRequiredProps b = true

/-- `hasRequiredProps` depends only on `type`, and on whether `object` and `target` are
present. -/
theorem hasRequiredProps_mono {a b : Json} (ht : b.get? "type" = a.get? "type")
    (ho : (a.get? "object").isSome = true → (b.get? "object").isSome = true)
    (htg : (a.get? "target").isSome = true → (b.get? "target").isSome = true)
    (h : hasRequiredProps a = true) : hasRequiredProps b = true := by
  unfold hasRequiredProps at h ⊢
  rw [Json.types_congr ht]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases h1 t ht with h | h
    · exact Or.inl h
    · exact Or.inr (ho h)
  · rcases h2 t ht with h | h
    · exact Or.inl h
    · exact Or.inr (htg h)

theorem hasRequiredProps_create {b : Json} (ht : b.get? "type" = some (js "Create"))
    (ho : (b.get? "object").isSome = true) : hasRequiredProps b = true := by
  unfold hasRequiredProps
  simp [Json.types, ht, js, ho, needsTarget]

theorem stripBlind_required {a : Json} (h : hasRequiredProps a = true) : hasRequiredProps a.stripBlind = true :=
  hasRequiredProps_mono (stripBlind_get _ (by decide) (by decide))
    (by rw [stripBlind_get _ (by decide) (by decide)]; exact id)
    (by rw [stripBlind_get _ (by decide) (by decide)]; exact id) h

theorem deliveredForm_required (s : Server) {a : Json} (ho : a.isObj = true) (h : hasRequiredProps a = true) :
    hasRequiredProps (deliveredForm s a) = true := by
  unfold deliveredForm
  split
  · split
    · exact hasRequiredProps_mono (Json.get?_set_ne _ _ (by decide))
        (fun _ => by rw [Json.get?_set_same _ _ _ ho]; rfl)
        (by rw [Json.get?_set_ne _ _ (by decide)]; exact id) h
    · exact h
  · exact h

/-- Filling in `actor` and setting or erasing `id` keeps every other member. -/
theorem withIdFill_get (C : Config) (b : Json) (owner i : IRI) (k : String) (h1 : k ≠ "id") (h2 : k ≠ "actor") :
    (if C.isTransient b = true then (if b.actorOf.isNone = true then b.set "actor" (js owner) else b).erase "id"
     else (if b.actorOf.isNone = true then b.set "actor" (js owner) else b).set "id" (js i)).get? k = b.get? k := by
  have hf : (if b.actorOf.isNone = true then b.set "actor" (js owner) else b).get? k = b.get? k := by
    split
    · exact Json.get?_set_ne _ _ (Ne.symm h2)
    · rfl
  split
  · rw [Json.get?_erase_ne _ (Ne.symm h1), hf]
  · rw [Json.get?_set_ne _ _ (Ne.symm h1), hf]

theorem withId_get (C : Config) (b o : Json) (i : IRI) (k : String) (h1 : k ≠ "id") :
    (if C.isTransient b = true then o.erase "id" else o.set "id" (js i)).get? k = o.get? k := by
  split
  · exact Json.get?_erase_ne _ (Ne.symm h1)
  · exact Json.get?_set_ne _ _ (Ne.symm h1)

theorem prepCreate_get (owner : IRI) (a o : Json) (k : String) (hk : k ∉ audienceProps) (hko : k ≠ "object") :
    (prepCreate owner a o).get? k = a.get? k := by
  unfold prepCreate; dsimp only
  rw [Json.get?_set_ne _ _ (Ne.symm hko)]
  exact (mergeAud_get_notin _ _ _ _ hk).1

theorem prepCreate_object (owner : IRI) (a o : Json) (ha : a.isObj = true) (ho : o.isObj = true) :
    ((prepCreate owner a o).get? "object").isSome = true := by
  unfold prepCreate; dsimp only
  rw [Json.get?_set_same _ _ _ (mergeAud_isObj _ _ _ ha (by rw [Json.isObj_set]; exact ho)).1]
  rfl

/-- The activity the outbox stores and delivers has the required properties when the
submitted one has them. -/
theorem outboxActivity_required (E : Env) (C : Config) (n : Nat) (owner : IRI) (b : Json)
    (hb : b.isObj = true) (h : hasRequiredProps b = true) :
    hasRequiredProps (outboxActivity E C n owner b) = true := by
  unfold outboxActivity; dsimp only
  split
  · split
    · split
      · rename_i o _
        have hA := isObj_withId C b _ (E.mint n) (isObj_actorFill b owner hb)
        refine hasRequiredProps_mono (a := b) ?_ (fun _ => prepCreate_object _ _ _ hA (isObj_withId _ _ _ _ rfl)) ?_ h
        · rw [prepCreate_get _ _ _ _ (by decide) (by decide), withIdFill_get _ _ _ _ _ (by decide) (by decide)]
        · rw [prepCreate_get _ _ _ _ (by decide) (by decide), withIdFill_get _ _ _ _ _ (by decide) (by decide)]
          exact id
      · exact hasRequiredProps_mono (withIdFill_get _ _ _ _ _ (by decide) (by decide))
          (by rw [withIdFill_get _ _ _ _ _ (by decide) (by decide)]; exact id)
          (by rw [withIdFill_get _ _ _ _ _ (by decide) (by decide)]; exact id) h
    · exact hasRequiredProps_mono (withIdFill_get _ _ _ _ _ (by decide) (by decide))
        (by rw [withIdFill_get _ _ _ _ _ (by decide) (by decide)]; exact id)
        (by rw [withIdFill_get _ _ _ _ _ (by decide) (by decide)]; exact id) h
  · -- a non-activity object is wrapped in a Create
    apply hasRequiredProps_create
    · rw [withId_get _ _ _ _ _ (by decide)]
      unfold wrapCreate
      rw [prepCreate_get _ _ _ _ (by decide) (by decide)]
      rfl
    · rw [withId_get _ _ _ _ _ (by decide)]
      unfold wrapCreate
      exact prepCreate_object _ _ _ rfl (isObj_withId _ _ _ _ hb)

theorem mkAnswer_required (ty : String) (hty : needsTarget.contains ty = false) (id f : IRI) (follow : Json)
    (actor : IRI) : hasRequiredProps (mkAnswer ty id f follow actor) = true := by
  have ht : (mkAnswer ty id f follow actor).get? "type" = some (js ty) := by
    simp [mkAnswer, jo, JObj.ofList, Json.get?, JObj.get?]
  have ho : ((mkAnswer ty id f follow actor).get? "object").isSome = true := by
    simp [mkAnswer, jo, JObj.ofList, Json.get?, JObj.get?]
  unfold hasRequiredProps
  simp [Json.types, ht, js, ho]
  left; intro hm
  have : needsTarget.contains ty = true := by simpa using hm
  simp_all

/-- The deliveries among the inbox side effects (the Accept / Reject answers of 7.5) carry the
required properties. -/
theorem inboxEffects_required (E C s actor a) : ∀ e ∈ inboxEffects E C s actor a, ∀ q, e = .send q →
    ∃ b, q.body = some b ∧ hasRequiredProps b = true := by
  have noSend : ∀ (l : List Edit), (∀ e ∈ l, e.isSend = false) → ∀ e ∈ l, ∀ q, e = .send q →
      ∃ b, q.body = some b ∧ hasRequiredProps b = true := by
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
             · rcases deliverEdits_mem h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, _, hb⟩
               · cases h2
               · cases h2; exact ⟨_, hb, mkAnswer_required "Accept" (by decide) _ _ _ _⟩
           · split at he
             · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
               rcases he with h1 | h1 | h1 | h1
               · cases h1
               · cases h1
               · split at h1
                 · exact absurd (pushIf_noSend _ _ _ _ _ h1) (by simp [Edit.isSend])
                 · simp at h1
               · rcases deliverEdits_mem h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, _, hb⟩
                 · cases h2
                 · cases h2; exact ⟨_, hb, mkAnswer_required "Reject" (by decide) _ _ _ _⟩
             · simp at he
           · simp at he
         · simp at he
       · simp at he)

/-- 7: every delivery of the reference server provides `object` (and `target`) as its type
requires: outbox deliveries, forwarded activities and Follow answers. -/
theorem ref_deliveryRequiredProps (E : Env) (C : Config) : S7_DeliveryRequiredProps (handle E C) := by
  intro s r q hq
  unfold handle at hq
  split at hq
  · split at hq
    · rename_i c hc
      by_cases hk : c.kind = .outbox
      · rw [if_pos hk] at hq
        have hpost : IsOutboxPost s r c := ⟨by assumption, hc, hk⟩
        rw [← handle_outbox (E := E) (C := C) hpost] at hq
        obtain ⟨c0, _, hb⟩ := outbox_sends hpost hq
        have hobj := Json.isObj_of_types c0.hTyped
        exact ⟨_, hb, stripBlind_required (deliveredForm_required s
          (outboxActivity_isObj E C _ _ _ hobj) (outboxActivity_required E C _ _ _ hobj c0.hReq))⟩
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
            · exact inboxEffects_required E C s _ _ _ h1 q rfl
            · rcases h1 with ⟨_, _, _, h2, _⟩ | ⟨q', h2, _, hb⟩
              · cases h2
              · cases h2; exact ⟨_, hb, c0.hReq⟩
            · cases h1
        · rw [if_neg hk2] at hq; simp at hq
    · simp at hq
  · rw [getResource_edits] at hq; simp at hq
  · simp at hq

end Owl2Verify.SemWeb.Full.ActivityPub
