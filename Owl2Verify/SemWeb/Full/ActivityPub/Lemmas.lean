import Owl2Verify.SemWeb.Full.ActivityPub.Clauses
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Lemmas

  General lemmas: JSON member access, the reverse-chronological evolution of collections (5),
  de-duplication, and the delivery-targeting algorithm (7.1, 7.1.2, 7.1.3).
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-! ## JSON members -/

theorem JObj.get?_erase_same : ∀ (o : JObj) (k : String), (o.erase k).get? k = none
  | .nil, _ => rfl
  | .cons k' v rest, k => by
    unfold JObj.erase
    by_cases h : k' = k
    · simp only [h, ite_true]; exact JObj.get?_erase_same rest k
    · simp only [h, ite_false, JObj.get?]; exact JObj.get?_erase_same rest k

theorem JObj.get?_erase_ne : ∀ (o : JObj) {k k' : String}, k ≠ k' → (o.erase k).get? k' = o.get? k'
  | .nil, _, _, _ => rfl
  | .cons k0 v rest, k, k', hne => by
    unfold JObj.erase
    by_cases h : k0 = k
    · subst h
      simp only [ite_true, JObj.get?, hne, ite_false]
      exact JObj.get?_erase_ne rest hne
    · simp only [h, ite_false, JObj.get?]
      by_cases h2 : k0 = k'
      · simp [h2]
      · simp only [h2, ite_false]; exact JObj.get?_erase_ne rest hne

theorem JObj.get?_set_same : ∀ (o : JObj) (k : String) (v : Json), (o.set k v).get? k = some v
  | .nil, k, v => by simp [JObj.set, JObj.get?]
  | .cons k0 v0 rest, k, v => by
    unfold JObj.set
    by_cases h : k0 = k
    · simp [h, JObj.get?]
    · simp only [h, ite_false, JObj.get?]; exact JObj.get?_set_same rest k v

theorem JObj.get?_set_ne : ∀ (o : JObj) {k k' : String} (v : Json), k ≠ k' → (o.set k v).get? k' = o.get? k'
  | .nil, k, k', v, hne => by simp [JObj.set, JObj.get?, hne]
  | .cons k0 v0 rest, k, k', v, hne => by
    unfold JObj.set
    by_cases h : k0 = k
    · subst h
      simp only [ite_true, JObj.get?, hne, ite_false]
      exact JObj.get?_erase_ne rest hne
    · simp only [h, ite_false, JObj.get?]
      by_cases h2 : k0 = k'
      · simp [h2]
      · simp only [h2, ite_false]; exact JObj.get?_set_ne rest v hne

theorem Json.get?_set_ne (j : Json) {k k' : String} (v : Json) (h : k ≠ k') :
    (j.set k v).get? k' = j.get? k' := by
  cases j <;> simp [Json.set, Json.get?, JObj.get?_set_ne _ _ h]

theorem Json.get?_set_same (j : Json) (k : String) (v : Json) (h : j.isObj = true) :
    (j.set k v).get? k = some v := by
  cases j <;> simp_all [Json.isObj, Json.set, Json.get?, JObj.get?_set_same]

theorem Json.get?_erase_ne (j : Json) {k k' : String} (h : k ≠ k') : (j.erase k).get? k' = j.get? k' := by
  cases j <;> simp [Json.erase, Json.get?, JObj.get?_erase_ne _ h]

theorem Json.get?_erase_same (j : Json) (k : String) : (j.erase k).get? k = none := by
  cases j <;> simp [Json.erase, Json.get?, JObj.get?_erase_same]

theorem Json.isObj_set (j : Json) (k : String) (v : Json) : (j.set k v).isObj = j.isObj := by
  cases j <;> rfl

theorem Json.isObj_erase (j : Json) (k : String) : (j.erase k).isObj = j.isObj := by
  cases j <;> rfl

/-- A value with a type is an object. -/
theorem Json.isObj_of_types {j : Json} (h : j.types ≠ []) : j.isObj = true := by
  cases j <;> simp_all [Json.types, Json.get?, Json.isObj]

/-- `bto` and `bcc` are gone after `stripBlind` (6). -/
theorem stripBlind_bto (j : Json) : j.stripBlind.get? "bto" = none := by
  unfold Json.stripBlind
  rw [Json.get?_erase_ne _ (by decide), Json.get?_erase_same]

theorem stripBlind_bcc (j : Json) : j.stripBlind.get? "bcc" = none := by
  unfold Json.stripBlind; rw [Json.get?_erase_same]

/-- Members other than `bto`/`bcc` are kept by `stripBlind`. -/
theorem stripBlind_get (j : Json) {k : String} (h1 : k ≠ "bto") (h2 : k ≠ "bcc") :
    j.stripBlind.get? k = j.get? k := by
  unfold Json.stripBlind
  rw [Json.get?_erase_ne _ (Ne.symm h2), Json.get?_erase_ne _ (Ne.symm h1)]

theorem Json.idOf_of_get (j : Json) (h : j.isObj = true) : j.idOf = (match j.get? "id" with
    | some (.str s) => some s
    | _ => none) := by
  cases j <;> first | rfl | simp_all [Json.isObj, Json.idOf, Json.get?]

/-- Identifier preserved when another member changes. -/
theorem Json.idOf_set_ne (j : Json) {k : String} (v : Json) (h : k ≠ "id") (ho : j.isObj = true) :
    (j.set k v).idOf = j.idOf := by
  rw [Json.idOf_of_get _ (by rw [Json.isObj_set]; exact ho), Json.idOf_of_get _ ho,
      Json.get?_set_ne _ _ h]

theorem Json.idOf_erase_ne (j : Json) {k : String} (h : k ≠ "id") (ho : j.isObj = true) :
    (j.erase k).idOf = j.idOf := by
  rw [Json.idOf_of_get _ (by rw [Json.isObj_erase]; exact ho), Json.idOf_of_get _ ho,
      Json.get?_erase_ne _ h]

theorem Json.idOf_set_id (j : Json) (i : IRI) (ho : j.isObj = true) : (j.set "id" (js i)).idOf = some i := by
  rw [Json.idOf_of_get _ (by rw [Json.isObj_set]; exact ho), Json.get?_set_same _ _ _ ho]; rfl

theorem stripBlind_idOf (j : Json) (ho : j.isObj = true) : j.stripBlind.idOf = j.idOf := by
  unfold Json.stripBlind
  rw [Json.idOf_erase_ne _ (by decide) (by rw [Json.isObj_erase]; exact ho),
      Json.idOf_erase_ne _ (by decide) ho]

theorem Json.refsOf_congr {j j' : Json} {k : String} (h : j.get? k = j'.get? k) : j.refsOf k = j'.refsOf k := by
  unfold Json.refsOf; rw [h]

theorem Json.types_congr {j j' : Json} (h : j.get? "type" = j'.get? "type") : j.types = j'.types := by
  unfold Json.types; rw [h]

theorem JList.refs_jas : ∀ l : List IRI, JList.refs (JList.ofList (l.map Json.str)) = l
  | [] => rfl
  | x :: xs => by simp [JList.ofList, JList.refs, Json.refs, JList.refs_jas xs]

theorem refsOf_set_same (j : Json) (k : String) (l : List IRI) (h : j.isObj = true) :
    (j.set k (jas l)).refsOf k = l := by
  unfold Json.refsOf; rw [Json.get?_set_same _ _ _ h]
  simp [jas, Json.refs, JList.refs_jas]

theorem JList.toList_ofList : ∀ l : List Json, (JList.ofList l).toList = l
  | [] => rfl
  | x :: xs => by simp [JList.ofList, JList.toList, JList.toList_ofList xs]

/-! ## 5: collections evolve in reverse chronological order -/

theorem Evolves.refl (l : List Json) : Evolves l l := ⟨[], l, rfl, List.Sublist.refl l⟩

theorem Evolves.trans {a b c : List Json} (h1 : Evolves a b) (h2 : Evolves b c) : Evolves a c := by
  obtain ⟨f1, r1, rfl, s1⟩ := h1
  obtain ⟨f2, r2, rfl, s2⟩ := h2
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.sublist_append_iff.mp s2
  exact ⟨f2 ++ l1, l2, by simp, hl2.trans s1⟩

theorem Coll.push_evolves (c : Coll) (x : Json) : c.id = (c.push x).id ∧ Evolves c.items (c.push x).items := by
  unfold Coll.push
  split
  · split
    · exact ⟨rfl, Evolves.refl _⟩
    · exact ⟨rfl, [x], c.items, rfl, List.Sublist.refl _⟩
  · exact ⟨rfl, [x], c.items, rfl, List.Sublist.refl _⟩

theorem Coll.drop_evolves (c : Coll) (i : IRI) : c.id = (c.drop i).id ∧ Evolves c.items (c.drop i).items :=
  ⟨rfl, [], _, rfl, List.filter_sublist⟩

/-- The relation of `S5_ReverseChronological`. -/
def CollRel (c c' : Coll) : Prop := c.id = c'.id ∧ Evolves c.items c'.items

theorem Pointwise.refl' : ∀ l : List Coll, Pointwise CollRel l l
  | [] => .nil
  | c :: cs => .cons ⟨rfl, Evolves.refl _⟩ (Pointwise.refl' cs)

theorem Pointwise.trans' : ∀ {a b c : List Coll}, Pointwise CollRel a b → Pointwise CollRel b c → Pointwise CollRel a c
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ (Pointwise.trans' t1 t2)

theorem Pointwise.map' (f : Coll → Coll) (hf : ∀ c, CollRel c (f c)) : ∀ l : List Coll, Pointwise CollRel l (l.map f)
  | [] => .nil
  | c :: cs => .cons (hf c) (Pointwise.map' f hf cs)

theorem apply1_rel (s : Server) (e : Edit) : Pointwise CollRel s.colls (s.apply1 e).colls := by
  cases e with
  | push cid x =>
    simp only [Server.apply1, Server.modColl]
    apply Pointwise.map'
    intro c; by_cases h : c.id = cid
    · simp only [h, ite_true]; exact Coll.push_evolves c x
    · simp only [h, ite_false]; exact ⟨rfl, Evolves.refl _⟩
  | drop cid i =>
    simp only [Server.apply1, Server.modColl]
    apply Pointwise.map'
    intro c; by_cases h : c.id = cid
    · simp only [h, ite_true]; exact Coll.drop_evolves c i
    · simp only [h, ite_false]; exact ⟨rfl, Evolves.refl _⟩
  | _ => exact Pointwise.refl' _

theorem apply_rel : ∀ (es : List Edit) (s : Server), Pointwise CollRel s.colls (s.apply es).colls
  | [], s => Pointwise.refl' _
  | e :: es, s => by
    show Pointwise CollRel s.colls ((s.apply1 e).apply es).colls
    exact Pointwise.trans' (apply1_rel s e) (apply_rel es (s.apply1 e))

/-- 5: every implementation that changes collections only through edits keeps ordered
collections in reverse chronological order. -/
theorem reverseChronological_any (H : Handler) : S5_ReverseChronological H := by
  intro s r; exact apply_rel _ s

/-! ## De-duplication -/

theorem dedupById_sub : ∀ (seen : List IRI) (l : List Json), ∀ x ∈ dedupById seen l, x ∈ l
  | _, [] => by simp [dedupById]
  | seen, y :: ys => by
    intro x hx
    unfold dedupById at hx
    split at hx
    · split at hx
      · exact List.mem_cons_of_mem _ (dedupById_sub _ ys x hx)
      · simp only [List.mem_cons] at hx
        rcases hx with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (dedupById_sub _ ys x h)
    · simp only [List.mem_cons] at hx
      rcases hx with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupById_sub _ ys x h)

theorem dedupById_nodup : ∀ (seen : List IRI) (l : List Json),
    ((dedupById seen l).filterMap Json.idOf).Nodup ∧ ∀ i ∈ (dedupById seen l).filterMap Json.idOf, i ∉ seen
  | _, [] => by simp [dedupById]
  | seen, y :: ys => by
    unfold dedupById
    split
    · rename_i i hi
      split
      · exact dedupById_nodup seen ys
      · rename_i hc
        obtain ⟨h1, h2⟩ := dedupById_nodup (i :: seen) ys
        simp only [List.filterMap_cons, hi]
        refine ⟨List.nodup_cons.mpr ⟨fun hm => by simpa using h2 i hm, h1⟩, ?_⟩
        intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · simpa using hc
        · have := h2 j hj; simp only [List.mem_cons, not_or] at this; exact this.2
    · rename_i hi
      obtain ⟨h1, h2⟩ := dedupById_nodup seen ys
      simp only [List.filterMap_cons, hi]
      exact ⟨h1, h2⟩

theorem dedupRecips_sub : ∀ (seen : List IRI) (l : List Recip), ∀ x ∈ dedupRecips seen l, x ∈ l
  | _, [] => by simp [dedupRecips]
  | seen, y :: ys => by
    intro x hx
    unfold dedupRecips at hx
    split at hx
    · exact List.mem_cons_of_mem _ (dedupRecips_sub _ ys x hx)
    · simp only [List.mem_cons] at hx
      rcases hx with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupRecips_sub _ ys x h)

theorem dedupRecips_nodup : ∀ (seen : List IRI) (l : List Recip),
    ((dedupRecips seen l).map Recip.actor).Nodup ∧ ∀ x ∈ dedupRecips seen l, x.actor ∉ seen
  | _, [] => by simp [dedupRecips]
  | seen, y :: ys => by
    unfold dedupRecips
    split
    · exact dedupRecips_nodup seen ys
    · rename_i hc
      obtain ⟨h1, h2⟩ := dedupRecips_nodup (y.actor :: seen) ys
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩
        obtain ⟨z, hz, hza⟩ := List.mem_map.mp hm
        have := h2 z hz; rw [hza] at this; simp at this
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa using hc
        · have := h2 x hx; simp only [List.mem_cons, not_or] at this; exact this.2

theorem dedupStr_mem : ∀ (seen l : List IRI) (y : IRI), y ∈ l → y ∉ seen → y ∈ dedupStr seen l
  | _, [], _, h, _ => by simp at h
  | seen, x :: xs, y, h, hs => by
    unfold dedupStr
    by_cases hx : seen.contains x = true
    · simp only [hx, ite_true]
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd (by simpa using hx) hs
      · exact dedupStr_mem seen xs y h hs
    · simp only [hx]
      by_cases hy : y = x
      · subst hy; exact List.mem_cons_self
      · simp only [List.mem_cons, hy, false_or] at h
        apply List.mem_cons_of_mem
        exact dedupStr_mem (x :: seen) xs y h (by simp [hy, hs])

theorem dedupStr_sub : ∀ (seen l : List IRI) (y : IRI), y ∈ dedupStr seen l → y ∈ l
  | _, [], _, h => by simp [dedupStr] at h
  | seen, x :: xs, y, h => by
    unfold dedupStr at h
    split at h
    · exact List.mem_cons_of_mem _ (dedupStr_sub _ xs y h)
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupStr_sub _ xs y h)

/-! ## 7.1 targeting -/

/-- 5.6: the Public collection is never a recipient. -/
theorem resolveTarget_notPublic (E : Env) (s : Server) (as : IRI) (fol : Option IRI) :
    ∀ (fuel : Nat) (via : Bool) (t : IRI), ∀ x ∈ resolveTarget E s as fol fuel via t, isPublicId x.actor = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro via t x hx
    unfold resolveTarget at hx
    split at hx
    · simp at hx
    · rename_i hp
      split at hx
      · simp at hx
      · split at hx
        · simp at hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; simpa using hp
          · simp at hx
  | succ n ih =>
    intro via t x hx
    unfold resolveTarget at hx
    split at hx
    · simp at hx
    · rename_i hp
      split at hx
      · simp at hx
      · split at hx
        · simp only [List.mem_flatMap] at hx
          obtain ⟨m, _, hm⟩ := hx
          exact ih _ m x hm
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; simpa using hp
          · simp at hx

theorem recipients_mem {E : Env} {C : Config} {s : Server} {a : Json} {props : List String} {ex : List IRI}
    {x : Recip} (hx : x ∈ recipients E C s a props ex) :
    x.actor ≠ (a.actorOf).getD "" ∧ x.actor ∉ ex ∧ C.keepTarget x.actor = true ∧
    ∃ t ∈ props.flatMap a.refsOf, x ∈ resolveTarget E s ((a.actorOf).getD "")
      (s.actorColl ((a.actorOf).getD "") "followers") C.depth
      (s.actorColl ((a.actorOf).getD "") "followers" == some t) t := by
  unfold recipients at hx
  have h1 := dedupRecips_sub _ _ x hx
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1
  obtain ⟨hm, ⟨⟨hne, hex⟩, hk⟩⟩ := h1
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hm
  refine ⟨hne, ?_, hk, t, ht, hxt⟩
  simpa using hex

/-- 7.1: the recipients satisfy the three MUSTs (not Public, not the actor, no duplicates). -/
theorem recipients_ok (E : Env) (C : Config) : S7_1_Recipients E C := by
  intro s a props ex
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, _, t, _, hxt⟩ := recipients_mem hx
    exact resolveTarget_notPublic E s _ _ _ _ t x hxt
  · intro x hx me hme
    obtain ⟨hne, _⟩ := recipients_mem hx
    rw [hme] at hne; exact hne
  · exact (dedupRecips_nodup [] _).1

/-- Errata 6.11 / 7.1.1: only filtered (`keepTarget`) and excluded actors are left out. -/
theorem recipients_errata (E : Env) (C : Config) : S7_1_1_DeliveryErrata E C := by
  intro s a props ex x hx
  obtain ⟨_, hex, hk, _⟩ := recipients_mem hx
  exact ⟨hk, hex⟩

/-- 7.1.3: recipients without a `sharedInbox` keep their own inbox. -/
theorem stillDeliver (E : Env) (C : Config) : S7_1_3_StillDeliver E C := by
  intro a rs x hx hs
  unfold deliveryInboxes
  apply dedupStr_mem _ _ _ _ (by simp)
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨x, hx, ?_⟩
  simp [hs]

theorem dedupRecips_complete {x : Recip} : ∀ (seen : List IRI) (l : List Recip), x ∈ l → x.actor ∉ seen →
    ∃ y ∈ dedupRecips seen l, y.actor = x.actor
  | _, [], h, _ => by simp at h
  | seen, y :: ys, hm, hs => by
    unfold dedupRecips
    by_cases hy : seen.contains y.actor = true
    · simp only [hy, ite_true]
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact absurd (by simpa using hy) hs
      · exact dedupRecips_complete seen ys hm hs
    · simp only [hy]
      by_cases he : y.actor = x.actor
      · exact ⟨y, List.mem_cons_self, he⟩
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact absurd rfl he
        · obtain ⟨z, hz, hz'⟩ := dedupRecips_complete (y.actor :: seen) ys hm (by simp [Ne.symm he, hs])
          exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩

/-- 7.1: a directly addressed actor (not a collection, not the actor, not excluded or filtered)
is among the recipients: the targets are computed from `to`, `bto`, `cc`, `bcc`, `audience`
of the activity given (with `bto` / `bcc` still present). -/
theorem recipients_complete {E : Env} {C : Config} {s : Server} {a : Json} {props : List String}
    {ex : List IRI} {t : IRI} {x : Recip} (ht : t ∈ props.flatMap a.refsOf)
    (hx : x ∈ resolveTarget E s ((a.actorOf).getD "") (s.actorColl ((a.actorOf).getD "") "followers") C.depth
      (s.actorColl ((a.actorOf).getD "") "followers" == some t) t)
    (h1 : x.actor ≠ (a.actorOf).getD "") (h2 : x.actor ∉ ex) (h3 : C.keepTarget x.actor = true) :
    ∃ y ∈ recipients E C s a props ex, y.actor = x.actor := by
  have hmem : x ∈ ((props.flatMap a.refsOf).flatMap fun t =>
      resolveTarget E s ((a.actorOf).getD "") (s.actorColl ((a.actorOf).getD "") "followers") C.depth
        (s.actorColl ((a.actorOf).getD "") "followers" == some t) t).filter
      (fun r => r.actor != (a.actorOf).getD "" && !ex.contains r.actor && C.keepTarget r.actor) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨t, ht, hx⟩, ?_⟩
    simp [h1, h2, h3]
  exact dedupRecips_complete [] _ hmem (by simp)

/-- 7.1: the depth limit: with no layers left, a collection contributes no recipient. -/
theorem resolveTarget_zero_collection (E : Env) (s : Server) (as : IRI) (fol : Option IRI) (via : Bool)
    (t : IRI) (o : Json) (hd : deref E s (some as) t = some o) (hc : collectionTypes.any o.hasType = true) :
    resolveTarget E s as fol 0 via t = [] := by
  unfold resolveTarget
  split
  · rfl
  · rw [hd]; simp [hc]

/-! ## Delivery edits -/

theorem pushInbox_mem {s : Server} {ib : IRI} {x : Json} {e : Edit} (h : e ∈ pushInbox s ib x) :
    ∃ c, e = .push ib x ∧ s.coll? ib = some c ∧ (c.kind = .inbox ∨ c.kind = .sharedInbox) := by
  unfold pushInbox at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hk; simp only [List.mem_singleton] at h; exact ⟨c, h, hc, hk⟩
    · simp at h
  · simp at h

theorem pushIf_mem {s : Server} {cid : IRI} {k : Kind} {x : Json} {e : Edit} (h : e ∈ pushIf s cid k x) :
    ∃ c, e = .push cid x ∧ s.coll? cid = some c ∧ c.kind = k := by
  unfold pushIf at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hk; simp only [List.mem_singleton] at h; exact ⟨c, h, hc, hk⟩
    · simp at h
  · simp at h

theorem dropIf_mem {s : Server} {cid : IRI} {k : Kind} {i : IRI} {e : Edit} (h : e ∈ dropIf s cid k i) :
    e = .drop cid i := by
  unfold dropIf at h
  split at h
  · split at h
    · simpa using h
    · simp at h
  · simp at h

/-- What a delivery edit can be: a push into a hosted inbox, or a well-formed POST carrying
the given body. -/
def DeliveryEdit (s : Server) (body : Json) (e : Edit) : Prop :=
  (∃ ib x c, e = .push ib x ∧ s.coll? ib = some c ∧ (c.kind = .inbox ∨ c.kind = .sharedInbox)) ∨
  (∃ q, e = .send q ∧ SendOk q ∧ q.body = some body)

theorem deliverEdits_mem {E : Env} {C : Config} {s : Server} {a body : Json} {props : List String}
    {ex : List IRI} {e : Edit} (h : e ∈ deliverEdits E C s a body props ex) : DeliveryEdit s body e := by
  unfold deliverEdits at h
  obtain ⟨ib, _, hib⟩ := List.mem_flatMap.mp h
  split at hib
  · obtain ⟨c, h1, h2, h3⟩ := pushInbox_mem hib
    exact Or.inl ⟨ib, _, c, h1, h2, h3⟩
  · simp only [List.mem_singleton] at hib
    refine Or.inr ⟨_, hib, ⟨rfl, ?_⟩, rfl⟩
    simp [deliveryRequest, header?, lower, lowerL]

theorem DeliveryEdit.notInto {s : Server} {body : Json} {e : Edit} {k : Kind} (h : DeliveryEdit s body e)
    (hk1 : k ≠ .inbox) (hk2 : k ≠ .sharedInbox) : ¬ PushesInto s k e := by
  rintro ⟨cid, x, c, rfl, hc, hck⟩
  rcases h with ⟨ib, y, c', he, hc', hk'⟩ | ⟨q, he, _⟩
  · cases he
    rw [hc] at hc'; cases hc'
    rcases hk' with h | h <;> (rw [h] at hck; exact (by subst hck; contradiction))
  · cases he

/-! ## 7.1.2 forwarding -/

/-- 7.1.2: the reference forwarding test is exactly the three conditions. -/
theorem shouldForward_iff (E : Env) (C : Config) (s : Server) (a : Json) :
    shouldForward E C s a = true ↔ ForwardConditions E C s a := by
  unfold shouldForward ForwardConditions addressesOwnCollection
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨h1, ⟨t, ht, h2, h3⟩⟩, h4⟩
    refine ⟨?_, ⟨t, ht, h2, by simpa using h3⟩, h4⟩
    split at h1
    · rename_i i hi; exact ⟨i, hi, by simpa using h1⟩
    · simp at h1
  · rintro ⟨⟨i, hi, hs⟩, ⟨t, ht, h2, h3⟩, h4⟩
    refine ⟨⟨?_, ⟨t, ht, h2, by simpa using h3⟩⟩, h4⟩
    rw [hi]; simpa using hs

end Owl2Verify.SemWeb.Full.ActivityPub
