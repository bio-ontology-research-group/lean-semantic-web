import Owl2Verify.SemWeb.Full.ActivityPub.Examples
import Owl2Verify.SemWeb.Full.ActivityPub.Lemmas
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Gaps

  Requirements of ActivityPub that need more than one request/response step of the reference
  server, translated on top of it:

  * 5 and B.9: ActivityStreams paging of collections, with a page-size bound; a paged GET
    layer `pagedHandle` over any handler, every collection body it returns has at most the
    bound of items, and the pages together give every item in order.
  * 6.4 and Example 17: Tombstones that keep `published` / `updated` and record `deleted`; a
    clock value is an argument (`handleAt`).
  * 4.1: the `proxyUrl` POST with an `application/x-www-form-urlencoded` body; the encoding is
    a parameter (URL Standard).
  * 6.1: recursion through attached objects with an explicit limit.
  * 6, 7: HTTP caching (RFC 7234 as a parameter) in clients and servers.
  * 7.1: asynchronous delivery with retries on network errors; B.7 exponential back-off.
  * B.7, B.8: rate limiting of submissions per sender (a sliding window), with the bound
    proved to hold over every run.
  * B.10: sanitising markup before display (the HTML sanitiser is a parameter).
  * 6.10: undoing a Like or Follow lowers the collection's `totalItems` counter.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-! ## 5, B.9: paging -/

/-- Split a list into consecutive pieces of at most `n` elements (`fuel` bounds the recursion;
`chunks` gives enough fuel). -/
def chunksF {α : Type} : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | f + 1, n, x :: xs => (x :: xs).take n :: chunksF f n ((x :: xs).drop n)

/-- The pages of `l` with page size `n`. -/
def chunks {α : Type} (n : Nat) (l : List α) : List (List α) := chunksF l.length n l

theorem chunksF_flatten {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ (f : Nat) (l : List α), l.length ≤ f → (chunksF f n l).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this; rfl
  | f + 1, [], _ => rfl
  | f + 1, x :: xs, h => by
    simp only [chunksF, List.flatten_cons]
    rw [chunksF_flatten n hn f]
    · exact List.take_append_drop n (x :: xs)
    · simp only [List.length_drop, List.length_cons] at h ⊢; omega

theorem chunksF_le {α : Type} (n : Nat) :
    ∀ (f : Nat) (l : List α), ∀ p ∈ chunksF f n l, p.length ≤ n
  | 0, _, p, h => by simp [chunksF] at h
  | _ + 1, [], p, h => by simp [chunksF] at h
  | f + 1, x :: xs, p, h => by
    simp only [chunksF, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact List.length_take_le n _
    · exact chunksF_le n f _ p h

/-- 5: "ActivityPub makes use of ActivityStreams paging to traverse large sets of objects":
following the pages in order gives every item, in order. -/
theorem chunks_flatten {α : Type} (n : Nat) (hn : 0 < n) (l : List α) : (chunks n l).flatten = l :=
  chunksF_flatten n hn l.length l (Nat.le_refl _)

/-- B.9: every page has at most `n` items. -/
theorem chunks_le {α : Type} (n : Nat) (l : List α) : ∀ p ∈ chunks n l, p.length ≤ n :=
  chunksF_le n l.length l

/-- The implementation's paging choices: the page size and how page IRIs are formed and
recognised (e.g. `?page=k`); `parse_page` says the two agree. -/
structure Paging where
  size : Nat
  pageIri : IRI → Nat → IRI
  parse : IRI → Option (IRI × Nat)

/-- The member holding the items of a collection document, by its type. -/
def itemsKey? (j : Json) : Option String :=
  if j.hasType "OrderedCollection" || j.hasType "OrderedCollectionPage" then some "orderedItems"
  else if j.hasType "Collection" || j.hasType "CollectionPage" then some "items"
  else none

/-- The items of a collection document. -/
def Json.collItems (j : Json) (key : String) : List Json :=
  match j.get? key with
  | some (.arr xs) => xs.toList
  | _ => []

/-- The items a collection or page document carries inline (`items` and `orderedItems`). -/
def inlineItems (j : Json) : List Json :=
  if (collectionTypes.any j.hasType) then j.collItems "orderedItems" ++ j.collItems "items" else []

/-- Page `k` of a collection document (Activity Streams 2.0 `CollectionPage` /
`OrderedCollectionPage`, with `partOf`, `prev`, `next`). -/
def pageDoc (P : Paging) (j : Json) (key : String) (k : Nat) : Option Json :=
  let base := j.idOf.getD ""
  let ps := chunks P.size (j.collItems key)
  match ps[k]? with
  | none => none
  | some items =>
    some (jo ([("@context", js asContext),
               ("type", js (if key = "orderedItems" then "OrderedCollectionPage" else "CollectionPage")),
               (key, ja items), ("id", js (P.pageIri base k)), ("partOf", js base)] ++
              ((if k = 0 then [] else [("prev", js (P.pageIri base (k - 1)))]) ++
               (if k + 1 < ps.length then [("next", js (P.pageIri base (k + 1)))] else []))))

/-- The collection document without inline items: `totalItems`, and `first` / `last` page
links. -/
def pagedCollection (P : Paging) (j : Json) (key : String) : Json :=
  let base := j.idOf.getD ""
  let ps := chunks P.size (j.collItems key)
  jo ([("@context", js asContext),
       ("type", js (if key = "orderedItems" then "OrderedCollection" else "Collection")),
       ("id", js base), ("totalItems", .num (j.collItems key).length)] ++
      (if ps.length = 0 then [] else [("first", js (P.pageIri base 0)), ("last", js (P.pageIri base (ps.length - 1)))]))

theorem JObj.get?_ofList_append (a b : List (String × Json)) (k : String) :
    (JObj.ofList (a ++ b)).get? k = ((JObj.ofList a).get? k).or ((JObj.ofList b).get? k) := by
  induction a with
  | nil => simp [JObj.ofList, JObj.get?]
  | cons p ps ih =>
    obtain ⟨k', v⟩ := p
    simp only [List.cons_append, JObj.ofList, JObj.get?]
    split <;> simp [ih]

theorem JObj.get?_ofList_none (l : List (String × Json)) (k : String) (h : ∀ p ∈ l, p.1 ≠ k) :
    (JObj.ofList l).get? k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k', v⟩ := p
    simp only [JObj.ofList, JObj.get?]
    have := h (k', v) (List.mem_cons_self ..)
    simp only [ne_eq] at this
    simp only [this, if_false]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem links_keys (c1 c2 : Prop) [Decidable c1] [Decidable c2] (k1 k2 : String) (v1 v2 : Json) :
    ∀ p ∈ ((if c1 then [] else [(k1, v1)]) ++ (if c2 then [(k2, v2)] else [])), p.1 = k1 ∨ p.1 = k2 := by
  intro p hp
  split at hp <;> split at hp <;> simp at hp <;> (try rcases hp with rfl | rfl) <;> (try subst hp) <;> simp

/-- A collection body with more than `P.size` inline items is replaced by its paged form. -/
def limitBody (P : Paging) (j : Json) : Json :=
  match itemsKey? j with
  | some key => if P.size < (inlineItems j).length then pagedCollection P j key else j
  | none => j

/-- A paged GET layer over any handler: a page IRI is answered with that page of the
underlying collection, any other response has oversized collections replaced by their paged
form. -/
def pagedHandle (P : Paging) (H : Handler) (s : Server) (r : Request) : Response × List Edit :=
  match r.method with
  | .get =>
    match P.parse r.url with
    | some (base, k) =>
      let p := H s { r with url := base }
      match p.1.body with
      | some j =>
        match itemsKey? j with
        | some key =>
          match pageDoc P j key k with
          | some d => (⟨p.1.status, p.1.headers, some d⟩, p.2)
          | none => (resp 404, [])
        | none => (resp 404, [])
      | none => (resp 404, [])
    | none =>
      let p := H s r
      (⟨p.1.status, p.1.headers, p.1.body.map (limitBody P)⟩, p.2)
  | _ => H s r

/-- B.9: "servers should take care to limit the size of Collection pages they return to
clients": every collection or collection page a handler returns carries at most `n` items
inline. -/
def B9_PageSizeLimited (n : Nat) (H : Handler) : Prop :=
  ∀ s r j, (H s r).1.body = some j → (inlineItems j).length ≤ n

theorem inlineItems_jo_notColl (l : List (String × Json)) (h : (collectionTypes.any (jo l).hasType) = false) :
    inlineItems (jo l) = [] := by
  simp [inlineItems, h]

theorem limitBody_le (P : Paging) (j : Json) : (inlineItems (limitBody P j)).length ≤ P.size := by
  unfold limitBody
  split
  · rename_i key hk
    split
    · -- the paged collection has no inline items
      have hl : ∀ p ∈ (if (chunks P.size (j.collItems key)).length = 0 then [] else
          [("first", js (P.pageIri (j.idOf.getD "") 0)),
           ("last", js (P.pageIri (j.idOf.getD "") ((chunks P.size (j.collItems key)).length - 1)))]),
          p.1 = "first" ∨ p.1 = "last" := by
        intro p hp; split at hp <;> simp at hp; rcases hp with rfl | rfl <;> simp
      have hn : ∀ k, k = "orderedItems" ∨ k = "items" → (pagedCollection P j key).get? k = none := by
        intro k hk'
        unfold pagedCollection
        simp only [jo, Json.get?]
        rw [JObj.get?_ofList_append]
        rw [JObj.get?_ofList_none _ k, JObj.get?_ofList_none _ k]
        · rfl
        · intro p hp
          have := hl p hp
          rcases hk' with rfl | rfl <;> rcases this with h | h <;> rw [h] <;> decide
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hk' with rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> simp
      simp only [inlineItems, Json.collItems, hn "orderedItems" (Or.inl rfl), hn "items" (Or.inr rfl)]
      split <;> simp
    · omega
  · rename_i hk
    have : (collectionTypes.any j.hasType) = false := by
      unfold itemsKey? at hk
      simp only [collectionTypes, List.any_cons, List.any_nil, Bool.or_false]
      revert hk
      cases j.hasType "OrderedCollection" <;> cases j.hasType "OrderedCollectionPage" <;>
        cases j.hasType "Collection" <;> cases j.hasType "CollectionPage" <;> simp
    simp [inlineItems, this]

theorem itemsKey?_cases {j : Json} {key : String} (h : itemsKey? j = some key) :
    key = "orderedItems" ∨ key = "items" := by
  unfold itemsKey? at h
  split at h
  · simp at h; exact Or.inl h.symm
  · split at h
    · simp at h; exact Or.inr h.symm
    · simp at h

theorem collItems_some (d : Json) (k : String) (items : List Json) (h : d.get? k = some (ja items)) :
    d.collItems k = items := by
  simp [Json.collItems, h, ja, JList.toList_ofList]

theorem collItems_none (d : Json) (k : String) (h : d.get? k = none) : d.collItems k = [] := by
  simp [Json.collItems, h]

theorem inlineItems_le_of (d : Json) (n : Nat)
    (h : (d.collItems "orderedItems").length + (d.collItems "items").length ≤ n) : (inlineItems d).length ≤ n := by
  unfold inlineItems; split
  · simpa using h
  · simp

theorem pageDoc_le (P : Paging) (j : Json) (key : String) (k : Nat) (d : Json)
    (h : pageDoc P j key k = some d) (hkey : key = "orderedItems" ∨ key = "items") :
    (inlineItems d).length ≤ P.size := by
  unfold pageDoc at h
  cases hi : (chunks P.size (j.collItems key))[k]? with
  | none => simp only [hi] at h; exact absurd h (by simp)
  | some items =>
    simp only [hi, Option.some.injEq] at h
    subst h
    have hle : items.length ≤ P.size := chunks_le P.size _ items (List.mem_of_getElem? hi)
    have hl := links_keys (k = 0) (k + 1 < (chunks P.size (j.collItems key)).length) "prev" "next"
      (js (P.pageIri (j.idOf.getD "") (k - 1))) (js (P.pageIri (j.idOf.getD "") (k + 1)))
    have hget : ∀ k', k' = "orderedItems" ∨ k' = "items" →
        (Json.get? (jo ([("@context", js asContext),
               ("type", js (if key = "orderedItems" then "OrderedCollectionPage" else "CollectionPage")),
               (key, ja items), ("id", js (P.pageIri (j.idOf.getD "") k)), ("partOf", js (j.idOf.getD ""))] ++
              ((if k = 0 then [] else [("prev", js (P.pageIri (j.idOf.getD "") (k - 1)))]) ++
               (if k + 1 < (chunks P.size (j.collItems key)).length then
                 [("next", js (P.pageIri (j.idOf.getD "") (k + 1)))] else [])))) k') =
          (if key = k' then some (ja items) else none) := by
      intro k' hk'
      simp only [jo, Json.get?]
      rw [JObj.get?_ofList_append]
      have hn : (JObj.ofList ((if k = 0 then [] else [("prev", js (P.pageIri (j.idOf.getD "") (k - 1)))]) ++
               (if k + 1 < (chunks P.size (j.collItems key)).length then
                 [("next", js (P.pageIri (j.idOf.getD "") (k + 1)))] else []))).get? k' = none :=
        JObj.get?_ofList_none _ k' (by
          intro p hp; rcases hl p hp with h | h <;> rw [h] <;> rcases hk' with rfl | rfl <;> decide)
      rw [hn]
      rcases hk' with rfl | rfl <;> rcases hkey with rfl | rfl <;> simp [JObj.ofList, JObj.get?]
    apply inlineItems_le_of
    have h1 := hget "orderedItems" (Or.inl rfl)
    have h2 := hget "items" (Or.inr rfl)
    rcases hkey with rfl | rfl
    · rw [collItems_some _ _ _ (h1.trans (if_pos rfl)), collItems_none _ _ (h2.trans (if_neg (by decide)))]
      simpa using hle
    · rw [collItems_some _ _ _ (h2.trans (if_pos rfl)), collItems_none _ _ (h1.trans (if_neg (by decide)))]
      simpa using hle

/-- B.9 for the paged layer: whatever the underlying handler, no response carries more than
the page size of items. -/
theorem pagedHandle_limited (P : Paging) (H : Handler) (hH : ∀ s r, r.method ≠ .get → (H s r).1.body = none ∨
    ∀ j, (H s r).1.body = some j → (inlineItems j).length ≤ P.size) :
    B9_PageSizeLimited P.size (pagedHandle P H) := by
  intro s r j hj
  unfold pagedHandle at hj
  dsimp only at hj
  split at hj
  · split at hj
    · split at hj
      · split at hj
        · split at hj
          · simp only [Option.some.injEq] at hj; subst hj
            exact pageDoc_le P _ _ _ _ (by assumption) (itemsKey?_cases (by assumption))
          · simp [resp] at hj
        · simp [resp] at hj
      · simp [resp] at hj
    · simp only [Option.map_eq_some_iff] at hj
      obtain ⟨b, _, rfl⟩ := hj
      exact limitBody_le P b
  · rename_i hm
    rcases hH s r (by intro h; exact hm h) with h | h
    · rw [h] at hj; simp at hj
    · exact h j hj

/-- B.9: "Clients should still be prepared to limit the size of responses they are willing to
handle ... for example by timing out and generating an error": a client's response reader
(response to an error or the accepted body) refuses every body with more than `n` items. -/
def B9_ClientLimit (n : Nat) (read : Response → Except String Json) : Prop :=
  ∀ r j, r.body = some j → n < (inlineItems j).length → ∃ e, read r = .error e

/-- A reference reader with the bound `n`. -/
def limitedRead (n : Nat) (r : Response) : Except String Json :=
  match r.body with
  | none => .error "no body"
  | some j => if n < (inlineItems j).length then .error "response too large" else .ok j

theorem limitedRead_ok (n : Nat) : B9_ClientLimit n (limitedRead n) := by
  intro r j hb hn
  exact ⟨"response too large", by simp [limitedRead, hb, hn]⟩

namespace Ex

/-- An example page scheme: `?page=k`. -/
def demoPaging : Paging where
  size := 2
  pageIri := fun b k => b ++ "?page=" ++ toString k
  parse := fun u =>
    if u = "https://example.com/~alice/outbox?page=0" then some ("https://example.com/~alice/outbox", 0)
    else if u = "https://example.com/~alice/outbox?page=1" then some ("https://example.com/~alice/outbox", 1)
    else none

def outbox3 : Coll := ⟨"https://example.com/~alice/outbox", "https://example.com/~alice", .outbox, true,
  [js "https://example.com/~alice/a/3", js "https://example.com/~alice/a/2", js "https://example.com/~alice/a/1"]⟩

def pubNote (i : IRI) : Json := jo [("id", js i), ("type", js "Note"), ("to", jas [asPublic])]

def pagedStore : List Json :=
  [pubNote "https://example.com/~alice/a/3", pubNote "https://example.com/~alice/a/2",
   pubNote "https://example.com/~alice/a/1"]

def pagedSrv : Server := { alice0 with colls := [outbox3], store := pagedStore }

/-- A collection of three items with page size 2: the collection document carries no items and
links to the first and last page; page 0 has two items and a `next` link, page 1 the third
item and a `prev` link. -/
example :
    let H := pagedHandle demoPaging (handle aliceEnv cfg)
    (H pagedSrv (getReq "https://example.com/~alice/outbox" none)).1.body.map (fun b => ((inlineItems b).length,
        b.get? "first", b.get? "totalItems")) = some (0, some (js "https://example.com/~alice/outbox?page=0"), some (.num 3)) ∧
    (H pagedSrv (getReq "https://example.com/~alice/outbox?page=0" none)).1.body.map (fun b =>
        ((inlineItems b).length, b.get? "next", b.get? "type")) =
      some (2, some (js "https://example.com/~alice/outbox?page=1"), some (js "OrderedCollectionPage")) ∧
    (H pagedSrv (getReq "https://example.com/~alice/outbox?page=1" none)).1.body.map (fun b =>
        (inlineItems b, b.get? "prev", b.get? "next")) =
      some ([js "https://example.com/~alice/a/1"], some (js "https://example.com/~alice/outbox?page=0"), none) := by
  decide +kernel

end Ex

/-! ## 6.4 and Example 17: Tombstones with timestamps -/

/-- Copy member `k` of `src` (if present) into `t`. -/
def copyMember (src : Json) (k : String) (t : Json) : Json :=
  match src.get? k with
  | some v => t.set k v
  | none => t

theorem copyMember_get_ne (src t : Json) {k k' : String} (h : k ≠ k') :
    (copyMember src k t).get? k' = t.get? k' := by
  unfold copyMember; split
  · exact Json.get?_set_ne _ _ h
  · rfl

theorem copyMember_isObj (src t : Json) (k : String) : (copyMember src k t).isObj = t.isObj := by
  unfold copyMember; split
  · exact Json.isObj_set _ _ _
  · rfl

/-- 6.4 / Example 17: the Tombstone of `o` deleted at time `now` (an `xsd:dateTime` literal):
`id`, `type`, `formerType` as in `tombstoneOf`, the object's `published` and `updated`, and
`deleted`. -/
def tombstoneAt (now : String) (o : Json) : Json :=
  (copyMember o "updated" (copyMember o "published" (tombstoneOf o))).set "deleted" (js now)

/-- Stamp the Tombstones written by one step: a `put` of a Tombstone replacing a stored object
becomes `tombstoneAt now` of that object. -/
def stampEdits (now : String) (s : Server) : List Edit → List Edit
  | [] => []
  | .put t :: es =>
    (if t.hasType "Tombstone" then
      match t.idOf.bind s.lookup with
      | some old => if old.hasType "Tombstone" then Edit.put t else Edit.put (tombstoneAt now old)
      | none => Edit.put t
    else Edit.put t) :: stampEdits now s es
  | e :: es => e :: stampEdits now s es

/-- The reference server with a clock: the same responses, Tombstones carry their deletion
time. -/
def handleAt (E : Env) (C : Config) (now : String) (s : Server) (r : Request) : Response × List Edit :=
  let p := handle E C s r
  (p.1, stampEdits now s p.2)

theorem tombstoneOf_isObj (o : Json) : (tombstoneOf o).isObj = true := by
  simp [tombstoneOf, jo, Json.isObj]

theorem tombstoneAt_deleted (now : String) (o : Json) :
    (tombstoneAt now o).get? "deleted" = some (js now) := by
  unfold tombstoneAt
  apply Json.get?_set_same
  rw [copyMember_isObj, copyMember_isObj, tombstoneOf_isObj]

theorem tombstoneAt_type (now : String) (o : Json) : (tombstoneAt now o).hasType "Tombstone" = true := by
  have h0 : (tombstoneOf o).get? "type" = some (js "Tombstone") := by
    unfold tombstoneOf; split <;> split <;> rfl
  have h : (tombstoneAt now o).get? "type" = some (js "Tombstone") := by
    unfold tombstoneAt
    rw [Json.get?_set_ne _ _ (by decide), copyMember_get_ne _ _ (by decide), copyMember_get_ne _ _ (by decide), h0]
  simp [Json.hasType, Json.types, h, js]

namespace Ex

def note72 : Json := jo [("@context", ctx), ("id", js "https://example.com/~alice/note/72"), ("type", js "Note"),
  ("attributedTo", js "https://example.com/~alice"), ("content", js "x"), ("to", jas [asPublic]),
  ("published", js "2015-02-10T15:04:55Z"), ("updated", js "2015-02-10T15:04:55Z")]

def alice0t : Server := { alice0 with store := [alice0.store.head!, note72] }

/-- 6.4 and Example 17 in full: a Delete at 2015-02-10T15:04:55Z, then a GET of the note
answers 410 Gone with exactly Example 17 (plus the Activity Vocabulary's `formerType`). -/
example :
    let s1 := alice0t.apply (handleAt aliceEnv cfg "2015-02-10T15:04:55Z" alice0t delReq).2
    (handleAt aliceEnv cfg "2015-02-10T15:04:55Z" s1 (getReq "https://example.com/~alice/note/72" none)).1.status = 410 ∧
    ((handleAt aliceEnv cfg "2015-02-10T15:04:55Z" s1 (getReq "https://example.com/~alice/note/72" none)).1.body.map
      (fun b => jeq 2 ["formerType"] b ex17)) = some true := by
  decide +kernel

end Ex

/-! ## 4.1 `proxyUrl` with a form-encoded body -/

/-- An HTTP request whose body is kept as bytes-as-text (for media types other than JSON). -/
structure RawRequest where
  method : Method
  url : IRI
  headers : Headers
  body : String
  deriving DecidableEq

/-- 4.1 `proxyUrl`: "the client posts an x-www-form-urlencoded id parameter with the value
being the id of the requested ActivityStreams object".  `urlencode` is the
`application/x-www-form-urlencoded` serializer of the URL Standard (a parameter). -/
def proxyFormRequest (urlencode : List (String × String) → String) (proxy : IRI) (cred : Headers)
    (target : IRI) : RawRequest :=
  { method := .post, url := proxy,
    headers := ("Content-Type", "application/x-www-form-urlencoded") :: cred,
    body := urlencode [("id", target)] }

/-- 4.1: a client request to the proxy is a POST to the actor's `proxyUrl`, with the form
media type and the encoded `id` parameter of the requested object. -/
def S4_1_ProxyRequestOk (E : Env) (urlencode : List (String × String) → String) (actor : Json)
    (target : IRI) (q : RawRequest) : Prop :=
  ∃ eps proxy, endpointsOf E actor = some eps ∧ eps.proxyUrl = some proxy ∧
    q.method = .post ∧ q.url = proxy ∧
    header? q.headers "Content-Type" = some "application/x-www-form-urlencoded" ∧
    q.body = urlencode [("id", target)]

theorem proxyFormRequest_ok (E : Env) (urlencode : List (String × String) → String) (actor : Json)
    (eps : Endpoints) (proxy target : IRI) (cred : Headers) (h1 : endpointsOf E actor = some eps)
    (h2 : eps.proxyUrl = some proxy) :
    S4_1_ProxyRequestOk E urlencode actor target (proxyFormRequest urlencode proxy cred target) :=
  ⟨eps, proxy, h1, h2, rfl, rfl, by simp [proxyFormRequest, header?, lower, lowerL], rfl⟩

/-! ## 6.1: recursion through attached objects, with a limit -/

/-- 6.1: "Clients MAY recurse through attached objects, but if doing so, SHOULD set a limit for
this recursion": the addressees found within `limit` levels of attached objects. -/
def suggestedAddresseesRec (fetch : IRI → Option Json) (withAddressing : Bool) : Nat → Json → List IRI
  | 0, _ => []
  | d + 1, a =>
    linkProps.flatMap fun k =>
      ((a.embedded k) ++ (a.refsOf k).filterMap fetch).flatMap fun o =>
        o.refsOf "actor" ++ o.refsOf "attributedTo" ++
        (if withAddressing then o.refsOf "to" ++ o.refsOf "cc" else []) ++
        suggestedAddresseesRec fetch withAddressing d o

/-- One level of recursion is the non-recursive reading of `suggestedAddressees`. -/
theorem suggestedAddresseesRec_one (fetch : IRI → Option Json) (w : Bool) (a : Json) :
    suggestedAddresseesRec fetch w 1 a = suggestedAddressees fetch w a := by
  simp [suggestedAddresseesRec, suggestedAddressees]

/-- 6.1 (SHOULD, when recursing): the client's addressing adds the addressees found within
its recursion limit `limit`. -/
def ClientAddressesAttachedRec (fetch : IRI → Option Json) (limit : Nat) (a : Json) : Prop :=
  ∀ t ∈ suggestedAddresseesRec fetch false limit a, t ∈ a.refsOf "to" ++ a.refsOf "cc"

/-- A bounded recursion terminates on cyclic data: a reply to itself gives a finite answer. -/
example :
    let selfReply := jo [("id", js "https://e.org/n"), ("type", js "Note"),
      ("attributedTo", js "https://e.org/a"), ("inReplyTo", js "https://e.org/n")]
    suggestedAddresseesRec (Ex.table [selfReply]) false 3 selfReply =
      ["https://e.org/a", "https://e.org/a", "https://e.org/a"] := by decide +kernel

/-! ## 6, 7: HTTP caching (RFC 7234 as a parameter) -/

/-- What RFC 7234 decides: whether a response may be stored, whether a stored response (stored
at a time, for a request) may be reused for a new request at time `now`, and whether a
response a server sends is a correct response under RFC 7234 / RFC 7232 for the request
(cache-control header fields, conditional requests). -/
structure CachingRules where
  storable : Request → Response → Bool
  reusable : Nat → Request → Nat × Request × Response → Bool
  responseOk : Request → Response → Bool

/-- A client-side cache: entries (time stored, request, response). -/
abbrev Cache := List (Nat × Request × Response)

/-- 6, 7: "HTTP caching mechanisms [RFC7234] SHOULD be respected ... in clients receiving
responses from servers": a cached fetch `F` (time, cache, request to response and new cache)
answers from the network or from a stored response RFC 7234 allows reusing, and stores only
what RFC 7234 allows storing. -/
def ClientRespectsCaching (R : CachingRules) (net : Request → Response)
    (F : Nat → Cache → Request → Response × Cache) : Prop :=
  ∀ now c r,
    ((F now c r).1 = net r ∨ ∃ e ∈ c, R.reusable now r e = true ∧ (F now c r).1 = e.2.2) ∧
    (∀ e ∈ (F now c r).2, e ∈ c ∨ (e = (now, r, net r) ∧ R.storable r (net r) = true))

/-- 6, 7: "... as well as servers sending responses to clients": every response is correct
under RFC 7234 for its request. -/
def ServerRespectsCaching (R : CachingRules) (H : Handler) : Prop :=
  ∀ s r, R.responseOk r (H s r).1 = true

/-- A reference client cache. -/
def cachedFetch (R : CachingRules) (net : Request → Response) (now : Nat) (c : Cache) (r : Request) :
    Response × Cache :=
  match c.find? (R.reusable now r) with
  | some e => (e.2.2, c)
  | none => (net r, if R.storable r (net r) then (now, r, net r) :: c else c)

theorem cachedFetch_respects (R : CachingRules) (net : Request → Response) :
    ClientRespectsCaching R net (cachedFetch R net) := by
  intro now c r
  unfold cachedFetch
  split
  · rename_i e he
    exact ⟨Or.inr ⟨e, List.mem_of_find?_eq_some he, List.find?_some he, rfl⟩, fun x hx => Or.inl hx⟩
  · refine ⟨Or.inl rfl, fun x hx => ?_⟩
    split at hx
    · rename_i hs
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inr ⟨h, hs⟩
      · exact Or.inl h
    · exact Or.inl hx

/-! ## 7.1, B.7: asynchronous delivery, retries, exponential back-off -/

/-- The result of one delivery attempt. -/
inductive NetOutcome where
  | delivered
  | networkError
  | refused (status : Nat)
  deriving DecidableEq

/-- A queued delivery: the request, the attempts made, the earliest time of the next one. -/
structure Pending where
  req : Request
  attempts : Nat
  notBefore : Nat
  deriving DecidableEq

/-- B.7: "an exponential backoff strategy": the wait after the `k`-th failed attempt. -/
def backoff (base k : Nat) : Nat := base * 2 ^ k

/-- 7.1: one round of the delivery queue at time `now` (run apart from request handling, so
delivery is asynchronous): due entries are attempted; on a network error the entry is retried
later, after an exponentially growing wait, until `maxAttempts` attempts were made. -/
def deliverRound (net : Nat → Request → NetOutcome) (base maxAttempts now : Nat) : List Pending → List Pending
  | [] => []
  | p :: ps =>
    let rest := deliverRound net base maxAttempts now ps
    if p.notBefore ≤ now then
      match net now p.req with
      | .networkError =>
        if p.attempts + 1 < maxAttempts then
          { p with attempts := p.attempts + 1, notBefore := now + backoff base p.attempts } :: rest
        else rest
      | _ => rest
    else p :: rest

/-- The deliveries a step of the reference server queued (`Server.sent`, newest first). -/
def queueOf (s : Server) : List Pending := s.sent.reverse.map (fun q => ⟨q, 0, 0⟩)

/-- 7.1: "delivery SHOULD be performed asynchronously": the response to a request does not
depend on the delivery network (the handler has no network argument; deliveries are queued as
`send` edits); "and SHOULD additionally retry delivery to recipients if it fails due to network
error". -/
def S7_1_RetriesOnNetworkError (round : Nat → List Pending → List Pending) (maxAttempts : Nat)
    (net : Nat → Request → NetOutcome) : Prop :=
  ∀ now ps p, p ∈ ps → p.notBefore ≤ now → net now p.req = .networkError → p.attempts + 1 < maxAttempts →
    ∃ p' ∈ round now ps, p'.req = p.req ∧ p'.attempts = p.attempts + 1

theorem deliverRound_retries (net : Nat → Request → NetOutcome) (base maxAttempts : Nat) :
    S7_1_RetriesOnNetworkError (deliverRound net base maxAttempts) maxAttempts net := by
  intro now ps
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q qs ih =>
    intro p hp hnb hnet hmax
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨{ p with attempts := p.attempts + 1, notBefore := now + backoff base p.attempts },
        by simp [deliverRound, hnb, hnet, hmax], rfl, rfl⟩
    · obtain ⟨p', h1, h2, h3⟩ := ih p hp hnb hnet hmax
      refine ⟨p', ?_, h2, h3⟩
      simp only [deliverRound]
      split
      · split
        · split
          · exact List.mem_cons_of_mem _ h1
          · exact h1
        · exact h1
      · exact List.mem_cons_of_mem _ h1

/-- B.7: the waits double from one failed attempt to the next. -/
theorem backoff_succ (base k : Nat) : backoff base (k + 1) = 2 * backoff base k := by
  unfold backoff; rw [Nat.pow_succ]; rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm base 2, Nat.mul_assoc]

/-- A queue entry after a round: an old entry, or the retry of one with one more attempt and
the back-off wait. -/
def RetryOf (base now : Nat) (ps : List Pending) (p' : Pending) : Prop :=
  p' ∈ ps ∨ ∃ p ∈ ps, p'.req = p.req ∧ p'.attempts = p.attempts + 1 ∧ p'.notBefore = now + backoff base p.attempts

theorem RetryOf.cons {base now : Nat} {q : Pending} {qs : List Pending} {p' : Pending}
    (h : RetryOf base now qs p') : RetryOf base now (q :: qs) p' := by
  rcases h with h | ⟨p, hp, e⟩
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- B.7: a retried entry waits at least `backoff base attempts` before the next attempt. -/
theorem deliverRound_waits (net : Nat → Request → NetOutcome) (base maxAttempts now : Nat) :
    ∀ (ps : List Pending), ∀ p' ∈ deliverRound net base maxAttempts now ps, RetryOf base now ps p'
  | [] => by simp [deliverRound]
  | q :: qs => by
    intro p' hp'
    have ih := deliverRound_waits net base maxAttempts now qs p'
    simp only [deliverRound] at hp'
    split at hp'
    · split at hp'
      · split at hp'
        · rcases List.mem_cons.mp hp' with rfl | h
          · exact Or.inr ⟨q, List.mem_cons_self .., rfl, rfl, rfl⟩
          · exact (ih h).cons
        · exact (ih hp').cons
      · exact (ih hp').cons
    · rcases List.mem_cons.mp hp' with rfl | h
      · exact Or.inl (List.mem_cons_self ..)
      · exact (ih h).cons

/-! ## B.7, B.8: rate limiting -/

/-- A rate limit: at most `limit` accepted submissions per sender in any window of `window`
time units. -/
structure RateLimit where
  limit : Nat
  window : Nat

/-- The accepted submissions of `who` with time in `(lo, hi]` (log entries: time, sender). -/
def countIn (log : List (Nat × IRI)) (who : IRI) (lo hi : Nat) : Nat :=
  (log.filter fun e => e.2 == who && decide (lo < e.1) && decide (e.1 ≤ hi)).length

/-- The log respects the rate limit for every sender and every window. -/
def RateBounded (rl : RateLimit) (log : List (Nat × IRI)) : Prop :=
  ∀ who hi, countIn log who (hi - rl.window) hi ≤ rl.limit

/-- Admit a submission of `who` at time `now`. -/
def rateAdmit (rl : RateLimit) (log : List (Nat × IRI)) (now : Nat) (who : IRI) : Bool :=
  decide (countIn log who (now - rl.window) now < rl.limit)

theorem length_filter_mono {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | x :: xs, h => by
    have ih := length_filter_mono p q xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · have hq := h x (List.mem_cons_self ..) hp
      simp [hp, hq]; omega
    · cases hq : q x <;> simp [hp, hq] <;> omega

/-- Admitting a submission keeps every window within the limit (submission times do not
decrease). -/
theorem rateAdmit_bounded (rl : RateLimit) (log : List (Nat × IRI)) (now : Nat) (who : IRI)
    (hb : RateBounded rl log) (hmono : ∀ e ∈ log, e.1 ≤ now) (ha : rateAdmit rl log now who = true) :
    RateBounded rl ((now, who) :: log) := by
  intro w hi
  unfold countIn
  simp only [List.filter_cons]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hw, _⟩, hhi⟩ := hc
    rw [hw] at ha
    simp only [List.length_cons]
    have h1 : countIn log w (hi - rl.window) hi ≤ countIn log w (now - rl.window) now := by
      unfold countIn
      apply length_filter_mono
      intro e he hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp ⊢
      have := hmono e he
      refine ⟨⟨hp.1.1, ?_⟩, this⟩
      omega
    simp only [rateAdmit, decide_eq_true_eq] at ha
    unfold countIn at h1 ha; omega
  · exact hb w hi

/-- A rate-limited layer over any handler: POSTs are identified by `who` (the authenticated
client for 8 / the sending server or actor for B.7), a POST over the limit gets 429 Too Many
Requests (RFC 6585) and no side effects. -/
def rateLimited (rl : RateLimit) (who : Request → IRI) (H : Handler) (log : List (Nat × IRI)) (now : Nat)
    (s : Server) (r : Request) : (Response × List Edit) × List (Nat × IRI) :=
  if r.method = .post then
    if rateAdmit rl log now (who r) then (H s r, (now, who r) :: log) else ((resp 429, []), log)
  else (H s r, log)

/-- Run timed requests through the rate-limited layer. -/
def rateRun (rl : RateLimit) (who : Request → IRI) (H : Handler) :
    Server → List (Nat × IRI) → List (Nat × Request) → Server × List (Nat × IRI)
  | s, log, [] => (s, log)
  | s, log, (t, r) :: rs =>
    let p := rateLimited rl who H log t s r
    rateRun rl who H (s.apply p.1.2) p.2 rs

/-- Times do not decrease along a timed request list. -/
def TimesFrom : Nat → List (Nat × Request) → Prop
  | _, [] => True
  | t0, (t, _) :: rs => t0 ≤ t ∧ TimesFrom t rs

/-- B.7 ("some kind of ratelimiting mechanism"), B.8 ("Servers should ratelimit API client
submissions"): over every run with non-decreasing times, no sender has more than `limit`
accepted submissions in any window. -/
theorem rateRun_bounded (rl : RateLimit) (who : Request → IRI) (H : Handler) :
    ∀ (rs : List (Nat × Request)) (s : Server) (log : List (Nat × IRI)) (t0 : Nat),
      RateBounded rl log → (∀ e ∈ log, e.1 ≤ t0) → TimesFrom t0 rs →
      RateBounded rl (rateRun rl who H s log rs).2
  | [], _, _, _, hb, _, _ => hb
  | (t, r) :: rs, s, log, t0, hb, hm, ht => by
    simp only [rateRun]
    obtain ⟨h0, ht'⟩ := ht
    have hm' : ∀ e ∈ log, e.1 ≤ t := fun e he => Nat.le_trans (hm e he) h0
    unfold rateLimited
    split
    · split
      · rename_i _ ha
        apply rateRun_bounded rl who H rs _ _ t (rateAdmit_bounded rl log t (who r) hb hm' ha)
        · intro e he; rcases List.mem_cons.mp he with rfl | he; exact Nat.le_refl _; exact hm' e he
        · exact ht'
      · exact rateRun_bounded rl who H rs _ _ t hb hm' ht'
    · exact rateRun_bounded rl who H rs _ _ t hb hm' ht'

/-- B.8: a rate-limited handler: in every window each client has at most `limit` admitted
submissions. -/
def B8_RateLimited (rl : RateLimit) (who : Request → IRI)
    (F : Server → List (Nat × IRI) → List (Nat × Request) → Server × List (Nat × IRI)) : Prop :=
  ∀ rs s t0, TimesFrom t0 rs → RateBounded rl (F s [] rs).2

theorem rateRun_B8 (rl : RateLimit) (who : Request → IRI) (H : Handler) :
    B8_RateLimited rl who (rateRun rl who H) :=
  fun rs s t0 ht => rateRun_bounded rl who H rs s [] t0 (by intro w hi; simp [countIn]) (by simp) ht

/-- Three POSTs of one client within a window of 10 with a limit of 2: the third gets 429. -/
example :
    let rl : RateLimit := ⟨2, 10⟩
    let H := handle Ex.aliceEnv Ex.cfg
    let r := Ex.delReq
    let p1 := rateLimited rl (fun _ => "c") H [] 1 Ex.alice0 r
    let p2 := rateLimited rl (fun _ => "c") H p1.2 2 Ex.alice0 r
    let p3 := rateLimited rl (fun _ => "c") H p2.2 3 Ex.alice0 r
    let p4 := rateLimited rl (fun _ => "c") H p2.2 12 Ex.alice0 r
    p3.1.1.status = 429 ∧ p4.1.1.status = 201 := by decide +kernel

/-! ## B.10: sanitising markup -/

/-- The Activity Streams 2.0 natural-language properties whose values may contain markup. -/
def markupProps : List String := ["content", "summary", "name"]

/-- Apply the sanitiser to one string-valued property. -/
def sanitizeProp (san : String → String) (o : Json) (k : String) : Json :=
  match o.get? k with
  | some (.str v) => o.set k (js (san v))
  | _ => o

/-- B.10: the object as rendered for browsers, its markup fields passed through the HTML
sanitiser `san` (a parameter: HTML Standard / an XSS-safe sanitiser). -/
def sanitizeForDisplay (san : String → String) (o : Json) : Json := markupProps.foldl (sanitizeProp san) o

/-- B.10: "Any activity field being rendered for browsers ... should take care to sanitize
fields containing markup": every markup field of a rendering is the sanitiser's output. -/
def B10_Sanitized (san : String → String) (render : Json → Json) : Prop :=
  ∀ o k v, k ∈ markupProps → (render o).get? k = some (.str v) → ∃ v', v = san v'

theorem sanitizeProp_ne (san : String → String) (o : Json) {k k' : String} (h : k ≠ k') :
    (sanitizeProp san o k).get? k' = o.get? k' := by
  unfold sanitizeProp; split
  · exact Json.get?_set_ne _ _ h
  · rfl

theorem sanitizeProp_same (san : String → String) (o : Json) (k v : String)
    (h : (sanitizeProp san o k).get? k = some (.str v)) : ∃ v', v = san v' := by
  unfold sanitizeProp at h
  split at h
  · rename_i w hw
    have ho : o.isObj = true := by cases o <;> simp_all [Json.get?, Json.isObj]
    rw [Json.get?_set_same _ _ _ ho] at h
    simp [js] at h; exact ⟨w, h.symm⟩
  · rename_i hn; exact absurd h (hn v)

theorem sanitizeForDisplay_ok (san : String → String) : B10_Sanitized san (sanitizeForDisplay san) := by
  intro o k v hk h
  simp only [sanitizeForDisplay, markupProps, List.foldl] at h
  simp only [markupProps, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [sanitizeProp_ne _ _ (by decide), sanitizeProp_ne _ _ (by decide)] at h
    exact sanitizeProp_same san _ _ _ h
  · rw [sanitizeProp_ne _ _ (by decide)] at h
    exact sanitizeProp_same san _ _ _ h
  · exact sanitizeProp_same san _ _ _ h

/-! ## 6.10: undoing lowers the counter -/

/-- 6.10: "if undoing a Like, any counter that had been incremented previously should be
decremented appropriately": the counter of a collection is the `totalItems` of its
presentation, which drops when the undone item is removed. -/
theorem Coll.drop_lowers (c : Coll) (i : IRI) (h : ∃ x ∈ c.items, x.idOf = some i) :
    (c.drop i).items.length < c.items.length := by
  unfold Coll.drop
  obtain ⟨x, hx, hi⟩ := h
  simp only
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x, hx, by simp [hi]⟩

theorem Coll.render_totalItems (c : Coll) (items : List Json) :
    (c.render items).get? "totalItems" = some (.num items.length) := by
  unfold Coll.render; split <;> rfl

end Owl2Verify.SemWeb.Full.ActivityPub
