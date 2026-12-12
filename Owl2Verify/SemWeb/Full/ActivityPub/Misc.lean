import Owl2Verify.SemWeb.Full.ActivityPub.Network
import Owl2Verify.SemWeb.Full.ActivityPub.ProofsIn
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Misc

  The remaining items with formal content: the collection types of 5 / 5.1-5.8, the
  "private by default" note of 7.1, Public visibility (5.6), B.11, the security considerations
  B.3 / B.4 as a fetch guard, and identifier checks of 3.1 on the document's examples.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-- 5.1: "The outbox MUST be an OrderedCollection"; 5.2: "The inbox MUST be an
OrderedCollection"; 4.1: "sharedInbox endpoints SHOULD also be ... OrderedCollection objects". -/
def StateWF (s : Server) : Prop :=
  ∀ c ∈ s.colls, (c.kind = .inbox ∨ c.kind = .outbox ∨ c.kind = .sharedInbox) → c.ordered = true

/-- 5.3-5.8: "MUST be either an OrderedCollection or a Collection": every hosted collection is
presented as one of the two. -/
theorem render_type (c : Coll) (l : List Json) :
    (c.render l).types = ["OrderedCollection"] ∨ (c.render l).types = ["Collection"] := by
  unfold Coll.render
  split
  · left; rfl
  · right; rfl

/-- 5.1 / 5.2: in a well-formed state, inboxes and outboxes are presented as
`OrderedCollection`. -/
theorem render_ordered (s : Server) (hs : StateWF s) (c : Coll) (hc : c ∈ s.colls)
    (hk : c.kind = .inbox ∨ c.kind = .outbox) (l : List Json) :
    (c.render l).types = ["OrderedCollection"] := by
  have := hs c hc (by rcases hk with h | h <;> simp [h])
  unfold Coll.render; rw [if_pos this]; rfl

/-- 5.6: "Activities addressed to this special URI shall be accessible to all users, without
authentication." -/
theorem public_visible (s : Server) (v : Option IRI) (o : Json) (h : o.isPublic = true) : visibleTo s v o = true := by
  simp [visibleTo, h]

/-- 7.1 note: "if no recipients are specified the object remains completely private": an
anonymous reader does not see an unaddressed activity. -/
theorem unaddressed_private (s : Server) (o : Json) (h1 : o.audience = []) (h2 : actorTypes.any o.hasType = false)
    (h3 : collectionTypes.any o.hasType = false) : visibleTo s none o = false := by
  simp [visibleTo, Json.isPublic, h1, h2, h3]

/-- B.11: "servers should omit these properties during display as well": a reader who is not
the author does not see `bto` / `bcc`. -/
theorem display_omits_blind (v : Option IRI) (o : Json)
    (h : ∀ x, v = some x → (o.actorOf == some x || (o.refsOf "attributedTo").contains x) = false) :
    (presentObj v o).get? "bto" = none ∧ (presentObj v o).get? "bcc" = none := by
  unfold presentObj
  split
  · rename_i x
    have hx := h x rfl
    rw [if_neg (by rw [hx]; simp)]
    exact ⟨stripBlind_bto _, stripBlind_bcc _⟩
  · exact ⟨stripBlind_bto _, stripBlind_bcc _⟩

/-- B.3 and B.4: a request target the server may dereference: no localhost URI unless enabled
("consider making it a configuration option which defaults to off"), and only whitelisted
schemes ("potentially whitelist only certain safe URI types, such as http and https").  The
reference algorithms do not route `Env.fetch` through this guard (see coverage). -/
def mayFetch (E : Env) (C : Config) (i : IRI) : Bool :=
  (C.allowLocalhost || !E.isLocalhost i) && C.safeSchemes.contains (E.scheme i)

namespace Ex

/-- B.3 / B.4 with the example configuration (localhost off; http and https). -/
example : mayFetch envN cfg "https://social.example/alyssa/" = true ∧
    mayFetch envN cfg "http://localhost:8080/admin" = false ∧
    mayFetch envN cfg "file:///etc/passwd" = false := by decide +kernel

/-- 3.1 on Example 3: both identifiers are URIs of Alyssa's server. -/
example : (ex3.idOf.map refOrigin) = some "https://social.example" ∧
    ((ex3.first? "object").bind Json.idOf).map refOrigin = some "https://social.example" := by decide +kernel

/-- 3.1 on Example 16: the Create's identifier is on `example.net` but the wrapped object's is on
`example.com`, although the same server created both (Observation). -/
example : (ex16.idOf.map refOrigin) = some "https://example.net" ∧
    ((ex16.first? "object").bind Json.idOf).map refOrigin = some "https://example.com" := by decide +kernel

/-- 3.1: an identifier given as JSON `null` is allowed by the Recommendation and not by the
errata reading. -/
example : IdentifierOk envN cfg "https://social.example" (jo [("id", .null), ("type", js "Note")]) ∧
    ¬ IdentifierOkErrata envN "https://social.example" (jo [("id", .null), ("type", js "Note")]) := by
  refine ⟨by simp [IdentifierOk, jo, JObj.ofList, Json.get?, JObj.get?], ?_⟩
  simp [IdentifierOkErrata, jo, JObj.ofList, Json.get?, JObj.get?]

/-- 3.1 on Example 3's Create, for its originating server. -/
example : IdentifierOk envN cfg "https://social.example" ex3 := by
  have h : ex3.get? "id" = some (js "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3") := by
    decide +kernel
  unfold IdentifierOk; rw [h]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- 3: Examples 1, 3 and 9 include the ActivityPub context (SHOULD); Example 7's embedded object
carries only a language context. -/
example : hasAsContext ex1 = true ∧ hasAsContext ex3 = true ∧ hasAsContext ex9 = true ∧
    hasAsContext ex7Note = false := by decide +kernel

/-- 4.1 `endpoints`: a nested mapping is read; Dan's sharedInbox. -/
example : ((endpointsOf envN dan).bind Endpoints.sharedInbox) = some "https://big.example/shared" := by decide +kernel

/-- 4.1 `proxyUrl`: the request a client makes. -/
example : (proxyRequest "https://social.example/proxy" [] "https://chatty.example/ben/p/51085").body =
    some (jo [("id", js "https://chatty.example/ben/p/51085")]) := rfl

/-- The example states are well formed (5.1, 5.2). -/
example : StateWF sA0 := by
  intro c hc hk
  simp only [sA0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hk)

end Ex

end Owl2Verify.SemWeb.Full.ActivityPub
