import Owl2Verify.SemWeb.Full.ActivityPub.Examples
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Network

  Several reference servers exchanging requests: the walk-through of section 1 (Examples 2-6
  between Alyssa's and Ben's servers), the Follow / Accept round trip (6.5, 7.5, 7.6),
  inbox de-duplication (5.2), forwarding from an inbox (7.1.2, the "ghost replies" note),
  Block (6.9), Undo (6.10), the sharedInbox (4.1, 7.1.3), and a state in which the sentence of
  7.5 corrected by the errata cannot be met.  Each server's network view (`Env.fetch`) is the
  other server's state.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub.Ex

open Owl2Verify.SemWeb.Full.ActivityPub

def ben : IRI := "https://chatty.example/ben/"

def benDoc : Json := jo [("@context", ctx), ("type", js "Person"), ("id", js ben),
  ("inbox", js "https://chatty.example/ben/inbox"), ("outbox", js "https://chatty.example/ben/outbox"),
  ("followers", js "https://chatty.example/ben/followers"),
  ("following", js "https://chatty.example/ben/following"), ("liked", js "https://chatty.example/ben/liked")]

/-- Alyssa's server, with Ben as her follower. -/
def sA0 : Server where
  store := [ex1]
  colls := [⟨"https://social.example/alyssa/inbox/", alyssa, .inbox, true, []⟩,
            ⟨"https://social.example/alyssa/outbox/", alyssa, .outbox, true, []⟩,
            ⟨"https://social.example/alyssa/followers/", alyssa, .followers, false, [js ben]⟩,
            ⟨"https://social.example/alyssa/following/", alyssa, .following, false, []⟩,
            ⟨"https://social.example/alyssa/liked/", alyssa, .liked, true, []⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

/-- Ben's server. -/
def sB0 : Server where
  store := [benDoc]
  colls := [⟨"https://chatty.example/ben/inbox", ben, .inbox, true, []⟩,
            ⟨"https://chatty.example/ben/outbox", ben, .outbox, true, []⟩,
            ⟨"https://chatty.example/ben/followers", ben, .followers, false, []⟩,
            ⟨"https://chatty.example/ben/following", ben, .following, false, []⟩,
            ⟨"https://chatty.example/ben/liked", ben, .liked, true, []⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

/-- Alyssa's identifiers, as in Examples 3, 5 and 6. -/
def mintA (n : Nat) : IRI :=
  if n = 0 then "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3"
  else if n = 1 then "https://social.example/alyssa/posts/49e2d03d-b53a-4c4c-a95c-94a6abf45a19"
  else if n = 2 then "https://social.example/alyssa/posts/5312e10e-5110-42e5-a09b-934882b3ecec"
  else if n = 4 then "https://social.example/alyssa/posts/9282e9cc-14d0-42b3-a758-d6aeca6c876b"
  else if n = 5 then "https://social.example/alyssa/posts/d18c55d4-8a63-4181-9745-4e6cf7938fa1"
  else "https://social.example/alyssa/posts/" ++ toString n

/-- Ben's identifiers, as in Example 4. -/
def mintB (n : Nat) : IRI :=
  if n = 0 then "https://chatty.example/ben/p/51086"
  else if n = 1 then "https://chatty.example/ben/p/51085"
  else "https://chatty.example/ben/p/" ++ toString n

def envA (other : Server) : Env := mkEnv "https://social.example" [other] [] mintA [("Bearer alyssa", alyssa)]
def envB (other : Server) : Env := mkEnv "https://chatty.example" [other] [] mintB [("Bearer ben", ben)]

/-- The newest delivery request a server has issued. -/
def lastSent (s : Server) : Request := s.sent.headD ⟨.get, "", [], none⟩

/-! ## Examples 2 and 3: posting a Note; the server wraps it in a Create -/

def ex2 : Json := jo [("@context", ctx), ("type", js "Note"), ("to", jas [ben]), ("attributedTo", js alyssa),
  ("content", js "Say, did you finish reading that book I lent you?")]

def ex3 : Json := jo [("@context", ctx), ("type", js "Create"),
  ("id", js "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3"),
  ("to", jas [ben]), ("actor", js alyssa),
  ("object", jo [("type", js "Note"), ("id", js "https://social.example/alyssa/posts/49e2d03d-b53a-4c4c-a95c-94a6abf45a19"),
     ("attributedTo", js alyssa), ("to", jas [ben]),
     ("content", js "Say, did you finish reading that book I lent you?")])]

def r1 : Request := postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" ex2
def sA1 : Server := (step (envA sB0) cfg sA0 r1).1

/-- 1 and 6.2.1: Alyssa's server answers 201 with the Create's id, and the Create it stores
and delivers is Example 3 (up to member order and the object's `@context`). -/
example : (handle (envA sB0) cfg sA0 r1).1.status = 201 ∧
    (handle (envA sB0) cfg sA0 r1).1.location =
      some "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3" ∧
    jeq 4 ["@context"] (outboxActivity (envA sB0) cfg 0 alyssa ex2) ex3 = true := by decide +kernel

/-- 7.1: "Alyssa's server looks up Ben's ActivityStreams actor object, finds his inbox
endpoint, and POSTs her object to his inbox", with the AS media type. -/
example : sentTo (handle (envA sB0) cfg sA0 r1).2 = ["https://chatty.example/ben/inbox"] ∧
    header? (lastSent sA1).headers "Content-Type" = some asMediaType ∧
    ((lastSent sA1).body.map (jeq 4 ["@context"] · ex3)) = some true := by decide +kernel

def sB1 : Server := (step (envB sA1) cfg sB0 (lastSent sA1)).1

/-- 7.1: "This Activity is added by the receiver as an item in the inbox OrderedCollection." -/
example : (handle (envB sA1) cfg sB0 (lastSent sA1)).1.status = 202 ∧
    items sB1 "https://chatty.example/ben/inbox" =
      [js "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3"] := by decide +kernel

/-- 5.2: the same activity delivered again is not listed twice. -/
example : items (step (envB sA1) cfg sB1 (lastSent sA1)).1 "https://chatty.example/ben/inbox" =
    [js "https://social.example/alyssa/posts/a29a6843-9feb-4c74-a7f7-081b9c9201d3"] := by decide +kernel

/-! ## Example 4: Ben's reply reaches Alyssa's inbox -/

def ex4Note : Json := jo [("@context", ctx), ("type", js "Note"), ("to", jas [alyssa]),
  ("inReplyTo", js "https://social.example/alyssa/posts/49e2d03d-b53a-4c4c-a95c-94a6abf45a19"),
  ("content", js "<p>Argh, yeah, sorry, I'll get it back to you tomorrow.</p><p>I was reviewing the section on register machines, since it's been a while since I wrote one.</p>")]

def ex4 : Json := jo [("@context", ctx), ("type", js "Create"), ("id", js "https://chatty.example/ben/p/51086"),
  ("to", jas [alyssa]), ("actor", js ben),
  ("object", jo [("type", js "Note"), ("id", js "https://chatty.example/ben/p/51085"), ("attributedTo", js ben),
     ("to", jas [alyssa]),
     ("inReplyTo", js "https://social.example/alyssa/posts/49e2d03d-b53a-4c4c-a95c-94a6abf45a19"),
     ("content", js "<p>Argh, yeah, sorry, I'll get it back to you tomorrow.</p><p>I was reviewing the section on register machines, since it's been a while since I wrote one.</p>")])]

def r2 : Request := postReq "https://chatty.example/ben/outbox" "Bearer ben" ex4Note
def sB2 : Server := (step (envB sA1) cfg sB1 r2).1
def sA2 : Server := (step (envA sB2) cfg sA1 (lastSent sB2)).1

/-- Example 4 (the note's markup white space normalised): Ben's server produces it, and
Alyssa's inbox and store receive it. -/
example : jeq 4 ["@context"] (outboxActivity (envB sA1) cfg 0 ben ex4Note) ex4 = true ∧
    items sA2 "https://social.example/alyssa/inbox/" = [js "https://chatty.example/ben/p/51086"] ∧
    (sA2.lookup "https://chatty.example/ben/p/51085").isSome = true := by decide +kernel

/-- 5.2: "Her phone polls her inbox via GET": Alyssa sees Ben's Create; an anonymous reader
does not (it is addressed to Alyssa only). -/
example : ((handle (envA sB2) cfg sA2 (getReq "https://social.example/alyssa/inbox/" (some "Bearer alyssa"))).1.body.map
      presented) = some [js "https://chatty.example/ben/p/51086"] ∧
    ((handle (envA sB2) cfg sA2 (getReq "https://social.example/alyssa/inbox/" none)).1.body.map presented) = some [] := by
  decide +kernel

/-! ## Example 5 (Like) and Example 6 (public post to followers) -/

def ex5Body : Json := jo [("@context", ctx), ("type", js "Like"), ("to", jas [ben]), ("actor", js alyssa),
  ("object", js "https://chatty.example/ben/p/51086")]

def ex5 : Json := jo [("@context", ctx), ("type", js "Like"),
  ("id", js "https://social.example/alyssa/posts/5312e10e-5110-42e5-a09b-934882b3ecec"),
  ("to", jas [ben]), ("actor", js alyssa), ("object", js "https://chatty.example/ben/p/51086")]

def r5 : Request := postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" ex5Body
def sA3 : Server := (step (envA sB2) cfg sA2 r5).1

/-- Example 5: "(Since it's an activity, her server knows it doesn't need to wrap it in a Create
object)"; the Like is Example 5 and goes to her liked collection (6.8). -/
example : jeq 3 [] (outboxActivity (envA sB2) cfg 2 alyssa ex5Body) ex5 = true ∧
    items sA3 "https://social.example/alyssa/liked/" = [js "https://chatty.example/ben/p/51086"] := by decide +kernel

def ex6Note : Json := jo [("@context", ctx), ("type", js "Note"),
  ("to", jas ["https://social.example/alyssa/followers/", asPublic]), ("attributedTo", js alyssa),
  ("content", js "Lending books to friends is nice.  Getting them back is even nicer! :)")]

def ex6 : Json := jo [("@context", ctx), ("type", js "Create"),
  ("id", js "https://social.example/alyssa/posts/9282e9cc-14d0-42b3-a758-d6aeca6c876b"),
  ("to", jas ["https://social.example/alyssa/followers/", asPublic]), ("actor", js alyssa),
  ("object", jo [("type", js "Note"), ("id", js "https://social.example/alyssa/posts/d18c55d4-8a63-4181-9745-4e6cf7938fa1"),
     ("attributedTo", js alyssa), ("to", jas ["https://social.example/alyssa/followers/", asPublic]),
     ("content", js "Lending books to friends is nice.  Getting them back is even nicer! :)")])]

def r6 : Request := postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" ex6Note
def sA4 : Server := (step (envA sB2) cfg sA3 r6).1

/-- Example 6: "blasted to all the members of her followers collection" (Ben), and the Public
collection is not delivered to (5.6). -/
example : jeq 4 ["@context"] (outboxActivity (envA sB2) cfg 4 alyssa ex6Note) ex6 = true ∧
    sentTo (handle (envA sB2) cfg sA3 r6).2 = ["https://chatty.example/ben/inbox"] := by decide +kernel

/-- 5.1 and 5.6: "is generally readable by anyone": an anonymous GET of the outbox shows the
public Create and not the earlier Create addressed to Ben only (nor the Like). -/
example : ((handle (envA sB2) cfg sA4 (getReq "https://social.example/alyssa/outbox/" none)).1.body.map presented) =
    some [js "https://social.example/alyssa/posts/9282e9cc-14d0-42b3-a758-d6aeca6c876b"] := by decide +kernel

/-- 6.10: undoing the Like takes the object out of the liked collection. -/
example : items (step (envA sB2) cfg sA4 (postReq "https://social.example/alyssa/outbox/" "Bearer alyssa"
    (jo [("type", js "Undo"), ("actor", js alyssa),
         ("object", js "https://social.example/alyssa/posts/5312e10e-5110-42e5-a09b-934882b3ecec"),
         ("to", jas [ben])]))).1 "https://social.example/alyssa/liked/" = [] := by decide +kernel

/-! ## 6.5, 7.5, 7.6: Follow, Accept -/

def follow : Json := jo [("@context", ctx), ("type", js "Follow"), ("actor", js alyssa), ("object", js ben),
  ("to", jas [ben])]

def f1 : Server := (step (envA sB0) cfg sA0 (postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" follow)).1
def f2 : Server := (step (envB f1) cfg sB0 (lastSent f1)).1
def f3 : Server := (step (envA f2) cfg f1 (lastSent f2)).1

/-- 6.5: nothing is added to Alyssa's following collection when the Follow is posted; 7.5: Ben's
server accepts, adds Alyssa to his followers and sends the Accept to Alyssa's inbox; 7.6: on
receipt of the Accept, Ben joins Alyssa's following collection. -/
example : items f1 "https://social.example/alyssa/following/" = [] ∧
    sentTo (handle (envA sB0) cfg sA0 (postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" follow)).2 =
      ["https://chatty.example/ben/inbox"] ∧
    items f2 "https://chatty.example/ben/followers" = [js alyssa] ∧
    (lastSent f2).url = "https://social.example/alyssa/inbox/" ∧
    items f3 "https://social.example/alyssa/following/" = [js ben] := by decide +kernel

/-- 7.5 / 7.7: when Ben's server rejects, Alyssa is not added to Ben's followers and Ben is not
added to Alyssa's following. -/
def g2 : Server := (step (envB f1) { cfg with answerFollow := fun _ => some false } sB0 (lastSent f1)).1
def g3 : Server := (step (envA g2) cfg f1 (lastSent g2)).1

example : items g2 "https://chatty.example/ben/followers" = [] ∧
    (lastSent g2).url = "https://social.example/alyssa/inbox/" ∧
    items g3 "https://social.example/alyssa/following/" = [] := by decide +kernel

/-- The printed sentence of 7.5 ("In the case of receiving an Accept referencing this Follow as
the object, the server SHOULD add the actor to the object actor's Followers Collection") cannot
be met: here Alyssa's server holds a copy of Ben's actor document, receives Ben's Accept, and
the followers collection named there is Ben's, on Ben's server.  The reference server (which
follows 7.6 and the errata) adds nothing to it. -/
def f1c : Server := { f1 with store := benDoc :: f1.store }

/-- The Accept Ben's server sent. -/
def accBody : Json := ((lastSent f2).body).getD .null

/-- The Follow Alyssa's server stored. -/
def fwStored : Json := (f1c.lookup (accBody.objectId.getD "")).getD .null

theorem acceptLiteral_fails : ¬ S7_5_AcceptLiteral (handle (envA f2) cfg) := by
  intro h
  obtain ⟨x, hx⟩ := h f1c (lastSent f2) ⟨"https://social.example/alyssa/inbox/", alyssa, .inbox, true, []⟩
    accBody fwStored ben "https://chatty.example/ben/followers"
    ⟨by decide +kernel, by decide +kernel, Or.inl rfl⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hno : ((handle (envA f2) cfg f1c (lastSent f2)).2.any (fun e => match e with
      | .push c _ => c == "https://chatty.example/ben/followers"
      | _ => false)) = false := by decide +kernel
  have := List.any_eq_false.mp hno _ hx
  simp at this

/-- In the same state the errata reading (7.6) is met: Ben joins Alyssa's following. -/
example : items (step (envA f2) cfg f1c (lastSent f2)).1 "https://social.example/alyssa/following/" = [js ben] := by
  decide +kernel

/-! ## 7.1.2 forwarding from an inbox (the "ghost replies" note) -/

def carolDoc : Json := jo [("id", js "https://carol.example/"), ("type", js "Person"),
  ("inbox", js "https://carol.example/inbox")]

/-- Alyssa's server with a post of hers, followed by Ben and Carol. -/
def gA0 : Server where
  store := [ex1, jo [("id", js "https://social.example/alyssa/posts/p1"), ("type", js "Note"),
                     ("attributedTo", js alyssa), ("to", jas ["https://social.example/alyssa/followers/"]),
                     ("content", js "I presented my paper!")]]
  colls := [⟨"https://social.example/alyssa/inbox/", alyssa, .inbox, true, []⟩,
            ⟨"https://social.example/alyssa/followers/", alyssa, .followers, false, [js ben, js "https://carol.example/"]⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

/-- Ben's reply, addressed to Alyssa's followers collection. -/
def benReply : Json := jo [("type", js "Create"), ("id", js "https://chatty.example/ben/p/9"), ("actor", js ben),
  ("to", jas ["https://social.example/alyssa/followers/"]),
  ("object", jo [("type", js "Note"), ("id", js "https://chatty.example/ben/p/8"), ("attributedTo", js ben),
     ("inReplyTo", js "https://social.example/alyssa/posts/p1"), ("content", js "Congratulations!")])]

def gEnv : Env := mkEnv "https://social.example" [sB0] [carolDoc] mintA [("Bearer alyssa", alyssa)]
def gReq : Request := postReq "https://social.example/alyssa/inbox/" ("Signature " ++ ben) benReply

/-- 7.1.2: first time seen, addressed to a collection the server owns, replying to an object the
server owns (found by recursing into the embedded note): forwarded to Carol, not back to Ben;
the second time the activity arrives it is not forwarded again. -/
example : shouldForward gEnv cfg gA0 benReply = true ∧
    sentTo (handle gEnv cfg gA0 gReq).2 = ["https://carol.example/inbox"] ∧
    sentTo (handle gEnv cfg (step gEnv cfg gA0 gReq).1 gReq).2 = [] := by decide +kernel

/-- 7.1.2: with recursion limit 0 the embedded note is not inspected and nothing is forwarded. -/
example : shouldForward gEnv { cfg with forwardDepth := 0 } gA0 benReply = false := by decide +kernel

/-! ## 6.9 Block -/

def blockAct : Json := jo [("type", js "Block"), ("actor", js alyssa), ("object", js ben), ("to", jas [ben])]
def bA1 : Server := (step (envA sB0) cfg sA0 (postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" blockAct)).1

/-- 6.9: the Block is not delivered to its object, and afterwards Ben's activities are not taken
into Alyssa's inbox. -/
example : sentTo (handle (envA sB0) cfg sA0 (postReq "https://social.example/alyssa/outbox/" "Bearer alyssa" blockAct)).2 = [] ∧
    (handle (envA sB2) cfg bA1 (postReq "https://social.example/alyssa/inbox/" ("Signature " ++ ben) ex4)).2 = [] := by
  decide +kernel

/-! ## 4.1 sharedInbox, 7.1.3 -/

def shared0 : Server where
  store := [benDoc, jo [("id", js "https://chatty.example/x/1"), ("type", js "Note"), ("to", jas [asPublic])],
            jo [("id", js "https://chatty.example/x/2"), ("type", js "Note"), ("to", jas [ben])]]
  colls := [⟨"https://chatty.example/shared", "https://chatty.example/", .sharedInbox, true,
             [js "https://chatty.example/x/2", js "https://chatty.example/x/1"]⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

/-- 4.1: "Reading from the sharedInbox endpoint MUST NOT present objects which are not addressed
to the Public endpoint." -/
example : ((handle (envB sA0) cfg shared0 (getReq "https://chatty.example/shared" none)).1.body.map presented) =
    some [js "https://chatty.example/x/1"] := by decide +kernel

/-- Two followers on one remote server that share a sharedInbox. -/
def dan : Json := jo [("id", js "https://big.example/dan"), ("type", js "Person"), ("inbox", js "https://big.example/dan/inbox"),
  ("endpoints", jo [("sharedInbox", js "https://big.example/shared")])]
def eve : Json := jo [("id", js "https://big.example/eve"), ("type", js "Person"), ("inbox", js "https://big.example/eve/inbox"),
  ("endpoints", jo [("sharedInbox", js "https://big.example/shared")])]
def fay : Json := jo [("id", js "https://small.example/fay"), ("type", js "Person"), ("inbox", js "https://small.example/fay/inbox")]

def sh0 : Server where
  store := [ex1]
  colls := [⟨"https://social.example/alyssa/outbox/", alyssa, .outbox, true, []⟩,
            ⟨"https://social.example/alyssa/followers/", alyssa, .followers, false,
             [js "https://big.example/dan", js "https://big.example/eve", js "https://small.example/fay"]⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

def shEnv : Env := mkEnv "https://social.example" [] [dan, eve, fay] mintA [("Bearer alyssa", alyssa)]

/-- 7.1.3: with shared delivery, Dan and Eve (same sharedInbox) get one POST to it; Fay, who has
no sharedInbox, still gets her own ("MUST still deliver"). -/
example : sentTo (handle shEnv { cfg with sharedInboxes := true } sh0 r6).2 =
      ["https://big.example/shared", "https://small.example/fay/inbox"] ∧
    sentTo (handle shEnv cfg sh0 r6).2 =
      ["https://big.example/dan/inbox", "https://big.example/eve/inbox", "https://small.example/fay/inbox"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ActivityPub.Ex
