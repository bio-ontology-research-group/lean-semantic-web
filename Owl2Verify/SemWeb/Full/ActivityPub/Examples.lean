import Owl2Verify.SemWeb.Full.ActivityPub.Handlers
import Owl2Verify.SemWeb.Full.ActivityPub.Clauses
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Examples

  The document's Examples 1-17 as data, with checks evaluated by `decide +kernel`.  Expected
  values come from the document's text (the example bodies, Example 12's response, the prose
  around Examples 7, 13/14 and 15/16).

  Reference parameters used only here: a URI-origin function on character lists, a URI syntax
  test, bearer tokens and a "Signature <actor>" header standing for authentication (B.1 leaves
  the mechanism open), and a network made of fixed documents or of other `Server` states.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub.Ex

open Owl2Verify.SemWeb.Full.ActivityPub

/-! ## Reference parameters -/

/-- Characters up to the third `/` (scheme and authority of an `http(s)` URI). -/
def originL : Nat → List Char → List Char
  | _, [] => []
  | 0, '/' :: _ => []
  | n + 1, '/' :: xs => '/' :: originL n xs
  | n, c :: xs => c :: originL n xs

/-- Origin of an `http(s)` URI (scheme and authority). -/
def refOrigin (s : String) : String := String.ofList (originL 2 s.toList)

/-- URI syntax, simplified: a non-empty alphabetic scheme, `:`, a non-empty rest without spaces. -/
def schemeOk : Bool → List Char → Bool
  | b, ':' :: rest => b && !rest.isEmpty && !(rest.contains ' ')
  | _, c :: rest => c.isAlpha && schemeOk true rest
  | _, [] => false

/-- URI validity used by the examples. -/
def refValidUri (s : String) : Bool := schemeOk false s.toList

/-- The scheme of a URI. -/
def refScheme (s : String) : String := String.ofList (s.toList.takeWhile (· != ':'))

/-- Authentication: a bearer token from a table, or `Signature <actor IRI>`. -/
def refAuth (tokens : List (String × IRI)) (r : Request) : Option IRI :=
  match header? r.headers "Authorization" with
  | some v => if startsWith v "Signature " then some (String.ofList (v.toList.drop 10)) else tokens.lookup v
  | none => none

/-- What a server answers to a GET from another server. -/
def serveFrom (s : Server) (as : Option IRI) (i : IRI) : Option Json :=
  match s.coll? i with
  | some c => some (c.render (presentItems s as c))
  | none => s.lookup i

/-- First available answer. -/
def firstSome : List (Option Json) → Option Json
  | [] => none
  | some x :: _ => some x
  | none :: xs => firstSome xs

/-- A fixed table of documents. -/
def table (docs : List Json) (i : IRI) : Option Json := docs.find? (fun d => d.idOf == some i)

/-- An environment for a server at origin `self`, whose network consists of the other servers
and fixed documents. -/
def mkEnv (self : String) (others : List Server) (docs : List Json) (mint : Nat → IRI)
    (tokens : List (String × IRI)) : Env where
  self := self
  origin := refOrigin
  isValidUri := refValidUri
  scheme := refScheme
  isLocalhost := fun i => startsWith i "http://localhost"
  isLdAs := (· == asMediaType)
  isActJson := (· == activityJson)
  acceptAllows := fun v m => v == m
  authUser := refAuth tokens
  fetch := fun as i =>
    if refOrigin i == self then none
    else match firstSome (others.map (fun s => serveFrom s as i)) with
      | some d => some d
      | none => table docs i
  mint := mint
  credentials := fun a => [("Authorization", "Signature " ++ a)]

/-- The configuration used by the examples. -/
def cfg : Config where
  c2s := true
  s2s := true
  actJsonC2S := true
  depth := 1
  forwardDepth := 2
  tombstones := true
  hideExistence := false
  isTransient := fun _ => false
  allowAdd := fun _ _ => true
  allowRemove := fun _ _ => true
  answerFollow := fun _ => some true
  sendReject := true
  keepTarget := fun _ => true
  sharedInboxes := false
  publicToAllShared := false
  knownShared := []
  allowLocalhost := false
  safeSchemes := ["http", "https"]

/-- Order-insensitive comparison of JSON documents up to depth `n`, ignoring the members named
in `ign` (used to compare with the document's examples, whose member order is arbitrary). -/
def jeq : Nat → List String → Json → Json → Bool
  | 0, _, a, b => a == b
  | n + 1, ign, .obj a, .obj b =>
    let ka := a.keys.filter (fun k => !ign.contains k)
    let kb := b.keys.filter (fun k => !ign.contains k)
    ka.all (kb.contains ·) && kb.all (ka.contains ·) &&
    ka.all (fun k => match a.get? k, b.get? k with
                     | some x, some y => jeq n ign x y
                     | _, _ => false)
  | n + 1, ign, .arr a, .arr b =>
    a.toList.length == b.toList.length && (a.toList.zip b.toList).all (fun p => jeq n ign p.1 p.2)
  | _, _, a, b => a == b

/-- A GET with the AS media type. -/
def getReq (url : IRI) (auth : Option String) : Request where
  method := .get
  url := url
  headers := [("Accept", asMediaType)] ++ (match auth with
    | some a => [("Authorization", a)]
    | none => [])
  body := none

/-- A POST with the AS media type. -/
def postReq (url : IRI) (auth : String) (body : Json) : Request where
  method := .post
  url := url
  headers := [("Authorization", auth), ("Content-Type", asMediaType)]
  body := some body

/-- The URLs of the delivery POSTs among some edits. -/
def sentTo (es : List Edit) : List IRI :=
  es.filterMap fun e => match e with
    | .send q => some q.url
    | _ => none

/-- The items of a hosted collection. -/
def items (s : Server) (c : IRI) : List Json := ((s.coll? c).map Coll.items).getD []

def ctx : Json := js "https://www.w3.org/ns/activitystreams"

/-! ## Example 1 (Alyssa's actor) and Example 9 (an actor with `liked`) -/

def alyssa : IRI := "https://social.example/alyssa/"

def ex1 : Json := jo [("@context", ctx), ("type", js "Person"), ("id", js alyssa),
  ("name", js "Alyssa P. Hacker"), ("preferredUsername", js "alyssa"),
  ("summary", js "Lisp enthusiast hailing from MIT"),
  ("inbox", js "https://social.example/alyssa/inbox/"), ("outbox", js "https://social.example/alyssa/outbox/"),
  ("followers", js "https://social.example/alyssa/followers/"),
  ("following", js "https://social.example/alyssa/following/"),
  ("liked", js "https://social.example/alyssa/liked/")]

/-- 4.1: Example 1 has the mandatory and the recommended actor properties. -/
example : actorMust ex1 = true ∧ actorShould ex1 = true := by decide +kernel

def ex9 : Json := jo [("@context", ja [ctx, jo [("@language", js "ja")]]), ("type", js "Person"),
  ("id", js "https://kenzoishii.example.com/"),
  ("following", js "https://kenzoishii.example.com/following.json"),
  ("followers", js "https://kenzoishii.example.com/followers.json"),
  ("liked", js "https://kenzoishii.example.com/liked.json"),
  ("inbox", js "https://kenzoishii.example.com/inbox.json"),
  ("outbox", js "https://kenzoishii.example.com/feed.json"),
  ("preferredUsername", js "kenzoishii"), ("name", js "石井健蔵"), ("summary", js "この方はただの例です"),
  ("icon", jas ["https://kenzoishii.example.com/image/165987aklre4"])]

/-- 4.1 and 3: Example 9 is a conforming actor and includes the ActivityPub context. -/
example : actorMust ex9 = true ∧ actorShould ex9 = true ∧ hasAsContext ex9 = true := by decide +kernel

/-! ## Example 8 (`source`) and Example 10 (Public) -/

def ex8 : Json := jo [("@context", ja [ctx, jo [("@language", js "en")]]), ("type", js "Note"),
  ("id", js "http://postparty.example/p/2415"),
  ("content", js "<p>I <em>really</em> like strawberries!</p>"),
  ("source", jo [("content", js "I *really* like strawberries!"), ("mediaType", js "text/markdown")])]

/-- 3.3: the `source` of Example 8 is an object with `content` and `mediaType`. -/
example : sourceOk ex8 = true := by decide +kernel

/-- 3.3: a `source` that is a plain string is not of the required form. -/
example : sourceOk (jo [("type", js "Note"), ("source", js "x")]) = false := by decide +kernel

/-- 3.1: Example 8 uses an http (not https) URI for public-facing content?  It is not addressed
to Public, so the 3.1 SHOULD does not apply. -/
example : ex8.isPublic = false := by decide +kernel

def ex10 : Json := jo [("@context", ctx), ("id", js asPublic), ("type", js "Collection")]

/-- 5.6: Example 10 is the Public collection; its three compacted spellings are recognised. -/
example : (ex10.idOf.map isPublicId) = some true ∧ isPublicId "Public" = true ∧
    isPublicId "as:Public" = true ∧ isPublicId "https://example.com/Public" = false := by decide +kernel

/-! ## 4: ID normalisation -/

def envN : Env := mkEnv "https://social.example" [] [] (fun _ => "") []

/-- 4: "If the entered ID is a valid URI, then it is to be used directly"; "such as
example.org/alice/, clients MAY attempt to provide a default scheme, preferably https";
"Otherwise, the entered value should be considered invalid". -/
example : normalizeId envN true "https://example.org/alice/" = some "https://example.org/alice/" ∧
    normalizeId envN true "example.org/alice/" = some "https://example.org/alice/" ∧
    normalizeId envN false "example.org/alice/" = none ∧
    normalizeId envN true "not a uri" = none := by decide +kernel

/-! ## 6.3.1 partial update -/

def note0 : Json := jo [("id", js "https://example.com/n/1"), ("type", js "Note"),
  ("content", js "old"), ("summary", js "s")]

/-- 6.3.1: "any key value pair supplied is used to replace the existing value"; "when the value
is the json null type ... this field should be removed". -/
example : partialUpdate note0 (jo [("content", js "new"), ("summary", .null)]) =
    jo [("id", js "https://example.com/n/1"), ("type", js "Note"), ("content", js "new")] := by decide +kernel

/-- Errata 6.3.1: with the `null` sentence removed, the field stays. -/
example : partialUpdateErrata note0 (jo [("content", js "new"), ("summary", .null)]) =
    jo [("id", js "https://example.com/n/1"), ("type", js "Note"), ("content", js "new"),
        ("summary", js "s")] := by decide +kernel

/-! ## Examples 11-14 (client to server, client addressing) -/

def chris : IRI := "https://dustycloud.org/chris/"

def chrisDoc : Json := jo [("@context", ctx), ("type", js "Person"), ("id", js chris),
  ("inbox", js "https://dustycloud.org/chris/inbox"), ("outbox", js "https://dustycloud.org/outbox/"),
  ("followers", js "https://dustycloud.org/followers"),
  ("following", js "https://dustycloud.org/chris/following"),
  ("liked", js "https://dustycloud.org/chris/liked")]

def amyDoc : Json := jo [("id", js "https://rhiaro.co.uk/#amy"), ("type", js "Person"),
  ("inbox", js "https://rhiaro.co.uk/inbox/")]
def evanDoc : Json := jo [("id", js "https://e14n.com/evan"), ("type", js "Person"),
  ("inbox", js "https://e14n.com/evan/inbox")]
def jessDoc : Json := jo [("id", js "https://rhiaro.co.uk/jess"), ("type", js "Person"),
  ("inbox", js "https://rhiaro.co.uk/jess/inbox")]
def ninaDoc : Json := jo [("id", js "https://nina.example/"), ("type", js "Person"),
  ("inbox", js "https://nina.example/inbox")]
/-- Amy's followers (a remote collection): Jess and Evan. -/
def amyFollowers : Json := jo [("id", js "https://rhiaro.co.uk/followers/"), ("type", js "OrderedCollection"),
  ("orderedItems", jas ["https://rhiaro.co.uk/jess", "https://e14n.com/evan"])]

/-- Example 13. -/
def ex13 : Json := jo [("@context", ja [ctx, jo [("@language", js "en-GB")]]),
  ("id", js "https://rhiaro.co.uk/2016/05/minimal-activitypub"), ("type", js "Article"),
  ("name", js "Minimal ActivityPub update client"),
  ("content", js "Today I finished morph, a client for posting ActivityStreams2..."),
  ("attributedTo", js "https://rhiaro.co.uk/#amy"), ("to", js "https://rhiaro.co.uk/followers/"),
  ("cc", js "https://e14n.com/evan")]

def dustyEnv : Env :=
  mkEnv "https://dustycloud.org" [] [amyDoc, evanDoc, jessDoc, ninaDoc, amyFollowers, ex13]
    (fun n => "https://dustycloud.org/likes/" ++ toString n) [("Bearer XXXXXXXXXXX", chris)]

/-- Chris's server: his actor, outbox, liked collection and followers (Nina). -/
def dusty0 : Server where
  store := [chrisDoc]
  colls := [⟨"https://dustycloud.org/outbox/", chris, .outbox, true, []⟩,
            ⟨"https://dustycloud.org/chris/inbox", chris, .inbox, true, []⟩,
            ⟨"https://dustycloud.org/chris/liked", chris, .liked, true, []⟩,
            ⟨"https://dustycloud.org/chris/following", chris, .following, false, []⟩,
            ⟨"https://dustycloud.org/followers", chris, .followers, false, [js "https://nina.example/"]⟩]
  seen := []
  blocks := []
  counter := 345
  sent := []

/-- The body of Example 11. -/
def ex11Body : Json := jo [("@context", ja [ctx, jo [("@language", js "en")]]),
    ("type", js "Like"), ("actor", js chris), ("name", js "Chris liked 'Minimal ActivityPub update client'"),
    ("object", js "https://rhiaro.co.uk/2016/05/minimal-activitypub"),
    ("to", jas ["https://rhiaro.co.uk/#amy", "https://dustycloud.org/followers", "https://rhiaro.co.uk/followers/"]),
    ("cc", js "https://e14n.com/evan")]

/-- Example 11. -/
def ex11 : Request where
  method := .post
  url := "https://dustycloud.org/outbox/"
  headers := [("Host", "dustycloud.org"), ("Authorization", "Bearer XXXXXXXXXXX"), ("Content-Type", asMediaType)]
  body := some ex11Body

/-- 6: Example 11 is a conforming client request. -/
example : ClientPostOk dustyEnv chrisDoc ex11 := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, _, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Example 12: "HTTP/1.1 201 Created / Location: https://dustycloud.org/likes/345". -/
example : (handle dustyEnv cfg dusty0 ex11).1.status = 201 ∧
    (handle dustyEnv cfg dusty0 ex11).1.location = some "https://dustycloud.org/likes/345" := by
  decide +kernel

/-- 6.8: after Example 11 the article is in Chris's liked collection, and the Like is in his
outbox. -/
example : items (dusty0.apply (handle dustyEnv cfg dusty0 ex11).2) "https://dustycloud.org/chris/liked" =
      [js "https://rhiaro.co.uk/2016/05/minimal-activitypub"] ∧
    items (dusty0.apply (handle dustyEnv cfg dusty0 ex11).2) "https://dustycloud.org/outbox/" =
      [js "https://dustycloud.org/likes/345"] := by decide +kernel

/-- 6.1: "The receiving outbox can then perform delivery to not only the followers of Chris
(the liker), but also to Amy, and Amy's followers and Evan": the recipients are Amy, Nina
(Chris's follower), Jess and Evan (Amy's followers; Evan also directly). -/
example : ((recipients dustyEnv cfg dusty0 (outboxActivity dustyEnv cfg 345 chris ex11Body)
      audienceProps []).map Recip.actor) =
    ["https://rhiaro.co.uk/#amy", "https://nina.example/", "https://rhiaro.co.uk/jess", "https://e14n.com/evan"] := by
  decide +kernel

/-- 7.1: one POST per inbox, de-duplicated (Evan appears twice among the targets). -/
example : sentTo (handle dustyEnv cfg dusty0 ex11).2 =
    ["https://rhiaro.co.uk/inbox/", "https://nina.example/inbox", "https://rhiaro.co.uk/jess/inbox",
     "https://e14n.com/evan/inbox"] := by decide +kernel

/-- Example 14. -/
def ex14 : Json := jo [("@context", ja [ctx, jo [("@language", js "en")]]), ("type", js "Like"),
  ("actor", js chris), ("summary", js "Chris liked 'Minimal ActivityPub update client'"),
  ("object", js "https://rhiaro.co.uk/2016/05/minimal-activitypub"),
  ("to", jas ["https://rhiaro.co.uk/#amy", "https://dustycloud.org/followers", "https://rhiaro.co.uk/followers/"]),
  ("cc", js "https://e14n.com/evan")]

/-- 6.1 with Examples 13 and 14: the client added the Article's author (SHOULD) and its
addressing (MAY). -/
example : suggestedAddressees (table [ex13]) false ex14 = ["https://rhiaro.co.uk/#amy"] ∧
    suggestedAddressees (table [ex13]) true ex14 =
      ["https://rhiaro.co.uk/#amy", "https://rhiaro.co.uk/followers/", "https://e14n.com/evan"] ∧
    (suggestedAddressees (table [ex13]) true ex14).all
      (fun t => (ex14.refsOf "to" ++ ex14.refsOf "cc").contains t) = true := by decide +kernel

/-- 6.1: Example 14 satisfies the client-addressing clause. -/
example : ClientAddressesAttached (table [ex13]) ex14 := by
  intro t ht
  have : t = "https://rhiaro.co.uk/#amy" := by
    have h : suggestedAddressees (table [ex13]) false ex14 = ["https://rhiaro.co.uk/#amy"] := by decide +kernel
    rw [h] at ht; simpa using ht
  subst this; decide +kernel

/-- 6.1: Example 14 carries the `object` required for a Like. -/
example : hasRequiredProps ex14 = true ∧ hasRequiredProps (jo [("type", js "Add"), ("object", js "x")]) = false := by
  decide +kernel

/-- 3.2: a client GET with the required Accept header. -/
example : ClientGetOk dustyEnv (getReq "https://rhiaro.co.uk/2016/05/minimal-activitypub" none) :=
  ⟨rfl, asMediaType, by decide +kernel, by decide +kernel⟩

/-! ## Examples 15 and 16 (Create wrapper) -/

def mallory : IRI := "https://example.net/~mallory"

def ex15 : Json := jo [("@context", ctx), ("type", js "Note"), ("content", js "This is a note"),
  ("published", js "2015-02-10T15:04:55Z"), ("to", jas ["https://example.org/~john/"]),
  ("cc", jas ["https://example.com/~erik/followers", asPublic])]

def ex16 : Json := jo [("@context", ctx), ("type", js "Create"), ("id", js "https://example.net/~mallory/87374"),
  ("actor", js mallory),
  ("object", jo [("id", js "https://example.com/~mallory/note/72"), ("type", js "Note"),
     ("attributedTo", js mallory), ("content", js "This is a note"), ("published", js "2015-02-10T15:04:55Z"),
     ("to", jas ["https://example.org/~john/"]), ("cc", jas ["https://example.com/~erik/followers", asPublic])]),
  ("published", js "2015-02-10T15:04:55Z"), ("to", jas ["https://example.org/~john/"]),
  ("cc", jas ["https://example.com/~erik/followers", asPublic])]

/-- Identifiers as in Example 16. -/
def malloryMint (n : Nat) : IRI :=
  if n = 0 then "https://example.net/~mallory/87374" else "https://example.com/~mallory/note/72"

def malEnv : Env := mkEnv "https://example.net" [] [] malloryMint [("Bearer m", mallory)]

def mal0 : Server where
  store := [jo [("id", js mallory), ("type", js "Person"), ("inbox", js "https://example.net/~mallory/inbox"),
               ("outbox", js "https://example.net/~mallory/outbox")]]
  colls := [⟨"https://example.net/~mallory/outbox", mallory, .outbox, true, []⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

/-- 6.2.1 with Examples 15 and 16: the stored Create equals Example 16 up to member order,
`@context`, and `published` (which the document's Example copies but no rule requires). -/
example : jeq 4 ["@context", "published"] (outboxActivity malEnv cfg 0 mallory ex15) ex16 = true := by
  decide +kernel

/-- Without ignoring `published` the two differ: the Example also copies `published`. -/
example : jeq 4 ["@context"] (outboxActivity malEnv cfg 0 mallory ex15) ex16 = false := by decide +kernel

/-- Note to 6.2.1: "The Location value returned by the server should be the URL of the new
Create activity (rather than the object)". -/
example : (handle malEnv cfg mal0 (postReq "https://example.net/~mallory/outbox" "Bearer m" ex15)).1.location =
    some "https://example.net/~mallory/87374" := by decide +kernel

/-! ## Example 7 (content validation) -/

def ex7Note : Json := jo [("@context", jo [("@language", js "en")]), ("id", js "https://example.org/~alice/note/23"),
  ("type", js "Note"), ("attributedTo", js "https://example.org/~alice"), ("content", js "I'm a goat")]

/-- 3: "it should dereference the id both to ensure that it exists and is a valid object, and
that it is not misrepresenting the object": no document at the origin, the check fails; the
same document at the origin, it passes; a different author at the origin, it fails. -/
example : originConfirms (mkEnv "https://example.com" [] [] (fun _ => "") []) ex7Note = false ∧
    originConfirms (mkEnv "https://example.com" [] [ex7Note] (fun _ => "") []) ex7Note = true ∧
    originConfirms (mkEnv "https://example.com" []
      [ex7Note.set "attributedTo" (js "https://example.net/~mallory")] (fun _ => "") []) ex7Note = false := by
  decide +kernel

/-! ## Example 17 (Tombstone) -/

def aliceNote : Json := jo [("@context", ctx), ("id", js "https://example.com/~alice/note/72"), ("type", js "Note"),
  ("attributedTo", js "https://example.com/~alice"), ("content", js "x"), ("to", jas [asPublic])]

def ex17 : Json := jo [("@context", ctx), ("id", js "https://example.com/~alice/note/72"), ("type", js "Tombstone"),
  ("published", js "2015-02-10T15:04:55Z"), ("updated", js "2015-02-10T15:04:55Z"),
  ("deleted", js "2015-02-10T15:04:55Z")]

def aliceEnv : Env := mkEnv "https://example.com" [] [] (fun n => "https://example.com/~alice/a/" ++ toString n)
  [("Bearer a", "https://example.com/~alice")]

def alice0 : Server where
  store := [jo [("id", js "https://example.com/~alice"), ("type", js "Person"),
                ("inbox", js "https://example.com/~alice/inbox"), ("outbox", js "https://example.com/~alice/outbox")],
            aliceNote]
  colls := [⟨"https://example.com/~alice/outbox", "https://example.com/~alice", .outbox, true, []⟩]
  seen := []
  blocks := []
  counter := 0
  sent := []

def delReq : Request := postReq "https://example.com/~alice/outbox" "Bearer a"
  (jo [("@context", ctx), ("type", js "Delete"), ("object", js "https://example.com/~alice/note/72"),
       ("to", jas [asPublic])])

def alice1 : Server := alice0.apply (handle aliceEnv cfg alice0 delReq).2

/-- 6.4 and Example 17: after the Delete, the object is a Tombstone and a GET answers 410 Gone
with it (Example 17 up to its timestamps, which this model does not keep). -/
example : (handle aliceEnv cfg alice0 delReq).1.status = 201 ∧
    (handle aliceEnv cfg alice1 (getReq "https://example.com/~alice/note/72" none)).1.status = 410 ∧
    ((handle aliceEnv cfg alice1 (getReq "https://example.com/~alice/note/72" none)).1.body.map
      (fun b => jeq 2 ["published", "updated", "deleted", "formerType"] b ex17)) = some true := by
  decide +kernel

/-- 6.4: without Tombstones the deleted object is answered 404. -/
example : (handle aliceEnv cfg (alice0.apply (handle aliceEnv { cfg with tombstones := false } alice0 delReq).2)
    (getReq "https://example.com/~alice/note/72" none)).1.status = 404 := by decide +kernel

/-- 3.2: a request without the AS Accept header gets "other behavior" (406 here). -/
example : (handle aliceEnv cfg alice0 { getReq "https://example.com/~alice/note/72" none with headers := [] }).1.status
    = 406 := by decide +kernel

/-- 6: a non-C2S server answers 405 to an outbox POST; a wrong credential gets 403, none 401. -/
example : (handle aliceEnv { cfg with c2s := false } alice0 delReq).1.status = 405 ∧
    (handle aliceEnv cfg alice0 { delReq with headers := [("Authorization", "Bearer b"), ("Content-Type", asMediaType)] }).1.status = 401 ∧
    (handle aliceEnv cfg alice0 { delReq with headers := [("Authorization", "Signature https://example.org/x"),
      ("Content-Type", asMediaType)] }).1.status = 403 := by decide +kernel

/-- 6.1: an Add without `target` is refused. -/
example : (handle aliceEnv cfg alice0 (postReq "https://example.com/~alice/outbox" "Bearer a"
    (jo [("type", js "Add"), ("object", js "https://example.com/~alice/note/72")]))).1.status = 400 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ActivityPub.Ex
