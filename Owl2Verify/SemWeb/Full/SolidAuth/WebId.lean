import Owl2Verify.SemWeb.Full.SolidAuth.Rdf
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.WebId

  WebID 1.0, Web Identity and Discovery (WebID Community Group, Draft Community Group Report,
  05 March 2014; "not a W3C Standard nor ... on the W3C Standards Track").

  URIs are records (scheme, hierarchical part, fragment); RFC 3986 parsing and relative
  reference resolution are not modelled.  HTTP is a function from requests to responses.
  Turtle, RDFa and RDF/XML parsing are parameters (functions from bytes to graphs).
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-- A URI: scheme, the part between `:` and `#`, optional fragment. -/
structure Uri where
  scheme : String
  hier : String
  fragment : Option String := none
  deriving DecidableEq, Repr

/-- The string form of a URI. -/
def Uri.str (u : Uri) : String :=
  u.scheme ++ ":" ++ u.hier ++ (match u.fragment with | some f => "#" ++ f | none => "")

/-- The URI without its fragment. -/
def Uri.defrag (u : Uri) : Uri := { u with fragment := none }

/-- The URI as an RDF term. -/
def Uri.term (u : Uri) : Term := .iri u.str

/-! ## WebID 2: Terminology -/

/-- WebID 2 "WebID": "A WebID is a URI with an HTTP or HTTPS scheme which denotes an Agent".
(WebID 1 and 3 say "HTTP URI"; Observation 14.)  Denotation is not modelled. -/
def IsWebId (u : Uri) : Prop := u.scheme = "http" ∨ u.scheme = "https"

instance (u : Uri) : Decidable (IsWebId u) := by unfold IsWebId; infer_instance

/-- WebID 2: "For WebIDs with fragment identifiers (e.g. #me), the URI without the fragment
denotes the Profile Document." -/
def hashProfileDoc (u : Uri) : Option Uri :=
  match u.fragment with
  | some _ => some u.defrag
  | none => none

/-- An HTTP request: target URI and the `Accept` media ranges with their q-values
(in thousandths, 1000 = q=1). -/
structure HttpReq where
  uri : Uri
  accept : List (String × Nat) := []
  deriving DecidableEq, Repr

/-- An HTTP response: status, `Location`, `Content-Type`, Link headers (rel, type, target)
and body (left abstract as a string). -/
structure HttpResp where
  status : Nat
  location : Option Uri := none
  contentType : Option String := none
  links : List (String × String × String) := []
  body : String := ""
  deriving DecidableEq, Repr

/-- WebID 2: "For WebIDs without fragment identifiers an HTTP request on the WebID MUST return
a 303 with a Location header URI referring to the Profile Document." -/
def Clause303 (server : HttpReq → HttpResp) (profileOf : Uri → Option Uri) : Prop :=
  ∀ u acc, IsWebId u → u.fragment = none →
    (server ⟨u, acc⟩).status = 303 ∧ (server ⟨u, acc⟩).location = profileOf u ∧
    (profileOf u).isSome

/-- The Profile Document of a WebID: the URI without the fragment, or the `Location` of the
303 response. -/
def profileDocument (server : HttpReq → HttpResp) (u : Uri) : Option Uri :=
  match u.fragment with
  | some _ => some u.defrag
  | none =>
    let r := server ⟨u, [("text/turtle", 1000)]⟩
    if r.status = 303 then r.location else none

/-- WebID 2 "WebID Profile": "The server MUST provide a text/turtle representation of the
requested profile"; WebID 1 "MUST be available as text/turtle"; WebID 5 "servers MUST at
least be able to provide Turtle representation of profile documents".  Read as: a request for
a Profile Document that accepts `text/turtle` gets a 200 response in `text/turtle`. -/
def ClauseTurtle (server : HttpReq → HttpResp) (isProfile : Uri → Prop) : Prop :=
  ∀ d acc, isProfile d → ("text/turtle", 1000) ∈ acc →
    (server ⟨d, acc⟩).status = 200 ∧ (server ⟨d, acc⟩).contentType = some "text/turtle"

/-- WebID 3: "The WebID HTTP URI must be one that dereferences to a document the user
controls" (lower-case "must"; Observation 15).  Control is a parameter. -/
def ClauseControls (server : HttpReq → HttpResp) (controls : Uri → Prop) (u : Uri) : Prop :=
  ∃ d, profileDocument server u = some d ∧ controls d

/-! ## WebID 5: publishing -/

/-- WebID 5.1.1 (non-normative section with a SHOULD): the FOAF properties for personal
information. -/
def foafName := foafNs ++ "name"
def foafKnows := foafNs ++ "knows"
def foafImg := foafNs ++ "img"
def foafPerson := foafNs ++ "Person"
def foafPersonalProfileDocument := foafNs ++ "PersonalProfileDocument"
def foafMaker := foafNs ++ "maker"
def foafPrimaryTopic := foafNs ++ "primaryTopic"
def personalInfoProps : List String := [foafName, foafKnows, foafImg]

/-- WebID 5.3: "If a WebID provider would prefer not to mark up his WebID profile in
HTML+RDFa, but just provide a human readable format for users in plain HTML ... then he SHOULD
provide a link of type alternate to a machine readable format": an HTML response carries a
`rel="alternate"` link with an RDF media type. -/
def ClauseAlternate (r : HttpResp) : Prop :=
  r.contentType = some "text/html" →
    ∃ l ∈ r.links, l.1 = "alternate" ∧ l.2.1 = "text/turtle"

/-! ## WebID 6: processing -/

/-- A Requesting Agent: the media types it can parse, with the parser (parameter), and a
cache of profile graphs with a validity test (parameter). -/
structure RequestingAgent where
  parsers : List String
  parse : String → String → Option Graph
  cache : Uri → Option Graph
  cacheValid : Uri → Bool

/-- WebID 6: "The Agent requesting the WebID document MUST be able to parse documents in
Turtle". -/
def ClauseParsesTurtle (a : RequestingAgent) : Prop := "text/turtle" ∈ a.parsers

/-- WebID 6 Note: an `Accept` header that prefers `text/turtle` over HTML forms. -/
def prefersTurtle (acc : List (String × Nat)) : Bool :=
  let q := fun t => (acc.find? (·.1 == t)).map (·.2) |>.getD 0
  acc.all (fun p => p.1 == "text/turtle" || p.1 == "application/rdf+xml" ||
    p.2 < q "text/turtle")

/-- WebID 6: "The Requesting Agent needs to fetch the document, if it does not have a valid
one in cache ... The result of this processing should be a graph of RDF relations". -/
def fetchProfile (a : RequestingAgent) (server : HttpReq → HttpResp) (w : Uri) : Option Graph :=
  match profileDocument server w with
  | none => none
  | some d =>
    if a.cacheValid d then a.cache d
    else
      let r := server ⟨d, [("text/turtle", 1000), ("application/rdf+xml", 1000),
        ("application/xhtml+xml", 800), ("text/html", 700)]⟩
      match r.contentType with
      | some ct => if ct ∈ a.parsers then a.parse ct r.body else none
      | none => none

/-! ## A reference profile server, and checks -/

/-- A server holding Turtle profile documents: hash WebIDs need no redirect; a fragmentless
WebID `w` is redirected (303) to `redirect w`. -/
structure ProfileHost where
  docs : List (Uri × String)
  redirect : Uri → Option Uri

def ProfileHost.serve (h : ProfileHost) (q : HttpReq) : HttpResp :=
  match q.uri.fragment with
  | some _ => ⟨400, none, none, [], ""⟩
  | none =>
    match h.docs.find? (·.1 == q.uri) with
    | some (_, body) => ⟨200, none, some "text/turtle", [], body⟩
    | none => match h.redirect q.uri with
      | some l => ⟨303, some l, none, [], ""⟩
      | none => ⟨404, none, none, [], ""⟩

/-- The reference host meets the Turtle clause for its documents. -/
theorem host_turtle (h : ProfileHost) :
    ClauseTurtle h.serve (fun d => d.fragment = none ∧ ∃ b, (h.docs.find? (·.1 == d)) = some (d, b)) := by
  intro d acc ⟨hf, b, hb⟩ _
  simp [ProfileHost.serve, hf, hb]

/-- The reference host meets the 303 clause: a fragmentless WebID with a redirect target
that is not itself a stored document gets 303 with that `Location`. -/
theorem host_303 (h : ProfileHost)
    (hdocs : ∀ u, u.fragment = none → (h.redirect u).isSome → h.docs.find? (·.1 == u) = none)
    (hred : ∀ u, IsWebId u → u.fragment = none → (h.redirect u).isSome) :
    Clause303 h.serve h.redirect := by
  intro u acc hw hf
  have hs := hred u hw hf
  have hd := hdocs u hf hs
  cases hr : h.redirect u with
  | none => rw [hr] at hs; cases hs
  | some l => simp [ProfileHost.serve, hf, hd, hr]

/-- Example 1: Bob's WebID and profile document. -/
def bobWebId : Uri := ⟨"https", "//bob.example.org/profile", some "me"⟩
def bobDoc : Uri := ⟨"https", "//bob.example.org/profile", none⟩

/-- WebID 3: "if a user Bob controls https://bob.example.org/profile, then his WebID can be
https://bob.example.org/profile#me"; WebID 2: the URI without the fragment is the profile. -/
theorem bob_profile_doc :
    IsWebId bobWebId ∧ hashProfileDoc bobWebId = some bobDoc ∧
    bobDoc.str = "https://bob.example.org/profile" ∧
    bobWebId.str = "https://bob.example.org/profile#me" := by decide

/-- WebID 5.2 Example 1 as a graph (base `https://bob.example.org/profile`). -/
def example1 : Graph :=
  let me := bobWebId.term; let doc := bobDoc.term
  [⟨doc, .iri rdfType, .iri foafPersonalProfileDocument⟩, ⟨doc, .iri foafMaker, me⟩,
   ⟨doc, .iri foafPrimaryTopic, me⟩, ⟨me, .iri rdfType, .iri foafPerson⟩,
   ⟨me, .iri foafName, .lit "Bob"⟩, ⟨me, .iri foafKnows, .iri "https://example.edu/p/Alice#MSc"⟩,
   ⟨me, .iri foafImg, .iri "https://bob.example.org/picture.jpg"⟩]

/-- Example 1 uses the three personal-information properties of 5.1.1, and its primary topic
is the WebID. -/
theorem example1_props :
    personalInfoProps.all (fun p => !(objs example1 bobWebId.term p).isEmpty) = true ∧
    objs example1 bobDoc.term foafPrimaryTopic = [bobWebId.term] := by decide +kernel

/-- The reference host, serving Example 1 for Bob's document: resolving Bob's WebID gives
Example 1's text with `text/turtle`. -/
def bobHost : ProfileHost := ⟨[(bobDoc, "<example 1>")], fun _ => none⟩

theorem bob_host_serves :
    profileDocument bobHost.serve bobWebId = some bobDoc ∧
    bobHost.serve ⟨bobDoc, [("text/turtle", 1000)]⟩ =
      ⟨200, none, some "text/turtle", [], "<example 1>"⟩ := by decide

/-- WebID 5.4 Examples 5 and 6: the ACL rule names `http://example.edu/p/Alice#Msc`, while the
friends document (and Example 1) use `https://example.edu/p/Alice#MSc`; under IRI equality
these differ, so the rule does not grant Alice access (Observation 16). -/
theorem example6_alice_mismatch :
    (Term.iri "http://example.edu/p/Alice#Msc") ∉
      objs example1 bobWebId.term foafKnows := by decide +kernel

/-- WebID 6 Note: the example header "text/turtle,application/rdf+xml,
application/xhtml+xml;q=0.8,text/html;q=0.7" prefers Turtle. -/
theorem accept_example :
    prefersTurtle [("text/turtle", 1000), ("application/rdf+xml", 1000),
      ("application/xhtml+xml", 800), ("text/html", 700)] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SolidAuth
