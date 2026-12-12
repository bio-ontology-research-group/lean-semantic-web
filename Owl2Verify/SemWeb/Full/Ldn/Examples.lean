import Owl2Verify.SemWeb.Full.Ldn.Receiver
/-!
  Owl2Verify.SemWeb.Full.Ldn.Examples

  The LDN document's examples, checked with `decide +kernel` on an example environment:

  * Discovery examples 1 to 6 (3.1): the Inbox found, with each strategy, and the fragment rule
    on Example 5 (target `http://example.org/article#results`) and Example 6
    (`http://csarven.ca/#i`).
  * The sending example request (3.2) satisfies `SenderConforms`.
  * Receiver examples 1 to 3 (3.3): the reference receiver's OPTIONS, POST and GET answers.
  * The listing of Receiver example 3 read by a consumer (3.4).

  The example environment `exEnv` uses the reference header parsers of `Ldn.Http`, a small URL
  resolver, and an RDF "parser" that is a table from the document's example bodies to the
  graphs they encode.  The graphs of the table are read off the document's text (the Inbox
  relation of 3.1, "The subject of that relation is target and the object is the Inbox"; the
  `ldp:contains` listing of 3.3.2), with the RDFa of Examples 3 to 5 read by hand; the
  ActivityStreams payload of the sending example is transcribed by hand from the
  ActivityStreams 2.0 context and is not checked against the document.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace Ex

/-! ## A small URL toolkit (simplified RFC 3986, enough for the examples) -/

/-- The prefix up to (excluding) the first `#`. -/
def stripFragL : List Char → List Char
  | [] => []
  | '#' :: _ => []
  | c :: cs => c :: stripFragL cs

/-- Origin `scheme://host` of an absolute URL: everything before the third `/`. -/
def originL : Nat → List Char → List Char
  | _, [] => []
  | 0, '/' :: _ => []
  | n + 1, '/' :: cs => '/' :: originL n cs
  | n, c :: cs => c :: originL n cs

/-- Everything up to and including the last `/` (the "directory" of a URL). -/
def dirL (l : List Char) : List Char :=
  (l.reverse.dropWhile (· ≠ '/')).reverse

/-- Simplified RFC 3986 5.2 resolution: absolute references are kept, `/path` is joined to the
origin, `#frag` and `""` to the base without fragment, anything else to the base directory. -/
def resolveEx (b r : String) : String :=
  let base := stripFragL b.toList
  if startsWith r "http://" || startsWith r "https://" then r
  else match r.toList with
    | [] => String.ofList base
    | '/' :: _ => String.ofList (originL 2 base) ++ r
    | '#' :: _ => String.ofList base ++ r
    | _ => String.ofList (dirL base) ++ r

example : resolveEx "http://example.org/article" "/inbox/" = "http://example.org/inbox/" := by
  decide +kernel
example : resolveEx "http://example.org/article" "#results" = "http://example.org/article#results" := by
  decide +kernel

/-! ## The document's example bodies and the graphs they encode -/

def schemaEvent : String := "http://schema.org/Event"

/-- Discovery example 2 (JSON-LD). -/
def body2 : String :=
  "{\n  \"@context\": \"http://www.w3.org/ns/ldp\",\n  \"@id\": \"http://example.org/profile\",\n  \"inbox\": \"http://example.org/inbox/\"\n}"
/-- Discovery example 3 (visible HTML, RDFa). -/
def body3 : String :=
  "<p about=\"http://example.org/event\" typeof=\"http://schema.org/Event\" lang=\"en\">\n  <a rel=\"http://www.w3.org/ns/ldp#inbox\" href=\"/inbox/\">RSVP</a> to event\n</p>"
/-- Discovery example 4 (invisible HTML, RDFa `link`). -/
def body4 : String :=
  "<link href=\"/inbox/\" rel=\"http://www.w3.org/ns/ldp#inbox\" />"
/-- Discovery example 5 (invisible HTML, RDFa `property`). -/
def body5 : String :=
  "<section id=\"results\" about=\"#results\"\n  property=\"http://www.w3.org/ns/ldp#inbox\" resource=\"/inbox/\">\n</section>"
/-- Discovery example 6 (Turtle). -/
def body6 : String :=
  "<http://csarven.ca/#i>\n  <http://www.w3.org/ns/ldp#inbox> <http://csarven.ca/inbox/> ."
/-- Sending example request body (ActivityStreams 2.0). -/
def sendBody : String :=
  "{\n  \"@context\": \"https://www.w3.org/ns/activitystreams\",\n  \"@id\": \"\",\n  \"@type\": \"Announce\",\n  \"actor\": \"https://rhiaro.co.uk/#me\",\n  \"object\": \"http://example.net/note\",\n  \"target\": \"http://example.org/article\",\n  \"updated\": \"2016-06-28T19:56:20.114Z\"\n}"
/-- Receiver example 3 response body (Inbox listing). -/
def listBody : String :=
  "{\n  \"@context\": \"http://www.w3.org/ns/ldp\",\n  \"@id\": \"http://example.org/inbox/\",\n  \"contains\": [\n    \"http://example.org/inbox/5c6ca040\",\n    \"http://example.org/inbox/92d72f00\"\n  ]\n}"

def as_ (n : String) : String := "https://www.w3.org/ns/activitystreams#" ++ n

/-- The ActivityStreams payload of the sending example, with `"@id": ""` resolved against
`base` (hand transcription, see module comment). -/
def sendGraph (base : String) : Graph :=
  [tri base rdfType (as_ "Announce"), tri base (as_ "actor") "https://rhiaro.co.uk/#me",
   tri base (as_ "object") "http://example.net/note",
   tri base (as_ "target") "http://example.org/article",
   ⟨.iri base, as_ "updated",
    .lit "2016-06-28T19:56:20.114Z" "http://www.w3.org/2001/XMLSchema#dateTime" none⟩]

/-- The example RDF "parser": the document's bodies with their graphs. -/
def parseEx (m : MediaType) (base : String) (b : String) : Option Graph :=
  if m.essence = jsonLd ∧ b = body2 then
    some [tri "http://example.org/profile" ldpInbox "http://example.org/inbox/"]
  else if m.essence = textHtml ∧ b = body3 then
    some [tri "http://example.org/event" rdfType schemaEvent,
          tri "http://example.org/event" ldpInbox (resolveEx base "/inbox/")]
  else if m.essence = textHtml ∧ b = body4 then
    some [tri base ldpInbox (resolveEx base "/inbox/")]
  else if m.essence = textHtml ∧ b = body5 then
    some [tri (resolveEx base "#results") ldpInbox (resolveEx base "/inbox/")]
  else if m.essence = turtle ∧ b = body6 then
    some [tri "http://csarven.ca/#i" ldpInbox "http://csarven.ca/inbox/"]
  else if m.essence = jsonLd ∧ b = sendBody then
    some (sendGraph base)
  else if m.essence = jsonLd ∧ b = listBody then
    some [tri "http://example.org/inbox/" ldpContains "http://example.org/inbox/5c6ca040",
          tri "http://example.org/inbox/" ldpContains "http://example.org/inbox/92d72f00"]
  else none

/-- Example serialiser: writes the graph's triples as N-Triples-like lines (only used to give
the reference receiver something to send; not read back). -/
def termStr : Term → String
  | .iri s => "<" ++ s ++ ">"
  | .bnode s => "_:" ++ s
  | .lit l d _ => "\"" ++ l ++ "\"^^<" ++ d ++ ">"

def renderEx (g : Graph) : String :=
  String.join (g.map (fun t => termStr t.s ++ " <" ++ t.p ++ "> " ++ termStr t.o ++ " .\n"))

/-- Example negotiation: the first offered type named in `Accept` (q-values ignored), the first
offered type if there is no `Accept`, `none` (406) otherwise. -/
def negotiateEx (a : Option String) (offer : List String) : Option String :=
  match a with
  | none => offer.head?
  | some v =>
    let want := (parseCommaList v).filterMap (fun s => (refParseMediaType s).map (·.essence))
    offer.find? (fun o => want.contains o)

/-- Example host test. -/
def isLoopbackEx (u : String) : Bool :=
  startsWith u "http://localhost" || startsWith u "https://localhost" ||
  startsWith u "http://127." || startsWith u "https://127." || startsWith u "http://[::1]"

/-- The example environment. -/
def exEnv : Env where
  parseMediaType := refParseMediaType
  parseLinks := refParseLinks
  resolve := resolveEx
  stripFragment u := String.ofList (stripFragL u.toList)
  hasFragment u := u.toList.contains '#'
  parseRdf := parseEx
  serialize m _ g := if m.essence = jsonLd ∨ m.essence = turtle then some (renderEx g) else none
  negotiate := negotiateEx
  isLoopback := isLoopbackEx
  isHttps u := startsWith u "https://"

/-! ## Discovery examples 1 to 6 (3.1) -/

/-- The server of the discovery examples: the responses the document shows (a `Link` header on
`/article` for HEAD, Example 1; the bodies of Examples 2 to 6 for GET). -/
def fetchEx (r : Request) : Response :=
  if r.url = "http://example.org/article" ∧ r.method = .HEAD then
    { status := 200, headers := [("Link", "<http://example.org/inbox/>; rel=\"http://www.w3.org/ns/ldp#inbox\"")] }
  else if r.url = "http://example.org/profile" ∧ r.method = .GET then
    { status := 200, headers := [("Content-Type", "application/ld+json")], body := some body2 }
  else if r.url = "http://example.org/event" ∧ r.method = .GET then
    { status := 200, headers := [("Content-Type", "text/html;charset=utf-8")], body := some body3 }
  else if r.url = "http://example.org/article" ∧ r.method = .GET then
    { status := 200, headers := [("Content-Type", "text/html;charset=utf-8")], body := some body5 }
  else if r.url = "http://example.org/article4" ∧ r.method = .GET then
    { status := 200, headers := [("Content-Type", "text/html;charset=utf-8")], body := some body4 }
  else if r.url = "http://csarven.ca/" ∧ r.method = .GET then
    { status := 200, headers := [("Content-Type", "text/turtle;charset=utf-8")], body := some body6 }
  else { status := 404 }

/-- Discovery example 1: HEAD and the `Link` header. -/
theorem disc_ex1 :
    (discover exEnv fetchEx {} "http://example.org/article").2 = some "http://example.org/inbox/" := by
  decide +kernel

/-- Discovery example 1 takes one request (the Link header succeeded). -/
theorem disc_ex1_one :
    (discover exEnv fetchEx {} "http://example.org/article").1.length = 1 := by
  decide +kernel

/-- Discovery example 2: JSON-LD body.  With the Link header first, the first attempt fails
(no `Link` on `/profile`) and the body is tried, as 3.1 requires. -/
theorem disc_ex2 :
    (discover exEnv fetchEx {} "http://example.org/profile").2 = some "http://example.org/inbox/" ∧
    ((discover exEnv fetchEx {} "http://example.org/profile").1.map (·.mech)) =
      [.linkHeader, .rdfBody] := by
  decide +kernel

/-- Discovery example 2 with the body first: one request. -/
theorem disc_ex2_bodyFirst :
    (discover exEnv fetchEx { first := .rdfBody } "http://example.org/profile").2 =
      some "http://example.org/inbox/" ∧
    (discover exEnv fetchEx { first := .rdfBody } "http://example.org/profile").1.length = 1 := by
  decide +kernel

/-- Discovery example 3: visible HTML with RDFa. -/
theorem disc_ex3 :
    (discover exEnv fetchEx { first := .rdfBody, accept := some "text/html, application/ld+json" }
      "http://example.org/event").2 = some "http://example.org/inbox/" := by
  decide +kernel

/-- Discovery example 4: invisible HTML `link` element (served here at `/article4` because the
document uses `/article` for both Example 1 and Examples 4 and 5). -/
theorem disc_ex4 :
    (discover exEnv fetchEx { first := .rdfBody } "http://example.org/article4").2 =
      some "http://example.org/inbox/" := by
  decide +kernel

/-- Discovery example 5: the target has a fragment, so only the body is used (SHOULD of 3.1)
and the RDFa `about="#results"` subject matches the target. -/
theorem disc_ex5 :
    (discover exEnv fetchEx {} "http://example.org/article#results").2 =
      some "http://example.org/inbox/" ∧
    ((discover exEnv fetchEx {} "http://example.org/article#results").1.map (·.mech)) =
      [.rdfBody] := by
  decide +kernel

/-- Discovery example 6: Turtle, target `http://csarven.ca/#i`, request `GET /`. -/
theorem disc_ex6 :
    (discover exEnv fetchEx {} "http://csarven.ca/#i").2 = some "http://csarven.ca/inbox/" ∧
    ((discover exEnv fetchEx {} "http://csarven.ca/#i").1.map (·.req.url)) =
      ["http://csarven.ca/"] := by
  decide +kernel

/-- The Link header of Example 1 is for the fragment-less URL: a strategy that does NOT follow
the SHOULD of 3.1 and uses the Link header for `article#results` finds the Inbox of
`article`, while the body names the Inbox of `article#results` itself. -/
theorem disc_fragment_link :
    (discover exEnv fetchEx { omitLinkForFragment := false } "http://example.org/article#results").1.head?.map
      (·.mech) = some .linkHeader := by
  decide +kernel

/-- A target without an Inbox: both mechanisms are tried and discovery fails. -/
theorem disc_none :
    (discover exEnv fetchEx {} "http://example.org/nothing").2 = none ∧
    (discover exEnv fetchEx {} "http://example.org/nothing").1.length = 2 := by
  decide +kernel

/-- The resource of Examples 1 and 5 advertises one Inbox through both mechanisms. -/
theorem disc_onlyOne :
    AdvertisesOnlyOneInbox
      ((discover exEnv fetchEx { omitLinkForFragment := false, first := .linkHeader }
          "http://example.org/article").1 ++
       (discover exEnv fetchEx {} "http://example.org/article#results").1) := by
  unfold AdvertisesOnlyOneInbox
  decide +kernel

/-! ## Sending example (3.2) -/

/-- The sending example request. -/
def sendReq : Request :=
  { method := .POST, url := "http://example.org/inbox/",
    headers := [("Host", "example.org"),
                ("Content-Type", "application/ld+json;profile=\"https://www.w3.org/ns/activitystreams\""),
                ("Content-Language", "en")],
    body := some sendBody }

/-- The sending example conforms: POST to the Inbox, JSON-LD with a profile parameter. -/
theorem send_ex_conforms : SenderConforms exEnv "http://example.org/inbox/" none sendReq := by
  refine ⟨⟨rfl, rfl⟩, ⟨"application/ld+json", [("profile", "https://www.w3.org/ns/activitystreams")]⟩,
    by decide +kernel, rfl, sendBody, sendGraph "http://example.org/inbox/", rfl, by decide +kernel⟩

/-- The sending example's Inbox is not a loopback address (3.2 SHOULD NOT). -/
theorem send_ex_noLoopback : SenderAvoidsLoopback exEnv sendReq := fun _ => by decide +kernel

/-- The same request to `localhost` breaks the SHOULD NOT. -/
theorem send_localhost : ¬ SenderAvoidsLoopback exEnv { sendReq with url := "http://localhost:8080/inbox/" } := by
  intro h
  have := h rfl
  revert this; decide +kernel

/-! ## Receiver examples 1 to 3 (3.3) -/

/-- Notification URLs as in the document (`5c6ca040`, `92d72f00`, then `14a792f0`). -/
def suffixEx : Nat → String
  | 0 => "5c6ca040"
  | 1 => "92d72f00"
  | 2 => "14a792f0"
  | _ => "n"

/-- The receiver of the examples: JSON-LD and Turtle accepted (Receiver example 1). -/
def cfgEx : RConfig where
  inTypes := [turtle]
  outTypes := [turtle]
  mint i k := i ++ suffixEx k

/-- The Inbox before any notification. -/
def st0 : RState := { inbox := "http://example.org/inbox/" }

/-- Receiver example 1: `OPTIONS /inbox/` gives `Allow: GET, HEAD, OPTIONS, POST` and
`Accept-Post: application/ld+json, text/turtle`. -/
theorem recv_ex1 :
    (serve exEnv cfgEx st0 (optionsReq "http://example.org/inbox/")).1 =
      { status := 200, headers := [("Allow", "GET, HEAD, OPTIONS, POST"),
                                   ("Accept-Post", "application/ld+json, text/turtle")] } := by
  decide +kernel

/-- A first notification, then Receiver example 2: the second POST is answered `201 Created`
with `Location: http://example.org/inbox/92d72f00`. -/
def st1 : RState := (serve exEnv cfgEx st0 sendReq).2.1
def st2 : RState := (serve exEnv cfgEx st1 sendReq).2.1

theorem recv_first :
    (serve exEnv cfgEx st0 sendReq).1 =
      { status := 201, headers := [("Location", "http://example.org/inbox/5c6ca040")] } := by
  decide +kernel

theorem recv_ex2 :
    (serve exEnv cfgEx st1 sendReq).1 =
      { status := 201, headers := [("Location", "http://example.org/inbox/92d72f00")] } ∧
    (serve exEnv cfgEx st1 sendReq).2.2 = .created "http://example.org/inbox/92d72f00" := by
  decide +kernel

/-- Relative `"@id": ""` in the posted payload: this receiver resolves it against the minted
notification URL (Observation 4), so the stored notification is about itself. -/
theorem recv_ex2_base :
    lookupNote st2.notes "http://example.org/inbox/92d72f00" =
      some (sendGraph "http://example.org/inbox/92d72f00") := by
  decide +kernel

/-- Receiver example 3: `GET /inbox/` with `Accept: application/ld+json` gives 200, JSON-LD,
and a listing with exactly the two notifications. -/
def getInbox : Request :=
  { method := .GET, url := "http://example.org/inbox/",
    headers := [("Host", "example.org"), ("Accept", "application/ld+json"),
                ("Accept-Language", "en-GB,en;q=0.8, en-US;q=0.6")] }

theorem recv_ex3 :
    (serve exEnv cfgEx st2 getInbox).1.status = 200 ∧
    (serve exEnv cfgEx st2 getInbox).1.headers.get? "Content-Type" = some "application/ld+json" ∧
    (listingGraph cfgEx st2 getInbox).eqvB
      [tri "http://example.org/inbox/" ldpContains "http://example.org/inbox/5c6ca040",
       tri "http://example.org/inbox/" ldpContains "http://example.org/inbox/92d72f00"] = true := by
  decide +kernel

/-- A POST in an unsupported syntax is refused with 415. -/
theorem recv_415 :
    (serve exEnv cfgEx st0 { sendReq with headers := [("Content-Type", "application/rdf+xml")] }).1.status
      = 415 := by
  decide +kernel

/-- A notification failing the receiver's constraints gets a 4xx and is not stored (3.3.1). -/
theorem recv_constraint :
    (serve exEnv { cfgEx with constraintsOk := fun g => g.length > 10 } st0 sendReq).1.status = 422 ∧
    (serve exEnv { cfgEx with constraintsOk := fun g => g.length > 10 } st0 sendReq).2.1.notes = [] := by
  decide +kernel

/-- An asynchronous receiver answers 202 with a status body (3.3.1). -/
theorem recv_async :
    (serve exEnv { cfgEx with async := fun _ => true } st0 sendReq).1.status = 202 ∧
    (serve exEnv { cfgEx with async := fun _ => true } st0 sendReq).2.2 = .queued := by
  decide +kernel

/-! ## Consumer (3.4) -/

/-- The response of Receiver example 3, as printed in the document. -/
def listResp : Response :=
  { status := 200, headers := [("Content-Type", "application/ld+json"), ("Content-Language", "en")],
    body := some listBody }

/-- A consumer reading Receiver example 3 finds the two notification URLs via `ldp:contains`. -/
theorem consumer_ex :
    consumerListing exEnv "http://example.org/inbox/" listResp =
      ["http://example.org/inbox/5c6ca040", "http://example.org/inbox/92d72f00"] := by
  decide +kernel

/-- The consumer example request sets `Accept` including JSON-LD (3.4 SHOULD). -/
theorem consumer_accept :
    ConsumerSetsAccept exEnv
      { method := .GET, url := "http://example.org/inbox/14a792f0",
        headers := [("Accept", "application/ld+json, text/turtle, application/xhtml+xml, text/html")] } := by
  unfold ConsumerSetsAccept; decide +kernel

/-! ## 5.1 Constraints (illustration; the document has no example) -/

theorem constraints_ex :
    constraintsOf exEnv "http://example.org/inbox/"
      { status := 200, headers := [("Link", "<http://example.org/shapes>; rel=\"http://www.w3.org/ns/ldp#constrainedBy\"")] }
      = ["http://example.org/shapes"] := by
  decide +kernel

end Ex
end Owl2Verify.SemWeb.Full.Ldn
