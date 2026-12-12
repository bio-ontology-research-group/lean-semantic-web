import Owl2Verify.SemWeb.Full.Ldn.Discovery
/-!
  Owl2Verify.SemWeb.Full.Ldn.WebSubCore

  WebSub (W3C Recommendation; the edition saved is the one of 2 June 2026), Sections 1, 4, 5
  and 7.1.1: the definitions, discovery, the subscription request and its parameters, the
  validation (denial) and verification-of-intent requests, the `hub.challenge` alphabet, the
  query-string rule of 5.1.1, the recognised signature algorithms.  The HTTP model is the one
  of `Ldn.Http`; `WEnv` adds the pieces WebSub delegates: `application/x-www-form-urlencoded`
  (HTML5 / URL Standard, including percent-decoding), `<link>` elements of HTML and XML feeds
  (RFC 5988 appendices A and B), HMAC with the FIPS 180-4 hashes and hexadecimal output.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace WebSub

/-! ## Delegated pieces -/

/-- 7.1.1 "Recognized algorithm names". -/
inductive Alg where
  /-- "The SHA-1 algorithm as specified in Section 6.1 of [FIPS-PUB-180-4]". -/
  | sha1
  /-- "The SHA-256 algorithm as specified in Section 6.2". -/
  | sha256
  /-- "The SHA-384 algorithm as specified in Section 6.5". -/
  | sha384
  /-- "The SHA-512 algorithm as specified in Section 6.4". -/
  | sha512
  deriving DecidableEq, Repr

/-- The registered name of an algorithm. -/
def Alg.name : Alg → String
  | .sha1 => "sha1" | .sha256 => "sha256" | .sha384 => "sha384" | .sha512 => "sha512"

/-- Recognise an algorithm name. -/
def Alg.ofName (s : String) : Option Alg :=
  [Alg.sha1, .sha256, .sha384, .sha512].find? (fun a => a.name = s)

theorem Alg.ofName_name (a : Alg) : Alg.ofName a.name = some a := by
  cases a <;> decide

/-- The WebSub environment: the LDN/HTTP environment plus the pieces WebSub delegates. -/
structure WEnv extends Env where
  /-- Parse an `application/x-www-form-urlencoded` string (body or query), percent-decoding
  included (5.1, 5.1.1 "Hubs MUST always decode non-reserved characters"). -/
  formDecode : String → List (String × String)
  /-- Serialise name/value pairs as `application/x-www-form-urlencoded`. -/
  formEncode : List (String × String) → String
  /-- The `<link>` elements of an HTML page or XML feed (RFC 5988 appendices A and B). -/
  embeddedLinks : MediaType → String → List LinkValue
  /-- The media type is an XML feed or an HTML page (4). -/
  isFeedOrHtml : MediaType → Bool
  /-- HMAC (RFC 2104 / RFC 6151) with the given hash, key and data, as lower-case hex (7.1). -/
  hmac : Alg → String → String → String

/-- What WebSub assumes of the delegated pieces. -/
structure WEnv.WF (W : WEnv) : Prop where
  /-- Encoding then decoding gives the pairs back. -/
  form_roundTrip : ∀ ps, W.formDecode (W.formEncode ps) = ps

/-! ## Section 1: Definitions -/

/-- "Topic: An HTTP (or HTTPS) resource URL.  The unit to which one can subscribe to
changes." -/
abbrev Topic := String

/-- "Subscriber Callback URL: The URL at which a subscriber wishes to receive content
distribution requests." -/
abbrev Callback := String

/-- "A subscription's unique key is the tuple (Topic URL, Subscriber Callback URL)." -/
abbrev SubKey := Topic × Callback

/-- "Subscription: A unique relation to a topic by a subscriber ... Subscriptions may ... have
expiration times akin to DHCP leases".  `expires` is the time (in seconds) at which the lease
ends; `secret` is the `hub.secret` given, if any. -/
structure Subscription where
  topic : Topic
  callback : Callback
  expires : Nat
  secret : Option String := none
  deriving DecidableEq, Repr

/-- The key of a subscription. -/
def Subscription.key (s : Subscription) : SubKey := (s.topic, s.callback)

/-- A subscription is active at time `now` while its lease runs (5.3.1 "Hubs MUST enforce
lease expirations"). -/
def Subscription.active (s : Subscription) (now : Nat) : Bool := now < s.expires

/-- "Event: An event that causes updates to multiple topics." -/
structure Event where
  topics : List Topic
  deriving Repr

/-- "Content Distribution Notification: A payload describing how a topic's contents have
changed, or the full updated content." -/
structure Content where
  contentType : String
  body : String
  deriving DecidableEq, Repr

/-- The three roles (3.1.1). -/
inductive Role where
  | publisher | subscriber | hub
  deriving DecidableEq, Repr

/-! ## Section 4: Discovery -/

/-- The outcome of discovery: "The URL of one or more hubs" and "The canonical URL for the
topic" (the `rel=self` URL). -/
structure Discovered where
  hubs : List String
  self : String
  deriving DecidableEq, Repr

/-- Read hub and self from a list of link-values (targets resolved against `base`). -/
def fromLinks (E : Env) (base : String) (lvs : List LinkValue) : Option Discovered :=
  let hubs := (lvs.filter (fun lv => lv.rels.any (fun r => lower r = "hub"))).map
    (fun lv => E.resolve base lv.target)
  let selfs := (lvs.filter (fun lv => lv.rels.any (fun r => lower r = "self"))).map
    (fun lv => E.resolve base lv.target)
  match hubs, selfs with
  | _ :: _, s :: _ => some ⟨hubs, s⟩
  | _, _ => none

/-- The link-values of the response's `Link` headers that are `hub` or `self` links. -/
def hubSelfLinks (W : WEnv) (resp : Response) : List LinkValue :=
  (W.links resp.headers).filter
    (fun lv => lv.rels.any (fun r => lower r = "hub" || lower r = "self"))

/-- 4: "When perfoming discovery, subscribers MUST implement all two discovery mechanisms in
the following order, stopping at the first match: Issue a GET or HEAD request to retrieve the
topic URL.  Subscribers MUST check for HTTP Link headers first.  In the absence of HTTP Link
headers, and if the topic is an XML based feed or an HTML page, subscribers MUST check for
embedded link elements."  "Absence" is read as: no `hub` or `self` Link header
(Observation 15). -/
def discoverFrom (W : WEnv) (url : String) (resp : Response) : Option Discovered :=
  if (hubSelfLinks W resp).isEmpty then
    match W.contentType resp.headers, resp.body with
    | some m, some b => if W.isFeedOrHtml m then fromLinks W.toEnv url (W.embeddedLinks m b) else none
    | _, _ => none
  else fromLinks W.toEnv url (hubSelfLinks W resp)

/-- The discovery request (GET or HEAD on the resource URL). -/
def discoveryReq (m : Method) (url : String) (accept : Option String) : Request :=
  { method := m, url := url, headers := acceptHeaders accept }

/-- 4: a subscriber's discovery: request and reading of the response. -/
def discover (W : WEnv) (fetch : Fetch) (m : Method) (url : String) (accept : Option String) :
    Option Discovered :=
  discoverFrom W url (fetch (discoveryReq m url accept))

/-- 4 MUST (publisher): "Publishers MUST implement at least one of them" — the response to
the resource URL advertises hub and self through the Link headers or embedded links. -/
def PublisherAdvertises (W : WEnv) (url : String) (resp : Response) : Prop :=
  (fromLinks W.toEnv url (hubSelfLinks W resp)).isSome ∨
  ∃ m b, W.contentType resp.headers = some m ∧ resp.body = some b ∧ W.isFeedOrHtml m = true ∧
    (fromLinks W.toEnv url (W.embeddedLinks m b)).isSome

/-- 4 SHOULD (publisher): "at least one Link Header with rel=hub (a hub link header) as well as
exactly one Link Header with rel=self". -/
def PublisherLinkHeadersShould (W : WEnv) (resp : Response) : Prop :=
  ((W.links resp.headers).filter (fun lv => lv.rels.any (fun r => lower r = "hub"))).length ≥ 1 ∧
  ((W.links resp.headers).filter (fun lv => lv.rels.any (fun r => lower r = "self"))).length = 1

/-- 4.1 (informative): "it is important that the rel=self URL only offers a single
representation" — the self URL answers with one `Content-Type` whatever the `Accept`. -/
def SelfSingleRepresentation (W : WEnv) (fetch : Fetch) (self : String) : Prop :=
  ∀ a1 a2, W.contentType (fetch (discoveryReq .GET self a1)).headers =
           W.contentType (fetch (discoveryReq .GET self a2)).headers

/-! ## Section 5.1: the subscription request -/

/-- `hub.mode` of a subscription request. -/
inductive Mode where
  | subscribe | unsubscribe
  deriving DecidableEq, Repr

/-- "The literal string "subscribe" or "unsubscribe"". -/
def Mode.str : Mode → String
  | .subscribe => "subscribe" | .unsubscribe => "unsubscribe"

/-- The parameters of a subscription request (5.1). -/
structure SubRequest where
  /-- `hub.callback` REQUIRED. -/
  callback : Callback
  /-- `hub.mode` REQUIRED. -/
  mode : Mode
  /-- `hub.topic` REQUIRED. -/
  topic : Topic
  /-- `hub.lease_seconds` OPTIONAL, "a positive decimal integer". -/
  leaseSeconds : Option Nat := none
  /-- `hub.secret` OPTIONAL, "less than 200 bytes". -/
  secret : Option String := none
  /-- "Subscribers MAY also include additional HTTP request parameters". -/
  extra : List (String × String) := []
  deriving DecidableEq, Repr

/-- The decimal form of a natural number, with fuel (structural recursion so that the kernel
can evaluate it; fuel `n + 1` always suffices since every step divides by 10). -/
def natDigitsF : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | f + 1, n, acc =>
    if n < 10 then Char.ofNat (48 + n) :: acc
    else natDigitsF f (n / 10) (Char.ofNat (48 + n % 10) :: acc)

/-- The decimal string of a natural number. -/
def natStr (n : Nat) : String := String.ofList (natDigitsF (n + 1) n [])

example : natStr 3600 = "3600" ∧ natStr 0 = "0" := by decide +kernel

/-- Parse a decimal integer (digits only, at least one). -/
def parseDecimalL : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if '0' ≤ c ∧ c ≤ '9' then parseDecimalL cs (acc * 10 + (c.toNat - 48)) else none

/-- "given as a positive decimal integer". -/
def parsePositive (s : String) : Option Nat :=
  if s.toList.isEmpty then none
  else match parseDecimalL s.toList 0 with
    | some n => if n > 0 then some n else none
    | none => none

/-- The value of a parameter (first occurrence). -/
def param? (ps : List (String × String)) (n : String) : Option String :=
  (ps.find? (fun p => p.1 = n)).map (·.2)

/-- The parameter names this document defines for subscription requests. -/
def knownParams : List String :=
  ["hub.callback", "hub.mode", "hub.topic", "hub.lease_seconds", "hub.secret"]

/-- The form parameters of a subscription request. -/
def SubRequest.toParams (r : SubRequest) : List (String × String) :=
  [("hub.callback", r.callback), ("hub.mode", r.mode.str), ("hub.topic", r.topic)] ++
  (match r.leaseSeconds with | some n => [("hub.lease_seconds", natStr n)] | none => []) ++
  (match r.secret with | some s => [("hub.secret", s)] | none => []) ++ r.extra

/-- Why a subscription request is in error (5.1.2 "If a hub finds any errors in the
subscription request"). -/
inductive SubError where
  | missing (name : String)
  | badMode
  | badLease
  | secretTooLong
  deriving DecidableEq, Repr

/-- A hub's reading of the parameters.  "Hubs MUST ignore additional request parameters they
do not understand" (they go to `extra`, which the hub never uses).  `hub.lease_seconds` "MAY be
present for unsubscription requests and MUST be ignored by the hub in that case". -/
def parseSubRequest (ps : List (String × String)) : Except SubError SubRequest :=
  match param? ps "hub.callback", param? ps "hub.mode", param? ps "hub.topic" with
  | none, _, _ => .error (.missing "hub.callback")
  | _, none, _ => .error (.missing "hub.mode")
  | _, _, none => .error (.missing "hub.topic")
  | some cb, some md, some tp =>
    let mode? : Option Mode :=
      if md = "subscribe" then some .subscribe else if md = "unsubscribe" then some .unsubscribe
      else none
    match mode? with
    | none => .error .badMode
    | some mode =>
      let lease : Except SubError (Option Nat) :=
        match mode, param? ps "hub.lease_seconds" with
        | .unsubscribe, _ => .ok none
        | .subscribe, none => .ok none
        | .subscribe, some v => match parsePositive v with
          | some n => .ok (some n)
          | none => .error .badLease
      match lease with
      | .error e => .error e
      | .ok l =>
        match param? ps "hub.secret" with
        | some s =>
          if s.utf8ByteSize < 200 then
            .ok ⟨cb, mode, tp, l, some s, ps.filter (fun p => p.1 ∉ knownParams)⟩
          else .error .secretTooLong
        | none => .ok ⟨cb, mode, tp, l, none, ps.filter (fun p => p.1 ∉ knownParams)⟩

/-- 5.1: the HTTP request a subscriber sends: "making an HTTPS or HTTP POST request to the hub
URL ... MUST have a Content-Type header of application/x-www-form-urlencoded ... MUST use
UTF-8 ... MUST use the following parameters in its body". -/
def subscriptionHttpRequest (W : WEnv) (hub : String) (r : SubRequest) : Request :=
  { method := .POST, url := hub, headers := [("Content-Type", formUrlencoded)],
    body := some (W.formEncode r.toParams) }

/-- 5.1 MUST (subscriber): the request's form. -/
def SubscriptionRequestWF (W : WEnv) (hub : String) (req : Request) : Prop :=
  req.method = .POST ∧ req.url = hub ∧
  (∃ m, W.contentType req.headers = some m ∧ m.essence = formUrlencoded ∧
     (m.param? "charset" = none ∨ (m.param? "charset").map lower = some "utf-8")) ∧
  ∃ b r, req.body = some b ∧ parseSubRequest (W.formDecode b) = .ok r

/-- 5.1 MUST: "Note that this MUST be the "self" URL found during the discovery step".
5.1.1 MUST: "The topic URL MUST be the one advertised by the publisher in a Self Link Header
during the discovery phase." -/
def TopicIsSelf (d : Discovered) (r : SubRequest) : Prop := r.topic = d.self

/-- 5.1 SHOULD: "This parameter [hub.secret] SHOULD only be specified when the request was
made over HTTPS". -/
def SecretOverHttps (W : WEnv) (hub : String) (r : SubRequest) : Prop :=
  r.secret.isSome = true → W.isHttps hub = true

/-- 5.1 MUST: "This parameter MUST be less than 200 bytes in length." -/
def SecretShort (r : SubRequest) : Prop := ∀ s, r.secret = some s → s.utf8ByteSize < 200

/-- 5.1.1 SHOULD: "The callback URL SHOULD be an unguessable unique URL and SHOULD use HTTPS";
"SHOULD be unique (not re-used for multiple hubs) and changed when subscriptions are renewed".
Only the HTTPS part has formal content. -/
def CallbackHttps (W : WEnv) (r : SubRequest) : Prop := W.isHttps r.callback = true

/-! ## 5.1.1 Query strings of callback URLs -/

/-- 5.1.1: "Hubs MUST preserve the query string during subscription verification by appending
new parameters to the end of the list using the & (ampersand) character to join." -/
def appendQuery (W : WEnv) (url : String) (ps : List (String × String)) : String :=
  url ++ (if url.toList.contains '?' then "&" else "?") ++ W.formEncode ps

/-! ## 5.2 Subscription validation (denial) -/

/-- 5.2: the denial request: "sending an HTTP GET request to the subscriber's callback URL ...
query string arguments appended: hub.mode REQUIRED "denied", hub.topic REQUIRED, hub.reason
OPTIONAL". -/
def denialRequest (W : WEnv) (r : SubRequest) (reason : Option String) : Request :=
  { method := .GET,
    url := appendQuery W r.callback
      ([("hub.mode", "denied"), ("hub.topic", r.topic)] ++
       (match reason with | some x => [("hub.reason", x)] | none => [])) }

/-! ## 5.3 Verification of intent -/

/-- 5.3 `hub.challenge`: "This random string MUST only consist of characters in the set
[#x2B] | [#2D-#x39] | [#x3D] | [#41-#x5A] | [#x5F] | [#x61-#x7A]" (read with `#x` on every
bound, Observation 14). -/
def challengeChar (c : Char) : Bool :=
  c.toNat = 0x2B || (0x2D ≤ c.toNat && c.toNat ≤ 0x39) || c.toNat = 0x3D ||
  (0x41 ≤ c.toNat && c.toNat ≤ 0x5A) || c.toNat = 0x5F || (0x61 ≤ c.toNat && c.toNat ≤ 0x7A)

/-- A valid challenge string. -/
def validChallenge (s : String) : Bool := s.toList.all challengeChar

/-- 5.3: the verification request: GET to the callback with `hub.mode`, `hub.topic`,
`hub.challenge`, and `hub.lease_seconds` ("Hubs MUST supply this parameter when hub.mode is set
to "subscribe""). -/
def verificationParams (r : SubRequest) (challenge : String) (lease : Nat) :
    List (String × String) :=
  [("hub.mode", r.mode.str), ("hub.topic", r.topic), ("hub.challenge", challenge)] ++
  (if r.mode = .subscribe then [("hub.lease_seconds", natStr lease)] else [])

/-- The verification request. -/
def verificationRequest (W : WEnv) (r : SubRequest) (challenge : String) (lease : Nat) :
    Request :=
  { method := .GET, url := appendQuery W r.callback (verificationParams r challenge lease) }

/-- 5.3.1 (hub): "The hub MUST consider other server response codes (3xx, 4xx, 5xx) to mean
that the verification request has failed.  If the subscriber returns an HTTP success (2xx) but
the content body does not match the hub.challenge parameter, the hub MUST also consider
verification to have failed." -/
def verified (challenge : String) (resp : Response) : Bool :=
  is2xx resp.status && resp.body == some challenge

/-! ## 7 Content distribution: the request -/

/-- 7: the `Link` header value of a content distribution request: hub link(s) and the self
link, combined in one header ("The Hub SHOULD combine these headers into a single Link
Header"). -/
def distributionLink (hubs : List String) (topic : Topic) : String :=
  joinWith ", " (hubs.map (fun h => "<" ++ h ++ ">; rel=\"hub\"") ++ ["<" ++ topic ++ ">; rel=\"self\""])

/-- 7.1: "The X-Hub-Signature header's value MUST be in the form method=signature where method
is one of the recognized algorithm names and signature is the hexadecimal representation of
the signature." -/
def signatureValue (W : WEnv) (a : Alg) (secret body : String) : String :=
  a.name ++ "=" ++ W.hmac a secret body

/-- Split an `X-Hub-Signature` value into method and signature. -/
def parseSignature (v : String) : Option (Alg × String) :=
  match splitFirst '=' v.toList with
  | (m, some s) => (Alg.ofName (String.ofList m)).map (fun a => (a, String.ofList s))
  | _ => none

/-- The content distribution request (7, 7.1). -/
def distributionRequest (W : WEnv) (a : Alg) (hubs : List String) (s : Subscription)
    (selfUrl : Topic) (c : Content) : Request :=
  { method := .POST, url := s.callback,
    headers := [("Content-Type", c.contentType), ("Link", distributionLink hubs selfUrl)] ++
      (match s.secret with
       | some k => [("X-Hub-Signature", signatureValue W a k c.body)]
       | none => []),
    body := some c.body }

end WebSub
end Owl2Verify.SemWeb.Full.Ldn
