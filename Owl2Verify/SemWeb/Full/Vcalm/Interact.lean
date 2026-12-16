import Owl2Verify.SemWeb.Full.Vcalm.Workflow
/-!
# VCALM v1.0: initiating interactions (3.7) and status list management (appendix E)

* 3.7.1 interaction URLs (`iuv=1`, HTTPS, opaque, short); 3.7.2 interaction QR codes (length
  limits; the QR symbology is a parameter); 3.7.3 the `interaction:` / `web+interaction:`
  scheme grammar; 3.7.4 the protocols response (JSON for `Accept: application/json`, HTML
  otherwise) and the table of interaction protocols; 3.7.5 `inviteRequest`; 3.7.6 `vcapi`.
* 3.6.4 exchange protocols (same `protocols` object).
* E.1 to E.3 a reference status service with the `indexAllocator` rule ("subsequent status
  updates that depend on that allocation state MUST reuse the same indexAllocator value
  unless the implementation can unambiguously infer a single default allocator").

The URL Standard parser is a parameter (`UrlEnv`).
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-! ## 3.7.1 Interaction URL format -/

/-- The parts of a parsed URL (URL Standard) the document needs; parsing is delegated. -/
structure ParsedUrl where
  scheme : String
  host : String
  path : String
  /-- the query as name/value pairs (application/x-www-form-urlencoded parsing, delegated) -/
  query : List (String × String)

/-- The URL Standard as a parameter: `parse` returns `none` for an invalid URL string. -/
structure UrlEnv where
  parse : String → Option ParsedUrl

/-- 3.7.1: "The format of the interaction URL MUST conform to the syntax for the URL Standard
and contain an iuv query parameter encoding the interaction URL version number, which MUST be 1
when using this version of this API." -/
def InteractionUrlMust (u : UrlEnv) (s : String) : Prop :=
  ∃ p, u.parse s = some p ∧ lookupKV p.query "iuv" = some "1"

/-- 3.7.1: "The interaction URL SHOULD be an HTTPS URL that contains an interaction-specific
identifier" (the identifier is a property of the deployment, not checkable from the string). -/
def InteractionUrlShould (u : UrlEnv) (s : String) : Prop :=
  ∃ p, u.parse s = some p ∧ p.scheme = "https"

/-- 3.7.1: "Implementers SHOULD NOT put information that can be expressed in the response to a
GET request for an interaction URL ... into the query parameters" (read: no query parameter
other than `iuv`; Observation: what "can be expressed" is not decidable from the URL). -/
def InteractionQueryShould (u : UrlEnv) (s : String) : Prop :=
  ∀ p, u.parse s = some p → p.query.all (fun kv => kv.1 == "iuv") = true

/-- A small reference URL parser for the checks below: `scheme://host/path?query` with `&`
separated `name=value` pairs, no percent-decoding (simplified; not used by general theorems). -/
def refParseUrl (s : String) : Option ParsedUrl :=
  match splitFirst ':' s.toList with
  | (sch, some rest) =>
    if sch.isEmpty || !sch.all (fun c => isAlnumC c || c == '+' || c == '-' || c == '.') then none else
    match rest with
    | '/' :: '/' :: r =>
      let (beforeQ, q) := splitFirst '?' r
      let (host, path) := splitFirst '/' beforeQ
      if host.isEmpty then none else
      some { scheme := String.ofList sch, host := String.ofList host
             path := "/" ++ String.ofList (path.getD [])
             query := match q with
               | none => []
               | some qs => (splitL '&' qs).map (fun kv => match splitFirst '=' kv with
                   | (k, some v) => (String.ofList k, String.ofList v)
                   | (k, none) => (String.ofList k, "")) }
    | _ => none
  | _ => none

def refUrlEnv : UrlEnv := ⟨refParseUrl⟩

/-! ## 3.7.2 Interaction QR code format -/

/-- 3.7.2: "An interaction QR Code MUST be an interaction URL expressed as a QR code according to
ISO18004:2024.  ... the length of the interaction URL SHOULD be as short as possible, SHOULD NOT
exceed 400 alphanumeric characters, and MUST NOT exceed 4,296 alphanumeric characters."  The QR
encoder / decoder is a parameter (`decodeQr`). -/
def QrMust (u : UrlEnv) (decodeQr : List Bool → Option String) (code : List Bool) : Prop :=
  ∃ s, decodeQr code = some s ∧ InteractionUrlMust u s ∧ s.length ≤ 4296

def QrShould (s : String) : Prop := s.length ≤ 400

/-- 3.7.4 "Interactions URL lives on Coordinators, not Workflow Services" is a note
(non-normative); recorded as a predicate on origins for completeness. -/
def HostedOnCoordinator (coordinatorHost : String) (p : ParsedUrl) : Prop := p.host = coordinatorHost

/-! ## 3.7.3 Interaction scheme format -/

/-- 3.7.3: `scheme = ("interaction:" / "web+interaction:") interaction-url`,
`interaction-url = URL`. -/
def parseInteractionScheme (u : UrlEnv) (s : String) : Option String :=
  let rest :=
    if startsWith s "interaction:" then some (String.ofList (s.toList.drop 12))
    else if startsWith s "web+interaction:" then some (String.ofList (s.toList.drop 16))
    else none
  rest.bind (fun r => (u.parse r).map (fun _ => r))

/-- 3.7.3: "The interaction-url is any URL that conforms to the URL Standard and where retrieving
the resource at the URL results in an interaction protocols response" (the second half is a
property of the server, `servesProtocols`). -/
def InteractionSchemeMust (u : UrlEnv) (servesProtocols : String → Prop) (s : String) : Prop :=
  ∃ r, parseInteractionScheme u s = some r ∧ servesProtocols r

/-! ## 3.7.4 Interaction protocols response; 3.6.4 exchange protocols -/

/-- The table of interaction protocols of 3.7.4 (identifier, deprecated?). -/
def interactionProtocols : List (String × Bool) :=
  [ ("interact", false), ("inviteRequest", false), ("vcapi", false), ("didcomm", false)
  , ("oid4vci-1.0", false), ("oid4vp-1.0", false), ("OID4VCI", true), ("OID4VP", true) ]

/-- 3.7.4: "a single JSON object containing a protocols map MUST be returned where each key is a
protocol identifier and each value is a URL that can be used to initiate the interaction".
Identifiers are open-ended (the table lists those "supported today"). -/
def protocolsResponseOk (isUrl : String → Bool) (j : Json) : Bool :=
  match j.get? "protocols" with
  | some (.obj kvs) => kvs.all (fun p => match p.2 with | .str v => isUrl v | _ => false)
  | _ => false

/-- What the coordinator answers when the interaction URL is fetched. -/
inductive InteractionAnswer
  | json (body : Json)
  /-- "a text/html document ... with directions instructing a human being to use specific
  software that understands how to process interaction URLs" -/
  | html (directions : String)

/-- 3.7.4 reference handler: JSON for `Accept: application/json`; "When the interaction URL is
fetched using any unrecognized Accept header value, a text/html document MUST be returned". -/
def answerInteraction (protocols : List (String × String)) (accept : String) : InteractionAnswer :=
  if accept == "application/json" then
    .json (.obj [("protocols", .obj (protocols.map (fun p => (p.1, .str p.2))))])
  else .html "Open this link with software that understands interaction URLs."

def InteractionAnswerMust (ans : String → InteractionAnswer) (isUrl : String → Bool) : Prop :=
  (∃ b, ans "application/json" = .json b ∧ protocolsResponseOk isUrl b = true) ∧
  ∀ a, a ≠ "application/json" → ∃ d, ans a = .html d

theorem answerInteraction_must (protocols : List (String × String)) (isUrl : String → Bool)
    (hp : protocols.all (fun p => isUrl p.2) = true) :
    InteractionAnswerMust (answerInteraction protocols) isUrl := by
  constructor
  · refine ⟨_, rfl, ?_⟩
    simpa [answerInteraction, protocolsResponseOk, Json.get?, lookupKV, List.all_map,
      Function.comp_def] using hp
  · intro a ha
    have : (a == "application/json") = false := by simp [ha]
    refine ⟨"Open this link with software that understands interaction URLs.", ?_⟩
    simp [answerInteraction, this]

/-- 3.7.4 / 3.6.4: "Implementers are advised to use the versioned variant" (`oid4vci-1.0`,
`oid4vp-1.0`); the unversioned `OID4VCI` / `OID4VP` are deprecated. -/
def usesOnlyCurrent (j : Json) : Bool :=
  match j.get? "protocols" with
  | some ps => ps.keys.all (fun k => (lookupKV interactionProtocols k) != some true)
  | none => true

/-! ## 3.7.5 inviteRequest, 3.7.6 vcapi -/

/-- 3.7.5: "the local system sends data using an HTTP POST to instruct the remote system where to
send the individual" (`url`, `purpose`, `referenceId`); "this specification does not state any
requirements as to how the "url" field is formatted, but does recommend that an implementer ...
make use of a unique ID". -/
def inviteResponseOk (j : Json) : Bool := inviteResponseS.ok j && (j.str? "url").isSome

/-- 3.7.6: "The vcapi interaction protocol is used to initiate a specific exchange as described in
Section 3.6.6"; the `vcapi` value "should be the fully-qualified URL used as the ID for the
exchange".  A vcapi request body is an exchange message (3.6.6). -/
def vcapiRequestOk (j : Json) : Bool := exchangeRequestS.ok j

/-- 3.6.5 (Digital Credentials integration): "the browser MUST fetch the interaction URL, retrieve
the supported protocols, and perform an HTTP GET on the vcapi URL concatenated with /request." -/
def dcRequestUrl (protocolsBody : Json) : Option String :=
  ((protocolsBody.get? "protocols").bind (fun p => p.str? "vcapi")).map (· ++ "/request")

/-! ## Appendix E: status list management -/

/-- A status list the service manages. -/
structure StatusList where
  id : String
  statusPurpose : String
  indexAllocator : Option String
  /-- the status bits set so far (index, value) -/
  entries : List (String × Bool)

/-- The status service state. -/
structure StatusService where
  lists : List StatusList
  /-- whether the implementation "can unambiguously infer a single default allocator" -/
  singleDefaultAllocator : Bool

/-- E.1 reference handler (the list credential itself is produced by the parameter
`mkListCredential`, e.g. a Bitstring Status List credential). -/
def createStatusList (mkListCredential : StatusList → Json) (freshId : String) (st : StatusService)
    (req : Json) : Nat × Json × StatusService :=
  if !createStatusListRequestS.ok req then (400, Json.empty, st) else
  match req.str? "statusPurpose" with
  | none => (400, Json.empty, st)
  | some purpose =>
    let l : StatusList := ⟨(req.str? "id").getD freshId, purpose, req.str? "indexAllocator", []⟩
    (201, .obj [("verifiableCredential", mkListCredential l), ("id", .str l.id)],
      { st with lists := st.lists ++ [l] })

/-- E.2 reference handler. -/
def getStatusList (mkListCredential : StatusList → Json) (st : StatusService) (id : String) : Nat × Json :=
  match st.lists.find? (fun l => l.id == id) with
  | some l => (200, mkListCredential l)
  | none => (404, Json.empty)

/-- E.1 / E.3: the allocator a status update must carry for a list. -/
def allocatorOk (st : StatusService) (l : StatusList) (supplied : Option String) : Bool :=
  match l.indexAllocator with
  | none => true
  | some a => supplied == some a || (supplied.isNone && st.singleDefaultAllocator)

/-- E.3 reference handler: 400 for an invalid request or an allocator that does not match, 404
when the list is unknown, 200 otherwise. -/
def updateStatus (st : StatusService) (req : Json) : Nat × StatusService :=
  if !updateStatusRequestS.ok req then (400, st) else
  let cs := (req.get? "credentialStatus").getD Json.empty
  match cs.str? "statusListCredential", cs.str? "statusListIndex", req.bool? "status" with
  | some lid, some idx, some b =>
    match st.lists.find? (fun l => l.id == lid) with
    | none => (404, st)
    | some l =>
      if !allocatorOk st l (req.str? "indexAllocator") then (400, st) else
      (200, { st with lists := st.lists.map (fun l' =>
        if l'.id == lid then { l' with entries := (idx, b) :: l'.entries.filter (·.1 != idx) } else l') })
  | _, _, _ => (400, st)

/-- E.1: "If an indexAllocator is supplied at list creation ..., subsequent status updates that
depend on that allocation state MUST reuse the same indexAllocator value unless the
implementation can unambiguously infer a single default allocator."  The reference service
accepts an update of such a list only with the same value, or with none when a single default
allocator can be inferred. -/
theorem updateStatus_allocator (st : StatusService) (req : Json) (lid : String) (l : StatusList)
    (hl : st.lists.find? (fun l => l.id == lid) = some l) (a : String) (ha : l.indexAllocator = some a)
    (hcs : ((req.get? "credentialStatus").getD Json.empty).str? "statusListCredential" = some lid)
    (h : (updateStatus st req).1 = 200) :
    req.str? "indexAllocator" = some a ∨ (req.str? "indexAllocator" = none ∧ st.singleDefaultAllocator = true) := by
  unfold updateStatus at h
  split at h
  · simp at h
  · simp only [hcs] at h
    split at h
    · rename_i _ _ _ lid' idx b h1 _ _
      cases h1
      simp only [hl] at h
      split at h
      · simp at h
      · rename_i hok
        simp only [allocatorOk, ha, Bool.not_eq_true'] at hok
        cases hs : req.str? "indexAllocator" with
        | none => simp [hs] at hok; right; exact ⟨rfl, hok⟩
        | some v =>
          simp [hs] at hok
          left; rw [hok]
    · simp at h

/-! ## 3.6 custom properties; I.1 URI scheme registrations -/

/-- 3.6: the members of an exchange message the protocol defines. -/
def knownExchangeMembers : List String :=
  ["verifiablePresentationRequest", "verifiablePresentation", "exchangeVerifiablePresentation",
   "redirectUrl", "done", "referenceId"]

/-- The members of a message body that an implementation does not recognise. -/
def unrecognisedMembers (recognised : List String) (msg : Json) : List String :=
  match msg with
  | .obj kvs => (kvs.map (fun kv => kv.1)).filter (fun k => !recognised.contains k)
  | _ => []

/-- 3.6: "Custom properties and values might also be included, but are expected to trigger errors
in implementations that do not recognize them."  A service that recognises exactly `recognised`
answers 400 to a message with any other member and otherwise behaves as `participate`. -/
def participateStrict (recognised : List String) (env : EngineEnv) (w : Workflow) (now : Nat)
    (x : Exchange) (msg : Json) : PostResult :=
  if (unrecognisedMembers recognised msg).isEmpty then participate env w now x msg
  else ⟨400, problemJson "UNRECOGNISED_PROPERTY", x, []⟩

/-- The expectation of 3.6, as a property of a handler: a message with an unrecognised member
is answered with an error (status 400) and the exchange state is unchanged. -/
def CustomPropertiesError (recognised : List String) (h : Json → PostResult) (x : Exchange) : Prop :=
  ∀ msg, (unrecognisedMembers recognised msg).isEmpty = false →
    (h msg).code = 400 ∧ (h msg).exchange = x

theorem participateStrict_customPropertiesError (recognised : List String) (env : EngineEnv)
    (w : Workflow) (now : Nat) (x : Exchange) :
    CustomPropertiesError recognised (participateStrict recognised env w now x) x := by
  intro msg h
  simp [participateStrict, h]

example : (unrecognisedMembers knownExchangeMembers
    (.obj [("done", .bool true), ("x-custom", .num 1)])) = ["x-custom"] := by decide +kernel

/-- I.1 "URI Scheme Registration": the template fields of the two registrations. -/
structure SchemeRegistration where
  schemeName : String
  status : String
  usedBy : String
  contact : String
  changeController : String
  references : List String

def schemeRegistrations : List SchemeRegistration :=
  [ { schemeName := "interaction", status := "Provisional"
      usedBy := "VCALM v1.0, Section 3.7 Initiating Interactions"
      contact := "W3C Verifiable Credentials Working Group"
      changeController := "W3C Verifiable Credentials Working Group"
      references := ["VCALM v1.0"] }
  , { schemeName := "web+interaction", status := "Provisional"
      usedBy := "VCALM v1.0, Section 3.7 Initiating Interactions"
      contact := "W3C Verifiable Credentials Working Group"
      changeController := "W3C Verifiable Credentials Working Group"
      references := ["VCALM v1.0"] } ]

theorem schemeRegistrations_names :
    schemeRegistrations.map (·.schemeName) = ["interaction", "web+interaction"] := by decide +kernel

theorem schemeRegistrations_provisional : schemeRegistrations.all (·.status == "Provisional") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Vcalm
