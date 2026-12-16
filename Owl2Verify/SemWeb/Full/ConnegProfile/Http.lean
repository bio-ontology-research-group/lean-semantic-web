import Owl2Verify.SemWeb.Full.ConnegProfile.Model
/-!
  Owl2Verify.SemWeb.Full.ConnegProfile.Http

  Content Negotiation by Profile (W3C Working Draft 20 November 2026), sections 8.1, 8.2, 9 and
  Appendix A.1.1 / A.2:

  * 8.1 / A.2: the four functional profiles of the document (`cnpr:http`, `cnpr:qsa`,
    `cnpr:qsa-alt`, `cnpr:rrd`) and their Profiles Vocabulary hierarchy.
  * HTTP as an explicit parameter model: requests and responses are records; the `Link` header
    is a list of parsed link values (the RFC 8288 grammar itself is delegated: the examples'
    `Link` headers are transcribed into this form by hand), `Accept` is a parsed list.  A
    reference parser for `Accept-Profile` (8.2.2: angle brackets, commas, q-values) works on
    character lists.
  * 8.2: profile dominance in negotiation, the `Link: rel="profile"` duties, list profiles
    (8.2.1, Figure 3 mapping to the Alternate Representations Data Model), token mappings
    (8.2.1.2), get resource by profile (8.2.2), the HEAD rule of 7.3.2, and the HTTP functional
    profile as an instance of `FunctionalProfile`.
  * 9.1: the `token` link attribute.
  * A.1.1: requirements R.1.1.a to R.1.2.d as named propositions.
-/

namespace Owl2Verify.SemWeb.Full.ConnegProfile

/-! ## 8.1 Functional Profiles of this specification (and A.2) -/

/-- 8.1 "The namespace prefix for them is: cnpr → http://www.w3.org/ns/dx/connegp/profile/". -/
def cnprNs : URI := "http://www.w3.org/ns/dx/connegp/profile/"
/-- 8.1 Figure 2 `cnpr:http`, "HTTP Headers Functional Profile". -/
def cnprHttp : URI := cnprNs ++ "http"
/-- 8.1 Figure 2 `cnpr:qsa`, "QSA Functional Profile". -/
def cnprQsa : URI := cnprNs ++ "qsa"
/-- 8.1 Figure 2 `cnpr:qsa-alt`, "QSA Alternate Keywords Functional Profile". -/
def cnprQsaAlt : URI := cnprNs ++ "qsa-alt"
/-- 8.1 Figure 2 `cnpr:rrd`, "Resource Representation Description". -/
def cnprRrd : URI := cnprNs ++ "rrd"
/-- A.2 Code Listing 1: the URI given to this specification there (Observation 12: it is not
the document's own URI). -/
def connegSpecUri : URI := "https://www.w3.org/TR/dx-connegp/"

/-- A.2 Code Listing 1: the specification (`dcterms:Standard`, a functional specification) and its
four profiles; `cnpr:qsa prof:isProfileOf cnpr:qsa-alt`, the others profile the specification. -/
def cnprRegistry : Registry :=
  [ ⟨connegSpecUri, .functional, []⟩,
    ⟨cnprHttp, .functional, [connegSpecUri]⟩,
    ⟨cnprQsa, .functional, [cnprQsaAlt]⟩,
    ⟨cnprQsaAlt, .functional, [connegSpecUri]⟩,
    ⟨cnprRrd, .functional, [connegSpecUri]⟩ ]

/-- A.2 Code Listing 1: the annotations of one described resource (`rdfs:label`,
`rdfs:comment`, `skos:scopeNote`). -/
structure Annotation where
  uri : URI
  label : String
  comment : Option String
  scopeNote : Option String
  deriving DecidableEq, Repr

/-- A.2 Code Listing 1: the labels, comments and scope notes of the specification and its four
profiles, as written there (the section numbers in the comments are those of the listing, see
Observation 12). -/
def cnprAnnotations : List Annotation :=
  [ { uri := connegSpecUri, label := "Content Negotiation by Profile",
      comment := some "W3C Recommendation (a standard) for Content Negotiation by Profile",
      scopeNote := none },
    { uri := cnprHttp, label := "HTTP Headers Functional Profile",
      comment := some "For conformance with the functional profile of Content Negotiation by Profile presented in § 7.2 Hypertext Transfer Protocol Headers.",
      scopeNote := some "To be used if a resource conforms to the HTTP Headers functional profile" },
    { uri := cnprQsa, label := "QSA Functional Profile",
      comment := some "For conformance with the functional profile of Content Negotiation by Profile presented in § 7.3 URL Query String Arguments.",
      scopeNote := some "To be used if a resource conforms to the QSA Functional Profile using the Query String Arguments _profile and _mediatype as per the recommendations in § 7.3 URL Query String Arguments." },
    { uri := cnprQsaAlt, label := "QSA Alternate Keywords Functional Profile",
      comment := some "For conformance with the functional profile of Content Negotiation by Profile presented in § 7.3 URL Query String Arguments.",
      scopeNote := some "To be used if a resource conforms to the QSA Functional Profile but uses alternate keywords for the Query String Arguments _profile and _mediatype, as allowed by the recommendations in § 7.3 URL Query String Arguments." },
    { uri := cnprRrd, label := "Resource Representation Description Profile",
      comment := some "For conformance with Content Negotiation by Profile § 6.3.2 get resource by profile.",
      scopeNote := some "To be used if a resource representation is able to indicate which profile(s) it conforms to, in its appropriate functional profile, as per the abstract specification in § 6.3.2 get resource by profile." } ]

/-- The annotated resources are exactly the resources of the registry. -/
theorem cnprAnnotations_registry :
    cnprAnnotations.map (·.uri) = cnprRegistry.map (·.id) := by decide +kernel

/-- 8.1 "The /profile/ path segment indicates a register of profile objects which currently
contains just the 4 instances above from Figure 2." -/
def cnprRegister : List URI := [cnprHttp, cnprQsa, cnprQsaAlt, cnprRrd]

theorem cnpr_register_four : cnprRegister.length = 4 ∧ cnprRegister.Nodup := by decide

/-- A.2: all four are functional profiles, the hierarchy is coherent, and the QSA Functional
Profile profiles the specification through the QSA Alternate Keywords Functional Profile. -/
theorem cnpr_hierarchy :
    cnprRegister.all (fun u => match cnprRegistry.lookup u with
      | some s => cnprRegistry.isFunctionalProfile s | none => false) = true ∧
    cnprRegistry.kindsCoherent = true ∧
    dist cnprRegistry cnprQsa connegSpecUri = some 2 ∧
    dist cnprRegistry cnprQsa cnprQsaAlt = some 1 ∧
    dist cnprRegistry cnprQsaAlt cnprQsa = none := by
  decide +kernel

/-! ## HTTP messages (parameter model) -/

/-- HTTP methods used by the document (RFC 9110 9); others by name. -/
inductive Method where
  | GET | HEAD | POST | PUT
  | other (name : String)
  deriving DecidableEq, Repr

/-- A link value of an RFC 8288 `Link` header: target, relation type, and the other target
attributes (`type`, `formats`, `profile`, `token`, `anchor`, ...) with unquoted values (an `anchor`
without its angle brackets). -/
structure LinkValue where
  target : URI
  rel : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- The value of a target attribute. -/
def LinkValue.param (l : LinkValue) (k : String) : Option String :=
  (l.params.find? (·.1 == k)).map (·.2)

/-- An HTTP request.  `accept` is the parsed `Accept` header (media range, q-value in thousandths;
RFC 9110 12.5.1 is delegated), `acceptProfile` the parsed `Accept-Profile` fields concatenated in
order (8.2.2 "or be in separate Accept-Profile headers"), `links` the request's `Link` header. -/
structure HttpRequest where
  method : Method
  target : URI
  accept : List (String × Nat) := []
  acceptProfile : List (ProfileId × Nat) := []
  links : List LinkValue := []
  deriving DecidableEq, Repr

/-- An HTTP response; `otherHeaders` keeps any other header field by name. -/
structure HttpResponse where
  status : Nat
  contentType : Option String := none
  contentLocation : Option URI := none
  location : Option URI := none
  links : List LinkValue := []
  otherHeaders : List (String × String) := []
  body : Option String := none
  deriving DecidableEq, Repr

/-- `Link` targets with `rel="profile"`: the profiles a response (or request) indicates. -/
def profileLinks (links : List LinkValue) : List URI :=
  (links.filter (·.rel == "profile")).map (·.target)

/-- Links describing representations (8.2.1: `rel="canonical"` and `rel="alternate"`). -/
def isRepLink (l : LinkValue) : Bool := l.rel == "canonical" || l.rel == "alternate"

/-! ## 8.2.2 / A.1.1: the `Accept-Profile` header (reference parser) -/

/-- RFC 9110 5.6.2 `tchar`. -/
def isTchar (c : Char) : Bool :=
  c.isAlphanum || memC c "!#$%&'*+-.^_`|~".toList

/-- RFC 9110 5.6.2 `token = 1*tchar`. -/
def isTokenL (l : List Char) : Bool := !l.isEmpty && l.all isTchar

/-- Value of one decimal digit. -/
def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Up to three fractional digits as thousandths. -/
def fracThousandths : List Char → Option Nat
  | [] => some 0
  | [a] => (digitVal a).map (· * 100)
  | [a, b] => do let x ← digitVal a; let y ← digitVal b; pure (x * 100 + y * 10)
  | [a, b, c] => do
    let x ← digitVal a; let y ← digitVal b; let z ← digitVal c; pure (x * 100 + y * 10 + z)
  | _ => none

/-- RFC 9110 12.4.2 `qvalue = ( "0" [ "." 0*3DIGIT ] ) / ( "1" [ "." 0*3("0") ] )`, in
thousandths. -/
def parseQ : List Char → Option Nat
  | ['0'] => some 0
  | ['1'] => some 1000
  | '0' :: '.' :: ds => fracThousandths ds
  | '1' :: '.' :: ds => if ds.length ≤ 3 ∧ ds.all (· == '0') then some 1000 else none
  | _ => none

/-- The q parameter among `;`-separated parameters (default 1, RFC 9110 12.4.2); other
parameters are ignored. -/
def qOfParams : List (List Char) → Option Nat
  | [] => some 1000
  | p :: ps =>
    match trimL p with
    | 'q' :: '=' :: v => parseQ (trimL v)
    | 'Q' :: '=' :: v => parseQ (trimL v)
    | _ => qOfParams ps

/-- One element of `Accept-Profile`: `<URI>` or a token (8.2.1.2 allows tokens), then parameters.
8.2.2 "URIs, both in Requests and Responses, MUST be enclosed in angled brackets": an unbracketed
element that is not an RFC 9110 token (a URI contains `:`, which is not a `tchar`) is rejected. -/
def parseProfileElem (l : List Char) : Option (ProfileId × Nat) :=
  match splitOutside ';' false (trimL l) with
  | [] => none
  | idPart :: params =>
    let idt := trimL idPart
    let pid : Option ProfileId :=
      match idt with
      | '<' :: _ => (unangle idt).map (fun u => .uri (String.ofList u))
      | _ => if isTokenL idt then some (.token (String.ofList idt)) else none
    match pid, qOfParams params with
    | some i, some q => some (i, q)
    | _, _ => none

/-- 8.2.2 / R.1.2.c "A range of acceptable profile URIs MAY be supplied, and if they are, they MUST
be delimited by a comma": one `Accept-Profile` field value (empty list elements are skipped, as
RFC 9110 5.6.1 allows). -/
def parseAcceptProfile (s : String) : Option (List (ProfileId × Nat)) :=
  ((splitOutside ',' false s.toList).filter (fun e => !(trimL e).isEmpty)).mapM parseProfileElem

/-- R.1.2.c "... or be in separate Accept-Profile headers": several fields, concatenated. -/
def parseAcceptProfileFields : List String → Option (List (ProfileId × Nat))
  | [] => some []
  | f :: fs => do
    let a ← parseAcceptProfile f
    let b ← parseAcceptProfileFields fs
    pure (a ++ b)

/-- Insert before the first element whose q is not higher (stable for a list processed from the
front). -/
def insertByQ {α : Type} (x : α × Nat) : List (α × Nat) → List (α × Nat)
  | [] => [x]
  | y :: ys => if y.2 ≤ x.2 then x :: y :: ys else y :: insertByQ x ys

/-- Order by q-value, highest first, keeping the client's order among equal q-values. -/
def sortByQ {α : Type} : List (α × Nat) → List (α × Nat)
  | [] => []
  | x :: xs => insertByQ x (sortByQ xs)

/-- 8.2.2 "Preferences MAY be indicated by the Client using quality indicators (q-values) as an
ordering mechanism": the client's profiles in order of preference.  q = 0 means "not acceptable"
(RFC 9110 12.4.2) and is dropped. -/
def profilePrefs (ap : List (ProfileId × Nat)) : List ProfileId :=
  (sortByQ (ap.filter (·.2 != 0))).map (·.1)

theorem sortByQ_const {α : Type} (l : List α) (q : Nat) :
    sortByQ (l.map (·, q)) = l.map (·, q) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sortByQ, ih]
    cases xs with
    | nil => rfl
    | cons y ys => simp [insertByQ]

/-- A preference list sent with equal q-values is read back in the same order. -/
theorem profilePrefs_const (l : List ProfileId) :
    profilePrefs (l.map (·, 1000)) = l := by
  unfold profilePrefs
  have : (l.map (·, 1000)).filter (fun x : ProfileId × Nat => x.2 != 0) = l.map (·, 1000) := by
    rw [List.filter_eq_self]; intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; rfl
  rw [this, sortByQ_const, List.map_map]
  clear this
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Function.comp, ih]

/-! ## 8.2: negotiation with the profile dimension -/

/-- The best q-value of a listed profile the representation conforms to (0: none). -/
def profileScore (r : Registry) (prefs : List (URI × Nat)) (rep : Representation) : Nat :=
  prefs.foldr (fun pq acc => if rep.conformsTrans r pq.1 then Nat.max pq.2 acc else acc) 0

/-- The q-value of the representation's media type (RFC 9110 12.5.1, simplified: exact match only;
an empty `Accept` accepts everything with q = 1). -/
def mediaScore (accept : List (String × Nat)) (rep : Representation) : Nat :=
  if accept.isEmpty then 1000
  else match rep.format with
    | some f => match accept.find? (·.1 == f) with
      | some (_, q) => q
      | none => 0
    | none => 0

/-- Ranking for `bestOf` (smaller is better).  8.2 "if the User Agent sends an Accept-Profile
header, they SHOULD consider representations not conforming to any of the listed profiles as
non-interpretable by the client.  This means that a representation that conforms to a listed
profile, but has a low preference score on other dimensions, SHOULD be considered as more desired
than a representation with a higher preference score on other dimensions but that does not conform
to any listed profile.  If no Accept-Profile header preference is given, the profile dimension
SHOULD be ignored". -/
def negRank (r : Registry) (prefs : List (URI × Nat)) (accept : List (String × Nat))
    (rep : Representation) : Option (Nat × Nat) :=
  let ms := 1000 - Nat.min (mediaScore accept rep) 1000
  if prefs.isEmpty then some (0, ms)
  else
    let ps := profileScore r prefs rep
    if ps = 0 then none else some (1000 - Nat.min ps 1000, ms)

/-- Reference negotiation following the 8.2 SHOULDs; falls back to the default. -/
def negotiate (r : Registry) (prefs : List (URI × Nat)) (accept : List (String × Nat))
    (reps : List Representation) (dflt : Option Representation) : Option Representation :=
  match bestOf (negRank r prefs accept) reps with
  | some (rep, _) => some rep
  | none => dflt

theorem profileScore_pos (r : Registry) (rep : Representation) :
    ∀ prefs : List (URI × Nat), profileScore r prefs rep ≠ 0 →
      ∃ pq ∈ prefs, rep.conformsTrans r pq.1 = true := by
  intro prefs
  induction prefs with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro h
    unfold profileScore at h
    simp only [List.foldr_cons] at h
    split at h
    · exact ⟨x, List.mem_cons_self, by assumption⟩
    · obtain ⟨pq, hpq, hc⟩ := ih h
      exact ⟨pq, List.mem_cons_of_mem _ hpq, hc⟩

/-- 8.2 (profile dominance): with an `Accept-Profile` preference, whenever some representation
conforms to a listed profile, the negotiated one conforms to a listed profile, whatever the other
dimensions say. -/
theorem negotiate_profile_dominates (r : Registry) (prefs : List (URI × Nat))
    (accept : List (String × Nat)) (reps : List Representation) (dflt : Option Representation)
    (hp : prefs ≠ []) (rep0 : Representation) (h0 : rep0 ∈ reps)
    (hs : profileScore r prefs rep0 ≠ 0) :
    ∃ rep, negotiate r prefs accept reps dflt = some rep ∧ rep ∈ reps ∧
      ∃ pq ∈ prefs, rep.conformsTrans r pq.1 = true := by
  have hne : prefs.isEmpty = false := by cases prefs <;> simp_all
  unfold negotiate
  cases hb : bestOf (negRank r prefs accept) reps with
  | none =>
    have := bestOf_none _ reps hb rep0 h0
    simp [negRank, hne, hs] at this
  | some yk =>
    obtain ⟨y, k⟩ := yk
    obtain ⟨h1, h2, _⟩ := bestOf_spec _ reps y k hb
    refine ⟨y, rfl, h1, ?_⟩
    apply profileScore_pos r y prefs
    intro hz
    simp [negRank, hne, hz] at h2

/-- 8.2 "If no Accept-Profile header preference is given, the profile dimension SHOULD be
ignored": without profile preferences the outcome does not depend on the registry. -/
theorem negotiate_ignores_profiles (r r' : Registry) (accept : List (String × Nat))
    (reps : List Representation) (dflt : Option Representation) :
    negotiate r [] accept reps dflt = negotiate r' [] accept reps dflt := by
  unfold negotiate negRank; simp

/-! ## 8.2: `Link: rel="profile"` in responses -/

/-- An HTTP server: the abstract server it realises, its behaviour, and which representation its
answer carries (the body's meaning is a parameter: the document does not fix body formats). -/
structure HttpServer where
  abs : Server
  respond : HttpRequest → HttpResponse
  served : HttpRequest → Option Representation

/-- 8.2 "Nevertheless, in all cases, the server's response SHOULD contain a Link header with
rel="profile" listing the URIs of all profiles to which it knows the representation conforms." -/
def HttpServer.ListsAllProfiles (s : HttpServer) : Prop :=
  ∀ req rep, s.served req = some rep → ∀ p ∈ rep.conformsTo, p ∈ profileLinks (s.respond req).links

/-- 8.2 SHOULD (profile dominance), for a server: when the request has an `Accept-Profile`
preference and some representation conforms to a listed profile, the served one does. -/
def HttpServer.ProfileDominates (s : HttpServer) : Prop :=
  ∀ req, let prefs := req.acceptProfile.filterMap (fun pq =>
      (pq.1.resolve (s.abs.tokens req.target)).map (·, pq.2))
    prefs.filter (·.2 != 0) ≠ [] →
    (∃ rep0 ∈ s.abs.reps req.target, profileScore s.abs.registry prefs rep0 ≠ 0) →
    ∃ rep, s.served req = some rep ∧ ∃ pq ∈ prefs, rep.conformsTrans s.abs.registry pq.1 = true

/-! ## 8.2.1 List Profiles and 8.2.1.1 the Figure 3 mapping -/

/-- 8.2.1.1 Figure 3: one link value as a representation of the link context `ctx`: the link
target is the representation (a blank node when it is the context URI itself, Example 10), `type`
its `dcterms:format`, and the profile attribute its `dcterms:conformsTo`.  Figure 3 names a target
attribute "profile"; every example uses `formats` (Observation 9); both are read. -/
def linkToRep (ctx : URI) (l : LinkValue) : Representation :=
  { id := if l.target = ctx then none else some l.target,
    format := l.param "type",
    conformsTo := (l.param "formats").toList ++ (l.param "profile").toList }

/-- 8.2.1.1 Figure 3: a `Link` header as an Alternate Representations description of `ctx`:
`rel="canonical"` gives `altr:hasDefaultRepresentation`, `rel="alternate"` gives
`altr:hasRepresentation`.  Only the first canonical link is the default. -/
def linksToAltr (ctx : URI) (links : List LinkValue) : AltrDescription :=
  { resource := ctx,
    defaultRep := ((links.filter (·.rel == "canonical")).head?).map (linkToRep ctx),
    otherReps := ((links.filter (·.rel == "canonical")).drop 1 ++
      links.filter (·.rel == "alternate")).map (linkToRep ctx) }

/-- R.1.1.a (8.2.1) "A server implementing content negotiation by profile SHOULD return an HTTP
Link header containing information about the default and any alternate representations of that
resource including profiles they conform to": for GET and HEAD, the `Link` header describes
representations, and every profile of the server's representations of the resource is among the
described profiles. -/
def R_1_1_a (s : HttpServer) : Prop :=
  ∀ req, (req.method = .GET ∨ req.method = .HEAD) →
    let d := linksToAltr req.target (s.respond req).links
    d.allReps ≠ [] ∧
    ∀ rep ∈ s.abs.reps req.target, ∀ p ∈ rep.conformsTo, p ∈ d.profiles

/-- R.1.1.b (8.2.1) "The default representation – the one that will be returned when no specific
representation is requested – SHOULD be identified by rel="canonical", other representations by
rel="alternate"": exactly one canonical link, and its profiles and format are the default's. -/
def R_1_1_b (s : HttpServer) : Prop :=
  ∀ req dflt, (req.method = .GET ∨ req.method = .HEAD) → s.abs.default req.target = some dflt →
    let links := (s.respond req).links
    (links.filter (·.rel == "canonical")).length = 1 ∧
    ∃ l ∈ links, l.rel = "canonical" ∧ (linkToRep req.target l).conformsTo = dflt.conformsTo ∧
      (linkToRep req.target l).format = dflt.format

/-- 8.2.1 "A server MAY use Content-Location HTTP headers to indicate direct links to
representations ... and, if it does so, it may replace the unchanged URI in the Link header with
those direct URIs": a permission; in the mapping such a target becomes a named representation. -/
theorem linkToRep_direct (ctx : URI) (l : LinkValue) (h : l.target ≠ ctx) :
    (linkToRep ctx l).id = some l.target := by
  simp [linkToRep, h]

/-! ## 8.2.1.2 Token mappings and 9.1 the `token` attribute -/

/-- `http://www.w3.org/ns/dx/prof/Profile`, the Link Target of token mappings. -/
def profProfile : URI := "http://www.w3.org/ns/dx/prof/Profile"

/-- 8.2.1.2: "Each Link header MUST use the Link Target "http://www.w3.org/ns/dx/prof/Profile" and
MUST contain the following Target Attributes: rel "type"; token: The token mapped to the profile
URI in the anchor attribute; anchor: The profile URI of the profile mapped to the token". -/
def tokenLink (t : Token) (u : URI) : LinkValue :=
  { target := profProfile, rel := "type", params := [("token", t), ("anchor", u)] }

/-- Is this link value a token mapping of the 8.2.1.2 form? -/
def tokenOfLink (l : LinkValue) : Option (Token × URI) :=
  if l.target = profProfile ∧ l.rel = "type" then
    match l.param "token", l.param "anchor" with
    | some t, some u => some (t, u)
    | _, _ => none
  else none

/-- The token mapping a client reads from a `Link` header. -/
def tokenMapOfLinks (links : List LinkValue) : TokenMap := links.filterMap tokenOfLink

/-- The `Link` header values of a token mapping. -/
def tokenLinks (m : TokenMap) : List LinkValue := m.map (fun p => tokenLink p.1 p.2)

/-- A client reads back exactly the mapping the server sent. -/
theorem tokenMapOfLinks_tokenLinks (m : TokenMap) : tokenMapOfLinks (tokenLinks m) = m := by
  induction m with
  | nil => rfl
  | cons p ps ih =>
    simp only [tokenLinks, List.map_cons, tokenMapOfLinks, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp [tokenOfLink, tokenLink, LinkValue.param, profProfile]

/-- 8.2.1.2 "When implementing the HTTP Headers functional profile of this specification, a server
MUST include a Link header ([RFC8288]) for each profile URI/token pair in its response." -/
def HttpServer.TokenLinksPresent (s : HttpServer) : Prop :=
  ∀ req, ∀ p ∈ s.abs.tokens req.target, tokenLink p.1 p.2 ∈ (s.respond req).links

/-- 8.2.1.2 "the servers SHOULD indicate for every supported token to which profile URI it
corresponds": the mapping the client reads covers the server's. -/
def HttpServer.TokensIndicated (s : HttpServer) : Prop :=
  ∀ req, ∀ p ∈ s.abs.tokens req.target, p ∈ tokenMapOfLinks (s.respond req).links

theorem HttpServer.tokensIndicated_of_present (s : HttpServer) (h : s.TokenLinksPresent) :
    s.TokensIndicated := by
  intro req p hp
  unfold tokenMapOfLinks
  rw [List.mem_filterMap]
  exact ⟨tokenLink p.1 p.2, h req p hp, by simp [tokenOfLink, tokenLink, LinkValue.param]⟩

/-- RFC 9110 5.6.4 `qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text`. -/
def isQdtext (c : Char) : Bool :=
  c.toNat == 9 || c.toNat == 32 || c.toNat == 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) ||
  (0x5D ≤ c.toNat && c.toNat ≤ 0x7E) || (0x80 ≤ c.toNat && c.toNat ≤ 0xFF)

/-- RFC 9110 5.6.4 the characters allowed after `\` in a `quoted-pair`:
`HTAB / SP / VCHAR / obs-text`. -/
def isQuotedPairChar (c : Char) : Bool :=
  c.toNat == 9 || c.toNat == 32 || (0x21 ≤ c.toNat && c.toNat ≤ 0x7E) ||
  (0x80 ≤ c.toNat && c.toNat ≤ 0xFF)

/-- RFC 9110 5.6.4 `*( qdtext / quoted-pair )` (the inside of a quoted string). -/
def quotedInnerOk : List Char → Bool
  | [] => true
  | '\\' :: c :: rest => isQuotedPairChar c && quotedInnerOk rest
  | c :: rest => isQdtext c && quotedInnerOk rest
termination_by l => l.length

/-- RFC 9110 5.6.4 `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE`. -/
def isQuotedString (l : List Char) : Bool :=
  match l with
  | '"' :: rest => match rest.reverse with
    | '"' :: innerRev => quotedInnerOk innerRev.reverse
    | _ => false
  | _ => false

/-- 9.1 "The ABNF for the profile attribute's value is token / quoted-string" (RFC 9110 5.6;
read as the `token` attribute's value, Observation 10), with the full `quoted-string` syntax
including `quoted-pair` escapes. -/
def tokenAttrValueOk (raw : String) : Bool :=
  isTokenL raw.toList || isQuotedString raw.toList

/-- 9.1 "the use of the token as an alternative to the profile URI is per default limited to the
current resource (i. e. the resource identified by the current request URI)": a token resolves
under the mapping of the requested resource only (`Server.tokens` is per resource).  The theorem
records that a token mapped for one resource need not resolve for another. -/
theorem token_scope_per_resource :
    ∃ s : Server, (ProfileId.token "t").resolve (s.tokens "r1") = some "http://p" ∧
      (ProfileId.token "t").resolve (s.tokens "r2") = none :=
  ⟨{ registry := [], tokens := fun r => if r = "r1" then [("t", "http://p")] else [],
     reps := fun _ => [], default := fun _ => none,
     respond := fun _ => .profiles [] [] }, by decide +kernel, by decide +kernel⟩

/-! ## 8.2.2 Get Resource by Profile -/

/-- R.1.2.a (8.2.2) "A server implementing content negotiation by profile MUST respond with an
HTTP Response header containing a Link header with rel="profile" indicating the profile returned":
for a GET or HEAD with an `Accept-Profile` preference answered with a representation (2xx) or a
redirect (303, Example 6), some `rel="profile"` link is present, and every indicated profile is
one the served representation conforms to (when the server knows it). -/
def R_1_2_a (s : HttpServer) : Prop :=
  ∀ req, (req.method = .GET ∨ req.method = .HEAD) → req.acceptProfile ≠ [] →
    let resp := s.respond req
    ((200 ≤ resp.status ∧ resp.status < 300) ∨ resp.status = 303) →
    profileLinks resp.links ≠ [] ∧
    ∀ rep, s.served req = some rep → ∀ p ∈ profileLinks resp.links,
      rep.conformsTrans s.abs.registry p = true

/-- R.1.2.b (8.2.2) "URIs referenced in Accept-Profile headers MUST be enclosed in angled brackets,
'<' & '>'", R.1.2.c "MUST be delimited by a comma or be in separate Accept-Profile headers", R.1.2.d
"q-values ... separated from the URI by a semi-colon": a client's raw `Accept-Profile` fields are
well formed when the reference parser accepts them. -/
def acceptProfileOk (fields : List String) : Bool := (parseAcceptProfileFields fields).isSome

/-- R.1.2.b as a client duty. -/
def R_1_2_b (fields : List String) : Prop := acceptProfileOk fields = true
/-- R.1.2.c: the same parser enforces the delimiter rule. -/
def R_1_2_c (fields : List String) : Prop := acceptProfileOk fields = true
/-- R.1.2.d: a permission ("MAY"); its syntax is the `;q=` part of the parser. -/
def R_1_2_d (fields : List String) : Prop := acceptProfileOk fields = true

/-- 8.2.2 "Having performed content negotiation and returned a resource representation, it is
RECOMMENDED that the server also include a Link header indicating the availability of alternate
resources encoded in other Media Types and conforming to other profiles, as per 8.2.1". -/
def HttpServer.AlternatesAfterNegotiation (s : HttpServer) : Prop :=
  ∀ req, req.acceptProfile ≠ [] → (s.served req).isSome →
    (linksToAltr req.target (s.respond req).links).allReps ≠ []

/-- 7.3.2 "If the HEAD method is used in a request that specifies preferences in the profile,
media type, or other negotiation dimension, then the response should be the same as for a GET
method, including headers and status code, except that the body MUST be empty.  ... headers, for
which the value is determined only while generating the response content, MAY be omitted." -/
def HttpServer.HeadLikeGet (s : HttpServer) : Prop :=
  ∀ req, req.method = .HEAD →
    let h := s.respond req
    let g := s.respond { req with method := .GET }
    h.body = none ∧ h.status = g.status ∧
    (∀ l ∈ h.links, l ∈ g.links) ∧ (∀ x ∈ h.otherHeaders, x ∈ g.otherHeaders) ∧
    (h.contentType = none ∨ h.contentType = g.contentType)

/-- 8.2 Note "POST & PUT methods are considered out-of-scope for this Functional Profile"; "Link
headers with rel="profile" may be specified in POST & PUT requests to communicate the conformance
of a request message's content": the profiles a POST/PUT request claims. -/
def requestContentProfiles (req : HttpRequest) : List URI :=
  if req.method = .POST ∨ req.method = .PUT then profileLinks req.links else []

/-! ## The HTTP Headers functional profile as an instance of the Abstract Model -/

/-- 8.2.1 "The preferred way to retrieve a list of profiles the server supports for a specific
resource is to issue a GET or HEAD request for that resource"; 8.2.2 "issuing an HTTP GET request
against the resource and specifying the desired profile URI in an Accept-Profile header". -/
def httpImplements (c : HttpRequest) : Request → Prop
  | .listProfiles res => (c.method = .GET ∨ c.method = .HEAD) ∧ c.target = res
  | .getByProfile res prefs =>
    (c.method = .GET ∨ c.method = .HEAD) ∧ c.target = res ∧ profilePrefs c.acceptProfile = prefs

/-- The HTTP Headers functional profile (8.2). -/
def httpFP : FunctionalProfile HttpRequest HttpResponse :=
  { implements := httpImplements,
    indicated := fun r => profileLinks r.links,
    alternates := fun res r =>
      if r.links.any isRepLink then some (linksToAltr res r.links) else none }

/-- 7 / 8.1: the HTTP Headers functional profile implements both Abstract Model functions. -/
theorem httpFP_implementsAll : httpFP.ImplementsAll := by
  intro r
  cases r with
  | listProfiles res => exact ⟨{ method := .GET, target := res }, Or.inl rfl, rfl⟩
  | getByProfile res prefs =>
    exact ⟨{ method := .GET, target := res, acceptProfile := prefs.map (·, 1000) },
      Or.inl rfl, rfl, profilePrefs_const prefs⟩

/-- 8.2 conformance of an HTTP server, MUST clauses: R.1.2.a, 8.2.1.2 token links, the empty HEAD
body. -/
def HttpServer.ConformsMust (s : HttpServer) : Prop :=
  R_1_2_a s ∧ s.TokenLinksPresent ∧
  (∀ req, req.method = .HEAD → (s.respond req).body = none)

/-- 8.2 conformance, SHOULD / RECOMMENDED clauses. -/
def HttpServer.ConformsShould (s : HttpServer) : Prop :=
  R_1_1_a s ∧ R_1_1_b s ∧ s.ListsAllProfiles ∧ s.ProfileDominates ∧ s.TokensIndicated ∧
  s.AlternatesAfterNegotiation ∧ s.HeadLikeGet

end Owl2Verify.SemWeb.Full.ConnegProfile
