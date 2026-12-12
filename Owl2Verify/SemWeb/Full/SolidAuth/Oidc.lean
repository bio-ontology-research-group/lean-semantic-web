import Owl2Verify.SemWeb.Full.SolidAuth.WebId
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.Oidc

  Solid-OIDC, Version 0.1.0 (W3C Solid Community Group, 2022-03-28).

  OAuth 2.0, OpenID Connect Core / Discovery / Registration, DPoP, JWT/JWS signature checks,
  JWK thumbprints, UMA and TLS are delegated to other specifications: they are parameters
  (fields of `Crypto`, `Verifier`, `AsParams`).  JSON objects are records of the members the
  clauses mention.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-! ## Solid-OIDC 5: Client Identifiers -/

/-- Solid-OIDC 5.1 / Appendix A: "https://www.w3.org/ns/solid/oidc-context.jsonld". -/
def oidcContextUrl : String := "https://www.w3.org/ns/solid/oidc-context.jsonld"

/-- A Client ID Document (Solid-OIDC 5.1): the RFC 7591 section 2 registration members that
the JSON-LD context of Appendix A defines, plus `@context`. -/
structure ClientIdDocument where
  context : List String
  client_id : Uri
  client_name : Option String := none
  redirect_uris : List Uri := []
  post_logout_redirect_uris : List Uri := []
  client_uri : Option Uri := none
  logo_uri : Option Uri := none
  policy_uri : Option Uri := none
  tos_uri : Option Uri := none
  scope : List String := []
  grant_types : List String := []
  response_types : List String := []
  default_max_age : Option Nat := none
  require_auth_time : Option Bool := none
  application_type : Option String := none
  contacts : List String := []
  token_endpoint_auth_method : Option String := none
  deriving DecidableEq, Repr

/-- The response to dereferencing a Client Identifier: media type, whether content
negotiation chose it, and the parsed document (JSON-LD parsing is a parameter outside). -/
structure ClientIdResponse where
  mediaType : String
  negotiated : Bool
  doc : ClientIdDocument
  deriving DecidableEq, Repr

/-- Solid-OIDC 5: "Solid applications SHOULD use a URI that can be dereferenced as a Client ID
Document." -/
def DereferenceableClientId (deref : Uri → Option ClientIdResponse) (u : Uri) : Prop :=
  (deref u).isSome

/-- Solid-OIDC 5.1: "When a Client Identifier is dereferenced, the resource MUST be serialized
as an application/ld+json document unless content negotiation requires a different
outcome." -/
def ServedAsJsonLd (r : ClientIdResponse) : Prop :=
  r.negotiated = true ∨ r.mediaType = "application/ld+json"

/-- Solid-OIDC 5.1: "The serialized JSON form of a Client ID Document MUST use the normative
JSON-LD @context provided at https://www.w3.org/ns/solid/oidc-context.jsonld". -/
def UsesNormativeContext (d : ClientIdDocument) : Prop := oidcContextUrl ∈ d.context

/-- Solid-OIDC 5.1.1: "Client ID Documents that reference this JSON-LD context MUST use the
HTTPS scheme" (read as: the Client Identifier, i.e. `client_id`, uses `https`). -/
def HttpsClientId (d : ClientIdDocument) : Prop :=
  oidcContextUrl ∈ d.context → d.client_id.scheme = "https"

/-- Not stated by Solid-OIDC but shown by the example and implied by `"client_id": {"@id":
"@id"}`: the document's `client_id` is the URI it was dereferenced from (Observation 12). -/
def SelfIdentifying (u : Uri) (d : ClientIdDocument) : Prop := d.client_id = u

/-- An authorization request as far as Solid-OIDC 5.1 looks at it. -/
structure AuthRequest where
  client_id : Uri
  redirect_uri : Uri
  scope : List String
  deriving DecidableEq, Repr

/-- Solid-OIDC 5.1: "the OP MUST dereference the Client ID Document and match any
Client-supplied parameters with the values in the Client ID Document" (read as: the
`client_id` equals, and requested scopes are among the document's scopes), and "the
redirect_uri provided by the Client MUST be included in the registration redirect_uris
list." -/
def opMatches (d : ClientIdDocument) (q : AuthRequest) : Bool :=
  q.client_id == d.client_id && d.redirect_uris.contains q.redirect_uri &&
  q.scope.all (fun s => d.scope.contains s)

/-- Solid-OIDC 5.2: "If the Client does not use an identifier that can be dereferenced, then it
MUST present a client identifier registered with the OP via either OIDC dynamic or static
registration." -/
def ClientIdAcceptable (deref : Uri → Option ClientIdResponse) (registered : List Uri) (u : Uri) :
    Prop :=
  (deref u).isSome ∨ u ∈ registered

/-! ### Appendix A: the JSON-LD context as data -/

/-- One term definition of the context: term, `@id`, optional `@type`, `@container`. -/
structure CtxTerm where
  term : String
  id : String
  type : Option String := none
  container : List String := []
  deriving DecidableEq, Repr

/-- Appendix A: `"@version": 1.1`, `"@protected": true`, prefixes `oidc`, `xsd`. -/
def ctxVersion : String := "1.1"
def ctxProtected : Bool := true
def oidcNs : String := "http://www.w3.org/ns/solid/oidc#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"

/-- Appendix A: the fifteen term definitions, in document order (compact IRIs expanded). -/
def ctxTerms : List CtxTerm :=
  [⟨"client_id", "@id", some "@id", []⟩,
   ⟨"client_uri", oidcNs ++ "client_uri", some "@id", []⟩,
   ⟨"logo_uri", oidcNs ++ "logo_uri", some "@id", []⟩,
   ⟨"policy_uri", oidcNs ++ "policy_uri", some "@id", []⟩,
   ⟨"tos_uri", oidcNs ++ "tos_uri", some "@id", []⟩,
   ⟨"redirect_uris", oidcNs ++ "redirect_uris", some "@id", ["@id", "@set"]⟩,
   ⟨"require_auth_time", oidcNs ++ "require_auth_time", some (xsdNs ++ "boolean"), []⟩,
   ⟨"default_max_age", oidcNs ++ "default_max_age", some (xsdNs ++ "integer"), []⟩,
   ⟨"application_type", oidcNs ++ "application_type", none, []⟩,
   ⟨"client_name", oidcNs ++ "client_name", none, []⟩,
   ⟨"contacts", oidcNs ++ "contacts", none, []⟩,
   ⟨"grant_types", oidcNs ++ "grant_types", none, []⟩,
   ⟨"response_types", oidcNs ++ "response_types", none, []⟩,
   ⟨"scope", oidcNs ++ "scope", none, []⟩,
   ⟨"token_endpoint_auth_method", oidcNs ++ "token_endpoint_auth_method", none, []⟩]

/-- The members of the example Client ID Document of 5.1, in order. -/
def exampleMembers : List String :=
  ["client_id", "client_name", "redirect_uris", "post_logout_redirect_uris", "client_uri",
   "logo_uri", "tos_uri", "scope", "grant_types", "response_types", "default_max_age",
   "require_auth_time"]

/-- The context defines fifteen terms (the list above is complete), every term other than
`client_id` lies in the `oidc:` namespace ("the oidc vocabulary that is part of this context
uses the HTTP scheme"), and `client_id` is aliased to `@id`. -/
theorem ctx_terms_facts :
    ctxTerms.length = 15 ∧
    (ctxTerms.filter (·.term != "client_id")).all (fun t => t.id == oidcNs ++ t.term) = true ∧
    (ctxTerms.find? (·.term == "client_id")).map (·.id) = some "@id" := by decide +kernel

/-- The example Client ID Document uses `post_logout_redirect_uris`, which the protected
context does not define (Observation 13): it is the only such member. -/
theorem example_member_not_in_context :
    exampleMembers.filter (fun m => !(ctxTerms.any (·.term == m))) =
      ["post_logout_redirect_uris"] := by decide +kernel

/-! ## Solid-OIDC 6: WebID Profile and OIDC issuer discovery -/

/-- `solid:oidcIssuer`. -/
def oidcIssuerP : String := solidNs ++ "oidcIssuer"

/-- Solid-OIDC 6.1: "the WebID Profile MUST be checked for the existence of statements matching
`?webid <http://www.w3.org/ns/solid/terms#oidcIssuer> ?iss .` where ?webid is set to WebID. The
?iss will result in an IRI denoting valid issuer for that WebID." -/
def oidcIssuers (profile : Graph) (webid : Term) : List Term := objs profile webid oidcIssuerP

/-- Solid-OIDC 6.1: "The WebID Profile Document MUST include one or more statements matching
the OIDC issuer pattern." -/
def ProfileListsIssuer (profile : Graph) (webid : Term) : Prop := oidcIssuers profile webid ≠ []

/-- A Link header value with an anchor (resolved: relative anchors are resolved beforehand,
resolution is not modelled). -/
structure AnchoredLink where
  target : Term
  rel : String
  anchor : Term
  deriving DecidableEq, Repr

/-- Solid-OIDC 6.1.1: "A server hosting a WebID Profile Document MAY transmit the
http://www.w3.org/ns/solid/terms#oidcIssuer values via Link Headers, but they MUST be the same
as in the RDF representation." (read as: equal as sets, for each anchor WebID). -/
def LinkIssuersSame (links : List AnchoredLink) (profile : Graph) (webid : Term) : Prop :=
  ∀ i, (∃ l ∈ links, l.rel = oidcIssuerP ∧ l.anchor = webid ∧ l.target = i) ↔
    i ∈ oidcIssuers profile webid

/-- Solid-OIDC 6.1.1: "A client MUST treat the RDF in the body of the WebID Profile as
canonical but MAY use the Link Header values as an optimization": the issuers a client uses
are those of the body (links are ignored). -/
def clientIssuers (profile : Graph) (_links : List AnchoredLink) (webid : Term) : List Term :=
  oidcIssuers profile webid

/-- If the server honours 6.1.1, using the links instead gives the same issuers. -/
theorem link_optimisation_sound (links : List AnchoredLink) (profile : Graph) (webid : Term)
    (h : LinkIssuersSame links profile webid) (i : Term) :
    (∃ l ∈ links, l.rel = oidcIssuerP ∧ l.anchor = webid ∧ l.target = i) ↔
      i ∈ clientIssuers profile links webid := h i

/-! ## Solid-OIDC 7: the `webid` scope -/

/-- Solid-OIDC 7: "webid REQUIRED. This scope requests access to the End-User's webid Claim." -/
def webidScope : String := "webid"

/-! ## Solid-OIDC 8: tokens -/

/-- The `aud` claim: a string or an array of strings (JWT 4.1.3). -/
inductive Aud where
  | str (s : String)
  | arr (xs : List String)
  deriving DecidableEq, Repr

/-- An OIDC ID Token payload with the claims Solid-OIDC 8.1 names (absent claims are
`none`). -/
structure IdToken where
  webid : Option String := none
  iss : Option String := none
  sub : Option String := none
  aud : Option Aud := none
  azp : Option String := none
  iat : Option Nat := none
  exp : Option Nat := none
  cnf_jkt : Option String := none
  deriving DecidableEq, Repr

/-- A DPoP proof, abstracted to the public key (as a JWK string) it is signed with. -/
structure DPoPProof where
  jwk : String
  htm : String
  htu : String
  iat : Nat
  deriving DecidableEq, Repr

/-- Delegated cryptography and protocol checks (parameters):
* `dpopValid`: "valid according to" DPoP (section 5 for token requests, 4.3 for resource
  access);
* `thumbprint`: JWK SHA-256 thumbprint (DPoP section 6 / RFC 7638);
* `validUrl`: "a valid URL". -/
structure Crypto where
  dpopValid : DPoPProof → Bool
  thumbprint : String → String
  validUrl : String → Bool

/-- Solid-OIDC 8.1: "With the webid scope, the DPoP-bound OIDC ID Token payload MUST contain
these claims": webid ("MUST be the user's WebID"), iss ("MUST be a valid URL of the OP
instantiating this token"), aud ("MUST be an array of values. The values MUST include the
authorized party claim azp and the string solid"), azp, iat, exp, cnf ("used to identify the
DPoP Public Key bound to the OIDC ID Token"). -/
def TokenClaimsOk (k : Crypto) (userWebId opUrl : String) (proof : DPoPProof) (t : IdToken) :
    Prop :=
  t.webid = some userWebId ∧
  t.iss = some opUrl ∧ k.validUrl opUrl = true ∧
  (∃ xs azp, t.aud = some (.arr xs) ∧ t.azp = some azp ∧ azp ∈ xs ∧ "solid" ∈ xs) ∧
  t.iat.isSome ∧ t.exp.isSome ∧
  t.cnf_jkt = some (k.thumbprint proof.jwk)

/-- A token request (Solid-OIDC 8): the client identifier, how it authenticated, the DPoP
proof, the scopes, and the user. -/
structure TokenRequest where
  client_id : Uri
  secretOk : Bool
  scope : List String
  proof : DPoPProof
  userWebId : String
  deriving DecidableEq, Repr

/-- Solid-OIDC 8: "Assuming one of the following options: Client ID and Secret, and valid DPoP
Proof (for dynamic and static registration); Dereferencable Client Identifier with a proper
Client ID Document and valid DPoP Proof (for a Solid client identifier), the OP MUST return A
DPoP-bound OIDC ID Token."  `proper` is "a proper Client ID Document" (left as a parameter). -/
def ClauseTokenInstantiation (k : Crypto) (registered : List Uri)
    (proper : Uri → Bool) (opUrl : String)
    (op : TokenRequest → Option IdToken) : Prop :=
  ∀ q, k.dpopValid q.proof = true →
    ((q.client_id ∈ registered ∧ q.secretOk = true) ∨ proper q.client_id = true) →
    webidScope ∈ q.scope →
    ∃ t, op q = some t ∧ TokenClaimsOk k q.userWebId opUrl q.proof t

/-- A reference OP: issues a token with every required claim when the conditions of
Solid-OIDC 8 hold. -/
def refOp (k : Crypto) (registered : List Uri) (proper : Uri → Bool) (opUrl : String)
    (now : Nat) (q : TokenRequest) : Option IdToken :=
  if k.dpopValid q.proof && ((registered.contains q.client_id && q.secretOk) || proper q.client_id)
  then some { webid := some q.userWebId, iss := some opUrl, sub := some q.userWebId,
              aud := some (.arr [q.client_id.str, "solid"]), azp := some q.client_id.str,
              iat := some now, exp := some (now + 3600),
              cnf_jkt := some (k.thumbprint q.proof.jwk) }
  else none

theorem refOp_instantiation (k : Crypto) (registered : List Uri) (proper : Uri → Bool)
    (opUrl : String) (now : Nat) (hurl : k.validUrl opUrl = true) :
    ClauseTokenInstantiation k registered proper opUrl (refOp k registered proper opUrl now) := by
  intro q hd hc _
  have hc' : ((registered.contains q.client_id && q.secretOk) || proper q.client_id) = true := by
    rcases hc with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simp [h]
  simp only [refOp, hd, hc', Bool.true_and, ite_true]
  refine ⟨_, rfl, rfl, rfl, hurl, ⟨[q.client_id.str, "solid"], q.client_id.str, rfl, rfl, ?_, ?_⟩,
    rfl, rfl, rfl⟩ <;> simp

/-! ### 8.1.1 ID Token Validation -/

/-- The verifying party's delegated checks (parameters):
* `oidcCoreValid`: "An ID Token must be validated according to OIDC.Core, Section 3.1.3.7"
  (signature, iss/aud/exp/iat checks; keys obtained by OIDC Discovery or "other means");
* `fetchProfile`: dereferencing a WebID to its profile graph (WebID 1.0 / Solid Protocol). -/
structure Verifier where
  oidcCoreValid : IdToken → Bool
  fetchProfile : String → Option Graph

/-- Solid-OIDC 8.1.1: "The Verifying party MUST perform § 6.1 OIDC Issuer Discovery using the
value of the webid claim to dereference the WebID Profile Document" — the issuer must be among
the `solid:oidcIssuer` values of the WebID. -/
def verifyIdToken (v : Verifier) (t : IdToken) : Bool :=
  v.oidcCoreValid t &&
  match t.webid, t.iss with
  | some w, some i =>
    match v.fetchProfile w with
    | some g => (oidcIssuers g (.iri w)).contains (.iri i)
    | none => false
  | _, _ => false

/-- A verified token's issuer is listed in the WebID Profile of its `webid` claim. -/
theorem verified_issuer_listed (v : Verifier) (t : IdToken) (h : verifyIdToken v t = true) :
    ∃ w i g, t.webid = some w ∧ t.iss = some i ∧ v.fetchProfile w = some g ∧
      Term.iri i ∈ oidcIssuers g (.iri w) := by
  unfold verifyIdToken at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  revert h
  cases hw : t.webid with
  | none => simp
  | some w =>
    cases hi : t.iss with
    | none => simp
    | some i =>
      cases hg : v.fetchProfile w with
      | none => simp [hg]
      | some g =>
        intro h
        simp only [hg] at h
        exact ⟨w, i, g, rfl, rfl, hg, by simpa using h⟩

/-! ## Solid-OIDC 9: resource access -/

/-- A `WWW-Authenticate` challenge: scheme and parameters. -/
structure Challenge where
  scheme : String
  params : List (String × String)
  deriving DecidableEq, Repr

/-- A resource server response, as far as 9.1 looks at it. -/
structure RsResponse where
  status : Nat
  wwwAuthenticate : Option Challenge
  deriving DecidableEq, Repr

/-- Solid-OIDC 9.1: "When a Client performs an unauthenticated request to a protected resource,
the Resource Server MUST respond with the HTTP 401 status code, and a WWW-Authenticate HTTP
header ... The WWW-Authenticate HTTP header MUST include an as_uri parameter unless the
authentication scheme requires a different mechanism for discovering an associated
authorization server."  `otherDiscovery` lists schemes with their own mechanism (parameter). -/
def ClauseUnauthenticated (otherDiscovery : String → Bool) (protected_ : String → Bool)
    (rs : String → Bool → RsResponse) : Prop :=
  ∀ target, protected_ target = true →
    (rs target false).status = 401 ∧
    ∃ c, (rs target false).wwwAuthenticate = some c ∧
      (otherDiscovery c.scheme = true ∨ ∃ v, ("as_uri", v) ∈ c.params)

/-- Authorization Server discovery metadata (UMA 2.0 section 2). -/
structure AsMetadata where
  uma : Bool
  uma_profiles_supported : List String
  deriving DecidableEq, Repr

/-- Solid-OIDC 9.2: "http://openid.net/specs/openid-connect-core-1_0.html#IDToken". -/
def idTokenProfile : String := "http://openid.net/specs/openid-connect-core-1_0.html#IDToken"

/-- Solid-OIDC 9.1 "Authorization Servers SHOULD implement ... UMA" and 9.2 "For Authorization
Servers that conform to [UMA], the ...#IDToken profile MUST be supported. This profile MUST be
advertised in the uma_profiles_supported metadata". -/
def ClauseUmaProfile (m : AsMetadata) : Prop :=
  m.uma = true → idTokenProfile ∈ m.uma_profiles_supported

/-- An OAuth 2.0 access token issued by the AS (opaque except for the bound identities). -/
structure AccessToken where
  webid : String
  iss : String
  azp : String
  jkt : String
  deriving DecidableEq, Repr

/-- Solid-OIDC 9.3 DPoP Validation: "A DPoP Proof that is valid according to DPoP
Internet-Draft, Section 4.3, MUST be present when a DPoP-bound OIDC ID Token is used. The
DPoP-bound OIDC ID Token MUST be validated according to DPoP Internet-Draft, Section 6"
(the `cnf.jkt` is the thumbprint of the proof's key). -/
def dpopValidation (k : Crypto) (t : IdToken) (proof : Option DPoPProof) : Bool :=
  match proof with
  | some p => k.dpopValid p && t.cnf_jkt == some (k.thumbprint p.jwk)
  | none => false

/-- Solid-OIDC 9.2: "Authorization Server MUST pe[r]f[or]m § 9.3 DPoP Validation and § 8.1.1 ID
Token Validation": every exchange is preceded by both. -/
def ClauseAsValidates (k : Crypto) (v : Verifier)
    (exchange : IdToken → Option DPoPProof → Option AccessToken) : Prop :=
  ∀ t p a, exchange t p = some a → dpopValidation k t p = true ∧ verifyIdToken v t = true

/-- Solid-OIDC 9.2: "the Authorization Server MUST be capable of exchanging a valid Solid-OIDC
ID Token § 8.1 DPoP-bound OIDC ID Token for an OAuth 2.0 Access Token" (valid: passes both
validations and carries the claims). -/
def ClauseAsExchanges (k : Crypto) (v : Verifier)
    (exchange : IdToken → Option DPoPProof → Option AccessToken) : Prop :=
  ∀ t p, dpopValidation k t p = true → verifyIdToken v t = true → t.azp.isSome = true →
    (exchange t p).isSome = true

/-- A reference Authorization Server (the "MAY perform additional verification" of 9.3 is not
used). -/
def refExchange (k : Crypto) (v : Verifier) (t : IdToken) (p : Option DPoPProof) :
    Option AccessToken :=
  if dpopValidation k t p && verifyIdToken v t then
    match t.webid, t.iss, t.azp, t.cnf_jkt with
    | some w, some i, some a, some j => some ⟨w, i, a, j⟩
    | _, _, _, _ => none
  else none

theorem refExchange_validates (k : Crypto) (v : Verifier) :
    ClauseAsValidates k v (refExchange k v) := by
  intro t p a h
  unfold refExchange at h
  by_cases hc : (dpopValidation k t p && verifyIdToken v t) = true
  · simpa using hc
  · rw [if_neg hc] at h; cases h

theorem refExchange_exchanges (k : Crypto) (v : Verifier) :
    ClauseAsExchanges k v (refExchange k v) := by
  intro t p hd hv ha
  have hj : t.cnf_jkt.isSome = true := by
    unfold dpopValidation at hd
    cases p with
    | none => cases hd
    | some p =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      rw [hd.2]; rfl
  obtain ⟨w, i, g, hw, hi, _, _⟩ := verified_issuer_listed v t hv
  unfold refExchange
  rw [hd, hv, hw, hi]
  cases hazp : t.azp with
  | none => rw [hazp] at ha; cases ha
  | some a =>
    cases hjk : t.cnf_jkt with
    | none => rw [hjk] at hj; cases hj
    | some j => rfl

/-- End to end: an access token issued by the reference AS names a WebID whose profile lists
the issuer, and is bound to the key of a valid DPoP proof. -/
theorem refExchange_sound (k : Crypto) (v : Verifier) (t : IdToken) (p : Option DPoPProof)
    (a : AccessToken) (h : refExchange k v t p = some a) :
    (∃ g, v.fetchProfile a.webid = some g ∧ Term.iri a.iss ∈ oidcIssuers g (.iri a.webid)) ∧
    ∃ q, p = some q ∧ k.dpopValid q = true ∧ a.jkt = k.thumbprint q.jwk := by
  obtain ⟨hd, hv⟩ := refExchange_validates k v t p a h
  obtain ⟨w, i, g, hw, hi, hg, hm⟩ := verified_issuer_listed v t hv
  unfold refExchange at h
  rw [hd, hv, hw, hi] at h
  simp only [Bool.and_self, ite_true] at h
  cases p with
  | none => cases hd
  | some q =>
    unfold dpopValidation at hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    cases hazp : t.azp with
    | none => rw [hazp] at h; cases h
    | some az =>
      rw [hazp, hd.2] at h
      cases h
      exact ⟨⟨g, hg, hm⟩, q, rfl, hd.1, rfl⟩

/-! ## Solid-OIDC 10, 11 -/

/-- OpenID Provider discovery metadata (only `scopes_supported`). -/
structure OpMetadata where
  scopes_supported : List String
  deriving DecidableEq, Repr

/-- Solid-OIDC 10: "An OpenID Provider that conforms to the Solid-OIDC specification MUST
advertise it ... by including webid in its scopes_supported metadata property." -/
def AdvertisesSolidOidc (m : OpMetadata) : Prop := webidScope ∈ m.scopes_supported

/-- What is transmitted (Solid-OIDC 11.1). -/
inductive Payload where
  | token | clientCredential | userCredential | other
  deriving DecidableEq, Repr

/-- Solid-OIDC 11.1: "All tokens, Client, and User credentials MUST only be transmitted over
TLS." -/
def ClauseTls (sent : List (Payload × Bool)) : Prop :=
  ∀ p ∈ sent, p.1 ≠ .other → p.2 = true

/-- Solid-OIDC 11.3: "Client secrets SHOULD NOT be stored in browser local storage." -/
def ClauseNoLocalSecret (localStorage : List (String × String)) (secret : String) : Prop :=
  ∀ e ∈ localStorage, e.2 ≠ secret

/-! ## Examples of the document -/

namespace OidcEx

def appId : Uri := ⟨"https", "//app.example/id", none⟩

/-- Solid-OIDC 5.1 example Client ID Document. -/
def appDoc : ClientIdDocument :=
  { context := [oidcContextUrl], client_id := appId, client_name := some "Solid Application Name",
    redirect_uris := [⟨"https", "//app.example/callback", none⟩],
    post_logout_redirect_uris := [⟨"https", "//app.example/logout", none⟩],
    client_uri := some ⟨"https", "//app.example/", none⟩,
    logo_uri := some ⟨"https", "//app.example/logo.png", none⟩,
    tos_uri := some ⟨"https", "//app.example/tos.html", none⟩,
    scope := ["openid", "profile", "offline_access", "webid"],
    grant_types := ["refresh_token", "authorization_code"], response_types := ["code"],
    default_max_age := some 3600, require_auth_time := some true }

/-- The example meets 5.1 (context), 5.1.1 (HTTPS), is self-identifying, and an OP accepts a
request with the registered redirect URI and the `webid` scope but not another redirect. -/
theorem appDoc_ok :
    UsesNormativeContext appDoc ∧ HttpsClientId appDoc ∧ SelfIdentifying appId appDoc ∧
    opMatches appDoc ⟨appId, ⟨"https", "//app.example/callback", none⟩, ["openid", "webid"]⟩ = true ∧
    opMatches appDoc ⟨appId, ⟨"https", "//evil.example/cb", none⟩, ["openid", "webid"]⟩ = false := by
  refine ⟨?_, fun _ => rfl, rfl, ?_, ?_⟩
  · simp [UsesNormativeContext, appDoc]
  · decide +kernel
  · decide +kernel

/-- Solid-OIDC 8.1 example ID Token. -/
def janeToken : IdToken :=
  { webid := some "https://janedoe.com/web#id", iss := some "https://idp.example.com",
    sub := some "janedoe", aud := some (.arr ["https://client.example.com/web#id", "solid"]),
    azp := some "https://client.example.com/web#id", iat := some 1311280970,
    exp := some 1311281970, cnf_jkt := some "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I" }

/-- The example meets the claim requirements of 8.1, given that the proof key's thumbprint is
the `jkt` shown and the issuer is a valid URL. -/
theorem janeToken_claims (k : Crypto) (proof : DPoPProof)
    (ht : k.thumbprint proof.jwk = "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I")
    (hu : k.validUrl "https://idp.example.com" = true) :
    TokenClaimsOk k "https://janedoe.com/web#id" "https://idp.example.com" proof janeToken := by
  refine ⟨rfl, rfl, hu, ⟨_, "https://client.example.com/web#id", rfl, rfl, ?_, ?_⟩, rfl, rfl, ?_⟩
  · simp
  · simp
  · rw [ht]; rfl

/-- A token whose `aud` is the bare client string fails 8.1 ("MUST be an array"). -/
theorem string_aud_fails (k : Crypto) (proof : DPoPProof) :
    ¬ TokenClaimsOk k "https://janedoe.com/web#id" "https://idp.example.com" proof
      { janeToken with aud := some (.str "https://client.example.com/web#id") } := by
  rintro ⟨_, _, _, ⟨xs, _, h, _⟩, _⟩
  cases h

/-- Solid-OIDC 6.1 example profile `<#id> solid:oidcIssuer <https://oidc.example> .` (base
assumed `https://alice.example/profile`). -/
def aliceProfile : Graph :=
  [⟨.iri "https://alice.example/profile#id", .iri oidcIssuerP, .iri "https://oidc.example"⟩]

theorem alice_issuers :
    oidcIssuers aliceProfile (.iri "https://alice.example/profile#id") =
      [.iri "https://oidc.example"] := by decide +kernel

/-- The 6.1.1 Link header example (anchor `#id` resolved against the same base) is the same
as the RDF. -/
theorem alice_link_same :
    LinkIssuersSame [⟨.iri "https://oidc.example", oidcIssuerP,
      .iri "https://alice.example/profile#id"⟩] aliceProfile
      (.iri "https://alice.example/profile#id") := by
  intro i
  rw [alice_issuers]
  simp [eq_comm]

/-- Solid-OIDC 10 example: `"scopes_supported": ["openid", "offline_access", "webid"]`. -/
theorem discovery_example : AdvertisesSolidOidc ⟨["openid", "offline_access", "webid"]⟩ := by
  simp [AdvertisesSolidOidc, webidScope]

end OidcEx

end Owl2Verify.SemWeb.Full.SolidAuth
