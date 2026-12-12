import Owl2Verify.SemWeb.Full.Lws.Discovery
/-!
  Owl2Verify.SemWeb.Full.Lws.Authn

  The three LWS 1.0 authentication suites (W3C Working Drafts):
  * LWS 1.0 Authentication Suite: OpenID Connect (WD 03 December 2026), Sections 4 to 6;
  * LWS 1.0 Authentication Suite: SAML 2.0 (WD 16 November 2026), Sections 4 to 6;
  * LWS 1.0 Authentication Suite: Controlled Identifiers (self-issued, WD 16 November 2026),
    Sections 4 to 6.
  Each suite gives the serialisation requirements of an authentication credential (Section 4),
  the validation procedure (Section 5) and the token type URI (Section 6), with the documents'
  examples.

  Modelling notes.
  * "Authentication credential" and "authentication suite" are defined by the LWS OAuth Profile
    (an editor's draft, not translated): a credential yields the three LWS identifiers subject,
    issuer and client (`CredentialIds`).
  * A JWT is its decoded header and claims set (JSON) and an opaque signature; JWS signature
    verification [RFC7515], OpenID Connect Discovery, OpenID Connect Core 3.1.3.7 ID Token
    validation, JWK selection, dereferencing of identifiers, CID document validity [CID-1.0]
    and its verification-method retrieval (CID 3.3), SAML XML parsing and SAML Core Section 5
    signature validation are parameters (fields of the `...Env` structures).
  * Validation returns `ok` with the identifiers, or `reject n` naming the step that failed.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-- The LWS identifiers an authentication credential carries (OIDC / SAML / CID suites,
Section 4: "the LWS subject identifier", "the LWS issuer identifier", "the LWS client
identifier"). -/
structure CredentialIds where
  subject : String
  issuer : String
  client : String
  deriving Repr

/-- Result of a validation procedure: success, or rejection at a numbered step. -/
inductive Outcome where
  | ok (ids : CredentialIds)
  | reject (step : Nat)
  deriving Repr

/-- Did validation succeed? -/
def Outcome.isOk : Outcome → Bool
  | .ok _ => true
  | .reject _ => false

/-- The failing step, if any. -/
def Outcome.step? : Outcome → Option Nat
  | .ok _ => none
  | .reject n => some n

/-- A decoded JWT: JOSE header, claims set, signature (opaque). -/
structure Jwt where
  header : Json
  payload : Json
  signature : String
  deriving Repr

/-- The `aud` claim as a list (RFC 7519 4.1.3: a string or an array of strings); `none` when
absent. -/
def audOf (t : Jwt) : Option (List String) :=
  match t.payload.get? "aud" with
  | none => none
  | some (.str a) => some [a]
  | some (.arr xs) => some (xs.filterMap Json.asStr?)
  | some _ => some []

/-- "MUST NOT use "none" as the signing algorithm" (OIDC 4, CID 4): `alg` is present and is
not `none`. -/
def algOk (t : Jwt) : Bool :=
  match t.header.getStr? "alg" with
  | some a => !strEq a "none"
  | none => false

/-! ## OpenID Connect suite -/

/-- OIDC 6: "An ID Token used as an authentication credential MUST use the
urn:ietf:params:oauth:token-type:id_token URI when interacting with an authorization server." -/
def oidcTokenType : String := "urn:ietf:params:oauth:token-type:id_token"

/-- OIDC 5: the service type `https://www.w3.org/ns/lws#OpenIdProvider`. -/
def openIdProviderType : String := lws "OpenIdProvider"

/-- OIDC 4: "The ID Token MUST use the sub (subject) claim for the LWS subject identifier ...
iss (issuer) claim for the LWS issuer identifier ... azp (authorized party) claim for the LWS
client identifier". -/
def oidcIds (t : Jwt) : Option CredentialIds :=
  match t.payload.getStr? "sub", t.payload.getStr? "iss", t.payload.getStr? "azp" with
  | some s, some i, some c => some ⟨s, i, c⟩
  | _, _, _ => none

/-- OIDC 4: the serialisation requirements: "The ID Token MUST NOT use "none" as the signing
algorithm"; `sub`, `iss`, `azp` carry the three identifiers; "Any audience restriction in the ID
Token MUST use the aud (audience) claim. The aud claim MUST include the client identifier and
any additional target audience such as an authorization server" (`targets` are the additional
target audiences intended by the issuer). -/
def oidcSerializationOk (targets : List String) (t : Jwt) : Bool :=
  algOk t &&
    match oidcIds t with
    | none => false
    | some ids => match audOf t with
      | none => true
      | some auds => strIn ids.client auds && targets.all (fun x => strIn x auds)

/-- The parameters of OIDC 5 validation. -/
structure OidcEnv where
  /-- "there must be a trust relationship between the verifier and the issuing party": a
  pre-existing trust relationship with the issuer -/
  trusted : String → Bool
  /-- dereferencing a URI -/
  deref : String → Option Json
  /-- validity of a controlled identifier document [CID-1.0] -/
  cidValid : Json → Bool
  /-- OpenID Connect Discovery: the JWK set published for an issuer -/
  discoverJwks : String → Option (List Json)
  /-- selection of the JWK that signed a token (by `kid`) -/
  selectKey : List Json → Jwt → Option Json
  /-- JWS signature verification with a JWK -/
  verify : Json → Jwt → Bool
  /-- OpenID Connect Core Section 3.1.3.7 ID Token validation -/
  idTokenValid : Jwt → Bool

/-- OIDC 5: "In the absence of a pre-existing trust relationship, the validator MUST dereference
the sub (subject) claim ... The resulting resource MUST be formatted as a valid controlled
identifier document with an id value equal to the subject identifier. The verifier MUST use the
subject's controlled identifier document to locate a service object whose serviceEndpoint value
is equal to the value of the iss claim ... and whose type value is equal to
https://www.w3.org/ns/lws#OpenIdProvider. The verifier MUST perform OpenID Connect Discovery to
locate the public portion of the JSON Web Key (JWK) used to sign the authentication credential.
The JWT MUST be validated as described by OpenID Connect Core Section 3.1.3.7."
Steps: 0 serialisation (Section 4), 1 dereference, 2 CID validity and id, 3 provider service,
4 discovery, 5 key selection, 6 signature, 7 OIDC Core 3.1.3.7.  With a pre-existing trust
relationship steps 1 to 3 are skipped (Observation 11). -/
def oidcValidate (env : OidcEnv) (targets : List String) (t : Jwt) : Outcome :=
  match oidcIds t with
  | none => .reject 0
  | some ids =>
    if !oidcSerializationOk targets t then .reject 0
    else
      let cidStep : Option Nat :=
        if env.trusted ids.issuer then none
        else match env.deref ids.subject with
          | none => some 1
          | some doc =>
            if !(env.cidValid doc && doc.getStr? "id" == some ids.subject) then some 2
            else if !(doc.getArr "service").any (fun s =>
                s.getStr? "serviceEndpoint" == some ids.issuer && serviceHasType s openIdProviderType)
              then some 3
            else none
      match cidStep with
      | some n => .reject n
      | none =>
        match env.discoverJwks ids.issuer with
        | none => .reject 4
        | some keys => match env.selectKey keys t with
          | none => .reject 5
          | some k => if !env.verify k t then .reject 6
            else if !env.idTokenValid t then .reject 7
            else .ok ids

/-! ## SAML 2.0 suite -/

/-- SAML 6: "A SAML 2.0 assertion used as an authentication credential MUST use the
urn:ietf:params:oauth:token-type:saml2 URI when interacting with an authorization server." -/
def samlTokenType : String := "urn:ietf:params:oauth:token-type:saml2"

/-- A SAML token after XML parsing (parameter): whether it is signed, the assertion's
`saml:Issuer`, `saml:NameID`, the `Recipient` attribute of `saml:SubjectConfirmationData`, and the
`saml:Audience` values of an `saml:AudienceRestriction` (`none` when there is none). -/
structure SamlToken where
  signed : Bool
  issuer : Option String
  nameId : Option String
  recipient : Option String
  audiences : Option (List String)
  deriving Repr

/-- SAML 4: "The SAML token MUST use the saml:NameID element for the LWS subject identifier ...
the saml:Issuer element for the LWS issuer identifier ... the Recipient attribute within a
saml:SubjectConfirmationData element for the LWS client identifier." -/
def samlIds (t : SamlToken) : Option CredentialIds :=
  match t.nameId, t.issuer, t.recipient with
  | some s, some i, some c => some ⟨s, i, c⟩
  | _, _, _ => none

/-- SAML 4: "SAML tokens used as authentication credentials MUST be signed. In addition, a valid
SAML token MUST include the following elements and attributes" (the three identifiers); "Any
audience restriction in the SAML token MUST use the saml:Audience element" (by the token model);
"The saml:Audience element SHOULD include a client identifier and any additional target audience
such as an authorization server" (checked when `strict`). -/
def samlSerializationOk (strict : Bool) (targets : List String) (t : SamlToken) : Bool :=
  t.signed &&
    match samlIds t with
    | none => false
    | some ids => !strict || match t.audiences with
      | none => true
      | some auds => strIn ids.client auds && targets.all (fun x => strIn x auds)

/-- SAML 5: "In order to validate a SAML authentication credential, there must be a trust
relationship with the issuing identity provider ... established out-of-band. Using a trust
relationship with an issuer, the signature of the credential MUST be validated as described in
SAML Core, section 5."  Steps: 0 serialisation, 1 trust, 2 signature (parameter). -/
def samlValidate (trusted : String → Bool) (verify : SamlToken → Bool) (t : SamlToken) : Outcome :=
  match samlIds t with
  | none => .reject 0
  | some ids =>
    if !samlSerializationOk false [] t then .reject 0
    else if !trusted ids.issuer then .reject 1
    else if !verify t then .reject 2
    else .ok ids

/-! ## Controlled Identifiers (self-issued) suite -/

/-- CID 6: "A self-issued JSON Web Token used as an authentication credential MUST use the
urn:ietf:params:oauth:token-type:jwt URI when interacting with an authorization server." -/
def cidTokenType : String := "urn:ietf:params:oauth:token-type:jwt"

/-- CID 4: "The JWT MUST use the sub (subject) claim for the LWS subject identifier ... iss ...
issuer identifier ... client_id (client ID) claim for the LWS client identifier." -/
def selfIssuedIds (t : Jwt) : Option CredentialIds :=
  match t.payload.getStr? "sub", t.payload.getStr? "iss", t.payload.getStr? "client_id" with
  | some s, some i, some c => some ⟨s, i, c⟩
  | _, _, _ => none

/-- CID 4: "The JWT MUST NOT use "none" as the signing algorithm"; the three identifier claims;
"The claims sub, iss, and client_id MUST all use the same URI value" (URI syntax is a parameter);
"Any audience restriction in the JWT MUST use the aud (audience) claim. The aud claim MUST include
the target authorization server"; "MUST include an exp (expiration) claim"; "MUST include an iat
(issued at) claim" (NumericDate values, RFC 7519: numbers). -/
def selfIssuedSerializationOk (U : UriSyntax) (targetAs : List String) (t : Jwt) : Bool :=
  algOk t &&
    (match selfIssuedIds t with
     | none => false
     | some ids => U.isUri ids.subject && strEq ids.subject ids.issuer &&
         strEq ids.subject ids.client) &&
    (match audOf t with
     | none => true
     | some auds => targetAs.all (fun x => strIn x auds)) &&
    (match t.payload.get? "exp" with | some (.num _) => true | _ => false) &&
    (match t.payload.get? "iat" with | some (.num _) => true | _ => false)

/-- The parameters of CID 5 validation. -/
structure CidEnv where
  trusted : String → Bool
  deref : String → Option Json
  cidValid : Json → Bool
  /-- CID 3.3: the verification method of a CID document that a `kid` identifies -/
  selectVm : Json → String → Option Json
  /-- RFC 7515 Section 5.2 JWS validation with a verification method -/
  verify : Json → Jwt → Bool
  /-- the current time (NumericDate) -/
  now : Int
  /-- "Implementers MAY provide for some small leeway to account for clock skew" -/
  leeway : Int

/-- CID 5: "In the absence of a pre-existing trust relationship, the verifier MUST dereference the
sub (subject) claim ... a valid controlled identifier document with an id value equal to the
subject identifier. A verifier MUST reject any tokens using an alg header parameter that equals
"none". A verifier MUST validate all claims described by the authentication credential data
model. The verifier MUST use the kid (key ID) value from the signed JWT header to identify a
verification method from the subject's controlled identifier document ... the signature of the
JWT MUST be validated as described in [RFC7515], Section 5.2. A verifier MUST ensure that the
current time is before the time represented by the exp claim."
Steps: 0 `alg` none, 1 claims (Section 4), 2 dereference, 3 CID validity and id, 4 `kid` and
verification method, 5 signature, 6 expiry.  The key can only come from the CID document, so the
document is dereferenced whether or not a trust relationship exists; with a trust relationship
the CID validity check of step 3 is not required (Observation 11). -/
def selfIssuedValidate (U : UriSyntax) (env : CidEnv) (targetAs : List String) (t : Jwt) :
    Outcome :=
  if !algOk t then .reject 0
  else match selfIssuedIds t with
  | none => .reject 1
  | some ids =>
    if !selfIssuedSerializationOk U targetAs t then .reject 1
    else match env.deref ids.subject with
    | none => .reject 2
    | some doc =>
      if !env.trusted ids.issuer && !(env.cidValid doc && doc.getStr? "id" == some ids.subject) then
        .reject 3
      else match t.header.getStr? "kid" with
      | none => .reject 4
      | some kid => match env.selectVm doc kid with
        | none => .reject 4
        | some vm =>
          if !env.verify vm t then .reject 5
          else match t.payload.get? "exp" with
            | some (.num e) => if decide (env.now < e + env.leeway) then .ok ids else .reject 6
            | _ => .reject 1

/-! ## Examples of the three suites -/

/-- OIDC Example 1: an ID Token that is also an LWS authentication credential. -/
def oidcEx1 : Jwt where
  header := .obj [("typ", .str "JWT"), ("kid", .str "12dbe73a"), ("kty", .str "EC"),
    ("alg", .str "ES256"), ("crv", .str "P-256")]
  payload := .obj [("sub", .str "https://id.example/end-user"),
    ("iss", .str "https://openid.example"), ("azp", .str "https://client.example/17da1b"),
    ("aud", .arr [.str "https://client.example/17da1b", .str "https://as.example"]),
    ("iat", .num 1761313600), ("exp", .num 1761313900)]
  signature := "signature"

/-- OIDC Example 2: the agent's controlled identifier document. -/
def oidcEx2 : Json :=
  .obj [("@context", .arr [.str cidContext]), ("id", .str "https://id.example/end-user"),
    ("service", .arr [.obj [("type", .str "https://www.w3.org/ns/lws#OpenIdProvider"),
      ("serviceEndpoint", .str "https://openid.example")]])]

/-- The JWK the example issuer publishes (OIDC Discovery stand-in). -/
def oidcJwk : Json := .obj [("kid", .str "12dbe73a"), ("kty", .str "EC"), ("crv", .str "P-256")]

/-- Select a JWK by the token's `kid`. -/
def selectByKid (keys : List Json) (t : Jwt) : Option Json :=
  match t.header.getStr? "kid" with
  | some k => keys.find? (fun j => j.getStr? "kid" == some k)
  | none => none

/-- A stand-in environment for the OIDC examples (no pre-existing trust; the "signature" verifies
under the key with the token's `kid`; ID Token validation accepts tokens whose `exp` is after
the example's `iat`). -/
def oidcToyEnv : OidcEnv where
  trusted _ := false
  deref u := if strEq u "https://id.example/end-user" then some oidcEx2 else none
  cidValid := Json.isObj
  discoverJwks i := if strEq i "https://openid.example" then some [oidcJwk] else none
  selectKey := selectByKid
  verify k t := strEq t.signature "signature" && k.getStr? "kid" == t.header.getStr? "kid"
  idTokenValid t := match t.payload.get? "exp" with
    | some (.num e) => decide (1761313600 < e)
    | _ => false

theorem oidcEx1_serialization : oidcSerializationOk ["https://as.example"] oidcEx1 = true := by
  decide

theorem oidcEx1_valid : (oidcValidate oidcToyEnv ["https://as.example"] oidcEx1).isOk = true := by
  decide

/-- An `alg` of `none` is rejected at the serialisation step. -/
theorem oidc_alg_none :
    (oidcValidate oidcToyEnv [] { oidcEx1 with header := oidcEx1.header.set "alg" (.str "none") }).step?
      = some 0 := by decide

/-- An `aud` claim without the client identifier is rejected. -/
def oidcEx1NoClientAud : Jwt :=
  { oidcEx1 with payload := oidcEx1.payload.set "aud" (.arr [.str "https://as.example"]) }

theorem oidc_aud_without_client : oidcSerializationOk [] oidcEx1NoClientAud = false := by decide

/-- A CID document whose provider service has another type is rejected at step 3. -/
def oidcEnvWrongType : OidcEnv :=
  { oidcToyEnv with deref := fun _ => some (oidcEx2.set "service"
                      (.arr [.obj [("type", .str "OpenIdProvider"),
                        ("serviceEndpoint", .str "https://openid.example")]])) }

theorem oidc_wrong_service_type : (oidcValidate oidcEnvWrongType [] oidcEx1).step? = some 3 := by
  decide

/-- With a pre-existing trust relationship the CID document is not consulted. -/
theorem oidc_trusted_skips_cid :
    (oidcValidate { oidcToyEnv with trusted := fun _ => true, deref := fun _ => none } [] oidcEx1).isOk
      = true := by decide

/-- SAML Example 1, after parsing. -/
def samlEx1 : SamlToken where
  signed := true
  issuer := some "https://idp.example"
  nameId := some "https://id.example/end-user"
  recipient := some "https://app.example/SAML"
  audiences := some ["https://app.example/SAML", "https://as.example"]

theorem samlEx1_serialization : samlSerializationOk true ["https://as.example"] samlEx1 = true := by
  decide

theorem samlEx1_valid :
    (samlValidate (fun i => strEq i "https://idp.example") (fun t => t.signed) samlEx1).isOk = true := by
  decide

/-- An unsigned token is rejected; an untrusted issuer is rejected. -/
theorem saml_unsigned_untrusted :
    (samlValidate (fun _ => true) (fun _ => true) { samlEx1 with signed := false }).step? = some 0 ∧
    (samlValidate (fun _ => false) (fun _ => true) samlEx1).step? = some 1 := by decide

/-- CID suite Example 1: a self-issued JWT. -/
def cidEx1 : Jwt where
  header := .obj [("kid", .str "c1f52577"), ("kty", .str "EC"), ("alg", .str "ES256"),
    ("typ", .str "JWT"), ("crv", .str "P-256")]
  payload := .obj [("sub", .str "https://id.example/agent"), ("iss", .str "https://id.example/agent"),
    ("client_id", .str "https://id.example/agent"), ("aud", .arr [.str "https://as.example"]),
    ("iat", .num 1761313600), ("exp", .num 1761313900)]
  signature := "signature"

/-- CID suite Example 2: the agent's controlled identifier document. -/
def cidEx2 : Json :=
  .obj [("@context", .arr [.str cidContext]), ("id", .str "https://id.example/agent"),
    ("authentication", .arr [.obj [("id", .str "https://id.example/agent#c1f52577"),
      ("type", .str "JsonWebKey"), ("controller", .str "https://id.example/agent"),
      ("publicKeyJwk", .obj [("kid", .str "c1f52577"), ("kty", .str "EC"), ("crv", .str "P-256"),
        ("alg", .str "ES256"), ("x", .str "f83OJ3D2xF1Bg8vub9tLe1gHMzV76e8Tus9uPHvRVEU"),
        ("y", .str "x_FEzRu9m36HLN_tue659LNpXW6pCyStikYjKIWI5a0")])]])]

/-- A stand-in for CID 3.3 retrieval: the verification method under `authentication` whose
`publicKeyJwk.kid` equals the token's `kid`, or whose `id` is the document id with fragment
`kid` (the suite does not say how a bare `kid` maps to a verification method URL,
Observation 12). -/
def toySelectVm (doc : Json) (kid : String) : Option Json :=
  (doc.getArr "authentication").find? (fun vm =>
    (match vm.get? "publicKeyJwk" with
     | some k => k.getStr? "kid" == some kid
     | none => false) ||
    (match vm.getStr? "id", doc.getStr? "id" with
     | some i, some d => strEq i (d ++ "#" ++ kid)
     | _, _ => false))

/-- A stand-in environment for the CID suite examples, at time 1761313700. -/
def cidToyEnv : CidEnv where
  trusted _ := false
  deref u := if strEq u "https://id.example/agent" then some cidEx2 else none
  cidValid := Json.isObj
  selectVm := toySelectVm
  verify vm t := strEq t.signature "signature" && (vm.get? "publicKeyJwk").isSome
  now := 1761313700
  leeway := 0

theorem cidEx1_serialization : selfIssuedSerializationOk toyUri ["https://as.example"] cidEx1 = true := by
  decide

theorem cidEx1_valid : (selfIssuedValidate toyUri cidToyEnv ["https://as.example"] cidEx1).isOk = true := by
  decide

/-- Different `client_id` and `sub` values are rejected (CID 4 "MUST all use the same URI
value"); an expired token is rejected (step 6), unless within the leeway. -/
def cidEx1OtherClient : Jwt :=
  { cidEx1 with payload := cidEx1.payload.set "client_id" (.str "https://client.example/x") }

theorem cid_rejections :
    (selfIssuedValidate toyUri cidToyEnv [] cidEx1OtherClient).step? = some 1 ∧
    (selfIssuedValidate toyUri { cidToyEnv with now := 1761314000 } [] cidEx1).step? = some 6 ∧
    (selfIssuedValidate toyUri { cidToyEnv with now := 1761314000, leeway := 200 } [] cidEx1).isOk = true := by
  decide

/-- A token without `exp` or `iat` fails the claims check (CID 4). -/
def cidEx1NoExp : Jwt :=
  { cidEx1 with payload := .obj [("sub", .str "https://id.example/agent"),
                  ("iss", .str "https://id.example/agent"), ("client_id", .str "https://id.example/agent"),
                  ("iat", .num 1761313600)] }

theorem cid_requires_exp_iat : selfIssuedSerializationOk toyUri [] cidEx1NoExp = false := by decide

/-- The three token type URIs are distinct (OIDC 6, SAML 6, CID 6). -/
theorem token_types_distinct :
    strEq oidcTokenType samlTokenType = false ∧ strEq oidcTokenType cidTokenType = false ∧
    strEq samlTokenType cidTokenType = false := by decide

end Owl2Verify.SemWeb.Full.Lws
