import Owl2Verify.SemWeb.Full.VcExtras.Common
/-!
  Owl2Verify.SemWeb.Full.VcExtras.JoseCose

  Securing Verifiable Credentials using JOSE and COSE, W3C Recommendation (the edition of
  13 October 2026 served at https://www.w3.org/TR/vc-jose-cose/ when fetched; the task names the
  2025 Recommendation).

  Translated: conformance classes (1.1.1), JWT and SD-JWT format rules (1.1.2.1, 1.1.2.2), media
  types and header rules (3, 3.1-3.3, 6.1), key discovery (4), the verification algorithms (5.1-
  5.3) and validation (5.4).

  Parameters: signature creation and checking (any JWS / COSE algorithm), JSON parsing and
  serialisation, RFC 7519 "Validating a JWT", the SD-JWT verification and claim reconstruction,
  the COSE_Sign1 verification process, and fetching a controlled identifier document.  The
  container formats the document fixes are implemented: JWS compact serialisation with
  base64url, the SD-JWT `~` layout, `data:` URLs (RFC 2397) for enveloped credentials, and the
  CBOR heads needed to read a COSE_Sign1 structure (RFC 9052 / RFC 8949).
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.Jose

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## Envelopes, kinds and media types (3, 6.1) -/

/-- The three securing mechanisms. -/
inductive Envelope where
  | jose | sdjwt | cose
  deriving DecidableEq, Repr

/-- Credential or presentation. -/
inductive Kind where
  | vc | vp
  deriving DecidableEq, Repr

/-- 6.1: the registered media types ("application/vc+jwt", ...). -/
def mediaType : Envelope → Kind → String
  | .jose, .vc => "application/vc+jwt" | .jose, .vp => "application/vp+jwt"
  | .sdjwt, .vc => "application/vc+sd-jwt" | .sdjwt, .vp => "application/vp+sd-jwt"
  | .cose, .vc => "application/vc+cose" | .cose, .vp => "application/vp+cose"

/-- 6.1 "Encoding considerations" of each registration. -/
def encodingConsiderations : Envelope → String
  | .jose => "binary; application/jwt values are a series of base64url-encoded values (some of which may be the empty string) separated by period ('.')."
  | .sdjwt => "binary; application/sd-jwt values are a series of base64url-encoded values (some of which may be the empty string) separated by period ('.') and tilde ('~') characters."
  | .cose => "binary (CBOR)"

/-- 6.1: every registration has "Required parameters: N/A", "Optional parameters: N/A", and
"Intended usage: COMMON". -/
structure Registration where
  typeName : String := "application"
  subtypeName : String
  requiredParameters : List String := []
  optionalParameters : List String := []
  encoding : String
  intendedUsage : String := "COMMON"

/-- 6.1.1-6.1.6. -/
def registrations : List Registration :=
  [.jose, .sdjwt, .cose].flatMap fun e => [.vc, .vp].map fun k =>
    { subtypeName := String.ofList ((mediaType e k).toList.drop 12), encoding := encodingConsiderations e }

/-- The unsecured media type of a kind ("application/vc", "application/vp"). -/
def unsecuredType : Kind → String
  | .vc => "application/vc" | .vp => "application/vp"

/-- 3.1.1-3.3.2: the `typ` header value that SHOULD be used ("vc+jwt", "vp+jwt", "vc+sd-jwt",
"vp+sd-jwt", "application/vc+cose", "application/vp+cose"). -/
def recommendedTyp : Envelope → Kind → String
  | .jose, .vc => "vc+jwt" | .jose, .vp => "vp+jwt"
  | .sdjwt, .vc => "vc+sd-jwt" | .sdjwt, .vp => "vp+sd-jwt"
  | .cose, k => mediaType .cose k

/-- 3.1.1-3.3.2: the `cty` / content type (3) value that SHOULD be used when present ("vc",
"vp" for JOSE and SD-JWT; "application/vc", "application/vp" for COSE). -/
def recommendedCty : Envelope → Kind → String
  | .cose, k => unsecuredType k
  | _, .vc => "vc"
  | _, .vp => "vp"

/-- 3: "It is RECOMMENDED that media types be used ..." and "If implementations do not know
which media type to use, media types defined in this specification MUST be used": the media type
an implementation without other knowledge uses. -/
def defaultMediaType (e : Envelope) (k : Kind) : String := mediaType e k

/-- 3: "The most specific media type (or subtype) available SHOULD be used": given a
specificity order (a parameter: `moreSpecific a b` when `a` refines `b`), the chosen type is not
refined by another available one. -/
def MostSpecific (moreSpecific : String → String → Bool) (available : List String)
    (chosen : String) : Prop :=
  chosen ∈ available ∧ ∀ t ∈ available, moreSpecific t chosen = false

/-! ## 1.1.1 Conformance classes -/

/-- 1.1.1: the nine conformance classes. -/
inductive ConformanceClass where
  | jwsDocument | jwsIssuer | jwsVerifier
  | sdJwtDocument | sdJwtIssuer | sdJwtVerifier
  | coseDocument | coseIssuer | coseVerifier
  deriving DecidableEq, Repr

/-- The section each class refers to ("conforms to all of the "MUST" statements in Section
3.1 With JOSE", ...). -/
def ConformanceClass.section : ConformanceClass → String
  | .jwsDocument | .jwsIssuer | .jwsVerifier => "3.1"
  | .sdJwtDocument | .sdJwtIssuer | .sdJwtVerifier => "3.2"
  | .coseDocument | .coseIssuer | .coseVerifier => "3.3"

/-! ## Headers and claims (1.1.2.1, 3.1.3, 3.3.3, 4.1) -/

/-- 1.1.2.1: "the header parameter setting of "alg": "none" is used to communicate that a
Verifiable Credential or Verifiable Presentation encoded as a JWT Claims Set has no integrity
protection". -/
def hasIntegrity (header : Json) : Bool :=
  match header.getStr? "alg" with
  | some a => a != "none"
  | none => false

/-- 1.1.2.1 / 3.1.3: "The JWT Claim Names vc and vp MUST NOT be present in any JWT Claims Set
that comprises a verifiable credential or a verifiable presentation." -/
def noVcVpClaims (claims : Json) : Bool := !claims.has "vc" && !claims.has "vp"

/-- 3.1.1-3.3.2: the SHOULDs on `typ` and `cty` (JOSE and SD-JWT header names; for COSE the
labels 16 and 3 are read into the same names, see `coseHeaderNames`). -/
def TypCtyRecommended (e : Envelope) (k : Kind) (header : Json) : Prop :=
  header.getStr? "typ" = some (recommendedTyp e k) ∧
  ∀ c, header.getStr? "cty" = some c → c = recommendedCty e k

/-- 3.1.3 / 3.3.3: "Use of the nbf (Not Before) claim is NOT RECOMMENDED". -/
def noNbf (claims : Json) : Bool := !claims.has "nbf"

/-- The `issuer` of a credential: "The value of the issuer property can be either a string or
an object" (with an `id`). -/
def issuerId (vc : Json) : Option String :=
  match vc.get? "issuer" with
  | some (.str s) => some s
  | some o@(.obj _) => o.getStr? "id"
  | _ => none

/-- 3.1.3: "Implementers SHOULD avoid setting JWT claims to values that conflict with the values
of verifiable credential properties when a claim and property pair refer to the same conceptual
entity, especially with pairs such as iss and issuer, jti and id, and sub and
credentialSubject.id."  In the model the payload is the credential, so the claims live next to
the properties. -/
def NoConflictingClaims (vc : Json) : Prop :=
  (∀ i, vc.getStr? "iss" = some i → issuerId vc = none ∨ issuerId vc = some i) ∧
  (∀ j, vc.getStr? "jti" = some j → vc.getStr? "id" = none ∨ vc.getStr? "id" = some j) ∧
  (∀ s, vc.getStr? "sub" = some s →
    ((vc.get? "credentialSubject").bind (·.getStr? "id")) = none ∨
    ((vc.get? "credentialSubject").bind (·.getStr? "id")) = some s)

/-- 4.1.2: "When issuer value is a string, iss value, if present, MUST match issuer value. When
issuer value is an object with an id value, iss value, if present, MUST match issuer.id value."
`iss` may come from the JOSE header, the JWT claims or the COSE header (all three are given). -/
def issMatches (header claims : Json) (vc : Json) : Bool :=
  let isses := [header.getStr? "iss", claims.getStr? "iss"].filterMap id
  match issuerId vc with
  | some i => isses.all (· == i)
  | none => true

/-- 4.1.1: "kid MUST be present when the key of the issuer or subject is expressed as a DID
URL" (`keyRef` is how the key is expressed, `isDidUrl` the DID Core rule). -/
def KidRule (isDidUrl : String → Bool) (keyRef : Option String) (header : Json) : Prop :=
  ∀ k, keyRef = some k → isDidUrl k = true → header.has "kid" = true

/-- 3.1.3 / 3.3.3 / 5.4: "Additional members may be present as header parameters and claims.
If they are not understood, they MUST be ignored": a verdict that does not change when members
it does not understand are added. -/
def IgnoresUnknownMembers (understood : String → Bool) (verdict : Json → Bool) : Prop :=
  ∀ kvs extra, (∀ kv ∈ extra, understood kv.1 = false) →
    verdict (.obj (kvs ++ extra)) = verdict (.obj kvs)

/-! ## 4.2 Controlled identifier documents -/

/-- An absolute URL test: a scheme followed by ':' (RFC 3986 `absolute-URI`, simplified to
"has a scheme"). -/
def isAbsoluteUrl (s : String) : Bool :=
  match breakAt' s.toList with
  | (_ :: _, ':' :: _) => true
  | _ => false
where
  /-- Split at the first ':' (letters, digits, '+', '-', '.' before it). -/
  breakAt' : List Char → List Char × List Char
    | [] => ([], [])
    | c :: cs => if c = ':' then ([], c :: cs)
      else if c.isAlphanum || c = '+' || c = '-' || c = '.' then
        let r := breakAt' cs; (c :: r.1, r.2)
      else ([], c :: cs)

/-- The part of a URL before '#'. -/
def withoutFragment (s : String) : String := String.ofList (s.toList.takeWhile (· ≠ '#'))

/-- The verification methods of a controlled identifier document. -/
def verificationMethods (doc : Json) : List Json :=
  match doc.get? "verificationMethod" with
  | some (.arr xs) => xs
  | some o@(.obj _) => [o]
  | _ => []

/-- A verification method `id` resolved against the document `id` when it is a bare fragment
(Example 17 uses "#..." ids). -/
def vmAbsoluteId (doc vm : Json) : Option String :=
  match vm.getStr? "id" with
  | some i => if startsWithS i "#" then (doc.getStr? "id").map (· ++ i) else some i
  | none => none

/-- 4.2: "The value of the type property of the verification method MUST be JsonWebKey" and
"Verification material MUST be expressed in the publicKeyJwk property of a JsonWebKey". -/
def vmOk (vm : Json) : Bool :=
  vm.getStr? "type" == some "JsonWebKey" && ((vm.get? "publicKeyJwk").map Json.isObj).getD false

/-- 4.2 key discovery from `kid`: "When iss is absent, and the issuer is identified as a URL,
the kid MUST be an absolute URL to a verification method listed in a controlled identifier
documents or a DID Document."  `fetchDoc` retrieves the controlled identifier document (a
parameter).  The result is the JWK. -/
def discoverKey (fetchDoc : String → Option Json) (header : Json) : Option Json := do
  let kid ← header.getStr? "kid"
  if !isAbsoluteUrl kid then none
  let doc ← fetchDoc (withoutFragment kid)
  let vm ← (verificationMethods doc).find? (fun vm => vmAbsoluteId doc vm == some kid)
  if !vmOk vm then none
  vm.get? "publicKeyJwk"

/-- 4.2: the requirement on `kid` when `iss` is absent and the issuer (or holder) is identified
by a URL. -/
def KidRule42 (header claims : Json) (subjectIsUrl : Bool) : Prop :=
  header.has "iss" = false → claims.has "iss" = false → subjectIsUrl = true →
    ∃ k, header.getStr? "kid" = some k ∧ isAbsoluteUrl k = true

/-- 4.2: "the kid is RECOMMENDED to be an absolute URL that includes a JWK Thumbprint URI as
defined in [RFC7638]" (the URN prefix of RFC 9278). -/
def kidHasThumbprint (kid : String) : Bool :=
  isAbsoluteUrl kid && (splitS '/' kid).any (fun seg =>
    startsWithS seg "urn:ietf:params:oauth:jwk-thumbprint:" ||
    startsWithS (String.ofList (seg.toList.dropWhile (· ≠ '#') |>.drop 1))
      "urn:ietf:params:oauth:jwk-thumbprint:")

/-! ## JWS compact serialisation and 5.1 -/

/-- Cryptography and JSON, as parameters. -/
structure Crypto where
  /-- JSON text of a value (UTF-8 bytes). -/
  jsonBytes : Json → Bytes
  /-- Strict JSON parsing (7.2: "use a JSON parser that strictly validates"). -/
  parseJson : Bytes → Option Json
  /-- Signature creation for an algorithm and key. -/
  sign : String → Json → Bytes → Bytes
  /-- Signature verification for an algorithm, public key, signing input, signature. -/
  verify : String → Json → Bytes → Bytes → Bool

/-- The JWS Signing Input, ASCII(BASE64URL(header) || '.' || BASE64URL(payload)). -/
def signingInput (c : Crypto) (header payload : Json) : List Char :=
  b64uEncode (c.jsonBytes header) ++ '.' :: b64uEncode (c.jsonBytes payload)

/-- 3.1.1: "A conforming JWS issuer implementation MUST use [RFC7515] to secure this media type.
The unsecured verifiable credential is the unencoded JWS payload"; 3.1.2 "Implementations MUST
support the JWS compact serialization". -/
def secureJws (c : Crypto) (key : Json) (header payload : Json) : String :=
  let alg := (header.getStr? "alg").getD "none"
  let si := signingInput c header payload
  String.ofList (si ++ '.' :: b64uEncode (c.sign alg key (si.map Char.toNat)))

/-- 5: "The outputs for the following algorithms are: status ..., document ..., mediaType: vc
or vp" (none = null). -/
structure VerifyResult where
  status : Bool
  document : Option Json
  mediaType : Option Kind

/-- The failure result ("Set status to false, Set document to null, Set mediaType to null"). -/
def failed : VerifyResult := ⟨false, none, none⟩

/-- RFC 7519 section 7.2 "Validating a JWT", reduced to what this document relies on: three
base64url parts, JSON header and payload, an algorithm other than `none` (1.1.2.1: "MUST ignore
all JWT Claims Sets that have no integrity protection"), and a valid signature with the key
found by key discovery (4; "assumed to have succeeded prior to beginning the verification
process", so the key is an input). -/
def validateJwt (c : Crypto) (key : Json) (jwt : String) : Option (Json × Json) :=
  match splitL '.' jwt.toList with
  | [h, p, s] => do
      let hb ← b64uDecode h
      let pb ← b64uDecode p
      let sb ← b64uDecode s
      let header ← c.parseJson hb
      let payload ← c.parseJson pb
      if !hasIntegrity header then none
      let alg ← header.getStr? "alg"
      if !c.verify alg key ((h ++ '.' :: p).map Char.toNat) sb then none
      pure (header, payload)
  | _ => none

/-- The kind named by an input media type ("vc+jwt or vp+jwt", ...). -/
def kindOf (inputMediaType : String) : Option Kind :=
  if inputMediaType ∈ ["vc+jwt", "vc+sd-jwt", "vc+cose"] then some .vc
  else if inputMediaType ∈ ["vp+jwt", "vp+sd-jwt", "vp+cose"] then some .vp
  else none

/-- 5.1 Verifying a Credential or Presentation Secured with JOSE, steps 1-3.  "Set mediaType to
vc or vp" is read as: as named by the input media type. -/
def verifyJose (c : Crypto) (key : Json) (inputMediaType : String) (inputDocument : String) :
    VerifyResult :=
  match validateJwt c key inputDocument, kindOf inputMediaType with
  | some (_, payload), some k => ⟨true, some payload, some k⟩
  | _, _ => failed

/-! ## SD-JWT (1.1.2.2, 3.2, 5.2) -/

/-- 1.1.2.2: "An SD-JWT consists of three main parts: the SD-JWT itself, optional disclosures,
and an optional KB-JWT (Key Binding JWT). These parts are separated by tilde (~) characters.
If the KB-JWT is not present, the SD-JWT must end with a tilde (~) character." -/
structure SdJwtParts where
  issuerJwt : String
  disclosures : List String
  kbJwt : Option String
  deriving DecidableEq, Repr

/-- Split an SD-JWT at `~`. -/
def parseSdJwt (s : String) : Option SdJwtParts :=
  match splitL '~' s.toList with
  | [] | [_] => none
  | jwt :: rest =>
      let ds := rest.dropLast
      let last := rest.getLast?.getD []
      if ds.any List.isEmpty then none
      else some { issuerJwt := String.ofList jwt, disclosures := ds.map String.ofList,
                  kbJwt := if last.isEmpty then none else some (String.ofList last) }

/-- 1.1.2.2: "Selective disclosure is achieved through the use of disclosure objects. These are
base64url-encoded JSON arrays containing the digest of the disclosed claim, the claim name, and
the claim value."  Decoding a disclosure into its three elements (SD-JWT: salt, name, value;
Observation 9). -/
def decodeDisclosure (c : Crypto) (d : String) : Option (Json × String × Json) := do
  let b ← b64uDecode d.toList
  match ← c.parseJson b with
  | .arr [first, .str name, value] => pure (first, name, value)
  | _ => none

/-- 3.2.1 / 3.2.2: "implementers SHOULD ensure that properties necessary for the validation and
verification of a credential are NOT selectively disclosable ... These properties can include
but are not limited to @context, type, credentialStatus, credentialSchema, and
relatedResource." -/
def mustStayDisclosed : List String :=
  ["@context", "type", "credentialStatus", "credentialSchema", "relatedResource"]

/-- The SHOULD as a property of the disclosures of an SD-JWT. -/
def NotSelectivelyDisclosed (c : Crypto) (p : SdJwtParts) : Prop :=
  ∀ d ∈ p.disclosures, ∀ x, decodeDisclosure c d = some x → x.2.1 ∉ mustStayDisclosed

/-- The SD-JWT processing of [SD-JWT], a parameter: verification of the SD-JWT and
reconstruction of the JWT Claims Set. -/
structure SdJwtOps where
  verify : SdJwtParts → Bool
  claimsSet : SdJwtParts → Option Json

/-- 5.2 Verifying a Credential or Presentation Secured with SD-JWT.  Inputs: "inputMediaType:
vc+sd-jwt"; step 2: "Set mediaType to vc". -/
def verifySdJwt (ops : SdJwtOps) (inputMediaType : String) (inputDocument : String) :
    VerifyResult :=
  if inputMediaType ≠ "vc+sd-jwt" then failed
  else match parseSdJwt inputDocument with
    | none => failed
    | some p =>
        if !ops.verify p then failed
        else match ops.claimsSet p with
          | some cs => ⟨true, some cs, some .vc⟩
          | none => failed

/-! ## COSE (3.3, 5.3) and the CBOR it needs -/

/-- A CBOR head (RFC 8949 3): major type, argument, rest of the input.  Only the argument
encodings 0-23, 24 (1 byte), 25 (2 bytes) and 26 (4 bytes) are read. -/
def cborHead : Bytes → Option (Nat × Nat × Bytes)
  | b :: rest =>
      let major := b / 32
      let info := b % 32
      if info < 24 then some (major, info, rest)
      else if info = 24 then match rest with
        | x :: r => some (major, x, r) | _ => none
      else if info = 25 then match rest with
        | x :: y :: r => some (major, x * 256 + y, r) | _ => none
      else if info = 26 then match rest with
        | x :: y :: z :: w :: r => some (major, ((x * 256 + y) * 256 + z) * 256 + w, r)
        | _ => none
      else none
  | [] => none

/-- A byte string (major type 2). -/
def cborBstr (b : Bytes) : Option (Bytes × Bytes) := do
  let (m, n, r) ← cborHead b
  if m ≠ 2 ∨ r.length < n then none
  pure (r.take n, r.drop n)

/-- A small integer (major 0 or 1). -/
def cborInt (b : Bytes) : Option (Int × Bytes) := do
  let (m, n, r) ← cborHead b
  if m = 0 then pure (n, r) else if m = 1 then pure (-1 - (n : Int), r) else none

/-- An integer or text-string header value. -/
inductive HVal where
  | int (i : Int)
  | text (s : String)
  deriving DecidableEq, Repr

/-- A header value: integer or text string (major 3, ASCII). -/
def cborHVal (b : Bytes) : Option (HVal × Bytes) :=
  match cborInt b with
  | some (i, r) => some (.int i, r)
  | none => do
      let (m, n, r) ← cborHead b
      if m ≠ 3 ∨ r.length < n then none
      pure (.text (String.ofList ((r.take n).map Char.ofNat)), r.drop n)

/-- A header map with integer labels and integer or text values (enough for the protected
headers of the examples; nested maps such as CWT claims are not read). -/
def cborHeaderMap (b : Bytes) : Option (List (Int × HVal)) := do
  let (m, n, r) ← cborHead b
  if m ≠ 5 then none
  let rec go : Nat → Bytes → Option (List (Int × HVal))
    | 0, _ => some []
    | k + 1, bs => do
        let (l, r1) ← cborInt bs
        let (v, r2) ← cborHVal r1
        let rest ← go k r2
        pure ((l, v) :: rest)
  go n r

/-- RFC 9052 COSE_Sign1 = [protected : bstr, unprotected : header_map, payload : bstr,
signature : bstr], with tag 18.  The unprotected map is read as raw bytes only when empty
(the case of the examples). -/
structure CoseSign1 where
  protectedBytes : Bytes
  payload : Bytes
  signature : Bytes
  deriving DecidableEq, Repr

/-- Read a tagged COSE_Sign1 with an empty unprotected header. -/
def parseCoseSign1 (b : Bytes) : Option CoseSign1 := do
  let (m1, t, r1) ← cborHead b
  if m1 ≠ 6 ∨ t ≠ 18 then none
  let (m2, n, r2) ← cborHead r1
  if m2 ≠ 4 ∨ n ≠ 4 then none
  let (p, r3) ← cborBstr r2
  let (m4, u, r4) ← cborHead r3
  if m4 ≠ 5 ∨ u ≠ 0 then none
  let (pl, r5) ← cborBstr r4
  let (sg, r6) ← cborBstr r5
  if !r6.isEmpty then none
  pure ⟨p, pl, sg⟩

/-- RFC 9052 header labels used by the document: 1 alg, 3 content type, 4 kid, 15 CWT claims,
16 typ. -/
def coseHeaderNames : List (Int × String) :=
  [(1, "alg"), (3, "content type"), (4, "kid"), (15, "CWT Claims"), (16, "typ")]

/-- The COSE verification process of RFC 9052 (a parameter): verification of a COSE_Sign1 with
the discovered key. -/
structure CoseOps where
  verify : CoseSign1 → Bool
  /-- "the decoded COSE_Sign1 payload" as a document. -/
  decodePayload : Bytes → Option Json

/-- 5.3 Verifying a Credential or Presentation Secured with COSE. -/
def verifyCose (ops : CoseOps) (inputMediaType : String) (inputDocument : Bytes) : VerifyResult :=
  match parseCoseSign1 inputDocument, kindOf inputMediaType with
  | some s, some k =>
      if !ops.verify s then failed
      else match ops.decodePayload s.payload with
        | some d => ⟨true, some d, some k⟩
        | none => failed
  | _, _ => failed

/-- 3.3.1 / 3.3.2: the SHOULDs on the COSE `typ` (16) and content type (3) labels. -/
def CoseTypRecommended (k : Kind) (hdr : List (Int × HVal)) : Prop :=
  hdr.lookup 16 = some (.text (recommendedTyp .cose k)) ∧
  ∀ v, hdr.lookup 3 = some v → v = .text (recommendedCty .cose k)

/-! ## Presentations: enveloped credentials and data URLs -/

/-- An RFC 2397 `data:` URL: media type, whether `;base64`, and the data. -/
structure DataUrl where
  mediaType : String
  base64 : Bool
  data : String
  deriving DecidableEq, Repr

/-- Parse `data:<mediatype>[;base64],<data>`. -/
def parseDataUrl (s : String) : Option DataUrl :=
  match s.toList with
  | 'd' :: 'a' :: 't' :: 'a' :: ':' :: rest =>
      let r := breakAt (· = ',') rest
      match r.2 with
      | ',' :: d =>
          let parts := splitL ';' r.1
          let mt := String.ofList (parts.headD [])
          let b64 := (parts.drop 1).any (· == "base64".toList)
          some ⟨mt, b64, String.ofList d⟩
      | _ => none
  | _ => none

/-- 3.1.2 / 3.2.2 / 3.3.2: "Verifiable Credentials secured in verifiable presentations MUST use
the Enveloped Verifiable Credential type", "Credentials in verifiable presentations MUST be
secured" (with the envelope of the presentation), and 3.3.1: "When including verifiable
credentials secured with COSE in verifiable presentations as Enveloped Verifiable Credentials,
the credentials MUST be encoded using base64 as specified in [RFC2397]". -/
def envelopedCredentialOk (e : Envelope) (vcj : Json) : Bool :=
  vcj.types == ["EnvelopedVerifiableCredential"] &&
  match (vcj.getStr? "id").bind parseDataUrl with
  | some du => du.mediaType == mediaType e .vc && (e != .cose || du.base64)
  | none => false

/-- The rule on all credentials of a presentation. -/
def presentationCredentialsOk (e : Envelope) (vp : Json) : Bool :=
  match vp.get? "verifiableCredential" with
  | some (.arr xs) => xs.all (envelopedCredentialOk e)
  | some o@(.obj _) => envelopedCredentialOk e o
  | none => true
  | _ => false

/-! ## 5.4 Validation -/

/-- 5.4: "All claims expected for the typ MUST be present" (`expected` is a parameter). -/
def expectedClaimsPresent (expected : String → List String) (typ : String) (claims : Json) : Bool :=
  (expected typ).all claims.has

/-- 5.4: "Schema extension mechanisms such as credentialSchema SHOULD be checked. If the
extension mechanism type is not understood, this property MUST be ignored." (likewise
credentialStatus): the extension entries a verifier acts on. -/
def extensionsToCheck (understood : String → Bool) (doc : Json) (prop : String) : List Json :=
  let entries := match doc.get? prop with
    | some (.arr xs) => xs
    | some o@(.obj _) => [o]
    | _ => []
  entries.filter (fun x => x.types.any understood)

/-- 5.4 as a predicate: expected claims present, "The verified document returned from
verification MUST be a well-formed compact JSON-LD document" (`wellFormedCompactJsonLd` is a
parameter), and understood claims evaluated by the verifier's policy (a parameter). -/
def Validation (expected : String → List String) (wellFormedCompactJsonLd : Json → Bool)
    (policy : String → Json → Bool) (understood : String → Bool) (typ : String)
    (r : VerifyResult) : Prop :=
  r.status = true → ∃ d, r.document = some d ∧
    expectedClaimsPresent expected typ d = true ∧ wellFormedCompactJsonLd d = true ∧
    ∀ k ∈ d.keys, understood k = true → ∀ v, d.get? k = some v → policy k v = true

/-! ## General facts -/

/-- 1.1.2.1: "Issuers, Holders, and Verifiers MUST ignore all JWT Claims Sets that have no
integrity protection": a JWT accepted by `validateJwt` has an algorithm other than `none`. -/
theorem validateJwt_integrity (c : Crypto) (key : Json) (jwt : String) (header payload : Json)
    (h : validateJwt c key jwt = some (header, payload)) : hasIntegrity header = true := by
  unfold validateJwt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨hb, _, pb, _, sb, _, hd, _, pd, _, h⟩ := h
    by_cases hi : hasIntegrity hd = true
    · simp only [hi, Bool.not_true] at h
      simp only [Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
      obtain ⟨a, _, h⟩ := h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hi
    · simp [hi] at h
  · simp at h

end Owl2Verify.SemWeb.Full.VcExtras.Jose
