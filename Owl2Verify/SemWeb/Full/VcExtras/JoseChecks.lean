import Owl2Verify.SemWeb.Full.VcExtras.JoseCose
/-!
  Owl2Verify.SemWeb.Full.VcExtras.JoseChecks

  Securing Verifiable Credentials using JOSE and COSE: checks against the document's examples
  (the JOSE protected header of Examples 1-5, an SD-JWT disclosure of Example 4, the data URLs
  of Examples 21-23, the controlled identifier documents of Examples 10-17, the COSE header
  labels of Examples 24-26) and against the COSE_Sign1 of Bitstring Status List Example 4
  ("application/vc+cose"), and a round trip through the reference JWS code with toy
  cryptography.
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.Jose

set_option maxRecDepth 20000

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## Media types and header values (3.1-3.3, 6.1) -/

example : mediaType .jose .vc = "application/vc+jwt" ∧ mediaType .sdjwt .vp = "application/vp+sd-jwt" ∧
    mediaType .cose .vc = "application/vc+cose" := by decide
example : recommendedTyp .jose .vp = "vp+jwt" ∧ recommendedCty .jose .vp = "vp" ∧
    recommendedTyp .cose .vc = "application/vc+cose" ∧ recommendedCty .cose .vc = "application/vc" := by
  decide
example : registrations.map Registration.subtypeName =
    ["vc+jwt", "vp+jwt", "vc+sd-jwt", "vp+sd-jwt", "vc+cose", "vp+cose"] := by decide

/-! ## The JOSE protected header of the examples -/

/-- The first segment of the JWTs of Examples 1-3 (and of Bitstring Status List Examples 4, 5)
decodes to the "Protected Headers" the document shows. -/
example : b64uDecode "eyJraWQiOiJFeEhrQk1XOWZtYmt2VjI2Nm1ScHVQMnNVWV9OX0VXSU4xbGFwVXpPOHJvIiwiYWxnIjoiRVMyNTYifQ".toList
    = some (asciiBytes "{\"kid\":\"ExHkBMW9fmbkvV266mRpuP2sUY_N_EWIN1lapUzO8ro\",\"alg\":\"ES256\"}") := by
  decide +kernel

/-- That header, as data: integrity protected, no `typ` (the SHOULD of 3.1.1 is not followed by
the example), `kid` present. -/
def exHeader : Json := .obj [("kid", .str "ExHkBMW9fmbkvV266mRpuP2sUY_N_EWIN1lapUzO8ro"),
  ("alg", .str "ES256")]

example : hasIntegrity exHeader = true ∧ exHeader.has "typ" = false := by decide
example : hasIntegrity (.obj [("alg", .str "none")]) = false := by decide

/-! ## SD-JWT (1.1.2.2) -/

/-- A disclosure of Example 4 ("Claim: type ... Disclosure(s): WyJKdFFS...") decodes to a JSON
array whose first element is a salt string, not a digest (Observation 9). -/
example : b64uDecode "WyJKdFFSbm1pbF9rb3BRbXVQcTk0VmZnIiwgInR5cGUiLCAiRXhhbXBsZUJhY2hlbG9yRGVncmVlIl0".toList
    = some (asciiBytes "[\"JtQRnmil_kopQmuPq94Vfg\", \"type\", \"ExampleBachelorDegree\"]") := by
  decide +kernel

example : parseSdJwt "h.p.s~d1~d2~" = some ⟨"h.p.s", ["d1", "d2"], none⟩ := by decide
example : parseSdJwt "h.p.s~d1~kb.p.s" = some ⟨"h.p.s", ["d1"], some "kb.p.s"⟩ := by decide
/-- "If the KB-JWT is not present, the SD-JWT must end with a tilde (~) character." -/
example : parseSdJwt "h.p.s" = none := by decide

example : (verifySdJwt ⟨fun _ => true, fun _ => some .null⟩ "vp+sd-jwt" "h.p.s~").status = false := by
  decide

/-! ## Data URLs and enveloped credentials (3.1.2-3.3.2, 8.4) -/

/-- Example 23 (prefix): "data:application/vp+cose;base64,...". -/
example : parseDataUrl "data:application/vp+cose;base64,0oREoQE4IqBZ" =
    some ⟨"application/vp+cose", true, "0oREoQE4IqBZ"⟩ := by decide
/-- Example 21 (prefix): "data:application/vc+sd-jwt,eyJ...". -/
example : parseDataUrl "data:application/vc+sd-jwt,eyJhbGciOiJFUzM4NCJ9" =
    some ⟨"application/vc+sd-jwt", false, "eyJhbGciOiJFUzM4NCJ9"⟩ := by decide

/-- A COSE enveloped credential must use base64 (3.3.1); a JWT one need not. -/
example : envelopedCredentialOk .cose (.obj [("type", .str "EnvelopedVerifiableCredential"),
    ("id", .str "data:application/vc+cose;base64,0oRD")]) = true := by decide
example : envelopedCredentialOk .cose (.obj [("type", .str "EnvelopedVerifiableCredential"),
    ("id", .str "data:application/vc+cose,0oRD")]) = false := by decide
example : envelopedCredentialOk .jose (.obj [("type", .str "EnvelopedVerifiableCredential"),
    ("id", .str "data:application/vc+jwt,eyJ")]) = true := by decide
/-- A credential that is not enveloped in a presentation breaks "MUST use the Enveloped
Verifiable Credential type". -/
example : presentationCredentialsOk .jose (.obj [("verifiableCredential",
    .arr [.obj [("type", .str "VerifiableCredential")]])]) = false := by decide

/-! ## Key discovery (4) -/

/-- Example 15: a controlled identifier document with a JsonWebKey verification method. -/
def ex15 : Json := .obj
  [("id", .str "https://university.example/issuers/565049"),
   ("verificationMethod", .arr [.obj
     [("id", .str "https://university.example/issuers/565049#key-123"),
      ("type", .str "JsonWebKey"),
      ("controller", .str "https://university.example/issuers/565049"),
      ("publicKeyJwk", .obj [("kty", .str "EC"), ("crv", .str "P-384"), ("alg", .str "ES384"),
        ("x", .str "PxgAmVYOQvSNcMYL2tOzoLwSWn4Ta3tIMPEUKR8pxeb-gmR11-DyKHBoIiY-2LhM"),
        ("y", .str "BZEBTkImVdpwvxR9THIRw16eblnj5-tZa7m-ww5uVd4kyPJNRoWUn2aT9ZuarAe-")])]])]

/-- Example 17's second verification method (type JsonWebKey2020), in a document of its own. -/
def ex17 : Json := .obj
  [("id", .str "did:web:vendor.example"),
   ("verificationMethod", .arr [.obj
     [("id", .str "#z6MkhEdpG12jyQegrr62ACRmNY8gc531W2j9Xo39cHphuCEH"),
      ("type", .str "JsonWebKey2020"),
      ("controller", .str "https://vendor.example"),
      ("publicKeyJwk", .obj [("kty", .str "OKP"), ("crv", .str "Ed25519")])]])]

/-- Fetching the two documents. -/
def exFetch (u : String) : Option Json :=
  if u = "https://university.example/issuers/565049" then some ex15
  else if u = "did:web:vendor.example" then some ex17 else none

/-- Examples 11/15: the `kid` "https://university.example/issuers/565049#key-123" leads to the
P-384 key. -/
example : ((discoverKey exFetch (.obj [("alg", .str "ES384"),
    ("kid", .str "https://university.example/issuers/565049#key-123")])).bind (·.getStr? "crv")) =
    some "P-384" := by decide
/-- Example 17: a verification method of type JsonWebKey2020 is refused ("MUST be JsonWebKey";
Observation 13). -/
example : (discoverKey exFetch (.obj [("kid",
    .str "did:web:vendor.example#z6MkhEdpG12jyQegrr62ACRmNY8gc531W2j9Xo39cHphuCEH")])).isNone = true := by
  decide
/-- A relative `kid` is not an absolute URL. -/
example : (discoverKey exFetch (.obj [("kid", .str "#key-123")])).isNone = true := by decide

/-- 4.2: the thumbprint example. -/
example : kidHasThumbprint
    "https://vendor.example/issuers/42/keys/urn:ietf:params:oauth:jwk-thumbprint:sha-256:NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs" = true := by
  decide

/-- 4.1.2 with Example 10's issuer object. -/
example : issMatches (.obj [("iss", .str "https://university.example/issuers/565049")]) (.obj [])
    (.obj [("issuer", .obj [("id", .str "https://university.example/issuers/565049")])]) = true := by decide
example : issMatches (.obj []) (.obj [("iss", .str "https://other.example")])
    (.obj [("issuer", .str "https://university.example/issuers/14")]) = false := by decide

/-- 1.1.2.1: the claims `vc` and `vp` are forbidden. -/
example : noVcVpClaims (.obj [("vc", .obj [])]) = false := by decide

/-! ## COSE (3.3, 5.3, 8.5) -/

/-- Example 24/25/26 header labels. -/
example : coseHeaderNames.lookup 3 = some "content type" ∧ coseHeaderNames.lookup 16 = some "typ" ∧
    coseHeaderNames.lookup 4 = some "kid" ∧ coseHeaderNames.lookup 15 = some "CWT Claims" := by decide

/-- Bitstring Status List Example 4, "application/vc+cose": the 1232 hex digits as printed,
converted to 616 bytes outside Lean (the kernel is slow on long string literals); the first
12 bytes are checked against the printed hex below. -/
def bslCose : Bytes :=
[
   210, 132, 67, 161, 1, 40, 160, 89, 2, 28, 123, 34, 64, 99, 111, 110, 116, 101, 120, 116, 34, 58, 91, 34,
   104, 116, 116, 112, 115, 58, 47, 47, 119, 119, 119, 46, 119, 51, 46, 111, 114, 103, 47, 110, 115, 47, 99, 114,
   101, 100, 101, 110, 116, 105, 97, 108, 115, 47, 118, 50, 34, 44, 34, 104, 116, 116, 112, 115, 58, 47, 47, 119,
   119, 119, 46, 119, 51, 46, 111, 114, 103, 47, 110, 115, 47, 99, 114, 101, 100, 101, 110, 116, 105, 97, 108, 115,
   47, 101, 120, 97, 109, 112, 108, 101, 115, 47, 118, 50, 34, 93, 44, 34, 105, 100, 34, 58, 34, 104, 116, 116,
   112, 115, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 99, 114, 101, 100, 101, 110, 116,
   105, 97, 108, 115, 47, 50, 51, 56, 57, 52, 54, 55, 50, 51, 57, 52, 34, 44, 34, 116, 121, 112, 101, 34,
   58, 91, 34, 86, 101, 114, 105, 102, 105, 97, 98, 108, 101, 67, 114, 101, 100, 101, 110, 116, 105, 97, 108, 34,
   93, 44, 34, 105, 115, 115, 117, 101, 114, 34, 58, 34, 100, 105, 100, 58, 101, 120, 97, 109, 112, 108, 101, 58,
   49, 50, 51, 52, 53, 34, 44, 34, 118, 97, 108, 105, 100, 70, 114, 111, 109, 34, 58, 34, 50, 48, 50, 49,
   45, 48, 52, 45, 48, 53, 84, 49, 52, 58, 50, 55, 58, 52, 50, 90, 34, 44, 34, 99, 114, 101, 100, 101,
   110, 116, 105, 97, 108, 83, 116, 97, 116, 117, 115, 34, 58, 123, 34, 105, 100, 34, 58, 34, 104, 116, 116, 112,
   115, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 99, 114, 101, 100, 101, 110, 116, 105,
   97, 108, 115, 47, 115, 116, 97, 116, 117, 115, 47, 51, 35, 57, 52, 53, 54, 55, 34, 44, 34, 116, 121, 112,
   101, 34, 58, 34, 66, 105, 116, 115, 116, 114, 105, 110, 103, 83, 116, 97, 116, 117, 115, 76, 105, 115, 116, 69,
   110, 116, 114, 121, 34, 44, 34, 115, 116, 97, 116, 117, 115, 80, 117, 114, 112, 111, 115, 101, 34, 58, 34, 114,
   101, 118, 111, 99, 97, 116, 105, 111, 110, 34, 44, 34, 115, 116, 97, 116, 117, 115, 76, 105, 115, 116, 73, 110,
   100, 101, 120, 34, 58, 34, 57, 52, 53, 54, 55, 34, 44, 34, 115, 116, 97, 116, 117, 115, 76, 105, 115, 116,
   67, 114, 101, 100, 101, 110, 116, 105, 97, 108, 34, 58, 34, 104, 116, 116, 112, 115, 58, 47, 47, 101, 120, 97,
   109, 112, 108, 101, 46, 99, 111, 109, 47, 99, 114, 101, 100, 101, 110, 116, 105, 97, 108, 115, 47, 115, 116, 97,
   116, 117, 115, 47, 51, 34, 125, 44, 34, 99, 114, 101, 100, 101, 110, 116, 105, 97, 108, 83, 117, 98, 106, 101,
   99, 116, 34, 58, 123, 34, 105, 100, 34, 58, 34, 100, 105, 100, 58, 101, 120, 97, 109, 112, 108, 101, 58, 54,
   55, 56, 57, 34, 44, 34, 116, 121, 112, 101, 34, 58, 34, 80, 101, 114, 115, 111, 110, 34, 125, 125, 88, 64,
   31, 11, 14, 108, 225, 119, 99, 5, 129, 122, 22, 107, 145, 103, 29, 77, 26, 29, 167, 230, 140, 233, 17, 196,
   52, 39, 30, 47, 15, 3, 124, 88, 20, 62, 211, 241, 133, 199, 188, 241, 22, 236, 209, 45, 135, 244, 214, 250,
   145, 56, 65, 99, 157, 155, 155, 0, 176, 26, 94, 71, 153, 243, 202, 158]

example : hexBytes "d28443a10128a059021c7b22".toList = some (bslCose.take 12) := by decide
example : bslCose.length * 2 = 1232 := by decide

/-- It is a tagged (18) COSE_Sign1 with a 3-byte protected header, an empty unprotected
header, a 540-byte payload and a 64-byte signature. -/
example : (parseCoseSign1 bslCose).map
    (fun s => (s.protectedBytes, s.payload.length, s.signature.length)) =
    some ([0xa1, 0x01, 0x28], 540, 64) := by decide +kernel

/-- The protected header is {1: -9}: an algorithm and nothing else, so the COSE `typ` (16)
SHOULD of 3.3.1 is not followed by the example. -/
example : cborHeaderMap [0xa1, 0x01, 0x28] = some [(1, .int (-9))] := by decide
example : ¬ CoseTypRecommended .vc [(1, .int (-9))] := fun h => by
  have := h.1; revert this; decide

/-- The payload starts with the JSON text {"@context". -/
example : (parseCoseSign1 bslCose).map (fun s => s.payload.take 11) =
    some (asciiBytes "{\"@context\"") := by decide +kernel

/-! ## A JWS round trip with toy cryptography -/

/-- The toy credential. -/
def toyVc : Json := .obj [("type", .str "VerifiableCredential"), ("issuer", .str "did:ex:1")]
/-- The toy header. -/
def toyHeader : Json := .obj [("alg", .str "ES256"), ("typ", .str "vc+jwt")]
/-- The toy header with alg none. -/
def toyNone : Json := .obj [("alg", .str "none")]

/-- Toy cryptography: JSON text by table, "signature" = length of the signing input. -/
def toyCrypto : Crypto where
  jsonBytes := fun j => if j.beq toyHeader then [1, 2] else if j.beq toyVc then [3, 4, 5]
    else if j.beq toyNone then [6] else []
  parseJson := fun b => if b = [1, 2] then some toyHeader else if b = [3, 4, 5] then some toyVc
    else if b = [6] then some toyNone else none
  sign := fun _ _ si => [si.length % 256]
  verify := fun _ _ si sg => sg == [si.length % 256]

/-- Securing then verifying gives status true, mediaType vc and the credential back. -/
example : let r := verifyJose toyCrypto .null "vc+jwt" (secureJws toyCrypto .null toyHeader toyVc)
    r.status = true ∧ r.mediaType = some .vc ∧ (r.document.map (·.beq toyVc)) = some true := by
  decide
/-- With "alg": "none" the claims set is ignored (1.1.2.1). -/
example : (verifyJose toyCrypto .null "vc+jwt" (secureJws toyCrypto .null toyNone toyVc)).status
    = false := by decide
/-- A tampered signature fails. -/
example : (verifyJose toyCrypto .null "vc+jwt"
    (secureJws toyCrypto .null toyHeader toyVc ++ "A")).status = false := by decide
/-- The 3.1.1 SHOULD on typ holds for the toy header. -/
example : TypCtyRecommended .jose .vc toyHeader :=
  ⟨by decide, fun c h => by rw [show toyHeader.getStr? "cty" = none by decide] at h; cases h⟩

end Owl2Verify.SemWeb.Full.VcExtras.Jose
