import Owl2Verify.SemWeb.Full.Did11.Methods
/-!
# DID v1.1: the document's examples, checked

Examples 1-15 and Figure 3 of the DID 1.1 Candidate Recommendation (5 March 2026).  Inline
comments (`// external ...`) and ellipses (`...`) are removed, as 1.4 asks.  All checks use
`defaultParams` (approximate URL / Multibase / JWK checks) and a fixture codec (datetimes and
doubles as strings; no example contains either).
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- Fixture codec for the examples (not lawful for doubles; no example uses one). -/
def fixtureCodecs : Codecs String String where
  printDatetime d := d
  parseDatetime s := some s
  doubleToJson _ := ⟨false, 0, [0]⟩
  doubleOfJson _ := some "0.0"

def str (s : String) : V := .string s

/-- A verification method map. -/
def vmMb (id ty ctl mb : String) : V :=
  .map [("id", str id), ("type", str ty), ("controller", str ctl), ("publicKeyMultibase", str mb)]

def vmJwk (id ctl : String) (jwk : List (String × V)) : V :=
  .map [("id", str id), ("type", str "JsonWebKey"), ("controller", str ctl),
        ("publicKeyJwk", .map jwk)]

def ctx11 : Rse String String := [("@context", str didV11Context)]

/-- Round trip of a document through the JSON representation (production, then consumption
with media type `application/did`). -/
def jsonRoundTrip (doc : V) (rse : Rse String String) : Bool :=
  match produceJson defaultParams fixtureCodecs doc rse with
  | .ok (j, mt) =>
    mt == mediaTypeDid &&
    (match consumeJson defaultParams fixtureCodecs coreRseKeys mt j with
     | .ok (d, r) => d.beq doc && Value.beqMap r rse
     | .error _ => false)
  | .error _ => false

/-! ## Section 1 and 3 -/

/-- Figure 1 / 1.1: "did:example:123456789abcdefghi" is a DID: scheme, method, method-specific id. -/
theorem fig1_did : isDid "did:example:123456789abcdefghi" = true ∧
    (didUrlParts? "did:example:123456789abcdefghi").map (fun u => (u.methodName, u.msid)) =
      some ("example".toList, "123456789abcdefghi".toList) := by decide +kernel

/-- Example 1: a simple DID document (one embedded authentication method). -/
def example1 : V := .map [("id", str "did:example:123456789abcdefghi"),
  ("authentication", .set [vmMb "did:example:123456789abcdefghi#keys-1" "Multikey"
    "did:example:123456789abcdefghi" "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"])]

theorem example1_conforms : checkDocument defaultParams example1 = true ∧
    jsonRoundTrip example1 ctx11 = true := by decide +kernel

/-- Example 2: a DID URL with a path; it is not a DID. -/
theorem example2_path : isDidUrl "did:example:123456/path" = true ∧
    isDid "did:example:123456/path" = false ∧
    (didUrlParts? "did:example:123456/path").map (·.path) = some "/path".toList := by
  decide +kernel

/-- Example 3: a DID URL with a query. -/
theorem example3_query :
    (didUrlParts? "did:example:123456?versionId=1").map (·.query) =
      some (some "versionId=1".toList) := by decide +kernel

/-- Examples 4 and 5: DID fragments. -/
theorem example4_5_fragment :
    (didUrlParts? "did:example:123#public-key-1").map (·.fragment) =
      some (some "public-key-1".toList) ∧
    (didUrlParts? "did:example:123#service-5").map (·.fragment) =
      some (some "service-5".toList) := by decide +kernel

/-- 3.1 ABNF: upper-case method names, empty method-specific ids and a trailing colon are not
allowed; percent-encoding and empty colon-separated segments are. -/
theorem abnf_edge_cases :
    isDid "did:Example:123" = false ∧ isDid "DID:example:123" = false ∧
    isDid "did:example:" = false ∧ isDid "did:example:123:" = false ∧
    isDid "did::123" = false ∧ isDid "did:example:%2F" = true ∧
    isDid "did:example:%2" = false ∧ isDid "did:example::a" = true ∧
    isDid "did:example:a~b" = false ∧ isDidUrl "did:example:a/b~c" = true := by
  decide +kernel

/-- 3.2 note: the semicolon is allowed by the DID URL syntax but reserved. -/
theorem semicolon_allowed : isDidUrl "did:example:123/a;b=c" = true ∧
    usesSemicolon "did:example:123/a;b=c" = true := by decide +kernel

/-- Example 6: a relative DID URL in `authentication`; it resolves to the absolute DID URL of
the verification method. -/
def example6 : V := .map [("id", str "did:example:123456789abcdefghi"),
  ("verificationMethod", .set [vmMb "did:example:123456789abcdefghi#key-1" "Multikey"
    "did:example:123456789abcdefghi" "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("authentication", .set [str "#key-1"])]

theorem example6_conforms : checkDocument defaultParams example6 = true ∧
    relationshipTargets example6 "authentication" = ["did:example:123456789abcdefghi#key-1"] ∧
    (simpleFragmentResolution.resolve example6 "did:example:123456789abcdefghi#key-1").isSome =
      true := by
  decide +kernel

/-! ## Section 5 -/

/-- Example 7: a document with only `id`. -/
theorem example7 : checkDocument defaultParams
    (.map [("id", str "did:example:123456789abcdefghijk")] : V) = true := by decide +kernel

/-- Example 8: a document with a `controller`. -/
theorem example8 : checkDocument defaultParams
    (.map [("id", str "did:example:123456789abcdefghi"),
           ("controller", str "did:example:bcehfew7h32f32h7af3")] : V) = true := by
  decide +kernel

/-- 5.1.1 / 5.1.3: an `id` or `controller` with a query or fragment is rejected. -/
theorem identifier_restrictions :
    checkDocument defaultParams (.map [("id", str "did:example:123#frag")] : V) = false ∧
    checkDocument defaultParams (.map [("id", str "did:example:123"),
      ("controller", str "did:example:456?q=1")] : V) = false ∧
    checkDocument defaultParams (.map [("controller", str "did:example:456")] : V) = false := by
  decide +kernel

/-- Service table: `serviceEndpoint` strings must be URLs; a set must be nonempty. -/
theorem service_rules :
    checkService defaultParams (.map [("id", str "did:example:123#linked-domain"),
      ("type", str "LinkedDomains"), ("serviceEndpoint", str "https://bar.example.com")] : V) =
      true ∧
    checkService defaultParams (.map [("id", str "did:example:123#s"),
      ("type", .set [str "A", str "B"]),
      ("serviceEndpoint", .set [str "https://a.example", .map [("uri", str "x")]])] : V) = true ∧
    checkService defaultParams (.map [("id", str "did:example:123#s"), ("type", str "A"),
      ("serviceEndpoint", str "not a url")] : V) = false ∧
    checkService defaultParams (.map [("id", str "did:example:123#s"), ("type", str "A"),
      ("serviceEndpoint", .set [])] : V) = false := by
  decide +kernel

/-! ## Section 6 -/

/-- Example 9: the JSON representation round trip, media type `application/did`. -/
theorem example9_json : jsonRoundTrip example1 ctx11 = true ∧
    looksLikeDidDocument (rootObject fixtureCodecs
      [("id", str "did:example:123456789abcdefghi")] ctx11) = true := by decide +kernel

/-- Examples 10 and 11: valid `@context` values; a context whose first item is the DID 1.0
context is not valid for 1.1. -/
theorem example10_11_context :
    contextJsonOk (.str "https://www.w3.org/ns/did/v1.1") = true ∧
    contextJsonOk (.arr [.str "https://www.w3.org/ns/did/v1.1",
      .str "https://did-method-extension.example/v1"]) = true ∧
    contextJsonOk (.arr [.str "https://www.w3.org/ns/did/v1",
      .str "https://www.w3.org/ns/did/v1.1"]) = false := by decide +kernel

/-- 6.2.3: JSON-LD production requires the `@context` entry. -/
theorem jsonld_needs_context :
    (match produceJsonLd defaultParams fixtureCodecs example1 [] with
     | .ok _ => false | .error _ => true) = true ∧
    (match produceJsonLd defaultParams fixtureCodecs example1 ctx11 with
     | .ok (_, mt) => mt == mediaTypeDid | .error _ => false) = true := by decide +kernel

/-- 6.2.2: a root element that is not a JSON Object is an error; so is another media type. -/
theorem consume_errors :
    (match consumeJson defaultParams fixtureCodecs coreRseKeys mediaTypeDid (.arr []) with
     | .ok _ => false | .error _ => true) = true ∧
    (match consumeJson defaultParams fixtureCodecs coreRseKeys "application/json"
        (.obj [("id", .str "did:example:123")]) with
     | .ok _ => false | .error _ => true) = true := by decide +kernel

/-- Figure 3 (production and consumption): the JSON form round-trips.  The figure's own INFRA
notation gives `"id" → "example:123"`, which is not a DID (Observation 3). -/
def figure3 : V := .map [("id", str "did:example:123"),
  ("verificationMethod", .set [vmMb "did:example:123#keys-1" "Multikey" "did:example:123"
    "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("authentication", .set [str "did:example:123#keys-1"])]

theorem figure3_checks : jsonRoundTrip figure3 ctx11 = true ∧ jsonRoundTrip figure3 [] = true ∧
    isDid "example:123" = false := by decide +kernel

/-- The verification relationship rows read literally ("a string which conforms to rules
defined in Section 3.1 DID Syntax") reject Figure 3's `"did:example:123#keys-1"` and Example
6's `"#key-1"` (Observation 2). -/
theorem relationship_table_literal :
    checkDocumentWith defaultParams relRefTable figure3 = false ∧
    checkDocumentWith defaultParams relRefTable example6 = false ∧
    checkDocument defaultParams figure3 = true := by decide +kernel

/-! ## Appendix A.1 -/

/-- Example 12 (four relationships, embedded Multikey methods). -/
def example12 : V := .map [("id", str "did:example:123"),
  ("authentication", .set [vmMb "did:example:123#z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"
    "Multikey" "did:example:123" "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("capabilityInvocation", .set [vmMb "did:example:123#z6Mkvtac9bidSz9bBttzn7Yg3oCDHvMY2FtkFLs6SXRQGdQR"
    "Multikey" "did:example:123" "z6Mkvtac9bidSz9bBttzn7Yg3oCDHvMY2FtkFLs6SXRQGdQR"]),
  ("capabilityDelegation", .set [vmMb "did:example:123#z6MknxsdF4CGVxhRNsx6TvXPFczaHEkajKBBwu75uwBmgpom"
    "Multikey" "did:example:123" "z6MknxsdF4CGVxhRNsx6TvXPFczaHEkajKBBwu75uwBmgpom"]),
  ("assertionMethod", .set [vmMb "did:example:123#z6MkgYhVuWq4hyc7ZKBGhsY7pb5Bc8V6VPXGPG3EPja8JBFR"
    "Multikey" "did:example:123" "z6MkgYhVuWq4hyc7ZKBGhsY7pb5Bc8V6VPXGPG3EPja8JBFR"])]

/-- Example 13 (JsonWebKey methods; two of the eight shown). -/
def example13 : V := .map [("id", str "did:example:123"),
  ("verificationMethod", .set [
    vmJwk "did:example:123#key-0" "did:example:123" [("kty", str "OKP"), ("crv", str "Ed25519"),
      ("x", str "VCpo2LMLhn6iWku8MKvSLg2ZAoC-nlOyPVQaO3FxVeQ")],
    vmJwk "did:example:123#key-7" "did:example:123" [("kty", str "RSA"), ("e", str "AQAB"),
      ("n", str "UkhWaGJGOUZRMTlFVWtKSElBdENGV2hlU1F2djFNRXh1NVJMQ01UNGpWazlraEpLdjhK")]])]

/-- Example 15: a relative DID URL as a verification method `id` and in relationships; the
relative and the absolute reference denote the same method. -/
def example15 : V := .map [("id", str "did:example:123"),
  ("verificationMethod", .set [vmMb "#key-1" "Ed25519VerificationKey2020" "did:example:123"
    "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("authentication", .set [str "#key-1"]),
  ("capabilityInvocation", .set [str "#key-1"]),
  ("capabilityDelegation", .set [str "#key-1"]),
  ("assertionMethod", .set [str "did:example:123#key-1"])]

theorem appendixA_conform :
    checkDocument defaultParams example12 = true ∧ jsonRoundTrip example12 ctx11 = true ∧
    checkDocument defaultParams example13 = true ∧ jsonRoundTrip example13 ctx11 = true ∧
    checkDocument defaultParams example15 = true := by decide +kernel

theorem example15_relative_equals_absolute :
    relationshipTargets example15 "authentication" = relationshipTargets example15 "assertionMethod" ∧
    relationshipTargets example15 "assertionMethod" = ["did:example:123#key-1"] ∧
    (simpleFragmentResolution.resolve example15 "did:example:123#key-1").isSome = true := by
  decide +kernel

/-- 5.1.3: fragment identifiers expected to be unique; a document reusing one is flagged. -/
theorem fragments_unique_check :
    fragmentsUnique example13 = true ∧
    fragmentsUnique (.map [("id", str "did:example:123"), ("verificationMethod", .set [
      vmMb "did:example:123#k" "Multikey" "did:example:123" "z1",
      vmMb "did:example:123#k" "JsonWebKey" "did:example:123" "z2"])] : V) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Did11
