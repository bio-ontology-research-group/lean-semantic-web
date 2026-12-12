import Owl2Verify.SemWeb.Full.DidCore.Methods
/-!
# DID Core v1.0: the document's examples, Sections 3 to 6

Each check states the outcome the specification text gives (a DID is valid, a relative DID
URL "will be transformed to an absolute DID URL value of ...", a document conforms, ...) and
is proved by `decide +kernel` on the executable model.  Examples 12 (placeholders `...`
only), 33 to 38 (Verifiable Credentials and JWE, external to this document) and Figure 4's
CBOR box are not checked.
-/

namespace Owl2Verify.SemWeb.Full.DidCore.Examples

open Owl2Verify.SemWeb.Full.DidCore

/-! ## Section 3: DID and DID URL syntax -/

/-- Figure 1 / Example 1: the simple DID. -/
theorem fig1_did : isDid "did:example:123456789abcdefghi" = true := by decide +kernel

/-- Example 2: a DID URL with a path; it is not a DID. -/
theorem ex2_path : isDidUrl "did:example:123456/path" = true ∧ isDid "did:example:123456/path" = false ∧
    (didUrlParts? "did:example:123456/path").map (·.path) = some "/path".toList := by decide +kernel

/-- Example 3: a DID URL with a query. -/
theorem ex3_query : (didUrlParts? "did:example:123456?versionId=1").map (·.query) =
    some (some "versionId=1".toList) := by decide +kernel

/-- Examples 4 and 5: fragments. -/
theorem ex4_ex5_fragment :
    (didUrlParts? "did:example:123#public-key-0").map (·.fragment) = some (some "public-key-0".toList) ∧
    (didUrlParts? "did:example:123#agent").map (·.fragment) = some (some "agent".toList) := by
  decide +kernel

/-- Example 6: service, relativeRef and fragment. -/
theorem ex6 : isDidUrl "did:example:123?service=agent&relativeRef=/credentials#degree" = true ∧
    ((didUrlParts? "did:example:123?service=agent&relativeRef=/credentials#degree").map
      (fun u => parseParams u.query)) = some [("service", "agent"), ("relativeRef", "/credentials")] := by
  decide +kernel

/-- Example 7: the `versionTime` parameter value is a normalised XML datetime (3.2.1). -/
theorem ex7 : isDidUrl "did:example:123?versionTime=2021-05-10T17:00:00Z" = true ∧
    ((didUrlParts? "did:example:123?versionTime=2021-05-10T17:00:00Z").map
      (fun u => (parseParams u.query).all paramOk)) = some true := by decide +kernel

/-- Example 8: `service` and `relativeRef`. -/
theorem ex8 : ((didUrlParts? "did:example:123?service=files&relativeRef=/resume.pdf").map
      (fun u => (parseParams u.query).all paramOk)) = some true := by decide +kernel

/-- 3.2.1: a `versionTime` with sub-second precision or without `Z` is not allowed. -/
theorem versionTime_rules :
    paramOk ("versionTime", "2021-05-10T17:00:00.5Z") = false ∧
    paramOk ("versionTime", "2021-05-10T17:00:00") = false ∧
    paramOk ("versionTime", "2021-05-10T17:00:00+01:00") = false := by decide +kernel

/-- 3.1: what is not a DID: an upper-case method name, an empty or colon-terminated
method-specific id, a malformed percent-encoding, a missing method name. -/
theorem not_dids :
    isDid "did:Example:123" = false ∧ isDid "did:example:" = false ∧
    isDid "did:example:abc:" = false ∧ isDid "did:example:a%2" = false ∧
    isDid "did::123" = false ∧ isDid "DID:example:123" = false := by decide +kernel

/-- 3.1: empty `idchar` runs between colons are allowed (`*( *idchar ":" )`), and so are
percent-encodings. -/
theorem odd_dids : isDid "did:example::a" = true ∧ isDid "did:example:a%3Ab" = true ∧
    isDid "did:example:%2f" = true := by decide +kernel

/-- 3.2 Note: the semicolon is allowed by the grammar (reserved for future use). -/
theorem semicolon_allowed : isDidUrl "did:example:123/a;b=c" = true ∧
    usesSemicolon "did:example:123/a;b=c" = true := by decide +kernel

/-! ### RFC 3986 5.4 reference resolution examples (base `http://a/b/c/d;p?q`) -/

def rfcBase : String := "http://a/b/c/d;p?q"

/-- A sample of RFC 3986 5.4.1 (normal) and 5.4.2 (abnormal) examples. -/
theorem rfc3986_examples :
    ["g:h", "g", "./g", "g/", "/g", "//g", "?y", "g?y", "#s", "g#s", "g?y#s", ";x", "",
     ".", "..", "../g", "../..", "../../g", "../../../g", "/./g", "/../g", "g.", "..g",
     "./../g", "g/./h", "g/../h", "g;x=1/../y"].map (resolveRef rfcBase) =
    ["g:h", "http://a/b/c/g", "http://a/b/c/g", "http://a/b/c/g/", "http://a/g", "http://g",
     "http://a/b/c/d;p?y", "http://a/b/c/g?y", "http://a/b/c/d;p?q#s", "http://a/b/c/g#s",
     "http://a/b/c/g?y#s", "http://a/b/c/;x", "http://a/b/c/d;p?q", "http://a/b/c/",
     "http://a/b/", "http://a/b/g", "http://a/", "http://a/g", "http://a/g", "http://a/g",
     "http://a/g", "http://a/b/c/g.", "http://a/b/c/..g", "http://a/b/g", "http://a/b/c/g/h",
     "http://a/b/c/h", "http://a/b/c/y"] := by decide +kernel

/-! ### 3.2.2 Relative DID URLs -/

/-- Example 9: "the relative DID URL value will be transformed to an absolute DID URL value
of did:example:123456789abcdefghi#key-1". -/
theorem ex9_relative :
    isRelativeDidUrl "#key-1" = true ∧
    resolveDidUrl "did:example:123456789abcdefghi" "#key-1" = "did:example:123456789abcdefghi#key-1" := by
  decide +kernel

/-- Relative query references also give DID URLs. -/
theorem relative_query : resolveDidUrl "did:example:123" "?versionId=1" = "did:example:123?versionId=1" := by
  decide +kernel

/-- Observation 3: "Relative DID URLs MAY contain relative path components", but RFC 3986
resolution against a DID never yields a DID URL with a path: the DID has no authority, so a
path reference replaces the whole `method:msid` path. -/
theorem relative_path_breaks :
    resolveDidUrl "did:example:123" "/path" = "did:/path" ∧ isDidUrl "did:/path" = false ∧
    resolveDidUrl "did:example:123" "key-1" = "did:key-1" ∧ isDidUrl "did:key-1" = false := by
  decide +kernel

/-- Observation 3: with the components 3.2.2 describes (authority = `method:msid`), RFC 3986
recomposition (5.3) writes `//` before the authority, so even Example 9 fails. -/
theorem spec_reading_breaks :
    resolveDidUrlSpecReading "did:example:123456789abcdefghi" "#key-1" =
      "did://example:123456789abcdefghi#key-1" ∧
    isDidUrl "did://example:123456789abcdefghi#key-1" = false ∧
    resolveDidUrlSpecReading "did:example:123" "/path" = "did://example:123/path" := by
  decide +kernel

/-! ## Section 4: data model -/

/-- XML datetimes used by the document (3.2.1, 6.2.1, 7.1.3). -/
theorem datetimes :
    isNormalizedDateTime "2020-12-20T19:17:47Z" = true ∧
    isNormalizedDateTime "2021-05-10T17:00:00Z" = true ∧
    isNormalizedDateTime "2019-03-23T06:35:22Z" = true ∧
    isNormalizedDateTime "2023-08-10T13:40:06Z" = true ∧
    isNormalizedDateTime "2020-02-30T00:00:00Z" = false ∧
    isNormalizedDateTime "2021-02-29T00:00:00Z" = false ∧
    isNormalizedDateTime "2020-02-29T00:00:00Z" = true := by decide +kernel

/-- Normalisation to UTC crosses day, month and year boundaries. -/
theorem normalisation :
    (parseDateTime "2020-12-31T23:30:00-01:00".toList).map printUtc = some "2021-01-01T00:30:00Z".toList ∧
    (parseDateTime "1999-12-31T24:00:00Z".toList).map printUtc = some "2000-01-01T00:00:00Z".toList := by
  decide +kernel

/-- Section 4: a map with a repeated key and a set with a repeated item are not well formed. -/
theorem infra_constraints :
    (Value.map [("a", .null), ("a", .null)]).wf = false ∧
    (Value.set [.string "x", .string "x"]).wf = false ∧
    (Value.list [.string "x", .string "x"]).wf = true := by decide +kernel

/-! ## Section 5: documents -/

def s (x : String) : Value := .string x

def vmMb (id type ctrl key : String) : Value :=
  .map [("id", s id), ("type", s type), ("controller", s ctrl), ("publicKeyMultibase", s key)]

def ctxEd2020 : Value := .list [s didV1Context, s "https://w3id.org/security/suites/ed25519-2020/v1"]

/-- Example 1 (the missing comma after the `@context` array is ignored: Observation 2). -/
def ex1Doc : Value := .map [
  ("id", s "did:example:123456789abcdefghi"),
  ("authentication", .set [vmMb "did:example:123456789abcdefghi#keys-1" "Ed25519VerificationKey2020"
      "did:example:123456789abcdefghi" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"])]

theorem ex1_conforms : checkDocument {} ex1Doc = [] := by decide +kernel

/-- Example 9 (the `...` of the verification method set left out). -/
def ex9Doc : Value := .map [
  ("id", s "did:example:123456789abcdefghi"),
  ("verificationMethod", .set [vmMb "did:example:123456789abcdefghi#key-1" "Ed25519VerificationKey2020"
      "did:example:123456789abcdefghi" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"]),
  ("authentication", .set [s "#key-1"])]

theorem ex9_conforms : checkDocument {} ex9Doc = [] := by decide +kernel

/-- Example 9: the relative reference in `authentication` finds the verification method. -/
theorem ex9_lookup : (relIds ex9Doc "authentication") = ["did:example:123456789abcdefghi#key-1"] ∧
    (findVMIn {} ex9Doc "did:example:123456789abcdefghi#key-1").isSome = true := by decide +kernel

/-- Example 10: the smallest conforming DID document. -/
theorem ex10_conforms : checkDocument {} (.map [("id", s "did:example:123456789abcdefghijk")]) = [] := by
  decide +kernel

/-- Example 11: `controller` (the trailing comma is ignored: Observation 2). -/
def ex11Doc : Value := .map [("id", s "did:example:123456789abcdefghi"),
  ("controller", s "did:example:bcehfew7h32f32h7af3")]

theorem ex11 : checkDocument {} ex11Doc = [] ∧ controllers ex11Doc = ["did:example:bcehfew7h32f32h7af3"] ∧
    subjectIsController ex11Doc = false := by decide +kernel

/-- Example 13 (the `...` entries left out). -/
def ex13Doc : Value := .map [
  ("id", s "did:example:123456789abcdefghi"),
  ("verificationMethod", .set [
    .map [("id", s "did:example:123#_Qq0UL2Fq651Q0Fjd6TvnYE-faHiOpRlPVQcY_-tA4A"),
          ("type", s "JsonWebKey2020"), ("controller", s "did:example:123"),
          ("publicKeyJwk", .map [("crv", s "Ed25519"), ("x", s "VCpo2LMLhn6iWku8MKvSLg2ZAoC-nlOyPVQaO3FxVeQ"),
                                 ("kty", s "OKP"), ("kid", s "_Qq0UL2Fq651Q0Fjd6TvnYE-faHiOpRlPVQcY_-tA4A")])],
    vmMb "did:example:123456789abcdefghi#keys-1" "Ed25519VerificationKey2020"
      "did:example:pqrstuvwxyz0987654321" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"])]

theorem ex13_conforms : checkDocument {} ex13Doc = [] := by decide +kernel

/-- 5.2.1: a JWK with the private member `d`, and a method with two verification material
properties, are refused. -/
def badVm : Value := .map [("id", s "did:example:1#k"), ("type", s "JsonWebKey2020"),
  ("controller", s "did:example:1"),
  ("publicKeyJwk", .map [("kty", s "OKP"), ("d", s "secret")]),
  ("publicKeyMultibase", s "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV")]

theorem bad_vm : checkDocument {} (.map [("id", s "did:example:1"), ("verificationMethod", .set [badVm])]) =
    [.vmMultipleMaterial, .jwkPrivateMember] := by decide +kernel

/-- Example 15 (and Examples 14, 16, 18, 19, which have the same shape): one referenced and
one embedded verification method.  The `...` entries are left out; a `verificationMethod`
entry for `#keys-1` is added so that the reference can be followed. -/
def ex15Doc (rel : String) : Value := .map [
  ("@context", ctxEd2020),
  ("id", s "did:example:123456789abcdefghi"),
  ("verificationMethod", .set [vmMb "did:example:123456789abcdefghi#keys-1" "Ed25519VerificationKey2020"
      "did:example:123456789abcdefghi" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"]),
  (rel, .set [s "did:example:123456789abcdefghi#keys-1",
    vmMb "did:example:123456789abcdefghi#keys-2" "Ed25519VerificationKey2020"
      "did:example:123456789abcdefghi" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"])]

/-- The data model part of Example 15's document (without `@context`). -/
def ex15Model (rel : String) : Value := (ex15Doc rel).erase "@context"

theorem ex14_to_19_conform :
    checkDocument {} (ex15Model "authentication") = [] ∧
    checkDocument {} (ex15Model "assertionMethod") = [] ∧
    checkDocument {} (ex15Model "keyAgreement") = [] ∧
    checkDocument {} (ex15Model "capabilityInvocation") = [] ∧
    checkDocument {} (ex15Model "capabilityDelegation") = [] := by decide +kernel

/-- A verifier that accepts every proof (cryptography is a parameter). -/
def acceptAll : Crypto := ⟨fun _ _ _ => true⟩

def noDocs : String → Option Value := fun _ => none

/-- 5.3: the key embedded in `authentication` can be used for authentication but not for
key agreement ("a verification method in the value of the authentication property cannot be
used to engage in key agreement protocols"). -/
theorem ex15_relationships :
    verifyFor {} acceptAll noDocs (ex15Model "authentication") "authentication"
      "did:example:123456789abcdefghi#keys-2" "m" "p" = true ∧
    verifyFor {} acceptAll noDocs (ex15Model "authentication") "keyAgreement"
      "did:example:123456789abcdefghi#keys-2" "m" "p" = false ∧
    verifyFor {} acceptAll noDocs (ex15Model "authentication") "authentication"
      "did:example:123456789abcdefghi#keys-1" "m" "p" = true := by decide +kernel

def ex10Latest : Value := .map [("id", s "did:example:123456789abcdefghi")]

/-- 5.3 revocation: a key missing from the latest document is revoked and no longer
verifies. -/
theorem revocation :
    revoked {} noDocs ex10Latest "did:example:123456789abcdefghi#keys-2" = true := by
  decide +kernel

/-- Example 17 (key agreement), with its single `@context` entry. -/
def ex17Doc : Value := .map [
  ("@context", s didV1Context),
  ("id", s "did:example:123456789abcdefghi"),
  ("verificationMethod", .set [vmMb "did:example:123456789abcdefghi#keys-1" "Ed25519VerificationKey2020"
      "did:example:123456789abcdefghi" "zH3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV"]),
  ("keyAgreement", .set [s "did:example:123456789abcdefghi#keys-1",
    vmMb "did:example:123#zC9ByQ8aJs8vrNXyDhPHHNNMSHPcaSgNpjjsBYpMMjsTdS" "X25519KeyAgreementKey2019"
      "did:example:123" "z9hFgmPVfmBZwRvFEyniQDBkz9LmV7gDEqytWyGZLmDXE"])]

theorem ex17_model_conforms : checkDocument {} (ex17Doc.erase "@context") = [] := by decide +kernel

/-- Example 20: a service. -/
def ex20Doc : Value := .map [("id", s "did:example:123"),
  ("service", .set [.map [("id", s "did:example:123#linked-domain"), ("type", s "LinkedDomains"),
    ("serviceEndpoint", s "https://bar.example.com")]])]

theorem ex20_conforms : checkDocument {} ex20Doc = [] := by decide +kernel

/-- 5.4: duplicate service ids and a non-normalised endpoint are refused. -/
theorem service_rules :
    checkDocument {} (.map [("id", s "did:example:123"), ("service", .set [
      .map [("id", s "#a"), ("type", s "T"), ("serviceEndpoint", s "https://x.example/")],
      .map [("id", s "did:example:123#a"), ("type", s "T"), ("serviceEndpoint", s "HTTPS://x.example/")]])]) =
    [.serviceEndpointInvalid, .serviceDuplicateId] := by decide +kernel

/-- 5.3: an empty verification relationship is refused ("a set of one or more"). -/
theorem empty_relationship :
    checkDocument {} (.map [("id", s "did:example:123"), ("authentication", .set [])]) =
      [.relEmpty "authentication"] := by decide +kernel

/-- Example 30: four relationships with embedded methods. -/
def ex30Doc : Value := .map [
  ("id", s "did:example:123"),
  ("authentication", .set [vmMb "did:example:123#z6MkecaLyHuYWkayBDLw5ihndj3T1m6zKTGqau3A51G7RBf3"
    "Ed25519VerificationKey2020" "did:example:123" "zAKJP3f7BD6W4iWEQ9jwndVTCBq8ua2Utt8EEjJ6Vxsf"]),
  ("capabilityInvocation", .set [vmMb "did:example:123#z6MkhdmzFu659ZJ4XKj31vtEDmjvsi5yDZG5L7Caz63oP39k"
    "Ed25519VerificationKey2020" "did:example:123" "z4BWwfeqdp1obQptLLMvPNgBw48p7og1ie6Hf9p5nTpNN"]),
  ("capabilityDelegation", .set [vmMb "did:example:123#z6Mkw94ByR26zMSkNdCUi6FNRsWnc2DFEeDXyBGJ5KTzSWyi"
    "Ed25519VerificationKey2020" "did:example:123" "zHgo9PAmfeoxHG8Mn2XHXamxnnSwPpkyBHAMNF3VyXJCL"]),
  ("assertionMethod", .set [vmMb "did:example:123#z6MkiukuAuQAE8ozxvmahnQGzApvtW7KT5XXKfojjwbdEomY"
    "Ed25519VerificationKey2020" "did:example:123" "z5TVraf9itbKXrRvt2DSS95Gw4vqU3CHAdetoufdcKazA"])]

theorem ex30_conforms : checkDocument {} ex30Doc = [] := by decide +kernel

/-- Examples 31 and 32 have no `id`, so as printed they are not conforming DID documents
(5.1.1 "MUST exist in the root map"; Observation 4).  Shown on the first method of
Example 32. -/
theorem ex32_no_id :
    checkDocument {} (.map [("verificationMethod", .set [.map [("id", s "did:example:123#key-0"),
      ("type", s "Ed25519VerificationKey2018"), ("controller", s "did:example:123"),
      ("publicKeyBase58", s "3M5RCDjPTWPkKSN3sxUmmMqHbmRPegYP1tjcKyrDbt9J")]])]) = [.idMissing] := by
  decide +kernel

/-- Figure 4 / Figure 5: the INFRA box writes `"id" → "example:123"`, which is not a DID; the
JSON boxes write `did:example:123` (Observation 4). -/
theorem fig4_id : isDid "example:123" = false ∧ isDid "did:example:123" = true := by decide +kernel

/-! ## Section 6: representations -/

/-- Example 21 as a data model value. -/
def ex21Doc : Value := .map [
  ("id", s "did:example:123456789abcdefghi"),
  ("authentication", .set [.map [("id", s "did:example:123456789abcdefghi#keys-1"),
    ("type", s "Ed25519VerificationKey2018"), ("controller", s "did:example:123456789abcdefghi"),
    ("publicKeyBase58", s "H3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV")]])]

/-- Example 21 as JSON. -/
def ex21Json : Json := .obj [
  ("id", .str "did:example:123456789abcdefghi"),
  ("authentication", .arr [.obj [("id", .str "did:example:123456789abcdefghi#keys-1"),
    ("type", .str "Ed25519VerificationKey2018"), ("controller", .str "did:example:123456789abcdefghi"),
    ("publicKeyBase58", .str "H3C2AVvLMv6gmMNam3uVAjZpfkcJCwDwnZn6z3wXmqPV")]])]

/-- 6.2.1 / 6.2.2 on Example 21: production gives the JSON of the example with media type
`application/did+json`; consumption gives the data model back. -/
theorem ex21_roundtrip :
    (match produceJson {} ex21Doc [] with
     | .ok (j, mt) => j == ex21Json && mt == "application/did+json"
     | .error _ => false) = true ∧
    (match consumeJson {} ex21Json with
     | .ok (d, rse) => d.beq ex21Doc && rse.isEmpty
     | .error _ => false) = true := by decide +kernel

/-- 6.2.2: a root element that is not a JSON Object is an error. -/
theorem json_root_not_object :
    (match consumeJson {} (.arr []) with | .error .rootNotObject => true | _ => false) = true := by
  decide +kernel

/-- Examples 22 and 23: valid `@context` serializations; a context that does not start with
the DID v1 context is not. -/
theorem ex22_ex23 :
    contextOk (.str "https://www.w3.org/ns/did/v1") = true ∧
    contextOk (.arr [.str "https://www.w3.org/ns/did/v1", .str "https://did-method-extension.example/v1"]) = true ∧
    contextOk (.arr [.str "https://did-method-extension.example/v1", .str "https://www.w3.org/ns/did/v1"]) = false := by
  decide +kernel

/-- 6.3.1: JSON-LD production of Example 30 with its `@context` puts the DID v1 context
first and returns `application/did+ld+json`; 6.3.2 consumption gives the document back. -/
theorem ex30_jsonld :
    (match produceJsonLd {} ex30Doc [("@context", ctxEd2020)] with
     | .ok (j, mt) =>
       mt == "application/did+ld+json" &&
       (match j.get? "@context" with | some c => contextOk c | none => false) &&
       (match consumeJsonLd {} {} j with
        | .ok (d, _) => d.beq ex30Doc
        | .error _ => false)
     | .error _ => false) = true := by decide +kernel

/-- Observation 7: Example 17 has only the DID v1 context, which defines neither
`publicKeyMultibase` nor the key type's terms; a JSON-LD consumer that follows the SHOULD of
6.3.2 drops `publicKeyMultibase`, and the resulting document is no longer conforming. -/
theorem ex17_jsonld_drops_material :
    (match consumeJsonLd {} {} (produceJ ex17Doc) with
     | .error (.nonConforming vs) => vs.contains .vmMaterialMissing
     | _ => false) = true := by decide +kernel

/-- Observation 8: JSON production of a datetime "normalized to UTC 00:00:00 and without
sub-second decimal precision" maps two different data model datetimes to the same JSON, so
the datetime round trip is lossy, against 1.4 ("lossless") and the Section 4 datetime
("capable of losslessly expressing all values expressible by a dateTime"). -/
theorem datetime_lossy :
    let t1 : DateTime := { year := 2020, month := 12, day := 20, hour := 19, minute := 17, second := 47,
                            frac := [5], tz := some 0 }
    let t2 : DateTime := { t1 with frac := [] }
    t1 ≠ t2 ∧ (produceJ (.datetime t1)).beq (produceJ (.datetime t2)) = true := by
  decide +kernel

/-- A datetime that is already normalised survives the round trip. -/
theorem datetime_roundtrip :
    let t : DateTime := { year := 2020, month := 12, day := 20, hour := 19, minute := 17, second := 47,
                           frac := [], tz := some 0 }
    (match consumeJ .datetime (produceJ (.datetime t)) with
     | .ok (.datetime t') => decide (t' = t)
     | _ => false) = true := by decide +kernel

/-- 6.2.2: a number without fractional component is an integer unless the entry is a
double; with fractional digits it is a double. -/
theorem numbers :
    (match consumeJ .unknown (.num 7 0) with | .ok (.integer 7) => true | _ => false) = true ∧
    (match consumeJ .double (.num 7 0) with | .ok (.double ⟨7, 0⟩) => true | _ => false) = true ∧
    (match consumeJ .unknown (.num 75 1) with | .ok (.double ⟨75, 1⟩) => true | _ => false) = true ∧
    printNum 250 2 = "2.50".toList ∧ printNum (-5) 2 = "-0.05".toList := by decide +kernel

/-- 6.2.2: without a type hint a JSON array is consumed as a list, so a set under an
unregistered property comes back as a list (Observation 10). -/
theorem unknown_set_becomes_list :
    (match consumeJ (.map []) (produceJ (.map [("ext", .set [s "a", s "b"])])) with
     | .ok v => v.beq (.map [("ext", .list [s "a", s "b"])])
     | .error _ => false) = true := by decide +kernel

/-- JSON text of a small value (RFC 8259). -/
theorem print_example :
    (Json.obj [("id", .str "did:example:123"), ("n", .num 15 1), ("q", .str "a\"b")]).print =
      "{\"id\":\"did:example:123\",\"n\":1.5,\"q\":\"a\\\"b\"}" := by decide +kernel

end Owl2Verify.SemWeb.Full.DidCore.Examples
