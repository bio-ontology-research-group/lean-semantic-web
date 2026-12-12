import Owl2Verify.SemWeb.Full.Vcalm.Interact
/-!
# VCALM v1.0: the document's examples, checked

Every example of the specification that has checkable content is transcribed as a `Json`
value (long base-encoded values shortened where they play no role, as noted) and checked with
`decide +kernel` against the definitions of the translation.  Expected values come from the
text around each example ("Valid example values include", "might respond", the schemas).
A run of the reference workflow engine on Example 15 closes the file.
-/

namespace Owl2Verify.SemWeb.Full.Vcalm.Examples

open Owl2Verify.SemWeb.Full.Vcalm

/-! Short constructors. -/
abbrev s (x : String) : Json := .str x
abbrev o (kvs : List (String × Json)) : Json := .obj kvs
abbrev a (xs : List Json) : Json := .arr xs

/-- A URL test for the examples (the URL Standard is a parameter of the translation). -/
def exUrl (u : String) : Bool :=
  startsWith u "https://" || startsWith u "did:" || startsWith u "openid4vp://" || startsWith u "urn:"

/-! ## 2.4 Authorization: Example 1 and the delegated subsets; OAuth 2.0 scopes -/

def ex1 : Zcap :=
  { controller := "did:key:z6MknBxrctS4KsfiBsEaXsfnrnfNYTvDjVpLYYUAN6PX2EfG"
    invocationTarget := "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822/exchanges"
    allowedAction := [.write, .read] }

def client1 : String := "did:key:z6MknBxrctS4KsfiBsEaXsfnrnfNYTvDjVpLYYUAN6PX2EfG"

/-- Example 1: the coordinator ZCAP covers creating an exchange and reading any exchange of the
workflow, not the workflow configuration itself. -/
example :
    zcapPermits (fun _ => true) ex1 client1 .write
      "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822/exchanges" = true ∧
    zcapPermits (fun _ => true) ex1 client1 .read
      "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822/exchanges/z1ACK" = true ∧
    zcapPermits (fun _ => true) ex1 client1 .read
      "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822" = false ∧
    zcapPermits (fun _ => true) ex1 "did:example:other" .read
      "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822/exchanges" = false := by
  decide +kernel

/-- The issuance subset: `write` only on `/credentials/issue`. -/
def exIssueZcap : Zcap :=
  { controller := client1
    invocationTarget := "https://vcalm-instances.example.com/issuers/b77c9b57-c321-4d14-902c-8f442a37707d/credentials/issue"
    allowedAction := [.write] }

example :
    zcapPermits (fun _ => true) exIssueZcap client1 .write exIssueZcap.invocationTarget = true ∧
    zcapPermits (fun _ => true) exIssueZcap client1 .read exIssueZcap.invocationTarget = false := by
  decide +kernel

/-- The example scopes of 2.4 all follow the scope grammar. -/
example : ["read:/", "write:/", "write:/exchanges", "read:/exchanges", "write:/credentials/issue"].all
    (fun x => (parseScope x).isSome) = true := by decide +kernel

example : parseScope "admin:/" = none ∧ parseScope "read:exchanges" = none := by decide +kernel

def exToken : AccessToken :=
  { aud := "https://vcalm-instances.example.com/workflows/a6513552-8e5a-4efa-b36e-1fb2a8e06822"
    scopes := ["write:/exchanges", "read:/exchanges"] }

/-- "write:/exchanges would allow a client to create an exchange on a particular workflow
instance"; the token is pinned to its audience. -/
example :
    tokenPermits exToken exToken.aud .write "/exchanges" = true ∧
    tokenPermits exToken exToken.aud .read "/exchanges/z1ACK" = true ∧
    tokenPermits exToken "https://vcalm-instances.example.com/workflows/other" .write "/exchanges" = false ∧
    tokenPermits exToken exToken.aud .write "/credentials/issue" = false := by
  decide +kernel

/-- The prefix rule read literally: `read:/exchanges` also covers `/exchanges-archive`
(Observation). -/
theorem scope_prefix_literal :
    tokenPermits exToken exToken.aud .read "/exchanges-archive" = true := by decide +kernel

/-- Example 1's time values have a seconds field of 73 ("2027-06-30T16:45:73Z"), outside the
XML Schema `dateTime` range 00-59 (Observation). -/
def secondsField (t : String) : Nat :=
  match splitL ':' t.toList with
  | [_, _, sec] => (sec.takeWhile isDig).foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  | _ => 0

theorem ex1_seconds_out_of_range : secondsField "2027-06-30T16:45:73Z" = 73 ∧ ¬ (73 < 60) := by
  decide +kernel

/-! ## 3.4 Requests: Examples 2 to 14 -/

def ex2 : Json :=
  o [("query", a [o [("type", s "QueryByExample")]]), ("domain", s "domain.example"),
     ("challenge", s "f63cb0d2-760e-11f0-a2b1-67febb854a5f")]

def jwk1 : Json :=
  o [("kty", s "EC"), ("crv", s "P-256"), ("use", s "enc"), ("kid", s "ex-enc-1"),
     ("x", s "MKBCTNIcKUSDii11ySs3526iDZ8AiTo7Tu6KPAqv7D4"), ("y", s "4Etl6SRW2YiLUrN5vfvVHuhp7x8PxltmWWlbbM4IFyM")]

def ex3 : Json :=
  o [("query", a [o [("type", s "QueryByExample"), ("credentialQuery", o [
        ("reason", s "Please present your mDL to complete age verification."),
        ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2"]),
                       ("type", s "Iso18013DriversLicense")])])]]),
     ("challenge", s "f63cb0d2-760e-11f0-a2b1-67febb854a5f"), ("domain", s "verifier.example"),
     ("acceptedEncryption", o [("required", .bool false), ("jwks", a [jwk1])])]

def ex4 : Json :=
  o [("@context", a [s "https://www.w3.org/ns/credentials/v2"]),
     ("type", s "EnvelopedVerifiablePresentation"),
     ("id", s "data:application/jwt,eyJhbGciOiJFQ0RILUVTIiwiZW5jIjoiQTEyOEdDTSIsImtpZCI6ImV4LWVuYy0xIn0.encryptedKey.iv.ciphertext.tag")]

example : vprOk ex2 = true ∧ vprOk ex3 = true := by decide +kernel

/-- Example 4 has the encrypted-response shape (five segments, `data:application/jwt`) and
satisfies the `EnvelopedVerifiablePresentation` schema. -/
example : encryptedEnvelopeOk ex4 = true ∧ envelopedVpS.ok ex4 = true := by decide +kernel

/-- A JWK with private key material is rejected (3.4.1 "Private key material MUST NOT be
included"). -/
example : acceptedEncryptionOk (o [("required", .bool true), ("jwks", a [jwk1.set "d" (s "secret")])]) = false := by
  decide +kernel

def ex5cq : Json :=
  o [("reason", s "We need to know if you are an alumni of this school."),
     ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
                    ("type", s "ExampleAlumniCredential"),
                    ("credentialSubject", o [("type", s "Alumni")])]),
     ("acceptedIssuers", a [o [("id", s "did:web:authority.example")], s "did:web:different-issuer.example"])]

def ex5 : Json :=
  o [("query", a [o [("type", s "QueryByExample"), ("credentialQuery", ex5cq)]]),
     ("challenge", s "3182bdea-63d9-11ea-b6de-3b7c1404d57f"), ("domain", s "reunion.example")]

/-- The four "Valid example values" of `acceptedIssuers` items. -/
example : [s "did:web:red-issuer.example", s "https://blue-issuer.example/",
    o [("id", s "did:web:green-issuer.example")],
    o [("recognizedIn", o [("id", s "https://url.example/list.vc"), ("type", s "RecognizedEntityCredential")])]].all
    (acceptedIssuerItemOk exUrl) = true := by decide +kernel

def ex6cq : Json :=
  o [("reason", s "Please present your PermanentResidentCard to complete the verification process."),
     ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://w3id.org/citizenship/v3"]),
                    ("type", a [s "PermanentResidentCard"]),
                    ("credentialSubject", o [("birthCountry", s "")])]),
     ("acceptedCryptosuites", a [o [("cryptosuite", s "eddsa-rdfc-2022")], o [("cryptosuite", s "ecdsa-rdfc-2019")],
        o [("cryptosuite", s "bbs-2023")], o [("cryptosuite", s "ecdsa-sd-2023")]]),
     ("acceptedEnvelopes", a [o [("mediaType", s "application/jwt")], o [("mediaType", s "application/vc+sd-jwt")]])]

example : vprOk ex5 = true ∧ credentialQueryOk exUrl ex5cq = true ∧ credentialQueryOk exUrl ex6cq = true := by
  decide +kernel

/-- Example 5 / 6 matching: an alumni credential from an accepted issuer matches; a credential
from another issuer does not.  Example 6: `"birthCountry": ""` asks for the field with no
expected value, and the proof must use a listed suite. -/
def alumniVc (iss : String) : Json :=
  o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
     ("type", a [s "VerifiableCredential", s "ExampleAlumniCredential"]),
     ("issuer", s iss),
     ("credentialSubject", o [("id", s "did:example:abc"), ("type", s "Alumni")])]

def prcVc (suite : String) : Json :=
  o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://w3id.org/citizenship/v3"]),
     ("type", a [s "VerifiableCredential", s "PermanentResidentCard"]),
     ("issuer", s "did:web:gov.example"),
     ("credentialSubject", o [("birthCountry", s "Bahamas")]),
     ("proof", o [("type", s "DataIntegrityProof"), ("cryptosuite", s suite)])]

def noRecog : QbeEnv := ⟨fun _ _ => false⟩

example :
    qbeMatches noRecog ex5cq (alumniVc "did:web:authority.example") = true ∧
    qbeMatches noRecog ex5cq (alumniVc "did:web:different-issuer.example") = true ∧
    qbeMatches noRecog ex5cq (alumniVc "did:web:elsewhere.example") = false ∧
    qbeMatches noRecog ex6cq (prcVc "bbs-2023") = true ∧
    qbeMatches noRecog ex6cq (prcVc "rsa-2000") = false := by
  decide +kernel

def ex7q : Json := o [("type", s "DIDAuthentication"), ("acceptedMethods", a [o [("method", s "example")]])]
def ex7 : Json := o [("query", a [ex7q]), ("challenge", s "99612b24-63d9-11ea-b99f-4f66f3e4f81a"),
  ("domain", s "example.com")]

def ex8 : Json :=
  o [("@context", a [s "https://www.w3.org/ns/credentials/v2"]), ("type", s "VerifiablePresentation"),
     ("holder", s "did:example:12345"),
     ("proof", o [("type", s "DataIntegrityProof"), ("cryptosuite", s "eddsa-rdfc-2022"),
        ("verificationMethod", s "did:example:12345#key-1"),
        ("challenge", s "99612b24-63d9-11ea-b99f-4f66f3e4f81a"), ("domain", s "example.com"),
        ("created", s "2024-02-25T14:58:42Z"), ("proofPurpose", s "authentication"),
        ("proofValue", s "z3FXQjecWufY46...UAUL5n2Brbx")])]

/-- Example 8 is a correct response to Example 7 (3.4.3.2); with another domain it is not. -/
example : didAuthQueryOk ex7q = true ∧ vprOk ex7 = true ∧ didAuthResponseOk ex7 ex7q ex8 = true ∧
    didAuthResponseOk (ex7.set "domain" (s "evil.example")) ex7q ex8 = false := by
  decide +kernel

def ex9q : Json := o [("type", s "DIDAuthentication"), ("acceptedMethods", a [o [("method", s "key")]]),
  ("acceptedCryptosuites", a [o [("cryptosuite", s "ecdsa-rdfc-2019")]])]

def ex10 : Json :=
  o [("query", a [
        o [("type", s "DIDAuthentication"), ("acceptedMethods", a [o [("method", s "key")], o [("method", s "web")]]),
           ("acceptedCryptosuites", a [o [("cryptosuite", s "ecdsa-rdfc-2019")]])],
        o [("type", s "DIDAuthentication"), ("required", .bool false),
           ("acceptedMethods", a [o [("method", s "key")], o [("method", s "web")]]),
           ("acceptedCryptosuites", a [o [("cryptosuite", s "bbs-2023")]])]]),
     ("challenge", s "zLEwtBYgQVNR4tyeo"), ("domain", s "didauth.example")]

example : didAuthQueryOk ex9q = true ∧ vprOk ex10 = true ∧ (vprQueries ex10).all didAuthQueryOk = true := by
  decide +kernel

/-- Example 9's prose says "the DID Web method", its query lists only `key` (Observation): a
`did:web` holder does not satisfy it. -/
example : didAuthResponseOk (o [("query", a [ex9q])]) ex9q
    (o [("type", s "VerifiablePresentation"), ("holder", s "did:web:holder.example"),
        ("proof", o [("cryptosuite", s "ecdsa-rdfc-2019")])]) = false := by decide +kernel

/-- Example 10: `required` (in the second query) is not defined anywhere in the document;
under 3.4.5 both ungrouped queries are in one "AND" group, so the "optional" BBS proof is in
fact required (Observation). -/
example : vprSatisfied (fun q => !(q.has "required")) (vprQueries ex10) = false := by decide +kernel

def ex12 : Json :=
  o [("type", s "AuthorizationCapabilityQuery"), ("capabilityQuery", a [
      o [("referenceId", s "a-memorable-name"), ("allowedAction", a [s "read", s "write"]),
         ("controller", s "did:example:1234"), ("invocationTarget", o [("type", s "urn:edv:documents")])],
      o [("referenceId", s "another-memorable-name"), ("allowedAction", s "sign"),
         ("controller", s "did:example:1234"),
         ("invocationTarget", o [("type", s "Multikey"), ("proofPurpose", s "assertionMethod")])]]),
     ("challenge", s "111112b24-63d9-11ea-b99f-4f66f3e4f81a")]

example : zcapQueryShape ex12 = true := by decide +kernel

def ex13 : List Json :=
  [o [("type", s "QueryByExample"), ("group", s "certification")],
   o [("type", s "DigitalCredentialQueryLanguage"), ("group", s "certification")]]

def ex14 : List Json :=
  [o [("type", s "QueryByExample"), ("group", s "college-degree")],
   o [("type", s "DigitalCredentialQueryLanguage"), ("group", s "job-experience")]]

def onlyQbe (q : Json) : Bool := q.str? "type" == some "QueryByExample"

/-- Example 13 is "AND" (both needed), Example 14 is "OR" (either suffices). -/
example : vprSatisfied onlyQbe ex13 = false ∧ vprSatisfied (fun _ => true) ex13 = true ∧
    vprSatisfied onlyQbe ex14 = true := by decide +kernel

/-- The two readings of the undefined group differ when grouped and ungrouped queries are mixed
(Observation). -/
theorem group_readings_differ :
    let qs := [o [("type", s "A")], o [("type", s "B"), ("group", s "g")]]
    let sat := fun (q : Json) => q.str? "type" == some "B"
    vprSatisfied sat qs = true ∧ vprSatisfiedB sat qs = false := by decide +kernel

/-! ## 3.6 Workflows: Examples 15, 16, 30 to 33 -/

def ex15tmpl : String := "{ \"credential\": { ... } }"   -- the JSONata template text, shortened

def ex15 : Json :=
  o [("id", s "9fd3bc6d-4a04-4b3d-a983-3482d0586626"), ("initialStep", s "didAuthRequest"),
     ("steps", o [
        ("didAuthRequest", o [("createChallenge", .bool true),
          ("verifiablePresentationRequest", o [
            ("query", o [("type", s "DIDAuthentication"),
              ("acceptedMethods", a [o [("method", s "key")], o [("method", s "web")]]),
              ("acceptedCryptosuites", a [o [("cryptosuite", s "eddsa-rdfc-2022")], o [("cryptosuite", s "ed25519-2020")]])]),
            ("domain", s "https://issuer.example.com")]),
          ("nextStep", s "credentialDelivery")]),
        ("credentialDelivery", o [("issueRequests", a [
          o [("credentialTemplateId", s "caffb919-053a-4bfa-beba-80567904f842"),
             ("variables", s "sampleAchievementCredential")]])])]),
     ("credentialTemplates", a [o [("id", s "caffb919-053a-4bfa-beba-80567904f842"),
        ("type", s "jsonata"), ("template", s ex15tmpl)]]),
     ("controller", s "did:web:issuer.example.com")]

/-- Example 15 is a well-formed workflow (steps, references, exclusivity), and its VPR is a
valid 3.4.1 request ("one or more maps")... -/
example : (Workflow.ofJson ex15).wf = true ∧ stepsOk ((ex15.get? "steps").getD Json.empty) = false ∧
    vprOk ((((ex15.get? "steps").bind (·.get? "didAuthRequest")).bind
      (·.get? "verifiablePresentationRequest")).getD Json.empty) = true := by decide +kernel

/-- ... but it fails the OpenAPI schema of 3.6.1, which prints `query [array]` (its `query` is a
single object) (Observation). -/
theorem ex15_fails_api_schema : createWorkflowRequestOk ex15 = false := by decide +kernel

def ex16 : Json :=
  o [("id", s "9fd3bc6d-4a04-4b3d-a983-3482d0586626"), ("initialStep", s "didAuthRequest"),
     ("steps", o [
        ("didAuthRequest", o [("stepTemplate", o [("type", s "jsonata"),
          ("template", s "{ \"createChallenge\": true, \"verifiablePresentationRequest\": verifiablePresentationRequest, \"callback\": { \"url\": callbackUrl }, \"nextStep\": \"credentialDelivery\" }")])]),
        ("credentialDelivery", o [("issueRequests", a [
          o [("credentialTemplateId", s "caffb919-053a-4bfa-beba-80567904f842"),
             ("variables", s "sampleAchievementCredential")]])])]),
     ("credentialTemplates", a [o [("id", s "caffb919-053a-4bfa-beba-80567904f842"),
        ("type", s "jsonata"), ("template", s ex15tmpl)]]),
     ("controller", s "did:web:issuer.example.com")]

example : workflowJsonOk ex16 = true ∧ (Workflow.ofJson ex16).wf = true := by decide +kernel

/-- A step with both a template and step data violates "but not both sets". -/
example : stepExclusive (o [("stepTemplate", o [("type", s "jsonata"), ("template", s "{}")]),
    ("nextStep", s "x")]) = false := by decide +kernel

def ex30 : Json :=
  o [("id", s "https://localhost:18443/workflows/z19nXMUSyXawSMK6j65Vs4jb1"), ("sequence", .num 0),
     ("controller", s "did:key:z6Mko4QbcRSTBUFiPMU1PfrNM1KWK8qoSef263DfngFohXgZ"),
     ("steps", o [("verify", o [("stepTemplate", o [("type", s "jsonata"),
        ("template", s "{\"verifiablePresentationRequest\": verifiablePresentationRequest}")])])]),
     ("initialStep", s "verify")]

def ex31 : Json :=
  o [("id", s "https://localhost:18443/workflows/z19mYrRgRuwN9PnezmhoJhBoV"), ("sequence", .num 0),
     ("controller", s "did:key:z6Mko4QbcRSTBUFiPMU1PfrNM1KWK8qoSef263DfngFohXgZ"),
     ("credentialTemplates", a [o [("type", s "jsonata"), ("template", s "{\"@context\": [...], \"credentialSubject\": {\"name\": name}}")]]),
     ("steps", o [("issue", o [("issueRequests", a [
        o [("credentialTemplateIndex", .num 0), ("result", s "issuedExampleNameCredentialResult")]])])]),
     ("initialStep", s "issue")]

/-- Examples 30 and 31 ("zcaps": {...} omitted) are well-formed. -/
example : workflowJsonOk ex30 = true ∧ (Workflow.ofJson ex30).wf = true ∧
    workflowJsonOk ex31 = true ∧ (Workflow.ofJson ex31).wf = true := by decide +kernel

/-- The table prints `credentialTemplateIndex [string]`; Example 31 uses the integer 0, which the
schema as printed rejects (Observation). -/
theorem ex31_index_type :
    (Schema.obj [("credentialTemplateIndex", .str)] ["credentialTemplateIndex"]).ok
      (o [("credentialTemplateIndex", .num 0), ("result", s "issuedExampleNameCredentialResult")]) = false := by
  decide +kernel

/-- Example 32's verify step (JSON Schema body shortened to `{}`): its `credentialQuery` is an
array, while 3.4.2 says "The credentialQuery property in a QueryByExample query is a single
object" (Observation). -/
def ex32qbe : Json :=
  o [("type", s "QueryByExample"), ("credentialQuery", a [
      o [("reason", s "We require a verifiable credential to pass this test"),
         ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
                        ("type", s "UniversityDegreeCredential")])]])]

def ex32 : Json :=
  o [("id", s "https://localhost:18443/workflows/z19mYrRgRuwN9PnezmhoJhBoV"), ("sequence", .num 0),
     ("controller", s "did:key:z6Mko4QbcRSTBUFiPMU1PfrNM1KWK8qoSef263DfngFohXgZ"),
     ("credentialTemplates", a [o [("id", s "urn:credential-template-1"), ("type", s "jsonata"), ("template", s "...")]]),
     ("steps", o [
        ("verify", o [("createChallenge", .bool true),
          ("verifiablePresentationRequest", o [("query", a [
              o [("type", s "DIDAuthentication"), ("acceptedMethods", a [o [("method", s "key")]])], ex32qbe]),
            ("domain", s "https://localhost:18443")]),
          ("presentationSchema", o [("type", s "JsonSchema"), ("jsonSchema", o [])]),
          ("nextStep", s "issue")]),
        ("issue", o [("issueRequests", a [
          o [("credentialTemplateId", s "urn:credential-template-1")],
          o [("credentialTemplateId", s "urn:credential-template-1"),
             ("variables", o [("credentialId", s "urn:different"), ("validFrom", s "2024-01-01T00:00:00Z"),
               ("results", o [("verify", o [("did", s "did:example:1")])])])]])])]),
     ("initialStep", s "verify"),
     ("authorization", o [("oauth2", o [("issuerConfigUrl", s "https://localhost:18443/.well-known/oauth-authorization-server")])])]

example : (Workflow.ofJson ex32).wf = true ∧ qbeShapeOk ex32qbe = false := by decide +kernel

def ex33 : Json :=
  o [("id", s "https://localhost:18443/workflows/z19nXMUSyXawSMK6j65Vs4jb1"), ("sequence", .num 0),
     ("controller", s "did:key:z6Mko4QbcRSTBUFiPMU1PfrNM1KWK8qoSef263DfngFohXgZ"),
     ("steps", o [("verify", o [("stepTemplate", o [("type", s "jsonata"),
        ("template", s "{ \"createChallenge\": true, \"verifiablePresentationRequest\": verifiablePresentationRequest, \"callback\": { \"url\": callbackUrl } }")])])]),
     ("initialStep", s "verify")]

example : workflowJsonOk ex33 = true ∧ (Workflow.ofJson ex33).wf = true := by decide +kernel

/-! ## 3.6.6, 3.6.9, 3.7: Examples 18 to 27 -/

def ex18 : Json :=
  o [("verifiablePresentationRequest", o [("query", a [o [("type", s "QueryByExample"),
      ("credentialQuery", o [
        ("acceptedCryptosuites", a [o [("cryptosuite", s "eddsa-rdfc-2022")], o [("cryptosuite", s "ecdsa-rdfc-2019")],
          o [("cryptosuite", s "bbs-2023")]]),
        ("acceptedEnvelopes", a [o [("mediaType", s "application/jwt")]])])]])])]

def ex19 : Json :=
  o [("verifiablePresentationRequest", o [("query", a [o [("type", s "QueryByExample"),
      ("credentialQuery", o [
        ("reason", s "Please present your BusinessRegistrationCredential to complete the verification process."),
        ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2"]), ("type", a [s "BusinessRegistrationCredential"])]),
        ("acceptedCryptosuites", a [o [("cryptosuite", s "eddsa-rdfc-2022")]])])]])])]

/-- Examples 18 and 19 are valid exchange messages and valid VPRs; their `query[].type` is a
string, while the OpenAPI table prints `type [array]` (Observation). -/
example : exchangeRequestS.ok ex18 = false ∧
    vprOk ((ex18.get? "verifiablePresentationRequest").getD Json.empty) = true ∧
    vprOk ((ex19.get? "verifiablePresentationRequest").getD Json.empty) = true := by decide +kernel

def ex20 : String := "https://app.example/interactions/z8n38Dp7a?iuv=1"

/-- Example 20 meets the MUST and the SHOULDs of 3.7.1 (with the reference URL parser), and
3.7.2's length limits. -/
example : (refParseUrl ex20).map (fun p => (p.scheme, lookupKV p.query "iuv")) = some ("https", some "1") ∧
    ex20.length ≤ 400 := by decide +kernel

theorem ex20_must : InteractionUrlMust refUrlEnv ex20 := by
  refine ⟨_, rfl, ?_⟩; decide +kernel

/-- Examples 21 and 22: both schemes yield the interaction URL. -/
example : parseInteractionScheme refUrlEnv "interaction:https://app.example/interactions/z8n38Dp7a?iuv=1" = some ex20 ∧
    parseInteractionScheme refUrlEnv "web+interaction:https://app.example/interactions/z8n38Dp7a?iuv=1" = some ex20 ∧
    parseInteractionScheme refUrlEnv "foo:https://app.example/" = none := by decide +kernel

def ex23 : Json :=
  o [("protocols", o [
      ("inviteRequest", s "https://saas.example/workflows/123/exchanges/987/invite-request/response"),
      ("vcapi", s "https://saas.example/workflows/123/exchanges/987"),
      ("oid4vp-1.0", s "openid4vp://?client_id=https%3A%2F%2Fapp.example%2Fworkflows%2F123%2Fexchanges%2F987%2Fopenid%2Fclient%2Fauthorization%2Fresponse&request_uri=https%3A%2F%2Fapp.example%2Fworkflows%2F123%2Fexchanges%2F987%2Fopenid%2Fclient%2Fauthorization%2Frequest'")])]

def ex24 : Json := o [("protocols", o [("inviteRequest", s "https://saas.example/interactions/123/invite-request/response")])]

example : protocolsResponseOk exUrl ex23 = true ∧ protocolsResponseOk exUrl ex24 = true ∧
    exchangeProtocolsS.ok ex23 = true ∧ usesOnlyCurrent ex23 = true ∧
    dcRequestUrl ex23 = some "https://saas.example/workflows/123/exchanges/987/request" := by decide +kernel

def ex25 : Json := o [("url", s "https://website.example/checkout/8372974"), ("purpose", s "Checkout at ShopCo"),
  ("referenceId", s "417bcaf2-14d9-11f0-99d7-9f094678517b")]
def ex26 : Json := o [("url", s "https://website.example/forms/7864165"), ("purpose", s "Fill out online form"),
  ("referenceId", s "d4a6e5b8-1715-4654-8e47-e68b311756d1")]

example : inviteResponseOk ex25 = true ∧ inviteResponseOk ex26 = true := by decide +kernel

def ex27 : Json :=
  o [("verifiablePresentationRequest", o [("query", a [o [("type", s "QueryByExample"),
      ("credentialQuery", o [("reason", s "Please provide your student ID."),
        ("example", o [("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
          ("type", s "StudentIdCredential"), ("credentialSubject", o [("studentId", s "")])]),
        ("acceptedIssuers", a [o [("id", s "did:web:university.example")]])])]]),
     ("challenge", s "5e34826e-14da-11f0-98a5-8b1c0a196728"), ("domain", s "university.example")])]

example : vprOk ((ex27.get? "verifiablePresentationRequest").getD Json.empty) = true ∧
    credentialQueryOk exUrl ((((vprQueries ((ex27.get? "verifiablePresentationRequest").getD Json.empty)).head?).bind
      (·.get? "credentialQuery")).getD Json.empty) = true := by decide +kernel

/-! ## 3.8: Examples 28 and 29 -/

def ex28 : Json :=
  o [("type", s "https://www.w3.org/TR/vc-data-model#CRYPTOGRAPHIC_SECURITY_ERROR"), ("status", .num 400),
     ("title", s "CRYPTOGRAPHIC_SECURITY_ERROR"),
     ("detail", s "The cryptographic security mechanism couldn't be verified. This is likely due to a malformed proof or an invalid verificationMethod.")]

example : problemDetailsS.ok ex28 = true := by decide +kernel
theorem ex28_type : ProblemTypeOk exUrl ex28 := ⟨_, rfl, by decide +kernel⟩
theorem ex28_should : ProblemShould ex28 := by unfold ProblemShould; decide +kernel

/-- Example 29 (placeholders as strings) uses `warnings` / `errors` / `document` members, not
the `problemDetails` / `credential` members of the 3.3.1 response table (Observation). -/
def ex29 : Json :=
  o [("verified", .bool false), ("document", s "verifiableCredential"), ("mediaType", s "application/vc"),
     ("controller", s "issuer"), ("controllerDocument", s "didDocument"),
     ("warnings", a [s "ProblemDetails"]), ("errors", a [s "ProblemDetails"])]

theorem ex29_members : ex29.has "problemDetails" = false ∧ ex29.has "errors" = true ∧
    ex29.has "credential" = false := by decide +kernel

/-! ## A run of the reference engine on Example 15 -/

def demoVc : Json :=
  o [("@context", a [s "https://www.w3.org/ns/credentials/v2"]), ("type", a [s "VerifiableCredential", s "AchievementCredential"]),
     ("issuer", s "did:web:issuer.example.com")]

def demoEnv : EngineEnv :=
  { evalTemplate := fun _ _ _ => some demoVc
    issue := fun c => some (c.set "proof" (o [("type", s "DataIntegrityProof"), ("cryptosuite", s "eddsa-rdfc-2022")]))
    verifyVp := fun _ vp => (vp.str? "holder" == some "did:key:z6Mkholder", o [("verified", .bool true)])
    schemaCheck := fun _ _ => true
    newChallenge := fun n => "challenge-" ++ toString n
    answerClientVpr := fun _ => none
    referenceId := fun _ => some "urn:uuid:417bcaf2-14d9-11f0-99d7-9f094678517b" }

def demoWf : Workflow := Workflow.ofJson ex15

def demoX0 : Exchange :=
  ((createExchange (fun _ => some 1000) "z1ACK" demoWf
    (o [("expires", s "2026-12-31T00:00:00Z"), ("variables", o [("sampleAchievementCredential", o [])])])).2).getD
    { id := "", sequence := 0, expires := 0, step := "", state := .invalid, variables := Json.empty }

def demoR1 : PostResult := participate demoEnv demoWf 10 demoX0 Json.empty
def demoVp : Json := o [("type", s "VerifiablePresentation"), ("holder", s "did:key:z6Mkholder")]
def demoR2 : PostResult := participate demoEnv demoWf 11 demoR1.exchange (o [("verifiablePresentation", demoVp)])
def demoR3 : PostResult := participate demoEnv demoWf 12 demoR2.exchange Json.empty

/-- The run: creation gives `pending` / sequence 0 at the initial step; `{}` returns the DID
Authentication VPR with a challenge; the presentation is accepted, the credential is issued and
delivered in a presentation, the exchange completes; a further POST is refused. -/
example :
    (demoX0.state, demoX0.sequence, demoX0.step) = (.pending, 0, "didAuthRequest") ∧
    (demoR1.code, demoR1.exchange.state, demoR1.exchange.sequence) = (200, .active, 1) ∧
    ((demoR1.body.get? "verifiablePresentationRequest").bind (·.str? "challenge")) = some "challenge-1" ∧
    (demoR2.code, demoR2.exchange.state, demoR2.exchange.sequence) = (200, .complete, 2) ∧
    ((demoR2.body.get? "verifiablePresentation").bind (·.get? "verifiableCredential")).isSome = true ∧
    (resolvePointer demoR2.exchange.variables "/results/didAuthRequest/verifiablePresentation/holder")
      == some (s "did:key:z6Mkholder") ∧
    demoR3.code = 400 := by
  decide +kernel

/-- A presentation from the wrong holder is rejected with a 4xx status and recorded as
`lastError`, and the exchange stays at its step. -/
example :
    let r := participate demoEnv demoWf 11 demoR1.exchange
      (o [("verifiablePresentation", o [("holder", s "did:key:other")])])
    (r.code, r.exchange.step, r.exchange.lastError.isSome) = (400, "didAuthRequest", true) := by
  decide +kernel

/-- After expiry the exchange answers 400 and becomes invalid. -/
example : ((participate demoEnv demoWf 5000 demoX0 Json.empty).code,
    (participate demoEnv demoWf 5000 demoX0 Json.empty).exchange.state) = (400, .invalid) := by
  decide +kernel

/-- 3.6.5: while waiting for the presentation, the current VPR is the DID Authentication
request; after completion... the step has no VPR, so `{}` is returned. -/
example : ((currentVpr demoEnv demoWf demoR1.exchange).get? "verifiablePresentationRequest").bind
      (·.str? "domain") = some "https://issuer.example.com" ∧
    (currentVpr demoEnv demoWf demoR2.exchange).get? "verifiablePresentationRequest" == some Json.empty := by
  decide +kernel

/-- The 3.6.7 state document of the finished exchange satisfies the state schema. -/
example : exchangeStateOk (demoR2.exchange.toJson "2026-12-31T00:00:00Z") = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Vcalm.Examples
