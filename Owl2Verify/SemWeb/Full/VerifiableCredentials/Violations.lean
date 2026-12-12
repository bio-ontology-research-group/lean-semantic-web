import Owl2Verify.SemWeb.Full.VerifiableCredentials.Verify

/-!
# Verifiable Credentials Data Model v2.0: one violating document per MUST

Every constructor of `Req` has a document that violates exactly that requirement (and nothing
else), checked by `decide`.  The documents are small variations of `okBase`, a credential that
defines all its terms through the base context alone.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations
open Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- A conforming credential that uses only terms of the base context. -/
def okBase : Json :=
  .obj [
    ("@context", .arr [.str "https://www.w3.org/ns/credentials/v2"]),
    ("type", .arr [.str "VerifiableCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("credentialSubject", .obj [("id", .str "did:example:123"), ("name", .str "Jane Doe")])]

/-- The same credential with an embedded proof. -/
def okBaseSecured : Json :=
  okBase.set "proof" (.obj [("type", .str "DataIntegrityProof"), ("cryptosuite", .str "ecdsa-rdfc-2019"),
    ("proofPurpose", .str "assertionMethod"), ("proofValue", .str "z58DAdFfa9SkqZMVPxAQp")])

def sets (j : Json) (kvs : List (String × Json)) : Json :=
  kvs.foldl (fun a p => a.set p.1 p.2) j

def vpWith (kvs : List (String × Json)) : Json :=
  sets (.obj [("@context", .arr [.str "https://www.w3.org/ns/credentials/v2"]),
              ("type", .str "VerifiablePresentation")]) kvs

def okVP : Json := vpWith [("holder", .str "did:example:holder"), ("verifiableCredential", okBaseSecured)]

def envC (kvs : List (String × Json)) : Json :=
  vpWith [("verifiableCredential", sets (.obj [
    ("@context", .str "https://www.w3.org/ns/credentials/v2"),
    ("id", .str "data:application/vc+jwt,eyJ0eXAi"),
    ("type", .str "EnvelopedVerifiableCredential")]) kvs)]

/-- An environment that rejects `@graph` documents as not compacted. -/
def strictEnv : Env := { refEnv with isCompacted := fun j => j.isObj && !(j.has "@graph") }

/-- An environment whose JSON-LD context processor rejects contexts with a key `bad`. -/
def pickyEnv : Env := { refEnv with contextProcessable := fun o => !(o.has "bad") }

def u := "https://example.org/x"
def sri := "sha384-Ml/HrjlBCNWyAX91hr6LFV2Y3heB5Tcr6IeE4/Tje8YyzYBM8IhqjHWiWpr8+ZbYU"
def objType (t : String) : Json := .obj [("type", .str t)]

/-- (requirement, environment, document) -/
def violations : List (Req × Env × Json) := [
  (.documentNotObject, refEnv, .str "not a document"),
  (.notCompactedJsonLd, strictEnv, okBase.set "@graph" (.arr [])),
  (.neitherCredentialNorPresentation, refEnv, okBase.set "type" (.arr [.str "JsonSchema"])),
  (.contextMissing, refEnv, okBase.del "@context"),
  (.contextShape, refEnv, okBase.set "@context" (.num 5)),
  (.contextFirstNotBase, refEnv,
    okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/examples/v2", .str "https://www.w3.org/ns/credentials/v2"])),
  (.contextItemInvalid, refEnv,
    okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/v2", .num 3])),
  (.contextItemNotProcessable, pickyEnv,
    okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/v2", .obj [("bad", .str u)]])),
  (.contextDuplicate, refEnv,
    okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2", .str "https://www.w3.org/ns/credentials/examples/v2"])),
  (.undefinedTermsContextMissing, refEnv, okBase.set "foo" (.str "bar")),
  (.protectedTermRedefined, refEnv,
    okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/v2", .obj [("name", .str u)]])),
  (.idNotUrl, refEnv, okBase.set "id" (.str "not a url")),
  -- without the type `VerifiableCredential` its scoped terms (`issuer`, `credentialSubject`) are
  -- undefined (JSON-LD type-scoped context, `TermScope`); the example context (`@vocab`) keeps
  -- the document to this one violation
  (.typeMissing, refEnv, (okBase.del "type").set "@context"
     (.arr [.str "https://www.w3.org/ns/credentials/v2", .str "https://www.w3.org/ns/credentials/examples/v2"])),
  (.typeInvalid, refEnv, okBase.set "type" (.arr [.str "VerifiableCredential", .str "NoSuchType"])),
  (.typeMissingVerifiableCredential, refEnv, vpWith [("holder", .str "did:example:h"),
     ("verifiableCredential", (okBaseSecured.set "type" (.arr [.str "JsonSchema"])).set "@context"
        (.arr [.str "https://www.w3.org/ns/credentials/v2", .str "https://www.w3.org/ns/credentials/examples/v2"]))]),
  (.nameInvalid, refEnv, okBase.set "name" (.num 5)),
  (.descriptionInvalid, refEnv, okBase.set "description" (.bool true)),
  (.langValueMissingValue, refEnv, okBase.set "name" (.obj [("@language", .str "en")])),
  (.langValueExtraKey, refEnv, okBase.set "name" (.obj [("@value", .str "x"), ("@foo", .str "y")])),
  (.langValueDirectionInvalid, refEnv,
    okBase.set "name" (.obj [("@value", .str "x"), ("@direction", .str "sideways")])),
  (.issuerMissing, refEnv, okBase.del "issuer"),
  (.issuerInvalid, refEnv, okBase.set "issuer" (.str "not a url")),
  (.subjectMissing, refEnv, okBase.del "credentialSubject"),
  (.subjectNotObjects, refEnv, okBase.set "credentialSubject" (.str "did:example:1")),
  (.subjectNoClaims, refEnv, okBase.set "credentialSubject" (.obj [("id", .str "did:example:1")])),
  (.validFromInvalid, refEnv, okBase.set "validFrom" (.str "2010-01-01T00:00:00")),
  (.validUntilInvalid, refEnv, okBase.set "validUntil" (.str "yesterday")),
  (.validityOrder, refEnv, sets okBase [("validFrom", .str "2020-01-01T00:00:00Z"), ("validUntil", .str "2010-01-01T00:00:00Z")]),
  (.statusNotObjects, refEnv, okBase.set "credentialStatus" (.str u)),
  (.statusTypeMissing, refEnv, okBase.set "credentialStatus" (.obj [("id", .str u)])),
  (.schemaNotObjects, refEnv, okBase.set "credentialSchema" (.str u)),
  (.schemaTypeMissing, refEnv, okBase.set "credentialSchema" (.obj [("id", .str u)])),
  (.schemaIdInvalid, refEnv, okBase.set "credentialSchema" (.obj [("type", .str "JsonSchema"), ("id", .str "nope")])),
  (.singleValueExpected, refEnv, okBase.set "issuer" (.arr [.str u])),
  (.presentationCredentialNotObject, refEnv, vpWith [("holder", .str "did:example:h"), ("verifiableCredential", .str u)]),
  (.presentationCredentialNotSecured, refEnv, vpWith [("holder", .str "did:example:h"), ("verifiableCredential", okBase)]),
  (.holderInvalid, refEnv, vpWith [("holder", .num 1), ("verifiableCredential", okBaseSecured)]),
  (.selfAssertedHolderMissing, refEnv, vpWith [("proof", .obj [("type", .str "DataIntegrityProof")]), ("verifiableCredential", okBase)]),
  (.envelopedContextMissing, refEnv, vpWith [("verifiableCredential",
     .obj [("id", .str "data:application/vc+jwt,x"), ("type", .str "EnvelopedVerifiableCredential")])]),
  (.envelopedContextTerms, refEnv, envC [("@context", .str "https://www.w3.org/ns/credentials/examples/v2")]),
  (.envelopedIdNotDataUrl, refEnv, envC [("id", .str u)]),
  (.envelopedTypeInvalid, refEnv, envC [("type", .arr [.str "EnvelopedVerifiableCredential", .str "JsonSchema"])]),
  (.relatedResourceNotObjects, refEnv, okBase.set "relatedResource" (.str u)),
  (.relatedResourceIdMissing, refEnv, okBase.set "relatedResource" (.obj [("digestSRI", .str sri)])),
  (.relatedResourceIdNotUnique, refEnv, okBase.set "relatedResource"
     (.arr [.obj [("id", .str u), ("digestSRI", .str sri)], .obj [("id", .str u), ("digestSRI", .str sri)]])),
  (.relatedResourceMediaTypeInvalid, refEnv, okBase.set "relatedResource"
     (.obj [("id", .str u), ("digestSRI", .str sri), ("mediaType", .str "notamediatype")])),
  (.relatedResourceNoDigest, refEnv, okBase.set "relatedResource" (.obj [("id", .str u)])),
  (.relatedResourceDigestInvalid, refEnv, okBase.set "relatedResource"
     (.obj [("id", .str u), ("digestSRI", .str "md5-abcd")])),
  (.refreshNotObjects, refEnv, okBase.set "refreshService" (.str u)),
  (.refreshTypeMissing, refEnv, okBase.set "refreshService" (.obj [("id", .str u)])),
  (.termsNotObjects, refEnv, okBase.set "termsOfUse" (.str u)),
  (.termsTypeMissing, refEnv, okBase.set "termsOfUse" (.obj [("id", .str u)])),
  (.evidenceNotObjects, refEnv, okBase.set "evidence" (.str u)),
  (.evidenceTypeMissing, refEnv, okBase.set "evidence" (.obj [("id", .str u)])),
  (.reservedTypeMissing, refEnv, okBase.set "confidenceMethod" (.obj [("id", .str u)]))]

/-- Each document violates exactly its requirement. -/
def violatesExactly (r : Req) (env : Env) (j : Json) : Bool :=
  (checkDocument env j).map (·.req) == [r]

theorem okBase_conforms : (checkDocument refEnv okBase).isEmpty = true := by decide
theorem okBaseSecured_conforms : (checkDocument refEnv okBaseSecured).isEmpty = true := by decide
theorem okVP_conforms : (checkDocument refEnv okVP).isEmpty = true := by decide

/-- Section 1.3: a document without proof violates "MUST be secured". -/
theorem notSecured_violation : ((checkSecured false okBase).map (·.req) == [Req.notSecured]) = true := by decide

theorem violations_part1 : (violations.take 14).all (fun p => violatesExactly p.1 p.2.1 p.2.2) = true := by decide
theorem violations_part2 : ((violations.drop 14).take 14).all (fun p => violatesExactly p.1 p.2.1 p.2.2) = true := by decide
theorem violations_part3 : ((violations.drop 28).take 14).all (fun p => violatesExactly p.1 p.2.1 p.2.2) = true := by decide
theorem violations_part4 : (violations.drop 42).all (fun p => violatesExactly p.1 p.2.1 p.2.2) = true := by decide

/-- Every requirement except `notSecured` (checked by `checkSecured`) has a violating document. -/
theorem every_req_has_violation :
    Req.all.all (fun r => r == Req.notSecured || violations.any (fun p => p.1 == r)) = true := by decide

/-- `Req.all` lists every constructor. -/
theorem Req.all_complete (r : Req) : r ∈ Req.all := by
  cases r <;> simp [Req.all]

end Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations
