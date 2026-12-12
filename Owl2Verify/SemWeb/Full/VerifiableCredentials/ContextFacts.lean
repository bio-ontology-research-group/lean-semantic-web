import Owl2Verify.SemWeb.Full.VerifiableCredentials.Vocab

/-!
# Verifiable Credentials Data Model v2.0: validation of the base context and the vocabulary
(appendix B.1, B.2, B.3): the term table of the context file, `@protected`, and the comparison of
vocabulary, context and document.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.ContextFacts
open Owl2Verify.SemWeb.Full.VerifiableCredentials
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## The base context, term by term (B.1) -/

/-- `(term, IRI, type coercion, container, protected)` for the top-level terms. -/
def baseTable : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("description", "https://schema.org/description", .none, none, true),
  ("digestMultibase", "https://w3id.org/security#digestMultibase", .datatype "https://w3id.org/security#multibase", none, true),
  ("digestSRI", "https://www.w3.org/2018/credentials#digestSRI", .datatype "https://www.w3.org/2018/credentials#sriString", none, true),
  ("mediaType", "https://schema.org/encodingFormat", .none, none, true),
  ("name", "https://schema.org/name", .none, none, true),
  ("VerifiableCredential", "https://www.w3.org/2018/credentials#VerifiableCredential", .none, none, true),
  ("EnvelopedVerifiableCredential", "https://www.w3.org/2018/credentials#EnvelopedVerifiableCredential", .none, none, true),
  ("VerifiablePresentation", "https://www.w3.org/2018/credentials#VerifiablePresentation", .none, none, true),
  ("EnvelopedVerifiablePresentation", "https://www.w3.org/2018/credentials#EnvelopedVerifiablePresentation", .none, none, true),
  ("JsonSchemaCredential", "https://www.w3.org/2018/credentials#JsonSchemaCredential", .none, none, true),
  ("JsonSchema", "https://www.w3.org/2018/credentials#JsonSchema", .none, none, true),
  ("BitstringStatusListCredential", "https://www.w3.org/ns/credentials/status#BitstringStatusListCredential", .none, none, true),
  ("BitstringStatusList", "https://www.w3.org/ns/credentials/status#BitstringStatusList", .none, none, true),
  ("BitstringStatusListEntry", "https://www.w3.org/ns/credentials/status#BitstringStatusListEntry", .none, none, true),
  ("DataIntegrityProof", "https://w3id.org/security#DataIntegrityProof", .none, none, true),
  ("...", "https://www.iana.org/assignments/jwt#...", .none, none, true),
  ("_sd", "https://www.iana.org/assignments/jwt#_sd", .json, none, true),
  ("_sd_alg", "https://www.iana.org/assignments/jwt#_sd_alg", .none, none, true),
  ("aud", "https://www.iana.org/assignments/jwt#aud", .id, none, true),
  ("cnf", "https://www.iana.org/assignments/jwt#cnf", .none, none, true),
  ("exp", "https://www.iana.org/assignments/jwt#exp", .datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger", none, true),
  ("iat", "https://www.iana.org/assignments/jwt#iat", .datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger", none, true),
  ("iss", "https://www.iana.org/assignments/jose#iss", .id, none, true),
  ("jku", "https://www.iana.org/assignments/jose#jku", .id, none, true),
  ("kid", "https://www.iana.org/assignments/jose#kid", .id, none, true),
  ("nbf", "https://www.iana.org/assignments/jwt#nbf", .datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger", none, true),
  ("sub", "https://www.iana.org/assignments/jose#sub", .id, none, true),
  ("x5u", "https://www.iana.org/assignments/jose#x5u", .id, none, true)]

theorem baseTable_eq : (baseTerms.map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == baseTable) = true := by decide

/-- The type-scoped context of `VerifiableCredential`. -/
def scope_VerifiableCredential : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("confidenceMethod", "https://www.w3.org/2018/credentials#confidenceMethod", .id, none, true),
  ("credentialSchema", "https://www.w3.org/2018/credentials#credentialSchema", .id, none, true),
  ("credentialStatus", "https://www.w3.org/2018/credentials#credentialStatus", .id, none, true),
  ("credentialSubject", "https://www.w3.org/2018/credentials#credentialSubject", .id, none, true),
  ("description", "https://schema.org/description", .none, none, true),
  ("evidence", "https://www.w3.org/2018/credentials#evidence", .id, none, true),
  ("issuer", "https://www.w3.org/2018/credentials#issuer", .id, none, true),
  ("name", "https://schema.org/name", .none, none, true),
  ("proof", "https://w3id.org/security#proof", .id, some "@graph", true),
  ("refreshService", "https://www.w3.org/2018/credentials#refreshService", .id, none, true),
  ("relatedResource", "https://www.w3.org/2018/credentials#relatedResource", .id, none, true),
  ("renderMethod", "https://www.w3.org/2018/credentials#renderMethod", .id, none, true),
  ("termsOfUse", "https://www.w3.org/2018/credentials#termsOfUse", .id, none, true),
  ("validFrom", "https://www.w3.org/2018/credentials#validFrom", .datatype "http://www.w3.org/2001/XMLSchema#dateTime", none, true),
  ("validUntil", "https://www.w3.org/2018/credentials#validUntil", .datatype "http://www.w3.org/2001/XMLSchema#dateTime", none, true)]

theorem scope_VerifiableCredential_eq : ((innerTerms "VerifiableCredential").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_VerifiableCredential) = true := by decide

/-- The type-scoped context of `VerifiablePresentation`. -/
def scope_VerifiablePresentation : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("holder", "https://www.w3.org/2018/credentials#holder", .id, none, true),
  ("proof", "https://w3id.org/security#proof", .id, some "@graph", true),
  ("termsOfUse", "https://www.w3.org/2018/credentials#termsOfUse", .id, none, true),
  ("verifiableCredential", "https://www.w3.org/2018/credentials#verifiableCredential", .id, some "@graph", true)]

theorem scope_VerifiablePresentation_eq : ((innerTerms "VerifiablePresentation").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_VerifiablePresentation) = true := by decide

/-- The type-scoped context of `JsonSchema`. -/
def scope_JsonSchema : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("jsonSchema", "https://www.w3.org/2018/credentials#jsonSchema", .json, none, true)]

theorem scope_JsonSchema_eq : ((innerTerms "JsonSchema").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_JsonSchema) = true := by decide

/-- The type-scoped context of `BitstringStatusList`. -/
def scope_BitstringStatusList : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("encodedList", "https://www.w3.org/ns/credentials/status#encodedList", .datatype "https://w3id.org/security#multibase", none, true),
  ("statusPurpose", "https://www.w3.org/ns/credentials/status#statusPurpose", .none, none, true),
  ("ttl", "https://www.w3.org/ns/credentials/status#ttl", .none, none, true)]

theorem scope_BitstringStatusList_eq : ((innerTerms "BitstringStatusList").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_BitstringStatusList) = true := by decide

/-- The type-scoped context of `BitstringStatusListEntry`. -/
def scope_BitstringStatusListEntry : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("statusListCredential", "https://www.w3.org/ns/credentials/status#statusListCredential", .id, none, true),
  ("statusListIndex", "https://www.w3.org/ns/credentials/status#statusListIndex", .none, none, true),
  ("statusPurpose", "https://www.w3.org/ns/credentials/status#statusPurpose", .none, none, true),
  ("statusMessage", "https://www.w3.org/ns/credentials/status#statusMessage", .none, none, true),
  ("statusReference", "https://www.w3.org/ns/credentials/status#statusReference", .id, none, true),
  ("statusSize", "https://www.w3.org/ns/credentials/status#statusSize", .datatype "https://www.w3.org/2001/XMLSchema#integer", none, true)]

theorem scope_BitstringStatusListEntry_eq : ((innerTerms "BitstringStatusListEntry").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_BitstringStatusListEntry) = true := by decide

/-- The type-scoped context of `DataIntegrityProof`. -/
def scope_DataIntegrityProof : List (String × String × Coercion × Option String × Bool) := [
  ("id", "@id", .none, none, true),
  ("type", "@type", .none, none, true),
  ("challenge", "https://w3id.org/security#challenge", .none, none, true),
  ("created", "http://purl.org/dc/terms/created", .datatype "http://www.w3.org/2001/XMLSchema#dateTime", none, true),
  ("cryptosuite", "https://w3id.org/security#cryptosuite", .datatype "https://w3id.org/security#cryptosuiteString", none, true),
  ("domain", "https://w3id.org/security#domain", .none, none, true),
  ("expires", "https://w3id.org/security#expiration", .datatype "http://www.w3.org/2001/XMLSchema#dateTime", none, true),
  ("nonce", "https://w3id.org/security#nonce", .none, none, true),
  ("previousProof", "https://w3id.org/security#previousProof", .id, none, true),
  ("proofPurpose", "https://w3id.org/security#proofPurpose", .vocab, none, true),
  ("proofValue", "https://w3id.org/security#proofValue", .datatype "https://w3id.org/security#multibase", none, true),
  ("verificationMethod", "https://w3id.org/security#verificationMethod", .id, none, true)]

theorem scope_DataIntegrityProof_eq : ((innerTerms "DataIntegrityProof").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_DataIntegrityProof) = true := by decide

/-- The type-scoped context of `cnf`. -/
def scope_cnf : List (String × String × Coercion × Option String × Bool) := [
  ("kid", "https://www.iana.org/assignments/jwt#kid", .id, none, true),
  ("jwk", "https://www.iana.org/assignments/jwt#jwk", .json, none, true)]

theorem scope_cnf_eq : ((innerTerms "cnf").map (fun d => (d.term, d.iri, d.coercion, d.container, d.isProtected)) == scope_cnf) = true := by decide


/-- "The @protected properties feature ... is used to ensure that terms defined by this
specification cannot be overridden" (section 6.1): every term at every level is protected. -/
theorem all_terms_protected : allBaseDefs.all (·.isProtected) = true := by decide

/-- The aliases of 6.1: `@id` and `@type` are aliased to `id` and `type`. -/
theorem keyword_aliases : (baseIri "id" == some "@id" && baseIri "type" == some "@type") = true := by decide

/-- `verifiableCredential` is a graph container whose scoped context is `null` (so that every
embedded credential carries its own `@context`); `proof` is a graph container too. -/
theorem graph_containers :
    (((innerTerms "VerifiablePresentation").find? (·.term == "verifiableCredential")).map (fun d => (d.container, d.innerNull))
        == some (some "@graph", true)
     && ((innerTerms "VerifiableCredential").find? (·.term == "proof")).map (·.container) == some (some "@graph")) = true := by decide

/-- `validFrom`, `validUntil` are typed `xsd:dateTime` in the context (not `dateTimeStamp`). -/
theorem validity_datatype :
    (((innerTerms "VerifiableCredential").find? (·.term == "validFrom")).map (·.coercion)
      == some (Coercion.datatype "http://www.w3.org/2001/XMLSchema#dateTime")) = true := by decide

/-- 5.10: the vocabulary URLs of the reserved properties. -/
theorem reserved_iris :
    (((innerTerms "VerifiableCredential").find? (·.term == "confidenceMethod")).map (·.iri)
        == some "https://www.w3.org/2018/credentials#confidenceMethod"
     && ((innerTerms "VerifiableCredential").find? (·.term == "renderMethod")).map (·.iri)
        == some "https://www.w3.org/2018/credentials#renderMethod") = true := by decide

/-- 4.2: all listed properties are defined for a credential except `status` (the term is
`credentialStatus`). -/
theorem section42_status_undefined : section42Undefined = ["status"] := by decide

/-- 5.2: a context may not redefine `name` differently; redefining it identically is allowed. -/
theorem redefine_name_differs : (protectedRedefinitions (Json.obj [("name", Json.str "https://example.org/n")])) = ["name"] := by decide
theorem redefine_name_same : (protectedRedefinitions (Json.obj [("name", Json.str "https://schema.org/name")])).isEmpty = true := by decide

/-! ## The vocabulary (B.2, B.3) -/

theorem vocab_well_formed : vocabWellFormed = true := by decide
theorem vocab_size : vocabEntries.length = 34 := by decide
-- Comparisons of the context IRIs with the vocabulary's `schema:mentions` list (differences listed
-- in Observations 13 and 14 of the coverage file; review NAP-57: they belong to the version 2.1
-- draft served at the namespace, not to the Recommendation) were computed by evaluation (`#eval`); stating
-- them as `decide` theorems exhausts the kernel's memory, so they are not theorems.
theorem doc_properties_declared : docPropertiesMissing = [] := by decide
theorem doc_classes_declared : docClassesMissing = [] := by decide
theorem doc_datatypes_declared : docDatatypesMissing = [] := by decide
theorem base_classes_ranges : baseClassRangesAgree = true := by decide
/-- Terms of the vocabulary that the document never mentions. -/
theorem vocab_extra_terms : vocabNotInDoc = ["exchangeData", "expirationDate", "issuanceDate"] := by decide
/-- In the version 2.1 draft of the vocabulary now served at the namespace URL (not the
Recommendation's version 2.0), the classes `ConfidenceMethod`, `RenderMethod` are reserved and
the properties stable.  This is a property of the draft, not a difference within the
Recommendation (review NAP-58: refuted); version 2.0 agrees with 5.10, see
`v2_reserved_agrees_with_5_10`. -/
theorem reserved_status : ((vocabEntries.filter (fun e => e.status == "reserved")).map (·.name) == ["ConfidenceMethod", "RenderMethod"]
    && (vocabEntry? "confidenceMethod").map (·.status) == some "stable") = true := by decide
/-- Domain of the properties: `holder` only on presentations, `termsOfUse` on both. -/
theorem property_domains :
    ((vocabEntry? "holder").map (·.domain) == some ["VerifiablePresentation"]
     && (vocabEntry? "termsOfUse").map (·.domain) == some ["VerifiableCredential", "VerifiablePresentation"]
     && (vocabEntry? "credentialSubject").map (·.domain) == some ["VerifiableCredential"]) = true := by decide
/-- Section 5.10 ("none of these properties are defined by this specification"): in the
Recommendation's vocabulary 2.0 exactly the two reserved properties and their classes are
`reserved` (completion pass, review NAP-58). -/
theorem v2_reserved_agrees_with_5_10 :
    ((v2VocabularySource.filter (fun e => e.2.1 == "reserved")).map (·.1)
      == ["ConfidenceMethod", "RenderMethod", "confidenceMethod", "renderMethod"]) = true := by decide

/-- The version 2.1 draft differs from version 2.0 by the one name `exchangeData` (same
declarations otherwise, same deprecated terms). -/
theorem v21_minus_v2 :
    ((vocabEntries.map (·.name)).filter (fun n => !((v2VocabularySource.map (·.1)).contains n)) == ["exchangeData"]
     && (v2VocabularySource.map (·.1)).all (fun n => (vocabEntries.map (·.name)).contains n)
     && ((v2VocabularySource.filter (·.2.2)).map (·.1) == ["expirationDate", "issuanceDate"])) = true := by decide

/-- Deprecated 1.x terms are in the vocabulary (as deprecated), not in the context. -/
theorem deprecated_terms : (vocabEntries.filter (·.deprecated)).map (·.name) = ["expirationDate", "issuanceDate"] := by decide


end Owl2Verify.SemWeb.Full.VerifiableCredentials.ContextFacts
