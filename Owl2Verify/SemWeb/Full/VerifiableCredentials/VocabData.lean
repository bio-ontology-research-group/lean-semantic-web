import Owl2Verify.SemWeb.Full.VerifiableCredentials.BaseContext

/-!
# Verifiable Credentials Data Model v2.0: the vocabulary `https://www.w3.org/2018/credentials#`

The vocabulary as data (class, property and datatype declarations of the Turtle serialisation
fetched from the namespace URL on 11 December 2026, which is the draft of version 2.1 of the
vocabulary, see the coverage file; the Recommendation's own version 2.0 is
`v2VocabularySource`), the integrity conditions the specification states about it,
and its comparison with the base context and with the claims of the document (B.1, B.2, B.3).
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- Declared kind of a vocabulary term. -/
inductive VocabKind where
  | rdfsClass
  | objectProperty
  | datatypeProperty
  | deprecatedDatatypeProperty
  | datatype
  deriving Repr, BEq

/-- One declaration of the vocabulary (all names are local names in the `cred:` namespace;
range names outside the namespace are written as prefixed names). -/
structure VocabEntry where
  name : String
  kind : VocabKind
  /-- `rdfs:domain`: several entries mean `owl:unionOf` -/
  domain : List String
  range : Option String
  subClassOf : Option String
  label : String
  /-- `vs:term_status` -/
  status : String
  deprecated : Bool
  deriving Repr, BEq

/-- The declarations of the vocabulary, in the order of the Turtle file. -/
def vocabEntries : List VocabEntry := [
  { name := "credentialSchema", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:CredentialSchema", subClassOf := none, label := "Credential schema", status := "stable", deprecated := false },
  { name := "credentialStatus", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:CredentialStatus", subClassOf := none, label := "Credential status", status := "stable", deprecated := false },
  { name := "confidenceMethod", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:ConfidenceMethod", subClassOf := none, label := "Confidence method", status := "stable", deprecated := false },
  { name := "credentialSubject", kind := .objectProperty, domain := ["VerifiableCredential"], range := none, subClassOf := none, label := "Credential subject", status := "stable", deprecated := false },
  { name := "digestSRI", kind := .datatypeProperty, domain := [], range := some "cred:sriString", subClassOf := none, label := "Subresource integrity digest", status := "stable", deprecated := false },
  { name := "evidence", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:CredentialEvidence", subClassOf := none, label := "Evidence", status := "stable", deprecated := false },
  { name := "exchangeData", kind := .datatypeProperty, domain := ["VerifiablePresentation"], range := some "rdf:JSON", subClassOf := none, label := "Exchange data", status := "stable", deprecated := false },
  { name := "expirationDate", kind := .deprecatedDatatypeProperty, domain := [], range := some "xsd:dateTime", subClassOf := none, label := "Expiration date", status := "deprecated", deprecated := true },
  { name := "holder", kind := .objectProperty, domain := ["VerifiablePresentation"], range := none, subClassOf := none, label := "Holder", status := "stable", deprecated := false },
  { name := "jsonSchema", kind := .datatypeProperty, domain := ["JsonSchema"], range := some "rdf:JSON", subClassOf := none, label := "Referring to a Json Schema", status := "stable", deprecated := false },
  { name := "issuanceDate", kind := .deprecatedDatatypeProperty, domain := [], range := some "xsd:dateTime", subClassOf := none, label := "Issuance date", status := "deprecated", deprecated := true },
  { name := "issuer", kind := .objectProperty, domain := ["VerifiableCredential"], range := none, subClassOf := none, label := "Issuer", status := "stable", deprecated := false },
  { name := "refreshService", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:RefreshService", subClassOf := none, label := "Refresh service", status := "stable", deprecated := false },
  { name := "renderMethod", kind := .objectProperty, domain := ["VerifiableCredential"], range := some "cred:RenderMethod", subClassOf := none, label := "Render method", status := "stable", deprecated := false },
  { name := "relatedResource", kind := .objectProperty, domain := ["VerifiableCredential"], range := none, subClassOf := none, label := "Related resource", status := "stable", deprecated := false },
  { name := "termsOfUse", kind := .objectProperty, domain := ["VerifiableCredential", "VerifiablePresentation"], range := some "cred:TermsOfUse", subClassOf := none, label := "Terms of use", status := "stable", deprecated := false },
  { name := "validFrom", kind := .datatypeProperty, domain := [], range := some "xsd:dateTime", subClassOf := none, label := "Valid from", status := "stable", deprecated := false },
  { name := "validUntil", kind := .datatypeProperty, domain := [], range := some "xsd:dateTime", subClassOf := none, label := "Valid until", status := "stable", deprecated := false },
  { name := "verifiableCredential", kind := .objectProperty, domain := ["VerifiablePresentation"], range := some "cred:VerifiableCredentialGraph", subClassOf := none, label := "Verifiable credential graph", status := "stable", deprecated := false },
  { name := "CredentialEvidence", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Credential evidence", status := "stable", deprecated := false },
  { name := "CredentialSchema", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Credential schema", status := "stable", deprecated := false },
  { name := "CredentialStatus", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Credential status", status := "stable", deprecated := false },
  { name := "ConfidenceMethod", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Confidence method", status := "reserved", deprecated := false },
  { name := "EnvelopedVerifiableCredential", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Enveloped verifiable credential", status := "stable", deprecated := false },
  { name := "EnvelopedVerifiablePresentation", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Enveloped verifiable presentation", status := "stable", deprecated := false },
  { name := "JsonSchema", kind := .rdfsClass, domain := [], range := none, subClassOf := some "cred:CredentialSchema", label := "JSON schema validator", status := "stable", deprecated := false },
  { name := "JsonSchemaCredential", kind := .rdfsClass, domain := [], range := none, subClassOf := some "cred:VerifiableCredential", label := "JSON schema validator with schema contained in a credential", status := "stable", deprecated := false },
  { name := "RefreshService", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Refresh service", status := "stable", deprecated := false },
  { name := "RenderMethod", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Render method", status := "reserved", deprecated := false },
  { name := "TermsOfUse", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Terms of use", status := "stable", deprecated := false },
  { name := "VerifiableCredential", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Verifiable credential", status := "stable", deprecated := false },
  { name := "VerifiableCredentialGraph", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Verifiable credential graph", status := "stable", deprecated := false },
  { name := "VerifiablePresentation", kind := .rdfsClass, domain := [], range := none, subClassOf := none, label := "Verifiable presentation", status := "stable", deprecated := false },
  { name := "sriString", kind := .datatype, domain := [], range := none, subClassOf := some "xsd:string", label := "Datatype for digest SRI values", status := "stable", deprecated := false }]

/-- The terms the Turtle file lists as `schema:mentions` of the context file (the IRIs the
context maps to), as prefixed names. -/
def vocabMentions : List String := [
  "bsl:BitstringStatusList",
  "bsl:BitstringStatusListCredential",
  "bsl:BitstringStatusListEntry",
  "bsl:encodedList",
  "bsl:message",
  "bsl:status",
  "bsl:statusListCredential",
  "bsl:statusListIndex",
  "bsl:statusMessage",
  "bsl:statusPurpose",
  "bsl:statusReference",
  "bsl:statusSize",
  "bsl:ttl",
  "cred:EnvelopedVerifiableCredential",
  "cred:EnvelopedVerifiablePresentation",
  "cred:JsonSchema",
  "cred:JsonSchemaCredential",
  "cred:VerifiableCredential",
  "cred:VerifiablePresentation",
  "cred:confidenceMethod",
  "cred:credentialSchema",
  "cred:credentialStatus",
  "cred:credentialSubject",
  "cred:digestSRI",
  "cred:evidence",
  "cred:exchangeData",
  "cred:holder",
  "cred:issuer",
  "cred:jsonSchema",
  "cred:refreshService",
  "cred:relatedResource",
  "cred:renderMethod",
  "cred:termsOfUse",
  "cred:validFrom",
  "cred:validUntil",
  "cred:verifiableCredential",
  "dc:created",
  "jose:iss",
  "jose:jku",
  "jose:sub",
  "jose:x5u",
  "jwt:...",
  "jwt:_sd",
  "jwt:_sd_alg",
  "jwt:aud",
  "jwt:cnf",
  "jwt:exp",
  "jwt:iat",
  "jwt:jwk",
  "jwt:kid",
  "jwt:nbf",
  "sch:description",
  "sch:encodingFormat",
  "sch:name",
  "sec:DataIntegrityProof",
  "sec:assertionMethod",
  "sec:authentication",
  "sec:capabilityDelegation",
  "sec:capabilityInvocation",
  "sec:challenge",
  "sec:cryptosuite",
  "sec:digestMultibase",
  "sec:domain",
  "sec:expiration",
  "sec:keyAgreement",
  "sec:nonce",
  "sec:previousProof",
  "sec:proof",
  "sec:proofPurpose",
  "sec:proofValue",
  "sec:verificationMethod"]

/-- Completion pass (review NAP-57, NAP-58): the vocabulary of the Recommendation itself, version
2.0, from its source file `vocab/credentials/v2/vocabulary.yml` of the w3c/vc-data-model
repository (fetched 11 December 2026), which generates the JSON-LD file named in B.2.  Every
declared name with its `status` (`stable` when the file gives none) and `deprecated` flag, in
the order of the file (classes, properties, datatype). -/
def v2VocabularySource : List (String × String × Bool) := [
  ("CredentialEvidence", "stable", false),
  ("CredentialSchema", "stable", false),
  ("CredentialStatus", "stable", false),
  ("ConfidenceMethod", "reserved", false),
  ("EnvelopedVerifiableCredential", "stable", false),
  ("EnvelopedVerifiablePresentation", "stable", false),
  ("JsonSchema", "stable", false),
  ("JsonSchemaCredential", "stable", false),
  ("RefreshService", "stable", false),
  ("RenderMethod", "reserved", false),
  ("TermsOfUse", "stable", false),
  ("VerifiableCredential", "stable", false),
  ("VerifiableCredentialGraph", "stable", false),
  ("VerifiablePresentation", "stable", false),
  ("credentialSchema", "stable", false),
  ("credentialStatus", "stable", false),
  ("confidenceMethod", "reserved", false),
  ("credentialSubject", "stable", false),
  ("digestSRI", "stable", false),
  ("evidence", "stable", false),
  ("expirationDate", "stable", true),
  ("holder", "stable", false),
  ("jsonSchema", "stable", false),
  ("issuanceDate", "stable", true),
  ("issuer", "stable", false),
  ("refreshService", "stable", false),
  ("renderMethod", "reserved", false),
  ("relatedResource", "stable", false),
  ("termsOfUse", "stable", false),
  ("validFrom", "stable", false),
  ("validUntil", "stable", false),
  ("verifiableCredential", "stable", false),
  ("sriString", "stable", false)]

end Owl2Verify.SemWeb.Full.VerifiableCredentials
