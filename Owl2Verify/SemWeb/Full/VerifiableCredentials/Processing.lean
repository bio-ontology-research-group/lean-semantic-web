import Owl2Verify.SemWeb.Full.VerifiableCredentials.Verify

/-!
# Verifiable Credentials Data Model v2.0: completion pass (December 2026), processing rules

Items translated in the completion pass that build on the verifier of `Verify`:

* 1.2 / Figure 1: the roles and information flows;
* 1.3 / 2: "secured by at least one securing mechanism", verifiable credential and verifiable
  presentation as defined terms, relative to the securing mechanisms (parameters);
* 1.3: optional properties MAY be ignored;
* 4.11 / A.9: processing of `credentialSchema` by type (the schema processors are parameters);
* 4.13: "SHOULD be extremely short-lived and bound to a challenge" as a predicate;
* 5.3: the HTTP advice for related resources (Accept header, Content-Type check);
* 5.7: the non-correlation requirement on zero-knowledge securing mechanisms (abstract model);
* 6: other syntaxes that map to the data model;
* 7.1: "MAY be performed in a different order": the reordered algorithm and its equivalence;
* B.1: the document loader that treats the base context as already retrieved, and the digest
  check of context files; B.2: resolution of the vocabulary URLs to the normative files.

Cryptography (signatures, hashes) is a parameter throughout.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-! ## 1.2, Figure 1: roles and information flows (non-normative) -/

/-- The arrows of Figure 1 ("The roles and information flows forming the basis for this
specification"); labels read from the figure file `diagrams/ecosystem.svg` of the
Recommendation (two arrows carry "Verify Identifiers and use Schemas"; the figure is not
precise about which of them belongs to the holder, read here from the layout). -/
inductive Flow where
  /-- Issuer → Holder: "Issue Credentials" -/
  | issueCredentials
  /-- Holder → Verifier: "Send Presentation" -/
  | sendPresentation
  /-- Issuer → Registry: "Register Identifiers and Schemas" -/
  | issuerRegisters
  /-- Holder → Registry: "Verify Identifiers and use Schemas" -/
  | holderUsesRegistry
  /-- Verifier → Registry: "Verify Identifiers and use Schemas" -/
  | verifierUsesRegistry
  deriving Repr, BEq

/-- Source and target role of each flow. -/
def Flow.ends : Flow → Role × Role
  | .issueCredentials => (.issuer, .holder)
  | .sendPresentation => (.holder, .verifier)
  | .issuerRegisters => (.issuer, .verifiableDataRegistry)
  | .holderUsesRegistry => (.holder, .verifiableDataRegistry)
  | .verifierUsesRegistry => (.verifier, .verifiableDataRegistry)

def Flow.all : List Flow :=
  [.issueCredentials, .sendPresentation, .issuerRegisters, .holderUsesRegistry, .verifierUsesRegistry]

/-! ## 1.3 and 2: secured documents, verifiable credentials and presentations -/

/-- Section 1.3: "A conforming document MUST be secured by at least one securing mechanism as
described in Section 4.12": some mechanism known to the verifier accepts the secured form
(`inputMediaType`, `inputData`) and returns the document.  The mechanisms are parameters. -/
def SecuredBy (mechs : List SecuringMechanism) (mt : String) (data : InputData) (doc : Json) : Prop :=
  ∃ m ∈ mechs, ∃ r, m.verifyProof mt data = some r ∧ r.verified = true ∧ r.verifiedDocument = doc

/-- Section 2, "verifiable credential: A tamper-evident credential whose authorship can be
cryptographically verified", in the sense of 1.3: a conforming document of type
`VerifiableCredential` that is secured. -/
def IsVerifiableCredential (env : Env) (mechs : List SecuringMechanism) (mt : String)
    (data : InputData) (doc : Json) : Prop :=
  SecuredBy mechs mt data doc ∧ checkDocument { env with outerSecured := true } doc = []
    ∧ (typesOf doc).any isVCType = true

/-- Section 2, "verifiable presentation": the same with `VerifiablePresentation`. -/
def IsVerifiablePresentation (env : Env) (mechs : List SecuringMechanism) (mt : String)
    (data : InputData) (doc : Json) : Prop :=
  SecuredBy mechs mt data doc ∧ checkDocument { env with outerSecured := true } doc = []
    ∧ (typesOf doc).any isVPType = true

/-- Section 1.3: "Optional properties MAY be ignored by conforming issuer implementations and
conforming verifier implementations": the properties of 4.2 and 4.13 that are not required. -/
def optionalCredentialProperties : List String :=
  ["id", "name", "description", "validFrom", "validUntil", "credentialStatus", "credentialSchema",
   "refreshService", "termsOfUse", "evidence", "relatedResource", "confidenceMethod", "renderMethod"]

def requiredCredentialProperties : List String := ["@context", "type", "issuer", "credentialSubject"]

/-- Ignoring optional properties: drop them from a credential. -/
def ignoreOptional (j : Json) : Json := optionalCredentialProperties.foldl Json.del j

/-! ## 4.11 and A.9: data schemas -/

/-- Section 4.11: "If multiple schemas are present, validity is determined according to the
processing rules outlined by each associated type property."  `process t schema credential`
is the processing rule of the schema type `t` (for example JSON Schema validation for
`JsonSchema`); `none` = the type is unknown to the verifier.  A parameter. -/
structure SchemaProcessors where
  process : String → Json → Json → Option Bool

/-- The schema objects of a credential with their types. -/
def schemaObjects (j : Json) : List (String × Json) :=
  match j.get? "credentialSchema" with
  | some v => v.items.flatMap (fun x => (typesOf x).map (fun t => (t, x)))
  | none => []

/-- Validity against all schemas: every schema object is processed by the rule of its type and
accepts the credential.  An unknown type gives `none` (the verifier cannot decide). -/
def schemasValid (sp : SchemaProcessors) (j : Json) : Option Bool :=
  (schemaObjects j).foldl (fun acc (t, x) =>
    match acc, sp.process t x j with
    | some b, some c => some (b && c)
    | _, _ => none) (some true)

/-! ## 4.13: short-lived presentations bound to a challenge -/

/-- Section 4.13: "Verifiable presentations SHOULD be extremely short-lived and bound to a
challenge provided by a verifier."  The lifetime and the challenge are read by the securing
mechanism (parameters `lifetime`, `challengeOf`); `maxLifetime` is the verifier's bound in
seconds. -/
def ShortLivedAndBound (lifetime : Json → Option Nat) (challengeOf : Json → Option String)
    (maxLifetime : Nat) (challenge : String) (vp : Json) : Bool :=
  (match lifetime vp with | some s => Nat.ble s maxLifetime | none => false)
  && challengeOf vp == some challenge

/-! ## 5.3: retrieving a related resource over HTTP -/

/-- Section 5.3: "If a mediaType is listed, implementations that retrieve the resource
identified by the id property using HTTP Semantics SHOULD: use the media type in the Accept HTTP
Header". -/
def acceptHeaderFor (x : Json) : Option String := (x.get? "mediaType").bind Json.asStr?

/-- "... and reject the response if it includes a Content-Type HTTP Header with a different
media type."  `true` = reject.  Media types are compared as strings without parameters. -/
def rejectResponse (x : Json) (contentType : Option String) : Bool :=
  let base (s : String) : List Char := s.toList.takeWhile (· != ';')
  match acceptHeaderFor x, contentType with
  | some m, some c => base m != base c
  | _, _ => false

/-- Section 5.3: "Any objects for which selective disclosure or unlinkable disclosure is desired
SHOULD NOT be included as an object in the relatedResource array": the `id`s of the related
resources that appear in a list of identifiers meant for selective disclosure. -/
def relatedResourceDisclosureClash (selective : List String) (j : Json) : List String :=
  match j.get? "relatedResource" with
  | some v => (v.items.filterMap (fun x => (x.get? "id").bind Json.asStr?)).filter selective.contains
  | none => []

/-! ## 5.7: zero-knowledge securing mechanisms -/

/-- Section 5.7: "Specification authors that create securing mechanisms MUST NOT design them in
such a way that they leak information that would enable the verifier to correlate a holder
across multiple verifiable presentations to different verifiers."  Abstract model: `present c d v`
is what verifier `v` receives when the holder of credential `c` discloses the claims `d`.  The
mechanism does not leak when what two verifiers see of the same holder cannot be told apart from
what they see of two different holders who disclose the same claims (`view` is what a verifier
can compare across presentations, a parameter). -/
structure ZkpMechanism (Cred Disclosure VerifierId View : Type) where
  present : Cred → Disclosure → VerifierId → View
  /-- the part of a view that can be compared with another view -/
  linkable : View → List String

def ZkpMechanism.NonCorrelating {C D V W : Type} (m : ZkpMechanism C D V W) : Prop :=
  ∀ (c₁ c₂ : C) (d : D) (v₁ v₂ : V), v₁ ≠ v₂ →
    m.linkable (m.present c₁ d v₁) = m.linkable (m.present c₂ d v₁)
    ∧ m.linkable (m.present c₁ d v₂) = m.linkable (m.present c₂ d v₂)

/-! ## 6: other syntaxes -/

/-- Section 6: "applications and services can use any other data representation syntax ... that
is capable of being mapped back to application/vc or application/vp ... all serialization
syntaxes have to be deterministically translated to the data model".  A syntax is a media type
with a (deterministic, being a function) translation to the JSON-LD form. -/
structure AlternativeSyntax where
  mediaType : String
  toDataModel : List UInt8 → Option Json

/-- The translation yields a conforming document whenever it succeeds. -/
def AlternativeSyntax.MapsBack (env : Env) (s : AlternativeSyntax) : Prop :=
  ∀ b j, s.toDataModel b = some j → Conforming env j

/-! ## 7.1: the steps in another order -/

/-- Section 7.1: "The steps for verifying the state of the securing mechanism and verifying that
the input document is a conforming document MAY be performed in a different order than that
provided above as long as the implementation returns errors for the same invalid inputs."  The
conformance check first, then the cryptographic status. -/
def Verifier.finishStructureFirst (v : Verifier) (r : SecuringResult) : VerificationOutput :=
  match checkDocument v.stepEnv r.verifiedDocument, r.verified with
  | [], true =>
    { status := true, document := some r.verifiedDocument, mediaType := r.mediaType,
      controller := r.controller, controlledIdentifierDocument := r.controlledIdentifierDocument,
      warnings := r.warnings, errors := r.errors }
  | vs, b =>
    { status := false, document := if b then none else some r.verifiedDocument,
      mediaType := r.mediaType,
      controller := r.controller, controlledIdentifierDocument := r.controlledIdentifierDocument,
      warnings := r.warnings,
      errors := r.errors ++ vs.map Violation.toProblem
        ++ (if b then [] else
          [ProblemDetails.ofType .cryptographicSecurityError "Cryptographic security error"
            "the securing mechanism did not verify the document"]) }

/-- The reordered algorithm gives the same status, and reports an error exactly when the
original does ("returns errors for the same invalid inputs"), whenever the mechanism itself
returns no errors. -/
theorem Verifier.finishStructureFirst_same_status (v : Verifier) (r : SecuringResult) :
    (v.finishStructureFirst r).status = (v.finish r).status := by
  unfold Verifier.finishStructureFirst Verifier.finish
  cases hv : r.verified <;> cases hc : checkDocument v.stepEnv r.verifiedDocument <;> simp

theorem Verifier.finishStructureFirst_errors_iff (v : Verifier) (r : SecuringResult)
    (h : r.errors = []) :
    (v.finishStructureFirst r).errors.isEmpty = (v.finish r).errors.isEmpty := by
  unfold Verifier.finishStructureFirst Verifier.finish
  cases hv : r.verified <;> cases hc : checkDocument v.stepEnv r.verifiedDocument <;> simp [h]

/-! ## B.1 and B.2: context and vocabulary files -/

/-- A document loader (JSON-LD 1.1 API), a parameter: the document at a URL. -/
structure DocumentLoader where
  load : String → Option Json

/-- B.1: "Implementations MUST treat the base context value, located at
https://www.w3.org/ns/credentials/v2, as already retrieved": the loader returns the file of B.1
for that URL, whatever the network says. -/
def DocumentLoader.TreatsBaseAsRetrieved (l : DocumentLoader) : Prop :=
  l.load baseContextUrl = some baseContextJson

/-- The loader with the base context pinned. -/
def DocumentLoader.pinBase (l : DocumentLoader) : DocumentLoader :=
  ⟨fun u => if u == baseContextUrl then some baseContextJson else l.load u⟩

theorem DocumentLoader.pinBase_treats (l : DocumentLoader) : l.pinBase.TreatsBaseAsRetrieved := by
  simp [DocumentLoader.TreatsBaseAsRetrieved, DocumentLoader.pinBase]

/-- B.1: "Implementations are expected to throw errors if a cryptographic hash value for a
resource does not match the expected hash value."  `fetchBytes` and `sha256Hex` are parameters;
`expected` lists URL and hexadecimal SHA2-256 digest.  Returns the URLs whose digest differs. -/
def contextDigestErrors (fetchBytes : String → Option (List UInt8)) (sha256Hex : List UInt8 → String)
    (expected : List (String × String)) : List String :=
  expected.filterMap (fun (u, h) =>
    match fetchBytes u with
    | some b => if sha256Hex b == h then none else some u
    | none => some u)

/-- B.1: the expected digest of the base context. -/
def expectedContextDigests : List (String × String) := [(baseContextUrl, baseContextDigest)]

/-- B.2, "JSON-LD Documents and Hashes": vocabulary URL, resolved document, SHA2-256 digest. -/
def vocabularyFiles : List (String × String × String) := [
  ("https://www.w3.org/2018/credentials#", "https://www.w3.org/2018/credentials/index.jsonld",
   "9db03c54d69a8ec3944f10770e342b33e58a79045c957c35d51285976fc467c4"),
  ("https://w3id.org/security#", "https://w3c.github.io/vc-data-integrity/vocab/security/vocabulary.jsonld",
   "689af6f393b55c9b35c37cfad59d13cc421e0c89ce97cf0e8234f9b4a3074104")]

/-- B.2: "Implementations that depend on RDF vocabulary processing MUST ensure that the following
vocabulary URLs used in the base context ultimately resolve to the following files": the
resolution (`resolve`, after redirects) and the bytes of each file are parameters; the file must
be the one listed, with the listed digest. -/
def VocabularyResolutionOk (resolve : String → Option String)
    (fetchBytes : String → Option (List UInt8)) (sha256Hex : List UInt8 → String) : Prop :=
  ∀ v ∈ vocabularyFiles, resolve v.1 = some v.2.1 ∧
    ∃ b, fetchBytes v.2.1 = some b ∧ sha256Hex b = v.2.2

end Owl2Verify.SemWeb.Full.VerifiableCredentials
