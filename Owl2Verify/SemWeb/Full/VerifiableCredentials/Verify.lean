import Owl2Verify.SemWeb.Full.VerifiableCredentials.Core

/-!
# Verifiable Credentials Data Model v2.0: securing mechanisms, verification, problem details
(sections 4.12, 5.3, 5.11, 5.13, 6.2, 6.3, 7.1, 7.2, 11.2, appendix C)

The securing mechanism is a parameter (`SecuringMechanism`): the specification only fixes the
interface of its verification algorithm (5.13) and what the verifier does around it (7.1).
JSON parsing of bytes, hashing and retrieval of resources are parameters as well.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-! ## Problem details (7.2) -/

/-- Section 7.2: the problem description types "defined by this specification". -/
inductive ProblemType where
  | parsingError
  | cryptographicSecurityError
  | malformedValueError
  | rangeError
  deriving Repr, BEq

def ProblemType.all : List ProblemType :=
  [.parsingError, .cryptographicSecurityError, .malformedValueError, .rangeError]

def ProblemType.name : ProblemType → String
  | .parsingError => "PARSING_ERROR"
  | .cryptographicSecurityError => "CRYPTOGRAPHIC_SECURITY_ERROR"
  | .malformedValueError => "MALFORMED_VALUE_ERROR"
  | .rangeError => "RANGE_ERROR"

/-- `https://www.w3.org/TR/vc-data-model#PARSING_ERROR`, etc. -/
def ProblemType.url (t : ProblemType) : String := "https://www.w3.org/TR/vc-data-model#" ++ t.name

/-- Section 7.2: a ProblemDetails object (RFC 9457): `type` (MUST be present, a URL), `title`
and `detail` (SHOULD be provided).  `path` carries "the name of the property and the path to
the property" that the MALFORMED_VALUE_ERROR SHOULD report; `extensions` are the "additional
types or properties" that implementations MAY add. -/
structure ProblemDetails where
  type : String
  title : Option String := none
  detail : Option String := none
  path : Option (List String) := none
  extensions : List (String × Json) := []
  deriving Repr, BEq

def ProblemDetails.ofType (t : ProblemType) (title detail : String)
    (path : Option (List String) := none) : ProblemDetails :=
  { type := t.url, title := some title, detail := some detail, path := path }

/-- "The type property MUST be present and its value MUST be a URL." -/
def ProblemDetails.typeIsUrl (env : Env) (p : ProblemDetails) : Bool := env.isUrl p.type

/-- "SHOULD provide a short but specific human-readable string" (title) and a longer one
(detail): the SHOULDs of 7.2 as a predicate. -/
def ProblemDetails.hasHumanText (p : ProblemDetails) : Bool := p.title.isSome && p.detail.isSome

/-- The problem type defined by this specification that `p` has, if any. -/
def ProblemDetails.definedType? (p : ProblemDetails) : Option ProblemType :=
  ProblemType.all.find? (fun t => t.url == p.type)

/-- A violation as the MALFORMED_VALUE_ERROR of step 4 of the verification algorithm. -/
def Violation.toProblem (v : Violation) : ProblemDetails :=
  ProblemDetails.ofType .malformedValueError "Malformed value" v.req.quote (some v.path)

/-! ## Securing mechanisms (4.12, 5.13) -/

/-- Section 5.13: "A verification algorithm MUST provide an interface that receives a media type
(string inputMediaType) and input data (byte sequence or map inputData)". -/
inductive InputData where
  | bytes (b : List UInt8)
  | map (j : Json)

/-- Whether the algorithm expects a byte sequence or a map (section 7.1, step 1). -/
inductive InputKind where
  | bytes
  | map
  deriving Repr, BEq

/-- Section 5.13 and 7.1: what a verification algorithm returns: "boolean verified",
"map verifiedDocument", "string mediaType", and, for the call of section 7.1, the controller,
the controlled identifier document, warnings and errors. -/
structure SecuringResult where
  verified : Bool
  verifiedDocument : Json
  mediaType : String
  controller : Option String := none
  controlledIdentifierDocument : Option Json := none
  warnings : List ProblemDetails := []
  errors : List ProblemDetails := []

/-- The securing mechanism, a parameter.  `verifyProof` is the function of 7.1 step 1; `none`
models a call that was not successful. -/
structure SecuringMechanism where
  /-- the media types of the secured inputs the mechanism handles -/
  mediaTypes : List String
  expects : InputKind
  verifyProof : String → InputData → Option SecuringResult

/-- Section 4.12: the two classes of securing mechanisms. -/
inductive SecuringClass where
  | enveloping
  | embedded
  deriving Repr, BEq

/-- Section 5.13: requirements a mechanism has to meet for this specification; stated as
hypotheses on a given mechanism (never assumed). -/
structure SecuringMechanism.Lawful (m : SecuringMechanism) : Prop where
  /-- "returns the information in the conforming document that has been secured, in isolation,
  without including any securing mechanism information, such as proof" -/
  isolated : ∀ mt d r, m.verifyProof mt d = some r → r.verified = true →
    r.verifiedDocument.has "proof" = false
  /-- the interface of 5.13: the input has the form the mechanism expects -/
  inputFits : ∀ mt d r, m.verifyProof mt d = some r →
    (match m.expects, d with
     | .bytes, .bytes _ => True
     | .map, .map _ => True
     | _, _ => False)
  /-- "string mediaType: A media type as defined in [RFC6838]" -/
  mediaTypeValid : ∀ mt d r, m.verifyProof mt d = some r → approxIsMediaType r.mediaType = true

/-- Section 5.13, the obligations on the authors of a securing mechanism specification.  The
fields that speak about graphs are decidable over datasets; the others are the prose
obligations, kept as propositions the specification author discharges. -/
structure SecuringSpecification where
  providesIntegrityAlgorithms : Prop
  verificationAlgorithmReturnsSecuredDocument : Prop
  verificationInterface : Prop
  /-- "A securing mechanism specification that creates a new type of embedded proof MUST specify
  a property that relates the verifiable credential or verifiable presentation to a proof
  graph." -/
  proofProperty : Option String
  definesProofGraphTerms : Prop
  /-- the graphs the mechanism secures in a dataset (`none` = default graph) -/
  securedGraphs : Dataset → List (Option Node)

/-- "The securing mechanism MUST secure all graphs in the verifiable credential or the
verifiable presentation, except for any proof graphs securing the verifiable credential or the
verifiable presentation itself." -/
def SecuringSpecification.securesAllGraphs (s : SecuringSpecification) : Prop :=
  ∀ ds, ∀ g ∈ ds.graphsToSecure, g ∈ s.securedGraphs ds

/-- Section 5.13, "MUST define all terms used by the proof graph" for the terms of an embedded
proof, as a check on the context terms the mechanism provides. -/
def definesAllTerms (provided used : List String) : Bool := used.all provided.contains

/-! ## The verification algorithm (7.1) -/

/-- Section 7.1: the map returned by the algorithm. -/
structure VerificationOutput where
  status : Bool
  document : Option Json
  mediaType : String
  controller : Option String
  controlledIdentifierDocument : Option Json
  warnings : List ProblemDetails
  errors : List ProblemDetails

/-- Parameters of the verifier: the checks of section 4/5/6 (`env`), the known securing
mechanisms ("the Securing Mechanisms section of the Verifiable Credential Extensions document,
or other mechanisms known to the implementation") and "parse JSON bytes to an Infra value". -/
structure Verifier where
  env : Env
  mechanisms : List SecuringMechanism
  parseJsonBytes : List UInt8 → Option Json

def VerificationOutput.failure (mt : String) (e : ProblemDetails) : VerificationOutput :=
  { status := false, document := none, mediaType := mt, controller := none,
    controlledIdentifierDocument := none, warnings := [], errors := [e] }

/-- The conformance check of step 4.  The document returned by `verifyProof` has passed the
securing mechanism and, by 5.13, no longer shows its securing information; it is checked with
`outerSecured := true`, so that credentials of a presentation that were secured by the
presentation's own (removed) proof are not reported as unsecured (completion pass). -/
def Verifier.stepEnv (v : Verifier) : Env := { v.env with outerSecured := true }

/-- Steps 3 and 4 of section 7.1, applied to the `result` of the `verifyProof` call. -/
def Verifier.finish (v : Verifier) (r : SecuringResult) : VerificationOutput :=
  match r.verified, checkDocument v.stepEnv r.verifiedDocument with
  | true, [] =>
    { status := true, document := some r.verifiedDocument, mediaType := r.mediaType,
      controller := r.controller, controlledIdentifierDocument := r.controlledIdentifierDocument,
      warnings := r.warnings, errors := r.errors }
  | true, vs =>
    { status := false, document := none, mediaType := r.mediaType,
      controller := r.controller, controlledIdentifierDocument := r.controlledIdentifierDocument,
      warnings := r.warnings, errors := r.errors ++ vs.map Violation.toProblem }
  | false, _ =>
    { status := false, document := some r.verifiedDocument, mediaType := r.mediaType,
      controller := r.controller, controlledIdentifierDocument := r.controlledIdentifierDocument,
      warnings := r.warnings,
      errors := r.errors ++
        [ProblemDetails.ofType .cryptographicSecurityError "Cryptographic security error"
          "the securing mechanism did not verify the document"] }

/-- Section 7.1, steps 1 and 2 for a given mechanism: call `verifyProof`.  -/
def Verifier.run (v : Verifier) (mt : String) (m : SecuringMechanism) (d : InputData) :
    VerificationOutput :=
  match m.verifyProof mt d with
  | none => VerificationOutput.failure mt
      (ProblemDetails.ofType .parsingError "Parsing error" "the call of verifyProof failed")
  | some r => v.finish r

def Verifier.verify (v : Verifier) (inputMediaType : String) (inputData : List UInt8) :
    VerificationOutput :=
  match v.mechanisms.find? (fun m => m.mediaTypes.contains inputMediaType) with
  | none => VerificationOutput.failure inputMediaType
      (ProblemDetails.ofType .parsingError "Parsing error" "no securing mechanism for the media type")
  | some m =>
    match m.expects with
    | .bytes => v.run inputMediaType m (.bytes inputData)
    | .map =>
      match v.parseJsonBytes inputData with
      | none => VerificationOutput.failure inputMediaType
          (ProblemDetails.ofType .parsingError "Parsing error" "the input is not a JSON document")
      | some j => v.run inputMediaType m (.map j)

/-- Appendix B.1: "Implementations that apply the base context ... during operations such as
JSON-LD Expansion or transformation to RDF ... If such operations are performed and result in an
error, the verifiable credential or verifiable presentation MUST result in a verification
failure."  The JSON-LD processor is a parameter. -/
def Verifier.verifyWithJsonLd (v : Verifier) (p : JsonLdProcessor) (mt : String)
    (data : List UInt8) : VerificationOutput :=
  let out := v.verify mt data
  match out.status, out.document with
  | true, some d =>
    match p.toDataset d with
    | some _ => out
    | none => { out with status := false, document := none,
                         errors := out.errors ++
                           [ProblemDetails.ofType .malformedValueError "Malformed value"
                             "JSON-LD processing of the document failed"] }
  | _, _ => out

/-- Section 1.3: "A conforming issuer implementation produces conforming documents, MUST include
all required properties in the conforming documents it produces, and MUST secure the conforming
documents it produces using a securing mechanism."  `issue` is the issuer implementation and
`secured` says whether its output carries a securing mechanism. -/
def IssuerConforms {α : Type} (env : Env) (secured : Json → Bool) (issue : α → Option Json) : Prop :=
  ∀ x j, issue x = some j → checkDocument env j = [] ∧ secured j = true

/-- Section 1.3: "A conforming verifier implementation consumes conforming documents, MUST
perform verification ... as described in Section 4.12, MUST check that each required property
satisfies the normative requirements for that property, and MUST produce errors when
non-conforming documents are detected."  For the verification algorithm of section 7.1: a
positive status implies that the document returned is conforming. -/
def Verifier.Conforms (v : Verifier) : Prop :=
  ∀ mt data, (v.verify mt data).status = true →
    ∃ d, (v.verify mt data).document = some d ∧ checkDocument v.stepEnv d = []

/-! ## Facts about the algorithm -/

theorem VerificationOutput.failure_status (mt : String) (e : ProblemDetails) :
    (VerificationOutput.failure mt e).status = false := rfl

/-- If the mechanism reports `verified = false`, the result is a failure with a
CRYPTOGRAPHIC_SECURITY_ERROR (step 3). -/
theorem Verifier.finish_not_verified (v : Verifier) (r : SecuringResult) (h : r.verified = false) :
    (v.finish r).status = false ∧
    ∃ e ∈ (v.finish r).errors, e.type = ProblemType.cryptographicSecurityError.url := by
  unfold Verifier.finish
  simp [h, ProblemDetails.ofType]

/-- Step 4: a verified but non-conforming document gives a failure without document and with a
MALFORMED_VALUE_ERROR. -/
theorem Verifier.finish_nonconforming (v : Verifier) (r : SecuringResult) (h : r.verified = true)
    (hn : checkDocument v.stepEnv r.verifiedDocument ≠ []) :
    (v.finish r).status = false ∧ (v.finish r).document = none ∧
    ∃ e ∈ (v.finish r).errors, e.type = ProblemType.malformedValueError.url := by
  unfold Verifier.finish
  cases hc : checkDocument v.stepEnv r.verifiedDocument with
  | nil => exact absurd hc hn
  | cons x xs =>
    simp [h, Violation.toProblem, ProblemDetails.ofType]
    exact ⟨Violation.toProblem x, Or.inr (Or.inl rfl), rfl⟩

/-- Soundness of `finish`: a positive status means a conforming document. -/
theorem Verifier.finish_sound (v : Verifier) (r : SecuringResult)
    (h : (v.finish r).status = true) :
    (v.finish r).document = some r.verifiedDocument ∧ checkDocument v.stepEnv r.verifiedDocument = [] := by
  unfold Verifier.finish at *
  cases hv : r.verified <;> cases hc : checkDocument v.stepEnv r.verifiedDocument <;> simp_all

theorem Verifier.run_sound (v : Verifier) (mt : String) (m : SecuringMechanism) (d : InputData)
    (h : (v.run mt m d).status = true) :
    ∃ doc, (v.run mt m d).document = some doc ∧ checkDocument v.stepEnv doc = [] := by
  unfold Verifier.run at *
  cases hr : m.verifyProof mt d with
  | none => simp [hr, VerificationOutput.failure] at h
  | some r =>
    simp only [hr] at h ⊢
    exact ⟨r.verifiedDocument, (v.finish_sound r h).1, (v.finish_sound r h).2⟩

theorem Verifier.verify_cases (v : Verifier) (mt : String) (data : List UInt8) :
    (∃ e, v.verify mt data = VerificationOutput.failure mt e) ∨
    ∃ m d, v.verify mt data = v.run mt m d := by
  unfold Verifier.verify
  split
  · exact Or.inl ⟨_, rfl⟩
  · rename_i m _
    split
    · exact Or.inr ⟨m, _, rfl⟩
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨m, _, rfl⟩

/-- Soundness of the whole algorithm (`Verifier.Conforms`): status `true` implies that the returned document is a
conforming document (the verifier "MUST produce errors when non-conforming documents are
detected"). -/
theorem Verifier.verify_sound (v : Verifier) (mt : String) (data : List UInt8)
    (h : (v.verify mt data).status = true) :
    ∃ d, (v.verify mt data).document = some d ∧ checkDocument v.stepEnv d = [] := by
  rcases v.verify_cases mt data with ⟨e, he⟩ | ⟨m, d, hd⟩
  · rw [he] at h; simp [VerificationOutput.failure] at h
  · rw [hd] at h ⊢; exact v.run_sound mt m d h

/-! ## Related resources: integrity check (5.3) -/

/-- Parameters of the integrity check of section 5.3: retrieving the resource at a URL and the
hash functions of the SRI algorithms (as the integer of the digest bytes, the value space of
`sriString`). -/
structure ResourceAccess where
  fetch : String → Option (List UInt8)
  digest : String → List UInt8 → Nat

/-- Section 5.3: "A conforming verifier implementation that makes use of a resource ... MUST
compute the digest of the retrieved resource.  If the digest provided by the issuer does not
match the digest computed for the retrieved resource, the conforming verifier implementation
MUST produce an error."  Returns the errors for the `relatedResource` entry `x`. -/
def checkResourceDigests (acc : ResourceAccess) (x : Json) : List ProblemDetails :=
  match x.get? "id", x.get? "digestSRI" with
  | some (.str u), some d =>
    match acc.fetch u with
    | none => []
    | some bytes =>
      d.items.flatMap (fun e =>
        match e with
        | .str s =>
          match parseSriString s with
          | some l =>
            l.filterMap (fun (alg, val) =>
              if acc.digest alg bytes == val then none
              else some (ProblemDetails.ofType .cryptographicSecurityError "Digest mismatch"
                          ("the digest of " ++ u ++ " differs from digestSRI") (some ["relatedResource"])))
          | none => []
        | _ => [])
  | _, _ => []

/-- A used resource is accepted when no digest error is produced. -/
def resourceAccepted (acc : ResourceAccess) (x : Json) : Bool := (checkResourceDigests acc x).isEmpty

/-! ## Media types (6.2, appendix C) -/

/-- Section 6.2 ("Media Type Precision", the steps an application might perform): from a JSON
payload tagged with a lower precision media type to `application/vp` or `application/vc`.
Step 2: the first element of `@context` matches the base context; steps 3 and 4: the top-level
`type`. -/
def inferMediaType (j : Json) : Option String :=
  match (j.get? "@context").map Json.items with
  | some (.str u :: _) =>
    if u == baseContextUrl then
      if (typesOf j).any isVPType then some "application/vp"
      else if (typesOf j).any isVCType then some "application/vc"
      else none
    else none
  | _ => none

/-- Appendix C: the registration template of the two media types (non-normative section). -/
structure MediaTypeRegistration where
  typeName : String
  subtype : String
  requiredParameters : List String
  /-- "are required to conform to all of the requirements for the application/ld+json media
  type" -/
  baseType : String
  contact : String
  /-- "Contexts linked via a http://www.w3.org/ns/json-ld#context HTTP Link Header ... are
  ignored." -/
  ignoresContextLinkHeader : Bool
  deriving Repr, BEq

def applicationVc : MediaTypeRegistration :=
  { typeName := "application", subtype := "vc", requiredParameters := [],
    baseType := "application/ld+json", contact := "public-vc-wg@w3.org",
    ignoresContextLinkHeader := true }

def applicationVp : MediaTypeRegistration :=
  { typeName := "application", subtype := "vp", requiredParameters := [],
    baseType := "application/ld+json", contact := "public-vc-wg@w3.org",
    ignoresContextLinkHeader := true }

/-! ## Type-specific credential processing (6.3) -/

/-- Section 6.3: "Ensure that all values associated with a @context property are in the
expected order, the contents of the context files match known good cryptographic hashes for
each file, and domain experts have deemed that the contents are appropriate": the order check
and the hash check (the file digests are a parameter `knownGood`). -/
def contextsAsExpected (expected : List String) (knownGood : String → Bool) (j : Json) : Bool :=
  match j.get? "@context" with
  | some c =>
    let its := c.items
    its.length == expected.length
      && (its.zip expected).all (fun (it, e) => Json.eqF 4 it (Json.str e) && knownGood e)
  | none => false

/-! ## Language and direction defaults (11.2) -/

/-- "Natural language string values that do not have a language associated with them SHOULD be
treated as if the language value is undefined (language tag "und")." -/
def effectiveLanguage : Json → String
  | .obj kvs => match kvs.find? (fun p => p.1 == "@language") with
                | some (_, .str s) => s | _ => "und"
  | _ => "und"

/-- "... that do not have a base direction associated with them SHOULD be treated as if the
direction value is "auto"." -/
def effectiveDirection : Json → String
  | .obj kvs => match kvs.find? (fun p => p.1 == "@direction") with
                | some (_, .str s) => s | _ => "auto"
  | _ => "auto"

/-! ## Ecosystem compatibility (5.11) -/

/-- Direction of a transformation to this data model (5.11: "MUST identify whether the
transformation ... is one-way-only or round-trippable"). -/
inductive TransformationKind where
  | oneWay
  | roundTrippable
  deriving Repr, BEq

/-- Section 5.11: a transformation of another digital credential format (type `α`) to the data
model.  `contextOf` extracts the `@context` the source format carries, if any. -/
structure Transformation (α : Type) where
  kind : Option TransformationKind
  convert : α → Option Json
  contextOf : α → Option Json
  /-- "MUST specify a registered media type for the input document" -/
  inputMediaType : Option String
  hasTestSuite : Bool

/-- The MUSTs of 5.11 for a transformation, relative to the conformance check `env`; the
"registered" status of the media type is a parameter (`registered`). -/
def Transformation.Compatible {α : Type} (env : Env) (registered : String → Bool)
    (t : Transformation α) : Prop :=
  t.kind.isSome = true
  ∧ (t.kind = some .roundTrippable → ∀ x j, t.convert x = some j →
        t.contextOf x = none ∨ t.contextOf x = j.get? "@context")
  ∧ (∀ x j, t.convert x = some j → Conforming env j)
  ∧ (match t.inputMediaType with | some m => registered m = true | none => False)

/-! ## Status protocols (4.10) -/

/-- Section 4.10: "Credential status specifications MUST NOT enable tracking of individuals,
such as an issuer being notified (either directly or indirectly) when a verifier is interested
in a specific holder or subject."  Simplified model: a status protocol is described by what the
issuer observes (`issuerView`) when a verifier checks the status of a credential; it must not
depend on the credential. -/
structure StatusProtocol (Cred : Type) where
  issuerView : Cred → List String

def StatusProtocol.NonTracking {Cred : Type} (s : StatusProtocol Cred) : Prop :=
  ∀ c₁ c₂, s.issuerView c₁ = s.issuerView c₂

/-- The verification algorithm is a conforming verifier in the sense of section 1.3. -/
theorem Verifier.verify_conforms (v : Verifier) : v.Conforms := fun mt data h => v.verify_sound mt data h

end Owl2Verify.SemWeb.Full.VerifiableCredentials
