import Owl2Verify.SemWeb.Full.VcDataIntegrity.Cid

/-!
# Verifiable Credential Data Integrity 1.0: data model (sections 1.3, 1.4, 2, 3, 4.7)

* 2.1 the proof properties, as a list of violated requirements of one proof object, and the
  2.1.1 / 2.1.2 proof sets and chains (set-level requirements);
* 2.1.3 proof graphs (each value of `proof` is its own graph);
* 2.2 proof purposes; 2.3 resource integrity (`digestMultibase`);
* 2.4 the context and vocabulary hash tables, 2.4.1 / 2.4.2 context injection, 2.4.3 data
  loss detection and the null base URL, 2.4.4 the `cryptosuiteString` datatype;
* 2.6 the proof validity period and the controller association check;
* 3 the cryptographic suite requirements and the cryptosuite instance struct, 3.1
  `DataIntegrityProof`;
* 4.7 processing errors and ProblemDetails;
* 1.3 conforming secured documents.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-! ## 4.7 Processing Errors -/

/-- Error types.  The five of 4.7, plus the two error types the text names elsewhere without
defining them in 4.7 (`PARSING_ERROR` in 4.4 step 2, `DATA_LOSS_DETECTION_ERROR` in 2.4.3;
Observation 15), plus the errors of CID 3.5 and of Multikey decoding, which cryptosuite
algorithms propagate. -/
inductive DiError where
  | PROOF_GENERATION_ERROR
  | PROOF_VERIFICATION_ERROR
  | PROOF_TRANSFORMATION_ERROR
  | INVALID_DOMAIN_ERROR
  | INVALID_CHALLENGE_ERROR
  | PARSING_ERROR
  | DATA_LOSS_DETECTION_ERROR
  | cid (e : CidError)
  | multikey (e : MultikeyError)
  deriving DecidableEq, Repr

/-- The 4.7 suffixes. -/
def DiError.name : DiError → String
  | .PROOF_GENERATION_ERROR => "PROOF_GENERATION_ERROR"
  | .PROOF_VERIFICATION_ERROR => "PROOF_VERIFICATION_ERROR"
  | .PROOF_TRANSFORMATION_ERROR => "PROOF_TRANSFORMATION_ERROR"
  | .INVALID_DOMAIN_ERROR => "INVALID_DOMAIN_ERROR"
  | .INVALID_CHALLENGE_ERROR => "INVALID_CHALLENGE_ERROR"
  | .PARSING_ERROR => "PARSING_ERROR"
  | .DATA_LOSS_DETECTION_ERROR => "DATA_LOSS_DETECTION_ERROR"
  | .cid _ => "CID_ERROR"
  | .multikey _ => "MULTIKEY_ERROR"

/-- A ProblemDetails map [RFC9457]: `type`, `title`, `detail`. -/
structure ProblemDetails where
  type : String
  title : String := ""
  detail : String := ""
  deriving Repr, DecidableEq

/-- 4.7: "The type value of the error object MUST be a URL that starts with the value
https://w3id.org/security# and ends with the value in the section listed below." -/
def DiError.toProblem (e : DiError) : ProblemDetails :=
  match e with
  | .cid c => { type := c.typeUrl }
  | _ => { type := "https://w3id.org/security#" ++ e.name, title := e.name }

/-- The 4.7 requirement on a ProblemDetails map. -/
def ProblemDetails.typeOk (p : ProblemDetails) (e : DiError) : Bool :=
  startsWith p.type "https://w3id.org/security#" &&
    (e.name.toList.reverse.isPrefixOf p.type.toList.reverse || match e with | .cid _ => true | _ => false)

theorem toProblem_typeOk_proofGen :
    (DiError.toProblem .PROOF_GENERATION_ERROR).typeOk .PROOF_GENERATION_ERROR = true := by decide

/-! ## Parameters of the data model -/

/-- Parameters delegated to JSON-LD 1.1, the URL Standard and the cryptosuite registry. -/
structure DiEnv where
  cid : CidEnv := {}
  /-- "a string that maps to a URL": whether a term (or absolute URL) used as a value in the
  document expands to a URL under the document's `@context` (JSON-LD processing).  Default:
  absolute URLs and terms without `:` are accepted. -/
  mapsToUrl : Json → String → Bool := fun _ s => !s.isEmpty
  /-- Cryptosuite identifiers defined by "the collection of all Data Integrity cryptosuite
  specifications" (lexical space of `cryptosuiteString`, 2.4.4). -/
  cryptosuites : List String :=
    ["eddsa-rdfc-2022", "eddsa-jcs-2022", "ecdsa-rdfc-2019", "ecdsa-jcs-2019", "ecdsa-sd-2023",
     "bbs-2023"]

/-! ## 2.1 Proofs: one proof object -/

/-- Requirements of section 2.1 (and 3.1) on one proof object. -/
inductive ProofReq where
  /-- "its value MUST be either a single object, or an unordered set of objects" -/
  | notObject
  /-- id: "An optional identifier for the proof, which MUST be a URL" -/
  | idNotUrl
  /-- type: "The specific type of proof MUST be specified as a string that maps to a URL" -/
  | typeMissing
  | typeNotUrlString
  /-- proofPurpose: "The reason the proof was created MUST be specified as a string that maps
  to a URL" -/
  | proofPurposeMissing
  | proofPurposeNotUrlString
  /-- verificationMethod: "If included, the value MUST be a string that maps to a [URL]." -/
  | verificationMethodNotUrlString
  /-- cryptosuite: "If the proof type is DataIntegrityProof, cryptosuite MUST be specified" -/
  | cryptosuiteMissing
  /-- "If specified, its value MUST be a string." -/
  | cryptosuiteNotString
  /-- created: "MUST be specified as an [XMLSCHEMA11-2] dateTimeStamp string" -/
  | createdInvalid
  /-- expires: "If present, it MUST be an [XMLSCHEMA11-2] dateTimeStamp string" -/
  | expiresInvalid
  /-- domain: "the associated value MUST be either a string, or an unordered set of strings" -/
  | domainInvalid
  /-- challenge: "A string value" -/
  | challengeNotString
  /-- proofValue: "The value MUST use a header and encoding as described in Section 2.4
  Multibase of the Controlled Identifiers v1.0 specification" -/
  | proofValueNotMultibase
  /-- previousProof: "If present, it MUST be a string value or an unordered list of string
  values." -/
  | previousProofInvalid
  /-- nonce: "An OPTIONAL string value" -/
  | nonceNotString
  /-- 3.1 "The value of the cryptosuite property MUST be a string that identifies the
  cryptographic suite." -/
  | cryptosuiteUnknown
  /-- 3.1 "The proofValue property MUST be used" (for `DataIntegrityProof`) -/
  | proofValueMissing
  deriving DecidableEq, Repr

/-- The properties defined in 2.1. -/
def proofProperties : List String :=
  ["id", "type", "proofPurpose", "verificationMethod", "cryptosuite", "created", "expires",
   "domain", "challenge", "proofValue", "previousProof", "nonce"]

/-- Violations of the 2.1 and 3.1 requirements by one proof object; `doc` is the enclosing
document (whose `@context` decides what "maps to a URL"). -/
def proofReqs (env : DiEnv) (doc proof : Json) : List ProofReq :=
  match proof with
  | .obj _ =>
    let str? (k : String) : Option String := (proof.get? k).bind Json.asStr?
    let urlStr (k : String) (missing bad : ProofReq) (required : Bool) : List ProofReq :=
      match proof.get? k with
      | some (.str s) => if env.mapsToUrl doc s then [] else [bad]
      | some _ => [bad]
      | none => if required then [missing] else []
    let isDip := str? "type" == some "DataIntegrityProof"
    (match proof.get? "id" with
     | some (.str s) => if env.cid.isUrl s then [] else [.idNotUrl]
     | some _ => [.idNotUrl]
     | none => [])
    ++ urlStr "type" .typeMissing .typeNotUrlString true
    ++ urlStr "proofPurpose" .proofPurposeMissing .proofPurposeNotUrlString true
    ++ urlStr "verificationMethod" .verificationMethodNotUrlString .verificationMethodNotUrlString false
    ++ (match proof.get? "cryptosuite" with
        | some (.str s) => if isDip && !env.cryptosuites.contains s then [.cryptosuiteUnknown] else []
        | some _ => [.cryptosuiteNotString]
        | none => if isDip then [.cryptosuiteMissing] else [])
    ++ (match proof.get? "created" with
        | some (.str s) => if isDateTimeStamp s then [] else [.createdInvalid]
        | some _ => [.createdInvalid]
        | none => [])
    ++ (match proof.get? "expires" with
        | some (.str s) => if isDateTimeStamp s then [] else [.expiresInvalid]
        | some _ => [.expiresInvalid]
        | none => [])
    ++ (match proof.get? "domain" with
        | some d => if isStringOrSet (fun _ => true) d then [] else [.domainInvalid]
        | none => [])
    ++ (match proof.get? "challenge" with
        | some (.str _) => [] | some _ => [.challengeNotString] | none => [])
    ++ (match proof.get? "proofValue" with
        | some (.str s) => if isMultibase s then [] else [.proofValueNotMultibase]
        | some _ => [.proofValueNotMultibase]
        | none => if isDip then [.proofValueMissing] else [])
    ++ (match proof.get? "previousProof" with
        | some p => if isStringOrSet (fun _ => true) p then [] else [.previousProofInvalid]
        | none => [])
    ++ (match proof.get? "nonce" with
        | some (.str _) => [] | some _ => [.nonceNotString] | none => [])
  | _ => [.notObject]

/-- SHOULD-level advice of 2.1 that a document can fail. -/
inductive ProofWarn where
  /-- challenge: "A string value that SHOULD be included in a proof if a domain is
  specified." -/
  | challengeMissingWithDomain
  deriving DecidableEq, Repr

def proofWarns (proof : Json) : List ProofWarn :=
  if proof.has "domain" && !proof.has "challenge" then [.challengeMissingWithDomain] else []

/-! ## 2.1.1 Proof sets, 2.1.2 proof chains, 2.1.3 proof graphs -/

/-- The proofs associated with the `proof` key ("a single object, or an unordered set of
objects"). -/
def proofsOf (doc : Json) : List Json :=
  match doc.get? "proof" with
  | some v => v.items
  | none => []

def proofId? (p : Json) : Option String := (p.get? "id").bind Json.asStr?

/-- The `previousProof` values of a proof, as a list. -/
def previousProofs (p : Json) : List String :=
  match p.get? "previousProof" with
  | some v => v.items.filterMap Json.asStr?
  | none => []

/-- 2.1.2 / 2.1 previousProof: "Each value identifies another data integrity proof".  Set-level
requirement: every `previousProof` value is the `id` of another proof of the same set. -/
def previousProofsResolve (proofs : List Json) : Bool :=
  proofs.all (fun p => (previousProofs p).all (fun r =>
    proofs.any (fun q => proofId? q == some r && proofId? p != some r)))

/-- 2.1.2: "A proof chain ... is expressed by providing at least one proof with an id ... and
another proof with a previousProof value that identifies the previous proof." -/
def isProofChain (proofs : List Json) : Bool :=
  proofs.any (fun p => !(previousProofs p).isEmpty) && previousProofsResolve proofs

/-- 2.1.1: "A proof set, which has no order, is represented by associating a set of proofs with
the proof key in a document." -/
def isProofSet (doc : Json) : Bool :=
  match doc.get? "proof" with
  | some (.arr xs) => xs.all Json.isObj
  | _ => false

/-- 2.1.3 Proof graphs: "Each value associated with the proof property of the document
identifies a separate graph ... of type ProofGraph, which contains a single data integrity
proof."  The graphs of a document: the protected data (the document without `proof`) and one
proof graph per proof. -/
structure DocumentGraphs where
  data : Json
  proofGraphs : List Json
  deriving Repr

def documentGraphs (doc : Json) : DocumentGraphs :=
  { data := doc.del "proof", proofGraphs := proofsOf doc }

/-- The type of each proof graph (2.1.3: "a separate graph ... of type ProofGraph"). -/
def proofGraphType : String := "ProofGraph"

/-- 2.1.3: each proof graph "contains a single data integrity proof": there is one graph per
proof, and each graph is a proof of the document.  That a JSON-LD processor turns these into
named graphs of a dataset is the JSON-LD to RDF parameter (`ToRdf`). -/
theorem documentGraphs_one_per_proof (doc : Json) :
    (documentGraphs doc).proofGraphs.length = (proofsOf doc).length ∧
    ∀ g ∈ (documentGraphs doc).proofGraphs, g ∈ proofsOf doc := ⟨rfl, fun _ h => h⟩

/-! ## 2.2 Proof purposes -/

/-- "The following is a list of commonly used proof purpose values." -/
inductive ProofPurpose where
  | authentication | assertionMethod | keyAgreement | capabilityDelegation | capabilityInvocation
  deriving DecidableEq, Repr

def ProofPurpose.name : ProofPurpose → String
  | .authentication => "authentication" | .assertionMethod => "assertionMethod"
  | .keyAgreement => "keyAgreement" | .capabilityDelegation => "capabilityDelegation"
  | .capabilityInvocation => "capabilityInvocation"

def ProofPurpose.all : List ProofPurpose :=
  [.authentication, .assertionMethod, .keyAgreement, .capabilityDelegation, .capabilityInvocation]

/-- Each common proof purpose names a CID verification relationship (CID 2.3; DI 5.10). -/
theorem proofPurposes_are_relationships :
    (ProofPurpose.all.map ProofPurpose.name).all (relationshipNames.contains ·) = true ∧
    relationshipNames.length = ProofPurpose.all.length := by decide

/-! ## 2.3 Resource integrity -/

/-- 2.3: "If present, the digestMultibase value MUST be a single string value, or an list of
string values, each of which is a Multibase-encoded Multihash value." -/
def digestMultibaseOk (v : Json) : Bool :=
  isStringOrSet isMultibaseMultihash v

/-- Every `digestMultibase` member at any depth (fuel = depth) that violates 2.3. -/
def badDigests : Nat → Json → List Json
  | 0, _ => []
  | n + 1, .obj kvs =>
    kvs.flatMap (fun p =>
      (if p.1 == "digestMultibase" && !digestMultibaseOk p.2 then [p.2] else []) ++ badDigests n p.2)
  | n + 1, .arr xs => xs.flatMap (badDigests n)
  | _, _ => []

/-! ## 2.4 Contexts and vocabularies -/

/-- A context or vocabulary URL with its SHA2-256 digest. -/
structure HashedResource where
  url : String
  mediaType : String := "application/ld+json"
  digest : String
  deriving Repr, DecidableEq

/-- "Implementations that perform JSON-LD processing MUST treat the following JSON-LD context
URLs as already resolved, where the resolved document matches the corresponding hash values". -/
def diContexts : List HashedResource :=
  [{ url := "https://w3id.org/security/data-integrity/v2",
     digest := "67f21e6e33a6c14e5ccfd2fc7865f7474fb71a04af7e94136cb399dfac8ae8f4" },
   { url := "https://w3id.org/security/multikey/v1",
     digest := "ba2c182de2d92f7e47184bcca8fcf0beaee6d3986c527bf664c195bbc7c58597" },
   { url := "https://w3id.org/security/jwk/v1",
     digest := "0f14b62f6071aafe00df265770ea0c7508e118247d79b7d861a406d2aa00bece" }]

/-- "Implementations that perform RDF processing MUST treat the JSON-LD serialization of the
vocabulary URL as already dereferenced"; the three media types of the vocabulary table. -/
def securityVocabulary : List HashedResource :=
  [{ url := "https://w3id.org/security#", mediaType := "application/ld+json",
     digest := "082434d5b742418753bbc5d593f93b66d4f1ccf1c627417c0caa2dea40728245" },
   { url := "https://w3id.org/security#", mediaType := "text/turtle",
     digest := "9a5ba1e23f54b9adc9c39429f5eb3bd672cb392495cc4159561462921e012b37" },
   { url := "https://w3id.org/security#", mediaType := "text/html",
     digest := "dadc810b5bb2c01a3caf276dc03a7c826311cddfefe86160a8c7d34704f50422" }]

/-- The data integrity context URL. -/
def diContextUrl : String := "https://w3id.org/security/data-integrity/v2"
/-- The Verifiable Credentials v2.0 base context (2.4.2: "at least the same declarations"). -/
def vcContextUrl : String := "https://www.w3.org/ns/credentials/v2"

/-- A document loader that treats the listed URLs as already resolved: the loaded document
hashes to the listed digest.  `sha256Hex` (SHA-256 as lower-case hex) and the loader are
parameters. -/
def LoaderRespectsTable (sha256Hex : Bytes → String) (load : String → String → Option Bytes)
    (table : List HashedResource) : Prop :=
  ∀ r ∈ table, ∃ b, load r.url r.mediaType = some b ∧ sha256Hex b = r.digest

/-- 2.4: "all security terms in this vocabulary are of the form https://w3id.org/security#TERM". -/
def diTermUrl (term : String) : String := securityTermUrl term

/-! ## 2.4.2 Context injection -/

/-- 2.4.2: "if an @context property is not provided in the document or the Data Integrity
terms used in the document are not mapped by existing values in the @context property,
implementations SHOULD inject or append an @context property with a value of
https://w3id.org/security/data-integrity/v2 or one or more contexts with at least the same
declarations".  `termsMapped` is a parameter (JSON-LD processing). -/
def diInjectContext (termsMapped : Json → Bool) (doc : Json) : Json :=
  match doc.get? "@context" with
  | none => doc.set "@context" (.str diContextUrl)
  | some c =>
    if termsMapped doc then doc
    else doc.set "@context" (.arr (c.items ++ [.str diContextUrl]))

/-- 2.4.2: "if an @context declaration is not included, extensions (such as the addition of new
properties) related to this specification or corresponding cryptosuites MUST NOT be made."
Read as: a document without a top-level `@context` uses no proof property outside 2.1
(`extraAllowed` lists properties a cryptosuite itself defines). -/
def noExtensionWithoutContext (extraAllowed : List String) (doc : Json) : Bool :=
  doc.has "@context" ||
    (proofsOf doc).all (fun p => p.keys.all (fun k => (proofProperties ++ extraAllowed).contains k))

/-! ## 2.4.3 Securing data losslessly -/

/-- A JSON-LD to RDF deserializer (JSON-LD 1.1 API, a parameter): given a base URL and a
document it yields the N-Quads of the dataset and whether data was dropped (undefined terms,
relative URLs). -/
structure ToRdf where
  run : Option String → Json → List String × Bool

/-- 2.4.3: "Implementations that use JSON-LD processing ... MUST throw an error, which SHOULD be
DATA_LOSS_DETECTION_ERROR, when data is dropped by a JSON-LD processor" and "When deserializing
to RDF, implementations MUST ensure that the base URL is set to null." -/
def toRdfLossless (d : ToRdf) (doc : Json) : Except DiError (List String) :=
  let (nq, dropped) := d.run none doc
  if dropped then .error .DATA_LOSS_DETECTION_ERROR else .ok nq

/-! ## 2.4.4 The cryptosuiteString datatype -/

/-- "https://w3id.org/security#cryptosuiteString" -/
def cryptosuiteStringIri : String := "https://w3id.org/security#cryptosuiteString"

/-- The lexical space: "The union of all cryptosuite strings, expressed using ... [ASCII]
strings, that are defined by the collection of all Data Integrity cryptosuite
specifications." -/
def cryptosuiteLexical (env : DiEnv) (s : String) : Bool :=
  env.cryptosuites.contains s && s.toList.all (fun c => Nat.blt c.toNat 128)

/-- The value space and lexical-to-value mapping: "parsing it into an internal representation
that uniquely identifies the cryptosuite type"; the internal representation is the position
in the registry. -/
def cryptosuiteLexToValue (env : DiEnv) (s : String) : Option Nat :=
  if cryptosuiteLexical env s then some (env.cryptosuites.idxOf s) else none

/-- The canonical mapping: "Any element of the value space is mapped to the corresponding
string in the lexical space." -/
def cryptosuiteCanonical (env : DiEnv) (v : Nat) : Option String := env.cryptosuites[v]?

theorem cryptosuiteString_roundtrip :
    ({} : DiEnv).cryptosuites.all (fun s =>
      ((cryptosuiteLexToValue {} s).bind (cryptosuiteCanonical {})) == some s) = true := by decide

/-! ## 2.6 Relationship to Verifiable Credentials -/

/-- 2.6: "it is important to ensure that the time of interest ... is within the validity period
for the proof (that is, between created and expires)".  The comparison of timestamps is a
parameter `le` (XML Schema timeline order). -/
def proofValidAt (le : String → String → Bool) (proof : Json) (t : String) : Bool :=
  (match (proof.get? "created").bind Json.asStr? with | some c => le c t | none => true) &&
  (match (proof.get? "expires").bind Json.asStr? with | some e => !(le e t) | none => true)

/-- 2.6: "ensure that the value of the controller property of a proof's verification method
matches the URL value used to identify the issuer or holder". -/
def controllerMatches (vm : Json) (issuerOrHolder : String) : Bool :=
  (vm.get? "controller").bind Json.asStr? == some issuerOrHolder

/-! ## 3 Cryptographic suites -/

/-- 3: "The cryptosuite verification result is a struct": `verified` and `verifiedDocument`
("the secured data document with the verified proofs removed if verified is true, or null
otherwise").  `mediaType` is read by 4.5 step 6.2 (Observation 6). -/
structure CsVerificationResult where
  verified : Bool
  verifiedDocument : Option Json
  mediaType : Option String := none
  deriving Repr

/-- 3: "A data integrity cryptographic suite instance struct has the following items."
`createProof` takes an input document and proof options and produces a proof or an error;
`verifyProof` takes a secured document and produces a cryptosuite verification result or an
error.  An item is `none` when the instantiation algorithm left the struct empty (EdDSA 3.1
step 2, ECDSA 3.1 step 2). -/
structure CryptosuiteInstance where
  createProof : Option (Json → Json → Except DiError Json)
  verifyProof : Option (Json → Except DiError CsVerificationResult)

/-- The empty struct ("Initialize cryptosuite to an empty struct"). -/
def CryptosuiteInstance.empty : CryptosuiteInstance := { createProof := none, verifyProof := none }

/-- 3: the requirements on a cryptographic suite specification.  The items that are about the
prose of the specification are recorded as booleans; the ones with formal content are
functions (the transformation, hashing, serialization and verification algorithms) and the
JSON-LD context. -/
structure CryptosuiteSpecification where
  /-- "MUST be published as a human-readable document at a URL" -/
  url : String
  /-- "MUST identify a cryptographic suite type and any parameters" -/
  suiteType : String
  identifiers : List String
  /-- "MUST detail the transformation algorithms (if any)" -/
  transformation : Option (Json → Json → Except DiError String)
  /-- "MUST detail the hashing algorithms" -/
  hashing : String → String → Bytes
  /-- "MUST detail the proof serialization algorithms" -/
  serialization : Bytes → Json → Except DiError Bytes
  /-- "MUST detail the proof verification algorithms" -/
  verification : Bytes → Bytes → Json → Bool
  /-- "MUST define a data integrity cryptographic suite instantiation algorithm that accepts a
  set of options (map options) and returns a cryptosuite instance" -/
  instantiate : Json → CryptosuiteInstance
  /-- "MUST detail any known resource starvation attack ... and provide testable mitigations" -/
  starvationMitigations : Bool
  /-- "MUST contain a Security Considerations section" / "Privacy Considerations section" -/
  securitySection : Bool
  privacySection : Bool
  /-- "The JSON-LD context associated with the cryptographic suite" -/
  context : Json

/-- "MUST have its terms protected from unsafe redefinition, by use of the @protected
keyword": the context object sets `"@protected": true` (globally) or every term definition
that is an object sets it. -/
def contextProtected (ctx : Json) : Bool :=
  let inner := match ctx.get? "@context" with | some c => c | none => ctx
  inner.items.all (fun c => match c with
    | .obj kvs =>
      (match c.get? "@protected" with | some (.bool true) => true | _ => false) ||
      kvs.all (fun p => p.1.startsWith "@" || match p.2 with
        | .obj _ => (match p.2.get? "@protected" with | some (.bool true) => true | _ => false)
        | _ => false)
    | _ => true)

/-- A conforming cryptographic suite specification (1.3) for the requirements with formal
content: a URL, an identified suite type, the instantiation yields a full instance for each
identifier, the sections exist, and the context is protected. -/
def CryptosuiteSpecification.Conforming (cs : CryptosuiteSpecification) (env : CidEnv) : Prop :=
  env.isUrl cs.url = true ∧ cs.suiteType ≠ "" ∧ cs.starvationMitigations = true ∧
  cs.securitySection = true ∧ cs.privacySection = true ∧ contextProtected cs.context = true ∧
  ∀ i ∈ cs.identifiers,
    let inst := cs.instantiate (.obj [("type", .str cs.suiteType), ("cryptosuite", .str i)])
    inst.createProof.isSome ∧ inst.verifyProof.isSome

/-! ## 3.1 DataIntegrityProof -/

/-- 3.1: "The type property MUST contain the string DataIntegrityProof"; "The value of the
cryptosuite property MUST be a string that identifies the cryptographic suite"; "The proofValue
property MUST be used". -/
def isDataIntegrityProofShape (env : DiEnv) (p : Json) : Bool :=
  (p.get? "type").bind Json.asStr? == some "DataIntegrityProof" &&
  (match (p.get? "cryptosuite").bind Json.asStr? with
   | some s => env.cryptosuites.contains s | none => false) &&
  ((p.get? "proofValue").bind Json.asStr?).isSome

/-! ## 1.3 Conformance -/

/-- All requirement violations of sections 2.1, 2.3, 2.4 and 3.1 in a JSON document. -/
inductive DocReq where
  | proof (i : Nat) (r : ProofReq)
  /-- 2.1 "When expressing a data integrity proof on an object, a proof property MUST be used";
  a secured document has at least one proof (4: "A secured data document is a map that
  contains one or more proof values"). -/
  | noProof
  /-- 2.1 "If present, its value MUST be either a single object, or an unordered set of
  objects" -/
  | proofValueShape
  /-- 2.1 previousProof "Each value identifies another data integrity proof" -/
  | previousProofDangling
  /-- 2.3 digestMultibase -/
  | digestMultibaseInvalid
  /-- 2.4.2 no extension without `@context` -/
  | extensionWithoutContext
  deriving DecidableEq, Repr

def docReqs (env : DiEnv) (doc : Json) : List DocReq :=
  let ps := proofsOf doc
  (if doc.isObj then [] else [.proofValueShape])
  ++ (match doc.get? "proof" with
      | none => [.noProof]
      | some (.obj _) => []
      | some (.arr xs) => if xs.all Json.isObj && !xs.isEmpty then [] else [.proofValueShape]
      | some _ => [.proofValueShape])
  ++ ((List.range ps.length).zip ps).flatMap (fun ip =>
        (proofReqs env doc ip.2).map (DocReq.proof ip.1))
  ++ (if previousProofsResolve ps then [] else [.previousProofDangling])
  ++ (if (badDigests 32 doc).isEmpty then [] else [.digestMultibaseInvalid])
  ++ (if noExtensionWithoutContext [] doc then [] else [.extensionWithoutContext])

/-- 1.3: "A conforming secured document is any byte sequence that can be converted to a JSON
document that follows the relevant normative requirements in Sections 2.1 Proofs, 2.2 Proof
Purposes, 2.3 Resource Integrity, 2.4 Contexts and Vocabularies, and 3.1 DataIntegrityProof."
The conversion of bytes to JSON is the parameter `parse`. -/
def ConformingSecuredDocument (env : DiEnv) (parse : Bytes → Option Json) (b : Bytes) : Prop :=
  ∃ doc, parse b = some doc ∧ docReqs env doc = []

end Owl2Verify.SemWeb.Full.VcDataIntegrity
