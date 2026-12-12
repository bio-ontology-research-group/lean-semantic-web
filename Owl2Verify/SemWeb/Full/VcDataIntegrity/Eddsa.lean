import Owl2Verify.SemWeb.Full.VcDataIntegrity.Algorithms

/-!
# Data Integrity EdDSA Cryptosuites v1.0

Sections 2 (data model: Multikey, `DataIntegrityProof`), 3 (instantiate, `eddsa-rdfc-2022`,
`eddsa-jcs-2022`) and Appendix A (the legacy `Ed25519Signature2020` suite), transcribed step by
step.  SHA-256, UTF-8 encoding, RDF Dataset Canonicalization (with the JSON-LD to RDF step),
the JSON Canonicalization Scheme, Ed25519 signing and verification, private key access and
verification method retrieval are fields of `EddsaEnv`, with the properties the text states
("proofConfigHash will be exactly 32 bytes in size", "proofBytes will be exactly 64 bytes in
size") as fields.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- Parameters of the EdDSA cryptosuites. -/
structure EddsaEnv where
  /-- SHA-256 [RFC6234]. -/
  sha256 : Bytes → Bytes
  sha256_len : ∀ b, (sha256 b).length = 32
  /-- UTF-8 encoding ("Whenever this algorithm encodes strings, it MUST use UTF-8"). -/
  utf8 : String → Bytes
  /-- "converting unsecuredDocument to RDF statements, applying the RDF Dataset Canonicalization
  Algorithm [RDF-CANON] to the result, and then serializing the result to a serialized
  canonical form"; `none` when canonicalization aborts (dataset poisoning, 3.2) or data would
  be dropped (DI 2.4.3). -/
  rdfc : Json → Option String
  /-- "applying the JSON Canonicalization Scheme [RFC8785] to a JSON serialization". -/
  jcs : Json → String
  /-- Ed25519 signing (Pure EdDSA, [RFC8032]) with a private key. -/
  ed25519Sign : Bytes → Bytes → Bytes
  ed25519Sign_len : ∀ sk m, (ed25519Sign sk m).length = 64
  /-- Ed25519 verification with a public key: `verify publicKey data signature`. -/
  ed25519Verify : Bytes → Bytes → Bytes → Bool
  /-- "retrieving the private key bytes (or a signing interface enabling the use of the private
  key bytes) associated with the verification method". -/
  privateKey : String → Option Bytes
  /-- CID 3.3 Retrieve Verification Method (`vmIdentifier`, `verificationRelationship`). -/
  retrieve : String → String → Except CidError Json

/-! ## 2.1.1 Multikey and 2.2.1 DataIntegrityProof -/

/-- 2.1.1: "The publicKeyMultibase value of the verification method MUST start with the
base-58-btc prefix (z) ... A Multibase-encoded Ed25519 256-bit public key value follows ... Any
other encoding MUST NOT be allowed."  "Implementations of this specification will raise errors
if they encounter a Multikey prefix value other than 0xed01". -/
def eddsaPublicKeyBytes (s : String) : Except DiError Bytes :=
  match multikeyDecodePublic s with
  | .ok (.ed25519, k) => .ok k
  | .ok _ => .error (.multikey .unknownHeader)
  | .error e => .error (.multikey e)

/-- 2.1.1: the same for `secretKeyMultibase`. -/
def eddsaSecretKeyBytes (s : String) : Except DiError Bytes :=
  match multikeyDecodeSecret s with
  | .ok (.ed25519, k) => .ok k
  | .ok _ => .error (.multikey .unknownHeader)
  | .error e => .error (.multikey e)

/-- The EdDSA cryptosuite identifiers ("The cryptosuite property of the proof MUST be
eddsa-rdfc-2022 or eddsa-jcs-2022"). -/
def eddsaSuites : List String := ["eddsa-rdfc-2022", "eddsa-jcs-2022"]

/-- 2.2.1: "The type property MUST be DataIntegrityProof. The cryptosuite property of the proof
MUST be eddsa-rdfc-2022 or eddsa-jcs-2022. The proofValue property of the proof MUST be a
detached EdDSA signature produced according to [RFC8032], encoded using the base-58-btc header
and alphabet".  The signature shape is checked as 64 bytes. -/
def eddsaProofShapeOk (p : Json) : Bool :=
  (p.get? "type").bind Json.asStr? == some "DataIntegrityProof" &&
  (match (p.get? "cryptosuite").bind Json.asStr? with | some c => eddsaSuites.contains c | none => false) &&
  (match (p.get? "proofValue").bind Json.asStr? with
   | some v => ((base58MultibaseDecode v).map List.length) == some 64
   | none => false)

/-! ## Shared steps -/

def strOf (j : Json) (k : String) : Option String := (j.get? k).bind Json.asStr?

/-- Proof Serialization (3.2.6 / 3.3.6): "Let privateKeyBytes be the result of retrieving the
private key bytes ... Let proofBytes be the result of applying the Edwards-Curve Digital
Signature Algorithm (EdDSA) [RFC8032], using the Ed25519 variant (Pure EdDSA), with hashData as
the data to be signed".  Modelling note: a missing private key is a
`PROOF_GENERATION_ERROR` (the text does not say). -/
def eddsaProofSerialization (env : EddsaEnv) (hashData : Bytes) (options : Json) :
    Except DiError Bytes := do
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some privateKeyBytes := env.privateKey vm | .error .PROOF_GENERATION_ERROR
  pure (env.ed25519Sign privateKeyBytes hashData)

/-- Proof Verification (3.2.7 / 3.3.7): "Let publicKeyBytes be the result of retrieving the
public key bytes associated with the options.verificationMethod value as described in the
Retrieve Verification Method section of the Controlled Identifiers v1.0 specification."  The
verification relationship passed to retrieval is not named by the text; the proof's
`proofPurpose` is used (Observation 18).  Retrieval and key decoding failures give `false`. -/
def eddsaProofVerification (env : EddsaEnv) (hashData proofBytes : Bytes) (options : Json) : Bool :=
  match strOf options "verificationMethod", strOf options "proofPurpose" with
  | some vm, some pp =>
    match env.retrieve vm pp with
    | .ok vmDoc =>
      match (strOf vmDoc "publicKeyMultibase").map eddsaPublicKeyBytes with
      | some (.ok publicKeyBytes) => env.ed25519Verify publicKeyBytes hashData proofBytes
      | _ => false
    | .error _ => false
  | _, _ => false

/-- Hashing (3.2.4): "Let proofConfigHash be the result of applying the SHA-256 ... to the
canonicalProofConfig ... Let transformedDocumentHash be the result of applying the SHA-256 ...
to the transformedDocument ... Let hashData be the result of concatenating proofConfigHash ...
followed by transformedDocumentHash".  3.3.4 computes the two hashes in the other order and
"joins" them in the same order (`proofConfigHash` first). -/
def eddsaHashing (env : EddsaEnv) (transformedDocument canonicalProofConfig : String) : Bytes :=
  env.sha256 (env.utf8 canonicalProofConfig) ++ env.sha256 (env.utf8 transformedDocument)

theorem eddsaHashing_len (env : EddsaEnv) (t c : String) : (eddsaHashing env t c).length = 64 := by
  simp [eddsaHashing, env.sha256_len]

/-- The options check of the proof configuration algorithms: "If proofConfig.type is not set to
DataIntegrityProof and/or proofConfig.cryptosuite is not set to <suite>, an error MUST be
raised" and "If proofConfig.created is present and set to a value that is not a valid
[XMLSCHEMA11-2] datetime, an error MUST be raised". -/
def configChecks (suite : String) (proofConfig : Json) : Except DiError Unit := do
  if strOf proofConfig "type" != some "DataIntegrityProof" || strOf proofConfig "cryptosuite" != some suite then
    .error .PROOF_GENERATION_ERROR
  match proofConfig.get? "created" with
  | some (.str c) => if !isXsdDateTime c then .error .PROOF_GENERATION_ERROR
  | some _ => .error .PROOF_GENERATION_ERROR
  | none => pure ()

/-- The options check of the transformation algorithms, as written: "If options.type is not set
to the string DataIntegrityProof and options.cryptosuite is not set to the string <suite>, an
error MUST be raised" (both must fail for the error; Observation 19). -/
def transformCheckLiteral (suite : String) (options : Json) (err : DiError) : Except DiError Unit :=
  if strOf options "type" != some "DataIntegrityProof" && strOf options "cryptosuite" != some suite then
    .error err
  else pure ()

/-! ## 3.2 eddsa-rdfc-2022 -/

/-- 3.2.3 Transformation (eddsa-rdfc-2022).  Modelling note: a canonicalization failure is a
`PROOF_TRANSFORMATION_ERROR`. -/
def eddsaRdfcTransformation (env : EddsaEnv) (unsecuredDocument options : Json) :
    Except DiError String := do
  transformCheckLiteral "eddsa-rdfc-2022" options .PROOF_TRANSFORMATION_ERROR
  let some canonicalDocument := env.rdfc unsecuredDocument | .error .PROOF_TRANSFORMATION_ERROR
  pure canonicalDocument

/-- 3.2.5 Proof Configuration (eddsa-rdfc-2022): inputs `unsecuredDocument` and `options`. -/
def eddsaRdfcProofConfiguration (env : EddsaEnv) (unsecuredDocument options : Json) :
    Except DiError String := do
  -- 1.
  let proofConfig := options
  -- 2.-3.
  configChecks "eddsa-rdfc-2022" proofConfig
  -- 4. "Set proofConfig.@context to unsecuredDocument.@context."
  let proofConfig := proofConfig.set "@context" ((unsecuredDocument.get? "@context").getD .null)
  -- 5.
  let some canonicalProofConfig := env.rdfc proofConfig | .error .PROOF_GENERATION_ERROR
  pure canonicalProofConfig

/-- 3.2.1 Create Proof (eddsa-rdfc-2022).  Step 2 says "with options passed as a parameter",
but 3.2.5 also requires the unsecured document; it is passed (Observation 20). -/
def eddsaRdfcCreateProof (env : EddsaEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  -- 1.
  let proof := options
  -- 2.
  let proofConfig ← eddsaRdfcProofConfiguration env unsecuredDocument options
  -- 3.
  let transformedData ← eddsaRdfcTransformation env unsecuredDocument options
  -- 4.
  let hashData := eddsaHashing env transformedData proofConfig
  -- 5.
  let proofBytes ← eddsaProofSerialization env hashData options
  -- 6. "Let proof.proofValue be a base58-btc-encoded Multibase value of the proofBytes."
  pure (proof.set "proofValue" (.str (multibaseEncode .z proofBytes)))

/-- 3.2.2 Verify Proof (eddsa-rdfc-2022).  Modelling note: a proof value that is not base58-btc
Multibase, or a failure of a sub-algorithm, makes `verified` false. -/
def eddsaRdfcVerifyProof (env : EddsaEnv) (securedDocument : Json) : CsVerificationResult :=
  -- 1.
  let unsecuredDocument := securedDocument.del "proof"
  let proof := (securedDocument.get? "proof").getD .null
  -- 2.
  let proofOptions := proof.del "proofValue"
  -- 3.
  match (strOf proof "proofValue").bind base58MultibaseDecode with
  | none => { verified := false, verifiedDocument := none }
  | some proofBytes =>
    let r : Except DiError Bool := do
      -- 4.
      let transformedData ← eddsaRdfcTransformation env unsecuredDocument proofOptions
      -- 5.
      let proofConfig ← eddsaRdfcProofConfiguration env unsecuredDocument proofOptions
      -- 6.
      let hashData := eddsaHashing env transformedData proofConfig
      -- 7.
      pure (eddsaProofVerification env hashData proofBytes proofOptions)
    -- 8.
    match r with
    | .ok true => { verified := true, verifiedDocument := some unsecuredDocument }
    | _ => { verified := false, verifiedDocument := none }

/-! ## 3.3 eddsa-jcs-2022 -/

/-- 3.3.3 Transformation (eddsa-jcs-2022).  Its error type is `PROOF_VERIFICATION_ERROR`
(the other transformation algorithms say `PROOF_TRANSFORMATION_ERROR`; Observation 19). -/
def eddsaJcsTransformation (env : EddsaEnv) (unsecuredDocument options : Json) :
    Except DiError String := do
  transformCheckLiteral "eddsa-jcs-2022" options .PROOF_VERIFICATION_ERROR
  pure (env.jcs unsecuredDocument)

/-- 3.3.5 Proof Configuration (eddsa-jcs-2022): input `options` only. -/
def eddsaJcsProofConfiguration (env : EddsaEnv) (options : Json) : Except DiError String := do
  let proofConfig := options
  configChecks "eddsa-jcs-2022" proofConfig
  pure (env.jcs proofConfig)

/-- 3.3.1 step 2: copy the document's `@context` into the proof, if present. -/
def withDocContext (unsecuredDocument proof : Json) : Json :=
  match unsecuredDocument.get? "@context" with
  | some c => proof.set "@context" c
  | none => proof

/-- 3.3.1 Create Proof (eddsa-jcs-2022). -/
def eddsaJcsCreateProof (env : EddsaEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  -- 1.
  let proof := options
  -- 2. "If unsecuredDocument.@context is present, set proof.@context to
  --    unsecuredDocument.@context."
  let proof := withDocContext unsecuredDocument proof
  -- 3.
  let proofConfig ← eddsaJcsProofConfiguration env proof
  -- 4.
  let transformedData ← eddsaJcsTransformation env unsecuredDocument options
  -- 5.
  let hashData := eddsaHashing env transformedData proofConfig
  -- 6.
  let proofBytes ← eddsaProofSerialization env hashData options
  -- 7.
  pure (proof.set "proofValue" (.str (multibaseEncode .z proofBytes)))

/-- "Check that the securedDocument.@context starts with all values contained in the
proofOptions.@context in the same order." -/
def contextStartsWith (secured : Option Json) (proofCtx : Json) : Bool :=
  let s := (secured.map Json.items).getD []
  let p := proofCtx.items
  Nat.ble p.length s.length && (p.zip s).all (fun q => Json.eqF 64 q.1 q.2)

/-- 3.3.2 step 4: "If proofOptions.@context exists: 4.1 Check that the
securedDocument.@context starts with all values contained in the proofOptions.@context in the
same order. Otherwise, set verified to false and skip to the last step. 4.2 Set
unsecuredDocument.@context equal to proofOptions.@context."  `none` means "skip to the last
step". -/
def jcsContextStep (securedDocument unsecuredDocument proofOptions : Json) : Option Json :=
  match proofOptions.get? "@context" with
  | some pc =>
    if contextStartsWith (securedDocument.get? "@context") pc then
      some (unsecuredDocument.set "@context" pc)
    else none
  | none => some unsecuredDocument

/-- 3.3.2 Verify Proof (eddsa-jcs-2022). -/
def eddsaJcsVerifyProof (env : EddsaEnv) (securedDocument : Json) : CsVerificationResult :=
  -- 1.
  let unsecuredDocument := securedDocument.del "proof"
  let proof := (securedDocument.get? "proof").getD .null
  -- 2.
  let proofOptions := proof.del "proofValue"
  -- 3.
  match (strOf proof "proofValue").bind base58MultibaseDecode with
  | none => { verified := false, verifiedDocument := none }
  | some proofBytes =>
    -- 4.
    match jcsContextStep securedDocument unsecuredDocument proofOptions with
    | none => { verified := false, verifiedDocument := none }
    | some unsecuredDocument =>
      let r : Except DiError Bool := do
        -- 5.
        let transformedData ← eddsaJcsTransformation env unsecuredDocument proofOptions
        -- 6.
        let proofConfig ← eddsaJcsProofConfiguration env proofOptions
        -- 7.
        let hashData := eddsaHashing env transformedData proofConfig
        -- 8.
        pure (eddsaProofVerification env hashData proofBytes proofOptions)
      -- 9.
      match r with
      | .ok true => { verified := true, verifiedDocument := some unsecuredDocument }
      | _ => { verified := false, verifiedDocument := none }

/-! ## 3.1 Instantiate Cryptosuite -/

/-- 3.1 Instantiate Cryptosuite. -/
def eddsaInstantiate (env : EddsaEnv) (options : Json) : CryptosuiteInstance :=
  -- 1.-2.
  if strOf options "type" != some "DataIntegrityProof" then .empty
  -- 3.
  else if strOf options "cryptosuite" == some "eddsa-rdfc-2022" then
    { createProof := some (eddsaRdfcCreateProof env),
      verifyProof := some (fun d => .ok (eddsaRdfcVerifyProof env d)) }
  -- 4.
  else if strOf options "cryptosuite" == some "eddsa-jcs-2022" then
    { createProof := some (eddsaJcsCreateProof env),
      verifyProof := some (fun d => .ok (eddsaJcsVerifyProof env d)) }
  -- 5.
  else .empty

/-! ## Appendix A: Ed25519Signature2020 -/

/-- A.1.1.1: "The type of the verification method MUST be Ed25519VerificationKey2020. The
controller of the verification method MUST be a URL. The publicKeyMultibase value ... MUST
consist of a binary value that starts with the two-byte prefix 0xed01 ... followed by the
32-byte public key data". -/
def ed25519VerificationKey2020Ok (cid : CidEnv) (vm : Json) : Bool :=
  strOf vm "type" == some "Ed25519VerificationKey2020" &&
  (match strOf vm "controller" with | some c => cid.isUrl c | none => false) &&
  (match strOf vm "publicKeyMultibase" with
   | some k => match eddsaPublicKeyBytes k with | .ok _ => true | .error _ => false
   | none => false)

/-- A.1.2.1: "The verificationMethod property of the proof MUST be a URL. Dereferencing the
verificationMethod MUST result in an object containing a type property with the value set to
Ed25519VerificationKey2020. The type property of the proof MUST be Ed25519Signature2020. The
created property of the proof MUST be an [XMLSCHEMA11-2] formatted date string. The
proofPurpose property of the proof MUST be a string ... The proofValue property of the proof
MUST be a detached EdDSA ... encoded using the base-58-btc header". -/
def ed25519Signature2020ProofOk (cid : CidEnv) (deref : String → Option Json) (p : Json) : Bool :=
  (match strOf p "verificationMethod" with
   | some u => cid.isUrl u && ((deref u).map (fun vm => strOf vm "type" == some "Ed25519VerificationKey2020")
                == some true)
   | none => false) &&
  strOf p "type" == some "Ed25519Signature2020" &&
  (match strOf p "created" with | some c => isXsdDateTime c | none => false) &&
  (strOf p "proofPurpose").isSome &&
  (match strOf p "proofValue" with
   | some v => ((base58MultibaseDecode v).map List.length) == some 64
   | none => false)

/-- A.2.1.3 Transformation (Ed25519Signature2020): "If options.type is not set to the string
Ed25519Signature2020, an error MUST be raised"; the expansion, conversion and canonicalization
are `rdfc`. -/
def ed2020Transformation (env : EddsaEnv) (unsecuredDocument options : Json) : Except DiError String := do
  if strOf options "type" != some "Ed25519Signature2020" then .error .PROOF_TRANSFORMATION_ERROR
  let some c := env.rdfc unsecuredDocument | .error .PROOF_TRANSFORMATION_ERROR
  pure c

/-- A.2.1.5 Proof Configuration (Ed25519Signature2020).  Its inputs are "proof options" only but
step 4 reads `unsecuredDocument.@context`; the document is passed (Observation 20). -/
def ed2020ProofConfiguration (env : EddsaEnv) (unsecuredDocument options : Json) : Except DiError String := do
  if strOf options "type" != some "Ed25519Signature2020" then .error .PROOF_GENERATION_ERROR
  match options.get? "created" with
  | some (.str c) => if !isXsdDateTime c then .error .PROOF_GENERATION_ERROR
  | some _ => .error .PROOF_GENERATION_ERROR
  | none => pure ()
  let some c := env.rdfc (options.set "@context" ((unsecuredDocument.get? "@context").getD .null))
    | .error .PROOF_GENERATION_ERROR
  pure c

/-- A.2.1.1 Add Proof (Ed25519Signature2020): the Data Integrity Add Proof algorithm with the
A.2.1.3 transformation, A.2.1.4 hashing (as 3.2.4) and A.2.1.6 serialization (as 3.2.6), as the
`createProof` of a cryptosuite instance.  (The text points to "Section 4.1: Add Proof" of Data
Integrity, which is the processing model; 4.2 is Add Proof.) -/
def ed2020CreateProof (env : EddsaEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  let proofConfig ← ed2020ProofConfiguration env unsecuredDocument options
  let transformedData ← ed2020Transformation env unsecuredDocument options
  let proofBytes ← eddsaProofSerialization env (eddsaHashing env transformedData proofConfig) options
  pure (options.set "proofValue" (.str (multibaseEncode .z proofBytes)))

/-- A.2.1.2 Verify Proof (Ed25519Signature2020), with A.2.1.7 proof verification (as 3.2.7). -/
def ed2020VerifyProof (env : EddsaEnv) (securedDocument : Json) : CsVerificationResult :=
  let unsecuredDocument := securedDocument.del "proof"
  let proof := (securedDocument.get? "proof").getD .null
  let proofOptions := proof.del "proofValue"
  match (strOf proof "proofValue").bind base58MultibaseDecode with
  | none => { verified := false, verifiedDocument := none }
  | some proofBytes =>
    let r : Except DiError Bool := do
      let t ← ed2020Transformation env unsecuredDocument proofOptions
      let c ← ed2020ProofConfiguration env unsecuredDocument proofOptions
      pure (eddsaProofVerification env (eddsaHashing env t c) proofBytes proofOptions)
    match r with
    | .ok true => { verified := true, verifiedDocument := some unsecuredDocument }
    | _ => { verified := false, verifiedDocument := none }

/-- 5.1: "The cryptographic suites described in this specification do not support selective
disclosure or unlinkable disclosure": the verified document is the whole unsecured document. -/
theorem eddsaRdfc_no_selective_disclosure (env : EddsaEnv) (d : Json) :
    (eddsaRdfcVerifyProof env d).verifiedDocument = none ∨
    (eddsaRdfcVerifyProof env d).verifiedDocument = some (d.del "proof") := by
  simp only [eddsaRdfcVerifyProof]
  generalize (strOf ((d.get? "proof").getD Json.null) "proofValue").bind base58MultibaseDecode = x
  cases x with
  | none => left; rfl
  | some b =>
    simp only
    split <;> simp

end Owl2Verify.SemWeb.Full.VcDataIntegrity
