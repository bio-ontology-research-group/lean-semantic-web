import Owl2Verify.SemWeb.Full.VcDataIntegrity.Eddsa

/-!
# Data Integrity ECDSA Cryptosuites v1.0: data model, `ecdsa-rdfc-2019`, `ecdsa-jcs-2019`

Sections 2, 3 (preamble), 3.1, 3.2 and 3.3.  The curve (P-256 or P-384) is read from the
Multikey header of the key ("Parameters passed to functions in this section use information
from the verification method — such as the public key size — to determine function
parameters — such as the cryptographic hashing algorithm").  SHA-256, SHA-384, RDF
canonicalization (whose internal hash also depends on the curve), JCS and ECDSA signing and
verification are parameters.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- The two curves of the suite. -/
inductive Curve where
  | p256
  | p384
  deriving DecidableEq, Repr

/-- The curve of a Multikey key type (2.1.1: "a Multicodec value other than 0x1200 or 0x1201"
is an error). -/
def Curve.ofKeyType : KeyType → Option Curve
  | .p256 => some .p256
  | .p384 => some .p384
  | _ => none

/-- 3.2.6: "proofBytes will be exactly 64 bytes in size for a P-256 key, and 96 bytes in size
for a P-384 key." -/
def Curve.sigLen : Curve → Nat
  | .p256 => 64
  | .p384 => 96

/-- 3.2.4: "Respective transformedDocumentHash will be exactly 32 or 48 bytes in size." -/
def Curve.hashLen : Curve → Nat
  | .p256 => 32
  | .p384 => 48

/-- Parameters of the ECDSA cryptosuites. -/
structure EcdsaEnv where
  sha256 : Bytes → Bytes
  sha256_len : ∀ b, (sha256 b).length = 32
  sha384 : Bytes → Bytes
  sha384_len : ∀ b, (sha384 b).length = 48
  utf8 : String → Bytes
  /-- 3: "When the RDF Dataset Canonicalization Algorithm (RDFC-1.0) [RDF-CANON] is used with
  ECDSA algorithms, the cryptographic hashing function used by RDFC-1.0 is chosen based on the
  size of the associated public key."  JSON-LD to RDF, RDFC-1.0 with that hash, and N-Quads
  serialization; `none` when processing aborts (dataset poisoning). -/
  rdfc : Curve → Json → Option String
  jcs : Json → String
  /-- ECDSA [FIPS-186-5] signing, IEEE P1363 output (3: "the signature value MUST be expressed
  according to section 7 of [RFC4754]"). -/
  ecdsaSign : Curve → Bytes → Bytes → Bytes
  ecdsaSign_len : ∀ c sk m, (ecdsaSign c sk m).length = c.sigLen
  /-- ECDSA verification: `verify curve publicKey data signature`. -/
  ecdsaVerify : Curve → Bytes → Bytes → Bytes → Bool
  /-- The private key associated with a verification method, with its curve. -/
  privateKey : String → Option (Curve × Bytes)
  /-- CID 3.3 Retrieve Verification Method. -/
  retrieve : String → String → Except CidError Json

/-- "for curve P-256 one uses SHA-256 and for curve P-384 one uses SHA-384". -/
def EcdsaEnv.hash (env : EcdsaEnv) : Curve → Bytes → Bytes
  | .p256 => env.sha256
  | .p384 => env.sha384

theorem EcdsaEnv.hash_len (env : EcdsaEnv) (c : Curve) (b : Bytes) :
    (env.hash c b).length = c.hashLen := by
  cases c <;> simp [EcdsaEnv.hash, Curve.hashLen, env.sha256_len, env.sha384_len]

/-! ## 2 Data model -/

/-- 2.1.1: "The publicKeyMultibase value of the verification method MUST start with the
base-58-btc prefix (z) ... A Multibase-encoded ECDSA 256-bit public key value or an ECDSA
384-bit public key value follows ... Any other encoding MUST NOT be allowed." -/
def ecdsaPublicKey (s : String) : Except DiError (Curve × Bytes) :=
  match multikeyDecodePublic s with
  | .ok (kt, k) => match Curve.ofKeyType kt with
    | some c => .ok (c, k)
    | none => .error (.multikey .unknownHeader)
  | .error e => .error (.multikey e)

/-- 2.1.1: the same for `secretKeyMultibase`. -/
def ecdsaSecretKey (s : String) : Except DiError (Curve × Bytes) :=
  match multikeyDecodeSecret s with
  | .ok (kt, k) => match Curve.ofKeyType kt with
    | some c => .ok (c, k)
    | none => .error (.multikey .unknownHeader)
  | .error e => .error (.multikey e)

def ecdsaSuites : List String := ["ecdsa-rdfc-2019", "ecdsa-jcs-2019", "ecdsa-sd-2023"]

/-- 2.2.1: "The type property MUST be DataIntegrityProof. The cryptosuite property MUST be
ecdsa-rdfc-2019, ecdsa-jcs-2019, or ecdsa-sd-2023." -/
def ecdsaProofShapeOk (p : Json) : Bool :=
  strOf p "type" == some "DataIntegrityProof" &&
  (match strOf p "cryptosuite" with | some c => ecdsaSuites.contains c | none => false)

/-! ## Shared steps -/

/-- Hashing (3.2.4 / 3.3.4): hash both inputs with the curve's hash, `proofConfigHash` first. -/
def ecdsaHashing (env : EcdsaEnv) (c : Curve) (transformedDocument canonicalProofConfig : String) : Bytes :=
  env.hash c (env.utf8 canonicalProofConfig) ++ env.hash c (env.utf8 transformedDocument)

theorem ecdsaHashing_len (env : EcdsaEnv) (c : Curve) (t p : String) :
    (ecdsaHashing env c t p).length = 2 * c.hashLen := by
  simp [ecdsaHashing, EcdsaEnv.hash_len]; omega

/-- Proof Serialization (3.2.6 / 3.3.6). -/
def ecdsaProofSerialization (env : EcdsaEnv) (hashData : Bytes) (options : Json) :
    Except DiError Bytes := do
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some (c, privateKeyBytes) := env.privateKey vm | .error .PROOF_GENERATION_ERROR
  pure (env.ecdsaSign c privateKeyBytes hashData)

/-- The curve and public key of the proof's verification method (retrieved through CID 3.3,
with the proof purpose as relationship; see the EdDSA note). -/
def ecdsaVmKey (env : EcdsaEnv) (options : Json) : Option (Curve × Bytes) :=
  match strOf options "verificationMethod", strOf options "proofPurpose" with
  | some vm, some pp =>
    match env.retrieve vm pp with
    | .ok vmDoc => match (strOf vmDoc "publicKeyMultibase").map ecdsaPublicKey with
      | some (.ok ck) => some ck
      | _ => none
    | .error _ => none
  | _, _ => none

/-- Proof Verification (3.2.7 / 3.3.7). -/
def ecdsaProofVerification (env : EcdsaEnv) (hashData proofBytes : Bytes) (options : Json) : Bool :=
  match ecdsaVmKey env options with
  | some (c, publicKeyBytes) => env.ecdsaVerify c publicKeyBytes hashData proofBytes
  | none => false

/-! ## 3.2 ecdsa-rdfc-2019 -/

/-- 3.2.3 Transformation (ecdsa-rdfc-2019), with the "and" of step 1 as written. -/
def ecdsaRdfcTransformation (env : EcdsaEnv) (c : Curve) (unsecuredDocument options : Json) :
    Except DiError String := do
  transformCheckLiteral "ecdsa-rdfc-2019" options .PROOF_TRANSFORMATION_ERROR
  let some canonicalDocument := env.rdfc c unsecuredDocument | .error .PROOF_TRANSFORMATION_ERROR
  pure canonicalDocument

/-- 3.2.5 Proof Configuration (ecdsa-rdfc-2019).  Step 4 reads `unsecuredDocument.@context`,
which is not among the inputs; it is passed. -/
def ecdsaRdfcProofConfiguration (env : EcdsaEnv) (c : Curve) (unsecuredDocument options : Json) :
    Except DiError String := do
  let proofConfig := options
  configChecks "ecdsa-rdfc-2019" proofConfig
  let proofConfig := proofConfig.set "@context" ((unsecuredDocument.get? "@context").getD .null)
  let some canonicalProofConfig := env.rdfc c proofConfig | .error .PROOF_GENERATION_ERROR
  pure canonicalProofConfig

/-- 3.2.1 Create Proof (ecdsa-rdfc-2019).  The curve is that of the signing key.  Step 3 passes
"unsecuredDocument, proofConfig, and options" to a two-input algorithm; `proofConfig` is
dropped. -/
def ecdsaRdfcCreateProof (env : EcdsaEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some (c, _) := env.privateKey vm | .error .PROOF_GENERATION_ERROR
  let proof := options
  let proofConfig ← ecdsaRdfcProofConfiguration env c unsecuredDocument options
  let transformedData ← ecdsaRdfcTransformation env c unsecuredDocument options
  let hashData := ecdsaHashing env c transformedData proofConfig
  let proofBytes ← ecdsaProofSerialization env hashData options
  pure (proof.set "proofValue" (.str (multibaseEncode .z proofBytes)))

/-- 3.2.2 Verify Proof (ecdsa-rdfc-2019).  Step 5 hashes `proofConfig`, "a copy of
securedDocument.proof with proofValue removed", which is an object, not a canonical string;
here it is first put through 3.2.5 Proof Configuration (Observation 4).  The curve comes from
the retrieved verification method. -/
def ecdsaRdfcVerifyProof (env : EcdsaEnv) (securedDocument : Json) : CsVerificationResult :=
  let unsecuredDocument := securedDocument.del "proof"
  let proof := (securedDocument.get? "proof").getD .null
  let proofConfig := proof.del "proofValue"
  match (strOf proof "proofValue").bind base58MultibaseDecode, ecdsaVmKey env proofConfig with
  | some proofBytes, some (c, _) =>
    let r : Except DiError Bool := do
      let transformedData ← ecdsaRdfcTransformation env c unsecuredDocument proofConfig
      let canonicalProofConfig ← ecdsaRdfcProofConfiguration env c unsecuredDocument proofConfig
      let hashData := ecdsaHashing env c transformedData canonicalProofConfig
      pure (ecdsaProofVerification env hashData proofBytes proofConfig)
    match r with
    | .ok true => { verified := true, verifiedDocument := some unsecuredDocument }
    | _ => { verified := false, verifiedDocument := none }
  | _, _ => { verified := false, verifiedDocument := none }

/-! ## 3.3 ecdsa-jcs-2019 -/

/-- 3.3.3 Transformation (ecdsa-jcs-2019): "If options.type is not set to the string
DataIntegrityProof or options.cryptosuite is not set to the string ecdsa-jcs-2019, an error
MUST be raised" (here "or", unlike the other transformations). -/
def ecdsaJcsTransformation (env : EcdsaEnv) (unsecuredDocument options : Json) :
    Except DiError String := do
  if strOf options "type" != some "DataIntegrityProof" || strOf options "cryptosuite" != some "ecdsa-jcs-2019" then
    .error .PROOF_TRANSFORMATION_ERROR
  pure (env.jcs unsecuredDocument)

/-- 3.3.5 Proof Configuration (ecdsa-jcs-2019). -/
def ecdsaJcsProofConfiguration (env : EcdsaEnv) (options : Json) : Except DiError String := do
  configChecks "ecdsa-jcs-2019" options
  pure (env.jcs options)

/-- 3.3.1 Create Proof (ecdsa-jcs-2019). -/
def ecdsaJcsCreateProof (env : EcdsaEnv) (unsecuredDocument options : Json) : Except DiError Json := do
  let some vm := strOf options "verificationMethod" | .error .PROOF_GENERATION_ERROR
  let some (c, _) := env.privateKey vm | .error .PROOF_GENERATION_ERROR
  let proof := withDocContext unsecuredDocument options
  let proofConfig ← ecdsaJcsProofConfiguration env proof
  let transformedData ← ecdsaJcsTransformation env unsecuredDocument options
  let hashData := ecdsaHashing env c transformedData proofConfig
  let proofBytes ← ecdsaProofSerialization env hashData options
  pure (proof.set "proofValue" (.str (multibaseEncode .z proofBytes)))

/-- 3.3.2 Verify Proof (ecdsa-jcs-2019). -/
def ecdsaJcsVerifyProof (env : EcdsaEnv) (securedDocument : Json) : CsVerificationResult :=
  let unsecuredDocument := securedDocument.del "proof"
  let proof := (securedDocument.get? "proof").getD .null
  let proofOptions := proof.del "proofValue"
  match (strOf proof "proofValue").bind base58MultibaseDecode, ecdsaVmKey env proofOptions,
      jcsContextStep securedDocument unsecuredDocument proofOptions with
  | some proofBytes, some (c, _), some unsecuredDocument =>
    let r : Except DiError Bool := do
      let transformedData ← ecdsaJcsTransformation env unsecuredDocument proofOptions
      let proofConfig ← ecdsaJcsProofConfiguration env proofOptions
      let hashData := ecdsaHashing env c transformedData proofConfig
      pure (ecdsaProofVerification env hashData proofBytes proofOptions)
    match r with
    | .ok true => { verified := true, verifiedDocument := some unsecuredDocument }
    | _ => { verified := false, verifiedDocument := none }
  | _, _, _ => { verified := false, verifiedDocument := none }

/-! ## 3.1 Instantiate Cryptosuite -/

/-- 3.1 Instantiate Cryptosuite.  Steps 3.2 and 4.2 set `verifyProof` to "Section 3.2.7 Proof
Verification" / "3.3.7", which take hash data, proof bytes and options and return a boolean,
not the secured-document interface Data Integrity 4.4 calls; the Verify Proof algorithms 3.2.2
/ 3.3.2 are used (Observation 3).  The `ecdsa-sd-2023` algorithms of step 5 are passed in as
`sd`. -/
def ecdsaInstantiate (env : EcdsaEnv) (sd : CryptosuiteInstance) (options : Json) : CryptosuiteInstance :=
  if strOf options "type" != some "DataIntegrityProof" then .empty
  else if strOf options "cryptosuite" == some "ecdsa-rdfc-2019" then
    { createProof := some (ecdsaRdfcCreateProof env),
      verifyProof := some (fun d => .ok (ecdsaRdfcVerifyProof env d)) }
  else if strOf options "cryptosuite" == some "ecdsa-jcs-2019" then
    { createProof := some (ecdsaJcsCreateProof env),
      verifyProof := some (fun d => .ok (ecdsaJcsVerifyProof env d)) }
  else if strOf options "cryptosuite" == some "ecdsa-sd-2023" then sd
  else .empty

/-- 3.2.6: a P-256 signature has 64 bytes and a P-384 one 96. -/
theorem ecdsaProofSerialization_len (env : EcdsaEnv) (h : Bytes) (o : Json) (b : Bytes)
    (hs : ecdsaProofSerialization env h o = .ok b) :
    b.length = 64 ∨ b.length = 96 := by
  unfold ecdsaProofSerialization at hs
  revert hs
  cases strOf o "verificationMethod" with
  | none => intro hs; cases hs
  | some vm =>
    cases hk : env.privateKey vm with
    | none => simp [hk, bind, Except.bind]
    | some ck =>
      obtain ⟨c, sk⟩ := ck
      simp only [hk, pure, Except.pure, bind, Except.bind]
      intro hs
      injection hs with hs
      subst hs
      rw [env.ecdsaSign_len]
      cases c <;> simp [Curve.sigLen]

end Owl2Verify.SemWeb.Full.VcDataIntegrity
