import LeanSemanticWeb.Specs.VcDataIntegrity.ExamplesAlg
import LeanSemanticWeb.Specs.VcDataIntegrity.EcdsaSd
import LeanSemanticWeb.Specs.VcDataIntegrity.Eddsa
import LeanSemanticWeb.Specs.VcDataIntegrity.Cid
/-!
  LeanSemanticWeb.Specs.VcDataIntegrity.DefectProofs

  Lean statements of audit defects in Data Integrity 1.0, the ECDSA and EdDSA cryptosuites and
  Controlled Identifiers 1.0, over the existing translation.
-/

namespace LeanSemanticWeb.Specs.VcDataIntegrity.DefectProofs

open LeanSemanticWeb.Specs.VcDataIntegrity

/-- VC-DATA-INTEGRITY-O12, CID 4.3.1: the `multibase` datatype maps a lexical form to the
integer read from the decoded bytes, so two different Multibase strings, which decode to the
different byte strings `[1]` and `[0, 1]`, have the same value; the leading zero byte that
Multibase keeps is lost in the value space. -/
theorem vc_data_integrity_o12_multibase_value_loses_zero_bytes :
    multibaseLexical "z2" = true ∧ multibaseLexical "z12" = true ∧
    multibaseDecode "z2" = some (.z, [1]) ∧ multibaseDecode "z12" = some (.z, [0, 1]) ∧
    multibaseLexToValue "z2" = multibaseLexToValue "z12" ∧
    multibaseLexToValue "z2" = some 1 := by
  decide +kernel

/-- A controlled identifier document with a verification method whose `id` is absolute. -/
def cidDoc : Json :=
  .obj [("id", .str "https://ex.org/d"),
        ("verificationMethod", .arr [.obj [("id", .str "https://ex.org/d#k1"),
                                           ("type", .str "Multikey")]])]

/-- VC-DATA-INTEGRITY-O14, CID 3.4 step 3: `fullyQualifiedFragment` is the canonical document URL
with `fragmentIdentifier` appended, with no `#` inserted.  For the fragment identifier `k1`, as
a URL parser returns it (without the `#`), the string `https://ex.org/dk1` is built and the
verification method `https://ex.org/d#k1` is not found; only the identifier with its `#` finds
it. -/
theorem vc_data_integrity_o14_fragment_without_hash :
    fragmentResolution cidDoc "k1" = none ∧
    (fragmentResolution cidDoc "#k1").isSome = true := by
  decide +kernel

/-- DI 4.7: the error types the section lists (the suffixes the problem-details `type` URL must
end with). -/
def section47 : List String :=
  ["PROOF_GENERATION_ERROR", "PROOF_VERIFICATION_ERROR", "PROOF_TRANSFORMATION_ERROR",
   "INVALID_DOMAIN_ERROR", "INVALID_CHALLENGE_ERROR"]

/-- VC-DATA-INTEGRITY-O15, DI 4.4 step 2 and 2.4.3 vs 4.7: Verify Proof on bytes that do not
parse raises `PARSING_ERROR`, and 2.4.3 names `DATA_LOSS_DETECTION_ERROR`; neither name is in the
list of 4.7, whose entries the `type` URL of a problem-details map must end with. -/
theorem vc_data_integrity_o15_error_types_not_in_4_7 :
    (verifyProof (fun _ => none) "application/json" [] CryptosuiteInstance.empty {}).errors.map
        (·.title) = ["PARSING_ERROR"] ∧
    ("PARSING_ERROR" ∈ section47) = False ∧ ("DATA_LOSS_DETECTION_ERROR" ∈ section47) = False := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> simp [section47]

/-- VC-DATA-INTEGRITY-O16, DI 4.3 step 5: "any element of previousProof list has an `id`
attribute that does not match": the elements of the list are strings (step 4, option value a
string; the example options), and a string has no `id` attribute.  Read literally (the element's
`id` attribute), the list `["urn:proof-1"]` matches nothing, although the proof exists; read as
the ids themselves it matches. -/
def matchPreviousProofsLiteral (allProofs : List Json) (previousProof : Json) :
    Option (List Json) :=
  match previousProof with
  | .arr xs => xs.mapM (fun x =>
      ((x.get? "id").bind Json.asStr?).bind (fun s => allProofs.find? (fun p => proofId? p == some s)))
  | _ => some []

theorem vc_data_integrity_o16_previous_proof_elements :
    let allProofs : List Json := [.obj [("id", .str "urn:proof-1")]]
    let prev : Json := .arr [.str "urn:proof-1"]
    matchPreviousProofsLiteral allProofs prev = none ∧
    (matchPreviousProofs allProofs (some prev)).isSome = true := by
  decide +kernel

/-- VC-DATA-INTEGRITY-O17, DI 4.6 steps 3-4: the text says that "at least one error" is added to
`result.errors` but gives no error type.  Two environments that differ only in the problem they
report give different `errors` for the same input, both consistent with the text; `validated`
is `false` for both. -/
theorem vc_data_integrity_o17_context_error_type_unspecified :
    let e1 : ContextEnv := { knownGood := fun _ => true, compact := fun _ _ => none,
                             contextError := { type := "https://w3id.org/security#A" } }
    let e2 : ContextEnv := { e1 with contextError := { type := "https://w3id.org/security#B" } }
    let d : Json := .obj [("@context", .str "https://example.org/other")]
    let k : Json := .str "https://example.org/known"
    (contextValidation e1 d k false).validated = false ∧
    (contextValidation e2 d k false).validated = false ∧
    (contextValidation e1 d k false).errors ≠ (contextValidation e2 d k false).errors := by
  decide +kernel

/-- An EdDSA environment whose signature check is always true and whose retrieval of a
verification method succeeds only for the relationship `assertionMethod`. -/
def eddsaEnvA : EddsaEnv where
  sha256 := fun _ => List.replicate 32 0
  sha256_len := by intro b; simp
  utf8 := fun _ => []
  rdfc := fun _ => none
  jcs := fun _ => ""
  ed25519Sign := fun _ _ => List.replicate 64 0
  ed25519Sign_len := by intro sk m; simp
  ed25519Verify := fun _ _ _ => true
  privateKey := fun _ => none
  retrieve := fun vm rel =>
    if rel = "assertionMethod" then
      .ok (.obj [("id", .str vm),
        ("publicKeyMultibase", .str "z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2")])
    else .error .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD

/-- Proof Verification (EdDSA 3.2.7) with the verification relationship given explicitly
instead of being taken from `proofPurpose`: the second reading of the unnamed relationship. -/
def eddsaProofVerificationRel (env : EddsaEnv) (rel : String) (hashData proofBytes : Bytes)
    (options : Json) : Bool :=
  match strOf options "verificationMethod" with
  | some vm =>
    match env.retrieve vm rel with
    | .ok vmDoc =>
      match (strOf vmDoc "publicKeyMultibase").map eddsaPublicKeyBytes with
      | some (.ok publicKeyBytes) => env.ed25519Verify publicKeyBytes hashData proofBytes
      | _ => false
    | .error _ => false
  | none => false

/-- VC-DATA-INTEGRITY-O18, EdDSA 3.2.7 and CID 3.3: Retrieve Verification Method needs a
`verificationRelationship`, which 3.2.7 does not name.  For a proof with `proofPurpose`
`authentication` whose method is listed under `assertionMethod`, taking the relationship from
`proofPurpose` rejects the proof and fixing it to `assertionMethod` accepts it. -/
theorem vc_data_integrity_o18_relationship_unnamed :
    let opts : Json := .obj [("verificationMethod", .str "https://ex.org/d#k1"),
                             ("proofPurpose", .str "authentication")]
    eddsaProofVerification eddsaEnvA [] [] opts = false ∧
    eddsaProofVerificationRel eddsaEnvA "assertionMethod" [] [] opts = true := by
  decide +kernel

/-- Section titles of DI 1.0 chapter 4 (table of contents of the specification). -/
def diChapter4 : List (String × String) :=
  [("4.1", "Processing Model"), ("4.2", "Add Proof"), ("4.3", "Add Proof Set/Chain"),
   ("4.4", "Verify Proof"), ("4.5", "Verify Proof Sets and Chains"),
   ("4.6", "Context Validation"), ("4.7", "Processing Errors")]

/-- The cross references of EdDSA A.2.1.1 / A.2.1.2 and of the examples (section number, title)
into DI chapter 4: "Section 4.1: Add Proof", "Section 4.2: Verify Proof", "Section 4.4: Add Proof
Set/Chain". -/
def eddsaRefsToDi : List (String × String) :=
  [("4.1", "Add Proof"), ("4.2", "Verify Proof"), ("4.4", "Add Proof Set/Chain")]

/-- VC-DATA-INTEGRITY-O19, EdDSA A.2.1.1 (and the examples): none of the three cross references
into DI chapter 4 pairs a section number with the title that DI gives that number. -/
theorem vc_data_integrity_o19_wrong_section_numbers :
    eddsaRefsToDi.all (fun r => !(diChapter4.contains r)) = true ∧
    eddsaRefsToDi.all (fun r => (diChapter4.map (·.2)).contains r.2) = true := by
  decide +kernel

/-- Names of the algorithms of ECDSA 3.4 (`ecdsa-sd-2023` functions), from the table of
contents. -/
def ecdsa34Names : List String :=
  ["labelReplacementCanonicalizeNQuads", "labelReplacementCanonicalizeJsonLd",
   "createLabelMapFunction", "createHmacIdLabelMapFunction", "skolemizeNQuads",
   "deskolemizeNQuads", "skolemizeExpandedJsonLd", "skolemizeCompactJsonLd",
   "toDeskolemizedNQuads", "jsonPointerToPaths", "createInitialSelection", "selectPaths",
   "selectJsonLd", "relabelBlankNodes", "selectCanonicalNQuads", "canonicalizeAndGroup",
   "hashMandatoryNQuads"]

/-- The proof hash read literally: step 1 "Initialize proofHash to the result of perform RDF
Dataset Canonicalization on the proof options", the canonical N-Quads as bytes. -/
def proofHashLiteral (env : EcdsaEnv) (canonical : String) : Bytes := env.utf8 canonical

/-- The proof hash read with the hash of the note ("The hash used is the same as the one used in
the signature algorithm"). -/
def proofHashHashed (env : EcdsaEnv) (c : Curve) (canonical : String) : Bytes :=
  env.hash c (env.utf8 canonical)

/-- VC-DATA-INTEGRITY-O21, ECDSA 3.5.9 steps 1 and 8: step 8 calls "the "hashMandatory"
primitive", which is not among the algorithms of 3.4 (the algorithm is `hashMandatoryNQuads`);
and step 1 has no hashing verb, so two readings of `proofHash` exist, which differ whenever the
canonical form is not exactly 32 bytes long in UTF-8 (a hash of P-256 is 32 bytes). -/
theorem vc_data_integrity_o21_createVerifyData_readings :
    ("hashMandatory" ∈ ecdsa34Names) = False ∧
    ∀ (env : EcdsaEnv) (s : String), (env.utf8 s).length ≠ 32 →
      proofHashLiteral env s ≠ proofHashHashed env .p256 s := by
  refine ⟨by simp [ecdsa34Names], ?_⟩
  intro env s h heq
  apply h
  have := congrArg List.length heq
  rw [proofHashLiteral, proofHashHashed] at this
  rw [this]
  have := EcdsaEnv.hash_len env .p256 (env.utf8 s)
  simpa [Curve.hashLen] using this

/-- VC-DATA-INTEGRITY-O26, ECDSA 3.6.1 step 6 with 3.6.5 and 3.5.2: 3.6.5 already returns the
`u`-prefixed Multibase string of the serialized base proof; encoding that string again as step 6
says ("a base64-url-encoded Multibase value of the proofBytes") gives a value that the parser of
3.5.3 rejects, while the string itself parses. -/
theorem vc_data_integrity_o26_double_multibase :
    let pv := serializeBaseProofValue [1] [2] [3] [] []
    (match parseBaseProofValue pv with | .ok _ => true | .error _ => false) = true ∧
    (match parseBaseProofValue (multibaseEncode .u (Cbor.utf8 pv)) with
     | .ok _ => false | .error _ => true) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.VcDataIntegrity.DefectProofs
