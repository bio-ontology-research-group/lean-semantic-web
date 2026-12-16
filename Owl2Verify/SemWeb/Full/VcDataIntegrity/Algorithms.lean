import Owl2Verify.SemWeb.Full.VcDataIntegrity.DataModel

/-!
# Verifiable Credential Data Integrity 1.0: algorithms (section 4)

4.1 processing model, 4.2 Add Proof, 4.3 Add Proof Set/Chain, 4.4 Verify Proof, 4.5 Verify
Proof Sets and Chains, 4.6 Context Validation, transcribed step by step.  The cryptosuite is a
`CryptosuiteInstance` (section 3); parsing bytes to JSON, JSON-LD compaction and context
dereferencing are parameters.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-! ## 4.2 Add Proof -/

/-- Steps 1 to 6 of 4.2 Add Proof; returns the secured data document and the proof (4.3 step
7 reuses these steps and needs the proof).  Modelling note: a cryptosuite instance without a
`createProof` item (the empty struct of an instantiation algorithm) gives
`PROOF_GENERATION_ERROR`; the text does not say what happens. -/
def addProofSteps1to6 (cryptosuite : CryptosuiteInstance) (inputDocument options : Json) :
    Except DiError (Json × Json) := do
  let some createProof := cryptosuite.createProof | .error .PROOF_GENERATION_ERROR
  -- 1. "Let proof be the result of calling the createProof algorithm ... If the algorithm
  --    produces an error, the error MUST be propagated"
  let proof ← createProof inputDocument options
  -- 2. "If one or more of the proof.type, proof.verificationMethod, and proof.proofPurpose
  --    values is not set, an error MUST be raised"
  if !(proof.has "type" && proof.has "verificationMethod" && proof.has "proofPurpose") then
    .error .PROOF_GENERATION_ERROR
  -- 3. "If options has a non-null domain item, it MUST be equal to proof.domain"
  match options.get? "domain" with
  | some d => if !d.isNull && !((proof.get? "domain").map (· == d) == some true) then
      .error .PROOF_GENERATION_ERROR
  | none => pure ()
  -- 4. "If options has a non-null challenge item, it MUST be equal to proof.challenge"
  match options.get? "challenge" with
  | some c => if !c.isNull && !((proof.get? "challenge").map (· == c) == some true) then
      .error .PROOF_GENERATION_ERROR
  | none => pure ()
  -- 5. "Let securedDataDocument be a copy of inputDocument."
  -- 6. "Set securedDataDocument.proof to the value of proof."
  pure (inputDocument.set "proof" proof, proof)

/-- 4.2 Add Proof: inputs an input document, a cryptosuite instance and options; output a
secured data document or an error.  (UTF-8: the algorithm itself encodes no strings.) -/
def addProof (cryptosuite : CryptosuiteInstance) (inputDocument options : Json) :
    Except DiError Json := do
  let (securedDataDocument, _) ← addProofSteps1to6 cryptosuite inputDocument options
  -- 7. "Return securedDataDocument as the secured data document."
  pure securedDataDocument

/-! ## 4.3 Add Proof Set/Chain -/

/-- The value of `proof` as `allProofs` (4.3 step 1, 4.5 step 1): "If proof is a list, copy all
the elements of proof to allProofs. If proof is an object add a copy of that object". -/
def allProofsOf (securedDocument : Json) : List Json :=
  match securedDocument.get? "proof" with
  | some (.arr xs) => xs
  | some (.obj kvs) => [.obj kvs]
  | _ => []

/-- 4.3 steps 4-5 and 4.5 step 3.2: the proofs of `allProofs` whose `id` matches a
`previousProof` value (a string or a list); `none` if one value matches no proof. -/
def matchPreviousProofs (allProofs : List Json) (previousProof : Option Json) :
    Option (List Json) :=
  let find (s : String) : Option Json := allProofs.find? (fun p => proofId? p == some s)
  match previousProof with
  | some (.str s) => (find s).map (fun p => [p])
  | some (.arr xs) => xs.mapM (fun x => match x with | .str s => find s | _ => none)
  | _ => some []

/-- 4.3 Add Proof Set/Chain: inputs a secured data document, a cryptosuite instance and
options; output a new secured data document.  Step 5 says "If any element of previousProof list
has an id attribute that does not match"; the elements are strings and are read as the ids
themselves (Observation 16). -/
def addProofSetChain (suite : CryptosuiteInstance) (securedDocument options : Json) :
    Except DiError Json := do
  -- 1.
  let allProofs := allProofsOf securedDocument
  -- 2. "Let the inputDocument be a copy of the securedDocument with the proof attribute
  --    removed. Let output be a copy of the inputDocument."
  let inputDocument := securedDocument.del "proof"
  let output := inputDocument
  -- 3.-5.
  let some matchingProofs := matchPreviousProofs allProofs (options.get? "previousProof")
    | .error .PROOF_GENERATION_ERROR
  -- 6. "Set inputDocument.proof to matchingProofs."
  let inputDocument := inputDocument.set "proof" (.arr matchingProofs)
  -- 7. "Run steps 1 through 6 of the algorithm in section 4.2 Add Proof ... append the
  --    generated proof value to the allProofs"
  let (_, proof) ← addProofSteps1to6 suite inputDocument options
  let allProofs := allProofs ++ [proof]
  -- 8.-9.
  pure (output.set "proof" (.arr allProofs))

/-! ## 4.4 Verify Proof -/

/-- The verification result of 4.4: `verified`, `verifiedDocument` ("Null, if verified is
false"), `mediaType`, `warnings`, `errors`. -/
structure VerificationResult where
  verified : Bool
  verifiedDocument : Option Json
  mediaType : Option String
  warnings : List ProblemDetails := []
  errors : List ProblemDetails := []
  deriving Repr

/-- "When a step says 'an error MUST be raised', it means that a verification result MUST be
returned with a verified value of false and a non-empty errors list." -/
def raiseError (e : DiError) : VerificationResult :=
  { verified := false, verifiedDocument := none, mediaType := none, errors := [e.toProblem] }

/-- The optional inputs of 4.4. -/
structure VerifyOptions where
  expectedProofPurpose : Option String := none
  /-- "An optional set of strings" -/
  domain : Option (List String) := none
  challenge : Option String := none

/-- Same strings, as sets. -/
def sameStringSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- Steps 4 to 8 of 4.4 Verify Proof, for a secured document and the proof that steps 4 to 7
inspect (4.5 step 3.4 runs these steps "on inputDocument").  Modelling note: an error result
of `cryptosuite.verifyProof` (section 3 allows "a cryptosuite verification result or an
error") is raised with its error type. -/
def verifyProofSteps4to8 (cryptosuite : CryptosuiteInstance) (o : VerifyOptions)
    (securedDocument proof : Json) : Except VerificationResult CsVerificationResult := do
  -- 4.
  if !(proof.has "type" && proof.has "verificationMethod" && proof.has "proofPurpose") then
    .error (raiseError .PROOF_VERIFICATION_ERROR)
  -- 5. "If expectedProofPurpose was given, and it does not match proof.proofPurpose"
  match o.expectedProofPurpose with
  | some e => if (proof.get? "proofPurpose").bind Json.asStr? != some e then
      .error (raiseError .PROOF_VERIFICATION_ERROR)
  | none => pure ()
  -- 6. "If domain was given, and it does not contain the same strings as proof.domain
  --    (treating a single string as a set containing just that string)"
  match o.domain with
  | some d =>
    let pd := match proof.get? "domain" with
      | some v => v.items.filterMap Json.asStr? | none => []
    if !(proof.has "domain" && sameStringSet d pd) then .error (raiseError .INVALID_DOMAIN_ERROR)
  | none => pure ()
  -- 7. "If challenge was given, and it does not match proof.challenge"
  match o.challenge with
  | some c => if (proof.get? "challenge").bind Json.asStr? != some c then
      .error (raiseError .INVALID_CHALLENGE_ERROR)
  | none => pure ()
  -- 8. "Let cryptosuiteVerificationResult be the result of running the cryptosuite.verifyProof
  --    algorithm with securedDocument provided as input."
  let some vp := cryptosuite.verifyProof | .error (raiseError .PROOF_VERIFICATION_ERROR)
  match vp securedDocument with
  | .ok r => pure r
  | .error e => .error (raiseError e)

/-- 4.4 Verify Proof.  Inputs `mediaType`, `documentBytes`, `cryptosuite` and the optional
`expectedProofPurpose`, `domain`, `challenge`; "parse JSON bytes to an Infra value" is the
parameter `parse`. -/
def verifyProof (parse : Bytes → Option Json) (mediaType : String) (documentBytes : Bytes)
    (cryptosuite : CryptosuiteInstance) (o : VerifyOptions) : VerificationResult :=
  -- 1.
  match parse documentBytes with
  | none => raiseError .PARSING_ERROR
  | some securedDocument =>
    -- 2. "If either securedDocument is not a map or securedDocument.proof is not a map"
    match securedDocument, securedDocument.get? "proof" with
    | .obj _, some (.obj p) =>
      -- 3.
      let proof := Json.obj p
      match verifyProofSteps4to8 cryptosuite o securedDocument proof with
      | .error r => r
      -- 9.
      | .ok r => { verified := r.verified, verifiedDocument := r.verifiedDocument,
                   mediaType := some mediaType }
    | _, _ => raiseError .PARSING_ERROR

/-! ## 4.5 Verify Proof Sets and Chains -/

/-- The combined verification result of 4.5: step 5 creates an "empty struct" and sets
`status`, `document`, `mediaType`; step 6.1 sets `verified`, which no step initialises
(`none` = unset). -/
structure CombinedResult where
  status : Bool
  verified : Option Bool
  document : Option Json
  mediaType : Option String
  deriving Repr

/-- 4.5 step 6, one iteration: "If cryptosuiteVerificationResult.verified is false, set
combinedVerificationResult.verified to false. Otherwise, set combinedVerificationResult.document
to cryptosuiteVerificationResult.verifiedDocument, set combinedVerificationResult.mediaType to
cryptosuiteVerificationResult.mediaType, and append cryptosuiteVerificationResult to
successfulVerificationResults." -/
def combineStep (acc : CombinedResult × List CsVerificationResult) (r : CsVerificationResult) :
    CombinedResult × List CsVerificationResult :=
  if !r.verified then ({ acc.1 with verified := some false }, acc.2)
  else ({ acc.1 with document := r.verifiedDocument, mediaType := r.mediaType }, acc.2 ++ [r])

theorem combineStep_fold_status (rs : List CsVerificationResult)
    (acc : CombinedResult × List CsVerificationResult) (h : acc.1.status = true) :
    (rs.foldl combineStep acc).1.status = true := by
  induction rs generalizing acc with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.foldl]
    apply ih
    unfold combineStep
    split <;> exact h

/-- 4.5 Verify Proof Sets and Chains.  Step 3.4 says "Run steps 4 through 8 of the algorithm
in section 4.4 Verify Proof on inputDocument"; the document handed to `cryptosuite.verifyProof`
is the parameter `bind inputDocument proof` (the literal reading `bindLiteral` passes
`inputDocument`, whose `proof` is `matchingProofs`; Observation 5).  Steps 4 to 7 of 4.4
inspect the current proof.  A raised error ends the algorithm. -/
def verifyProofSetsChains (cryptosuite : CryptosuiteInstance) (o : VerifyOptions)
    (bind : Json → Json → Json) (securedDocument : Json) :
    Except VerificationResult (CombinedResult × List CsVerificationResult) := do
  -- 1.-2.
  let allProofs := allProofsOf securedDocument
  -- 3.
  let verificationResults ← allProofs.mapM (fun proof => do
    -- 3.1-3.2
    let some matchingProofs := matchPreviousProofs allProofs (proof.get? "previousProof")
      | .error (raiseError .PROOF_VERIFICATION_ERROR)
    -- 3.3 "Let inputDocument be a copy of securedDocument with the proof value removed and
    --     then set inputDocument.proof to matchingProofs."
    let inputDocument := (securedDocument.del "proof").set "proof" (.arr matchingProofs)
    -- 3.4
    verifyProofSteps4to8 cryptosuite o (bind inputDocument proof) proof)
  -- 4.
  -- 5. "Set combinedVerificationResult.status to true, combinedVerificationResult.document to
  --    null, and combinedVerificationResult.mediaType to null."
  let init : CombinedResult × List CsVerificationResult :=
    ({ status := true, verified := none, document := none, mediaType := none }, [])
  -- 6.
  let (c, succ) := verificationResults.foldl combineStep init
  -- 7. "If combinedVerificationResult.status is false, set ... document to null and ...
  --    mediaType to null."
  let c := if !c.status then { c with document := none, mediaType := none } else c
  -- 8.
  pure (c, succ)

/-- The literal binding of 4.5 step 3.4: the cryptosuite receives `inputDocument`. -/
def bindLiteral : Json → Json → Json := fun d _ => d

/-- An alternative reading: the cryptosuite receives `inputDocument` with `proof` set to the
current proof (the previous proofs are then not seen by the cryptosuite). -/
def bindCurrent : Json → Json → Json := fun d p => d.set "proof" p

/-- In 4.5 as written, `status` is set to `true` in step 5 and never changed: step 6.1 changes
`verified` instead, so step 7 never applies (Observation 6). -/
theorem verifyProofSetsChains_status_true (cs : CryptosuiteInstance) (o : VerifyOptions)
    (b : Json → Json → Json) (d : Json) (c : CombinedResult) (l : List CsVerificationResult)
    (h : verifyProofSetsChains cs o b d = .ok (c, l)) : c.status = true := by
  unfold verifyProofSetsChains at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i rs _
    have hs := combineStep_fold_status rs
      ({ status := true, verified := none, document := none, mediaType := none }, []) rfl
    revert h hs
    generalize (List.foldl combineStep _ rs) = p
    intro h hs
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h <;> simp_all

/-! ## 4.6 Context Validation -/

/-- The context validation result of 4.6. -/
structure ContextValidationResult where
  validated : Bool
  validatedDocument : Option Json
  warnings : List ProblemDetails := []
  errors : List ProblemDetails := []
  deriving Repr

/-- Parameters of 4.6: whether a URI in the context value "dereferences to a JSON-LD Context
file that ... match[es] a known good value or cryptographic hash", the JSON-LD Compaction
Algorithm, and the problem reported (4.7 defines no error type for context validation;
Observation 17). -/
structure ContextEnv where
  knownGood : String → Bool
  compact : Json → Json → Option Json
  contextError : ProblemDetails := { type := "https://w3id.org/security#PROOF_VERIFICATION_ERROR" }

/-- Does any proper subtree contain an `@context` property? (fuel = depth) -/
def subtreeHasContext : Nat → Json → Bool
  | 0, _ => false
  | n + 1, .obj kvs => kvs.any (fun p => match p.2 with
      | .obj _ => p.2.has "@context" || subtreeHasContext n p.2
      | .arr _ => subtreeHasContext n p.2
      | _ => false)
  | n + 1, .arr xs => xs.any (fun x => match x with
      | .obj _ => x.has "@context" || subtreeHasContext n x
      | .arr _ => subtreeHasContext n x
      | _ => false)
  | _, _ => false

/-- 4.6 Context Validation: inputs `inputDocument`, `knownContext`, `recompact`. -/
def contextValidation (env : ContextEnv) (inputDocument knownContext : Json) (recompact : Bool) :
    ContextValidationResult :=
  -- 1.
  let validatedDocument := inputDocument
  -- 2. "Let contextValue be the value of the @context property ... which might be undefined."
  let contextValue := validatedDocument.get? "@context"
  -- 3.
  let unknown :=
    !(contextValue.map (Json.eqF 64 · knownContext) == some true) ||
    subtreeHasContext 64 validatedDocument ||
    (contextValue.map (fun c => c.items.any (fun x => match x with
        | .str u => !env.knownGood u | _ => false))).getD false
  let (validatedDocument, errors) :=
    if unknown then
      if recompact then
        -- 3.1
        match env.compact inputDocument knownContext with
        | some d => (d, [])
        | none => (validatedDocument, [env.contextError])
      else (validatedDocument, [env.contextError])  -- 3.2
    else (validatedDocument, [])
  -- 4. "If result.errors is empty, set result.validated to true; otherwise, set
  --    result.validated to false, and remove the document property from result."
  if errors.isEmpty then { validated := true, validatedDocument := some validatedDocument }
  else { validated := false, validatedDocument := none, errors := errors }

/-! ## 4.1 Processing model -/

/-- 4.1, producer side: "uses the applicable algorithm(s) provided in Section 4.2 Add Proof or
Section 4.3 Add Proof Set/Chain to add one or more proofs"; the first proof with 4.2, each
further one with 4.3. -/
def secureWith (doc : Json) : List (CryptosuiteInstance × Json) → Except DiError Json
  | [] => .ok doc
  | (cs, opts) :: rest => do
    let d ← addProof cs doc opts
    rest.foldlM (fun d (p : CryptosuiteInstance × Json) => addProofSetChain p.1 d p.2) d

/-- 4.1, consumer side: transform the incoming data, validate it against the application's
schema, verify (4.4 for a single proof, 4.5 for a list), and for JSON-LD run context
validation (2.4.1: "Context validation MUST be run after running the applicable algorithm in
either Section 4.4 ... or Section 4.5").  Returns the document the application may use. -/
def consume (parse : Bytes → Option Json) (schemaOk : Json → Bool) (isJsonLd : Bool)
    (ctx : ContextEnv) (knownContext : Json) (cs : CryptosuiteInstance) (o : VerifyOptions)
    (mediaType : String) (bytes : Bytes) : Option Json := do
  let doc ← parse bytes
  if !schemaOk doc then none
  let verifiedDoc ← match doc.get? "proof" with
    | some (.arr _) =>
      match verifyProofSetsChains cs o bindLiteral doc with
      | .ok (c, _) => if c.verified == some false then none else c.document
      | .error _ => none
    | _ =>
      let r := verifyProof parse mediaType bytes cs o
      if r.verified then r.verifiedDocument else none
  if isJsonLd then (contextValidation ctx verifiedDoc knownContext false).validatedDocument
  else pure verifiedDoc

/-- 1.3: "Conforming processors MUST produce errors when non-conforming documents are consumed."
A conforming consumer rejects a document that is not a conforming secured document (some
requirement of 2.1, 2.2, 2.3, 2.4 or 3.1 is violated, `docReqs`) before running `consume`;
"produce an error" is the value `none`. -/
def consumeConforming (env : DiEnv) (parse : Bytes → Option Json) (schemaOk : Json → Bool)
    (isJsonLd : Bool) (ctx : ContextEnv) (knownContext : Json) (cs : CryptosuiteInstance)
    (o : VerifyOptions) (mediaType : String) (bytes : Bytes) : Option Json :=
  match parse bytes with
  | some doc =>
    if (docReqs env doc).isEmpty then
      consume parse schemaOk isJsonLd ctx knownContext cs o mediaType bytes
    else none
  | none => none

/-- 1.3: a byte sequence whose JSON document violates a requirement is rejected. -/
theorem consumeConforming_rejects (env : DiEnv) (parse : Bytes → Option Json)
    (schemaOk : Json → Bool) (isJsonLd : Bool) (ctx : ContextEnv) (knownContext : Json)
    (cs : CryptosuiteInstance) (o : VerifyOptions) (mediaType : String) (bytes : Bytes) (doc : Json)
    (hp : parse bytes = some doc) (hr : docReqs env doc ≠ []) :
    consumeConforming env parse schemaOk isJsonLd ctx knownContext cs o mediaType bytes = none := by
  unfold consumeConforming
  rw [hp]
  have : (docReqs env doc).isEmpty = false := by
    cases h : docReqs env doc with
    | nil => exact absurd h hr
    | cons _ _ => rfl
  simp [this]

end Owl2Verify.SemWeb.Full.VcDataIntegrity
