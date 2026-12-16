import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery
import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Sha256
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.ForgeryChecks

  Checks of the Verifiable Credential Forgery Defense translation: the document's examples
  (verbatim, line by line), the context of section 9, a concrete run of Generate / Verify with
  the reference SHA-256 (the document has no test vectors; the expected results come from the
  algorithm text: a stored witness equals the recomputed one exactly for the hash it was made
  from), and the observations.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery.Checks

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery

/-- Example 1: Witness List Credential, verbatim, line by line. -/
def fdEx1 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-forgery-defense/v1rc1""#,
  r#"  ],"#,
  r#"  "id": "https://issuer.example/witnesses/1","#,
  r#"  "type": ["VerifiableCredential", "WitnessListCredential"],"#,
  r#"  "issuer": "did:example:issuer","#,
  r#"  "validFrom": "2024-01-15T00:00:00Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "WitnessList","#,
  r#"    "witnessSeed": "26ea4078-968d-4d98-aba7-695610c0dfb6","#,
  r#"    "witnessLength": 128,"#,
  r#"    "witnessCount": 131072,"#,
  r#"    "encodedWitnesses": "uQYF16SSSbR_LrMZFbFvbGkn8B7ggEZtov3KVL...""#,
  r#"  },"#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "cryptosuite": "eddsa-rdfc-2022","#,
  r#"    "comment": "MAY use a post-quantum cryptosuite here","#,
  r#"    "verificationMethod": "did:example:issuer#pq-key-1","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z...""#,
  r#"  }"#,
  r#"}"#]

/-- Example 2: Credential with explicit Witness List Entry, verbatim, line by line. -/
def fdEx2 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-forgery-defense/v1rc1""#,
  r#"  ],"#,
  r#"  "id": "https://issuer.example/credentials/1234","#,
  r#"  "type": ["VerifiableCredential", "ExampleDegreeCredential"],"#,
  r#"  "issuer": "did:example:issuer","#,
  r#"  "validFrom": "2024-01-15T00:00:00Z","#,
  r#"  "credentialStatus": ["#,
  r#"    {"#,
  r#"      "id": "https://issuer.example/status/1#94567","#,
  r#"      "type": "BitstringStatusListEntry","#,
  r#"      "statusPurpose": "revocation","#,
  r#"      "statusListIndex": "94567","#,
  r#"      "statusListCredential": "https://issuer.example/status/1""#,
  r#"    },"#,
  r#"    {"#,
  r#"      "type": "WitnessListEntry","#,
  r#"      "witnessListCredential": "https://issuer.example/witnesses/1","#,
  r#"      "witnessIndex": 94567"#,
  r#"    }"#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:holder","#,
  r#"    "degree": {"type": "BachelorDegree", "name": "Computer Science"}"#,
  r#"  },"#,
  r#"  "proof": { ... }"#,
  r#"}"#]

/-- Example 4: Forgery Defense JSON-LD Context (v1rc1), verbatim, line by line. -/
def fdEx4 : List String := [
  r#"{"#,
  r#"  "@context": {"#,
  r#"    "@protected": true,"#,
  r#"    "id":   "@id","#,
  r#"    "type": "@type","#,
  r#""#,
  r#"    "WitnessListCredential": "https://w3id.org/vc-forgery-defense#WitnessListCredential","#,
  r#"    "WitnessList":           "https://w3id.org/vc-forgery-defense#WitnessList","#,
  r#"    "WitnessListEntry":      "https://w3id.org/vc-forgery-defense#WitnessListEntry","#,
  r#""#,
  r#"    "witnessSeed": {"#,
  r#"      "@id": "https://w3id.org/vc-forgery-defense#witnessSeed""#,
  r#"    },"#,
  r#"    "encodedWitnesses": {"#,
  r#"      "@id":   "https://w3id.org/vc-forgery-defense#encodedWitnesses","#,
  r#"      "@type": "https://w3id.org/security#multibase""#,
  r#"    },"#,
  r#"    "witnessLength": {"#,
  r#"      "@id":   "https://w3id.org/vc-forgery-defense#witnessLength","#,
  r#"      "@type": "http://www.w3.org/2001/XMLSchema#integer""#,
  r#"    },"#,
  r#"    "witnessCount": {"#,
  r#"      "@id":   "https://w3id.org/vc-forgery-defense#witnessCount","#,
  r#"      "@type": "http://www.w3.org/2001/XMLSchema#integer""#,
  r#"    },"#,
  r#"    "witnessIndex": {"#,
  r#"      "@id":   "https://w3id.org/vc-forgery-defense#witnessIndex","#,
  r#"      "@type": "http://www.w3.org/2001/XMLSchema#integer""#,
  r#"    },"#,
  r#"    "witnessListCredential": {"#,
  r#"      "@id":   "https://w3id.org/vc-forgery-defense#witnessListCredential","#,
  r#"      "@type": "@id""#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Example 2 with the illustrative line `"proof": { ... }` removed and the comma before it dropped (so that it is JSON); otherwise verbatim. -/
def fdEx2NoProof : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-forgery-defense/v1rc1""#,
  r#"  ],"#,
  r#"  "id": "https://issuer.example/credentials/1234","#,
  r#"  "type": ["VerifiableCredential", "ExampleDegreeCredential"],"#,
  r#"  "issuer": "did:example:issuer","#,
  r#"  "validFrom": "2024-01-15T00:00:00Z","#,
  r#"  "credentialStatus": ["#,
  r#"    {"#,
  r#"      "id": "https://issuer.example/status/1#94567","#,
  r#"      "type": "BitstringStatusListEntry","#,
  r#"      "statusPurpose": "revocation","#,
  r#"      "statusListIndex": "94567","#,
  r#"      "statusListCredential": "https://issuer.example/status/1""#,
  r#"    },"#,
  r#"    {"#,
  r#"      "type": "WitnessListEntry","#,
  r#"      "witnessListCredential": "https://issuer.example/witnesses/1","#,
  r#"      "witnessIndex": 94567"#,
  r#"    }"#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:holder","#,
  r#"    "degree": {"type": "BachelorDegree", "name": "Computer Science"}"#,
  r#"  }"#,
  r#"}"#]

/-- Parse lines (`null` if not JSON). -/
def JL (ls : List String) : Json := (Json.parseLines ls).getD .null

/-! ## Examples 1, 2, 4 -/

/-- Example 1 is a well-formed witness list credential (4.1 / 4.1.1), but its encodedWitnesses
value is truncated ("..."), so the expected-length rule cannot hold (illustrative example). -/
theorem ex1_checks :
    witnessListCredentialWF (JL fdEx1) = true ∧ encodedLengthOk (JL fdEx1) = false ∧
    witnessLengthShould (JL fdEx1) = true := by
  decide +kernel

/-- Example 2 is not JSON as displayed (`"proof": { ... }`). -/
theorem ex2_not_json : Json.wellFormedL fdEx2 = false := by decide +kernel

/-- Stand-in parameters: URL = starts with https://; SHA-256 = the reference; proofs verify;
signing is the identity. -/
def envT : Env where
  hash := Sha256.sha256
  isUrl := fun u => u.startsWith "https://"
  verifyProofs := fun _ => true
  sign := id

/-- Example 2 (without its proof line): the witness list entry is well formed (4.2) and its
index 94567 is within Example 1's witnessCount 131072. -/
theorem ex2_entry :
    ((statusEntries (JL fdEx2NoProof)).filter (fun e => e.hasType "WitnessListEntry")).all
      (fun e => witnessListEntryWF envT e && entryIndexInRange e (JL fdEx1)) = true := by
  decide +kernel

/-- Section 9: the context of Example 4 defines every term of the vocabulary with the IRIs and
value types listed in `contextTerms` / `contextTypes`. -/
theorem context_terms :
    contextTerms.all (fun p => termIri (JL fdEx4) p.1 == some p.2) = true ∧
    contextTypes.all (fun p => termType (JL fdEx4) p.1 == some p.2) = true := by
  decide +kernel

/-! ## A concrete run of 5.1 / 5.3 with SHA-256 -/

/-- Three credential hashes (SHA-256 of three strings). -/
def hs3 : List Bytes := [Sha256.sha256 (utf8 "credential-1"), Sha256.sha256 (utf8 "credential-2"),
  Sha256.sha256 (utf8 "credential-3")]

/-- The seed of Example 1. -/
def seed1 : String := "26ea4078-968d-4d98-aba7-695610c0dfb6"

/-- The witness list credential of `hs3` with b = 32 (5.2 step 2). -/
def wlc3 : Json :=
  match generate envT seed1 hs3 32 with
  | some (s, enc) => unsignedWitnessListCredential s 32 hs3.length enc
  | none => .null

/-- 5.3 on the generated list: every index verifies its own hash; a different hash is invalid;
indices 0 and 4 are out of range (step 6). -/
theorem run_verify :
    verify envT wlc3 (hs3.getD 0 []) 1 = .ok .valid ∧
    verify envT wlc3 (hs3.getD 1 []) 2 = .ok .valid ∧
    verify envT wlc3 (hs3.getD 2 []) 3 = .ok .valid ∧
    verify envT wlc3 (hs3.getD 0 []) 2 = .ok .invalid ∧
    verify envT wlc3 (Sha256.sha256 (utf8 "forged")) 3 = .ok .invalid ∧
    verify envT wlc3 (hs3.getD 0 []) 0 = .error .indexOutOfRange ∧
    verify envT wlc3 (hs3.getD 0 []) 4 = .error .indexOutOfRange := by
  decide +kernel

/-- 5.1 as written produces nothing for this input (offset (0 − 1) × 32 < 0). -/
theorem run_literal : generateLiteral envT seed1 hs3 32 = none := by decide +kernel

/-- 8.1 / 4.1.1: the 3-entry list is not a conforming witness list credential (witnessCount
below 131072), so strict verification refuses it. -/
theorem run_strict : verifyStrict envT wlc3 (hs3.getD 0 []) 1 = .error .missingProperty := by
  decide +kernel

/-- A witness list with witnessLength 0. -/
def wlcZero : Json := unsignedWitnessListCredential seed1 0 131072 "u"

/-- Observation: 5.3 itself does not check witnessLength; with witnessLength 0 every credential
hash is "valid" at every index (empty witnesses are equal).  Only the separate conformance
check (4.1.1 "MUST be at least 32", 7.4) rejects such a list. -/
theorem zero_length_accepts :
    verify envT wlcZero (Sha256.sha256 (utf8 "anything")) 5 = .ok .valid ∧
    verifyStrict envT wlcZero (Sha256.sha256 (utf8 "anything")) 5 = .error .missingProperty := by
  decide +kernel

/-! ## 6.1 implicit mode and 6.2.1 explicit mode -/

/-- A protected credential with a status list entry (index given as a string) and a witness
list entry. -/
def protectedCred (statusIdx : String) (witnessIdx : Int) : Json :=
  .obj [("type", .arr [.str "VerifiableCredential"]),
        ("credentialStatus", .arr [
          .obj [("type", .str "BitstringStatusListEntry"),
                ("statusPurpose", .str "revocation"),
                ("statusListIndex", .str statusIdx),
                ("statusListCredential", .str "https://issuer.example/status/1")],
          .obj [("type", .str "WitnessListEntry"),
                ("witnessListCredential", .str "https://issuer.example/witnesses/1"),
                ("witnessIndex", .num witnessIdx)]])]

/-- Discovery and dereferencing as in Example 3, serving `wlc3`. -/
def modeEnv : ModeEnv where
  deref := fun u => if u == "https://issuer.example/witnesses/1" then some wlc3 else none
  discover := fun u => if u == "https://issuer.example/status/1"
    then some "https://issuer.example/witnesses/1" else none

/-- 6.1 / 6.2.1 on the concrete list. -/
theorem modes_run :
    verifyImplicit envT modeEnv (protectedCred "2" 2) (hs3.getD 1 []) = .ok .valid ∧
    verifyExplicit envT modeEnv (protectedCred "2" 3) (hs3.getD 2 []) = .ok .valid := by
  decide +kernel

/-- Observation: implicit mode "reuses the status list index as the witness index", but status
list indices start at 0 (Bitstring Status List) while witness indices start at 1 (3, 4.2); the
credential at status list index 0 can never be checked in implicit mode. -/
theorem implicit_index_zero :
    verifyImplicit envT modeEnv (protectedCred "0" 1) (hs3.getD 0 []) =
      .error (.witness .indexOutOfRange) := by
  decide +kernel

/-! ## Numbers stated in sections 7.3 and 7.4 -/

/-- 7.4: "At the default of b = 128, this probability is approximately 2.9 × 10^−39":
2^−128 lies between 2.9 × 10^−39 and 3.0 × 10^−39. -/
theorem false_positive_number :
    29 * 2 ^ 128 < 10 ^ 40 ∧ 10 ^ 40 < 30 * 2 ^ 128 := by decide

/-- 7.3: probability 10^−6 of the value 0 gives min-entropy log2(10^6) ≈ 19.9 bits ("around
20 bits"). -/
theorem min_entropy_number : 2 ^ 19 < 10 ^ 6 ∧ 10 ^ 6 < 2 ^ 20 := by decide


/-! ## Deployment predicates (4.1, 7.2, 7.3, 7.6, 7.7, 7.8, 8.2) -/

open Json in
theorem separateKey_example :
    SeparateKeyPair (.obj [("proof", .obj [("verificationMethod", .str "did:example:pq#k")])])
      [.obj [("proof", .obj [("verificationMethod", .str "did:example:i#k")])]] := by
  intro m hm vc hvc
  simp [proofMethods, Json.get?, Json.oneOrMany, Json.getStr?, Json.asStr?] at hm hvc ⊢
  subst hm; subst hvc; decide

theorem sameKey_rejected :
    ¬ SeparateKeyPair (.obj [("proof", .obj [("verificationMethod", .str "k")])])
      [.obj [("proof", .obj [("verificationMethod", .str "k")])]] := by
  intro h
  have := h "k" (by decide) (Json.obj [("proof", Json.obj [("verificationMethod", Json.str "k")])])
    (by simp)
  exact this (by decide)

theorem cborld_constrained_needed :
    CborLdRecommended ⟨true, true, true, true, []⟩ ∧ ¬ CborLdRecommended ⟨true, false, true, true, []⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [CborLdRecommended]

/-- A uniform generator over four seeds has 2 bits of min-entropy and not 3; a generator that
returns one value with weight 10^-6 and spreads the rest over many has min-entropy about 20
bits (`min_entropy_number`). -/
theorem minEntropy_uniform4 :
    MinEntropyAtLeast [("a", 1), ("b", 1), ("c", 1), ("d", 1)] 2 ∧
    ¬ MinEntropyAtLeast [("a", 1), ("b", 1), ("c", 1), ("d", 1)] 3 := by
  constructor
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide
  · intro h; have := h ("a", 1) (by simp); revert this; decide

theorem minEntropy_skewed : ¬ MinEntropyAtLeast [("a", 999), ("b", 1)] 2 := by
  intro h; have := h ("a", 999) (by simp); revert this; decide

theorem retains_example (w : Json) : RetainsEvidence true [w] [w] := by
  intro _ x hx; simpa using hx

theorem fixedTotal_nil : FixedWitnessTotal [] := by intro a ha; simp at ha

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Forgery.Checks
