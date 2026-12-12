import Owl2Verify.SemWeb.Full.VcDataIntegrity.Examples

/-!
# Data Integrity 1.0: checks of the section 4 algorithms with a toy cryptosuite
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace Examples

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-! ## Section 4 with a toy cryptosuite -/

/-- The ids of the proofs a document carries. -/
def toyIds (d : Json) : String := String.intercalate "," ((allProofsOf d).filterMap proofId?)

/-- A toy cryptosuite (not from the specification): the "signature" lists the ids of the proofs
in the input document, so one can see what was secured; verification recomputes it from the
secured document without its `proof`. -/
def toySuite : CryptosuiteInstance where
  createProof := some fun doc opts => .ok (opts.set "proofValue" (s ("z" ++ toyIds doc)))
  verifyProof := some fun doc =>
    match doc.get? "proof" with
    | some (.obj p) =>
      let ok := ((Json.obj p).get? "proofValue").bind Json.asStr? == some ("z" ++ toyIds (doc.del "proof"))
      .ok { verified := ok, verifiedDocument := if ok then some (doc.del "proof") else none }
    | _ => .ok { verified := false, verifiedDocument := none }

def opts (id : String) (prev : Option String) : Json :=
  o ([("id", s id), ("type", s "DataIntegrityProof"), ("cryptosuite", s "toy-2025"),
      ("verificationMethod", s "https://ldi.example/issuer#k"), ("proofPurpose", s "assertionMethod")] ++
     (match prev with | some p => [("previousProof", s p)] | none => []))

/-- Example 12 to 14 rebuilt with 4.2 and 4.3: proof 2 secures proof 1, proof 3 secures
proof 2 (4.3 step 6 "binds" the matching proofs). -/
def chain3 : Except DiError Json := do
  let d1 ← addProof toySuite ex1 (opts "urn:proof-1" none)
  let d2 ← addProofSetChain toySuite d1 (opts "urn:proof-2" (some "urn:proof-1"))
  addProofSetChain toySuite d2 (opts "urn:proof-3" (some "urn:proof-2"))

theorem chain3_values :
    (chain3.toOption.map (fun d => (allProofsOf d).map (fun p => (p.get? "proofValue").bind Json.asStr?)))
      = some [some "z", some "zurn:proof-1", some "zurn:proof-2"] := by decide

/-- 4.3 steps 4-5: an unknown `previousProof` is a `PROOF_GENERATION_ERROR`. -/
theorem chain_unknown_previous :
    (match chain3 >>= (fun d => addProofSetChain toySuite d (opts "urn:proof-4" (some "urn:proof-9"))) with
      | .error e => e == .PROOF_GENERATION_ERROR | .ok _ => false) = true := by decide

/-- A toy cryptosuite that drops the `domain` option. -/
def noDomainSuite : CryptosuiteInstance where
  createProof := some fun d op => .ok ((op.del "domain").set "proofValue" (s ("z" ++ toyIds d)))
  verifyProof := toySuite.verifyProof

/-- 4.2 steps 2 to 4: missing `proofPurpose`, and a `domain` / `challenge` option the proof
does not carry, are `PROOF_GENERATION_ERROR`s. -/
theorem addProof_checks :
    (match addProof toySuite ex1 ((opts "urn:p" none).del "proofPurpose") with
      | .error e => e == .PROOF_GENERATION_ERROR | .ok _ => false) = true ∧
    (match addProof noDomainSuite ex1
        ((opts "urn:p" none).set "domain" (s "domain.example")) with
      | .error e => e == .PROOF_GENERATION_ERROR | .ok _ => false) = true ∧
    (match addProof toySuite ex1 ((opts "urn:p" none).set "challenge" (s "abc")) with
      | .ok d => ((d.get? "proof").bind (·.get? "challenge")).map (Json.eqF 2 · (s "abc")) == some true
      | .error _ => false) = true := by decide

def parseConst (d : Json) : Bytes → Option Json := fun _ => some d

/-- 4.4 on a document secured by `addProof`: verified; with an expected purpose, domain or
challenge that does not match, the named errors. -/
theorem verifyProof_checks :
    (match addProof toySuite ex1 (opts "urn:p" none) with
      | .ok d =>
        (verifyProof (parseConst d) "application/json" [] toySuite {}).verified &&
        ((verifyProof (parseConst d) "application/json" [] toySuite
            { expectedProofPurpose := some "authentication" }).errors.map (·.type) ==
          ["https://w3id.org/security#PROOF_VERIFICATION_ERROR"]) &&
        ((verifyProof (parseConst d) "application/json" [] toySuite
            { domain := some ["domain.example"] }).errors.map (·.type) ==
          ["https://w3id.org/security#INVALID_DOMAIN_ERROR"]) &&
        ((verifyProof (parseConst d) "application/json" [] toySuite
            { challenge := some "abc" }).errors.map (·.type) ==
          ["https://w3id.org/security#INVALID_CHALLENGE_ERROR"]) &&
        ((verifyProof (parseConst ex7) "application/json" [] toySuite {}).errors.map (·.type) ==
          ["https://w3id.org/security#PARSING_ERROR"])
      | .error _ => false) = true := by decide

/-- 4.4 step 6: the domain check compares sets (order and a single string do not matter). -/
theorem verifyProof_domain_set :
    (match addProof toySuite ex1 ((opts "urn:p" none).set "domain" (a [s "b.example", s "a.example"])
        |>.set "challenge" (s "c")) with
      | .ok d => (verifyProof (parseConst d) "application/json" [] toySuite
          { domain := some ["a.example", "b.example"], challenge := some "c" }).verified
      | .error _ => false) = true := by decide

/-- 4.5 as written (literal binding): the cryptosuite receives `inputDocument`, whose `proof` is
the list of matching proofs, never the proof being checked; with the toy cryptosuite no proof
of the chain verifies, yet the combined `status` stays `true` (Observations 5 and 6). -/
theorem verifySets_literal_chain3 :
    (match chain3 with
      | .ok d => match verifyProofSetsChains toySuite {} bindLiteral d with
        | .ok (c, succ) => c.status && c.verified == some false && succ.isEmpty
        | .error _ => false
      | .error _ => false) = true := by decide

/-- 4.5 with the alternative binding (`proof` set to the current proof): the unchained proof
verifies and the chained ones do not (the previous proofs they secured are not in the
document the cryptosuite sees).  The combined result then has `verified = false` and a
non-null document, because step 7 tests `status`, which is never false (Observation 6). -/
theorem verifySets_current_chain3 :
    (match chain3 with
      | .ok d => match verifyProofSetsChains toySuite {} bindCurrent d with
        | .ok (c, succ) => c.status && c.verified == some false && c.document.isSome && succ.length == 1
        | .error _ => false
      | .error _ => false) = true := by decide

/-- 4.6: a document whose context equals the known context validates; an unknown context with
`recompact = false` gives an error and no document; with `recompact = true` the compaction
result is returned. -/
def ctxEnv : ContextEnv :=
  { knownGood := fun u => u == diContextUrl, compact := fun d c => some (d.set "@context" c) }

theorem contextValidation_checks :
    (contextValidation ctxEnv ex4 ctx34 false).validated = true ∧
    ((contextValidation ctxEnv ex4 (a [s diContextUrl]) false).validated = false ∧
     (contextValidation ctxEnv ex4 (a [s diContextUrl]) false).validatedDocument.isNone = true) ∧
    (contextValidation ctxEnv ex4 (a [s diContextUrl]) true).validated = true ∧
    (contextValidation ctxEnv (ex4.set "nested" (o [("@context", s "https://evil.example")])) ctx34
        false).validated = false := by decide

end Examples
end Owl2Verify.SemWeb.Full.VcDataIntegrity
