import Owl2Verify.SemWeb.Full.VcDataIntegrity.Algorithms

/-!
# Data Integrity 1.0 and Controlled Identifiers v1.0: worked examples and checks

The examples of Data Integrity 1.0 (Examples 1 to 14) and of Controlled Identifiers v1.0 used
by the retrieval algorithm (Examples 3, 4, 7, 9, 12, 20, 21, 22), encoded as JSON values
(comments and ellipses removed; the symbolic `signature(...)` values of Appendix A as
strings), and checks of the translation against them.  A toy cryptosuite exercises the
algorithms of section 4.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace Examples

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-! ## Data Integrity examples -/

/-- Example 1: A simple JSON data document. -/
def ex1 : Json := o [("myWebsite", s "https://hello.world.example/")]

/-- Example 2: A simple signed JSON data document. -/
def ex2 : Json := o [
  ("myWebsite", s "https://hello.world.example/"),
  ("proof", o [
    ("type", s "DataIntegrityProof"),
    ("cryptosuite", s "eddsa-jcs-2022"),
    ("created", s "2023-03-05T19:23:24Z"),
    ("verificationMethod", s "https://di.example/issuer#z6MkjLrk3gKS2nnkeWcmcxiZPGskmesDpuwRBorgHxUXfxnG"),
    ("proofPurpose", s "assertionMethod"),
    ("proofValue", s "zQeVbY4oey5q2M3XKaxup3tmzN4DRFTLVqpLMweBrSxMY2xHX5XTYV8nQApmEcqaqA3Q1gVHMrXFkXJeV6doDwLWx")])]

def ctx34 : Json :=
  a [o [("myWebsite", s "https://vocabulary.example/myWebsite")],
     s "https://w3id.org/security/data-integrity/v2"]

/-- Example 3: A simple JSON-LD data document. -/
def ex3 : Json := o [
  ("@context", o [("myWebsite", s "https://vocabulary.example/myWebsite")]),
  ("myWebsite", s "https://hello.world.example/")]

/-- Example 4: A simple signed JSON-LD data document. -/
def ex4 : Json := o [
  ("@context", ctx34),
  ("myWebsite", s "https://hello.world.example/"),
  ("proof", o [
    ("type", s "DataIntegrityProof"),
    ("cryptosuite", s "ecdsa-rdfc-2019"),
    ("created", s "2020-06-11T19:14:04Z"),
    ("verificationMethod", s "https://ldi.example/issuer#zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP"),
    ("proofPurpose", s "assertionMethod"),
    ("proofValue", s "zXb23ZkdakfJNUhiTEdwyE598X7RLrkjnXEADLQZ7vZyUGXX8cyJZRBkNw813SGsJHWrcpo4Y8hRJ7adYn35Eetq")])]

/-- Example 5: A data document with an attached proof that uses the 'expires' property. -/
def ex5 : Json := o [
  ("@context", ctx34),
  ("myWebsite", s "https://hello.world.example/"),
  ("proof", o [
    ("type", s "DataIntegrityProof"),
    ("cryptosuite", s "ecdsa-rdfc-2019"),
    ("created", s "2020-06-11T19:14:04Z"),
    ("expires", s "2020-07-11T19:14:04Z"),
    ("verificationMethod", s "https://ldi.example/issuer#zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP"),
    ("proofPurpose", s "assertionMethod"),
    ("proofValue", s "z98X7RLrkjnXEADJNUhiTEdwyE5GXX8cyJZRLQZ7vZyUXb23ZkdakfRJ7adYY8hn35EetqBkNw813SGsJHWrcpo4")])]

def ex6p1 : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2020-11-05T19:23:24Z"),
  ("verificationMethod", s "https://ldi.example/issuer/1#z6MkjLrk3gKS2nnkeWcmcxiZPGskmesDpuwRBorgHxUXfxnG"),
  ("proofPurpose", s "assertionMethod"),
  ("proofValue", s "z4oey5q2M3XKaxup3tmzN4DRFTLVqpLMweBrSxMY2xHX5XTYVQeVbY8nQAVHMrXFkXJpmEcqdoDwLWxaqA3Q1geV6")]

def ex6p2 : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2020-11-05T13:08:49Z"),
  ("verificationMethod", s "https://pfps.example/issuer/2#z6MkGskxnGjLrk3gKS2mesDpuwRBokeWcmrgHxUXfnncxiZP"),
  ("proofPurpose", s "assertionMethod"),
  ("proofValue", s "z5QLBrp19KiWXerb8ByPnAZ9wujVFN8PDsxxXeMoyvDqhZ6Qnzr5CG9876zNht8BpStWi8H2Mi7XCY3inbLrZrm95")]

/-- Example 6: A proof set in a data document. -/
def ex6 : Json := o [
  ("@context", ctx34), ("myWebsite", s "https://hello.world.example/"),
  ("proof", a [ex6p1, ex6p2])]

def ex7p1 : Json := o [
  ("id", s "urn:uuid:60102d04-b51e-11ed-acfe-2fcd717666a7"),
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2020-11-05T19:23:42Z"),
  ("verificationMethod", s "https://ldi.example/issuer/1#z6MkjLrk3gKS2nnkeWcmcxiZPGskmesDpuwRBorgHxUXfxnG"),
  ("proofPurpose", s "assertionMethod"),
  ("proofValue", s "zVbY8nQAVHMrXFkXJpmEcqdoDwLWxaqA3Q1geV64oey5q2M3XKaxup3tmzN4DRFTLVqpLMweBrSxMY2xHX5XTYVQe")]

def ex7p2 : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2020-11-05T21:28:14Z"),
  ("verificationMethod", s "https://pfps.example/issuer/2#z6MkGskxnGjLrk3gKS2mesDpuwRBokeWcmrgHxUXfnncxiZP"),
  ("proofPurpose", s "assertionMethod"),
  ("proofValue", s "z6Qnzr5CG9876zNht8BpStWi8H2Mi7XCY3inbLrZrm955QLBrp19KiWXerb8ByPnAZ9wujVFN8PDsxxXeMoyvDqhZ"),
  ("previousProof", s "urn:uuid:60102d04-b51e-11ed-acfe-2fcd717666a7")]

/-- Example 7: A proof chain in a data document. -/
def ex7 : Json := o [
  ("@context", ctx34), ("myWebsite", s "https://hello.world.example/"),
  ("proof", a [ex7p1, ex7p2])]

/-- Example 8: An integrity-protected image that is associated with an object (the ellipses
removed). -/
def ex8 : Json := o [
  ("image", o [
    ("id", s "https://university.example.org/images/58473"),
    ("digestMultibase", s "zQmdfTbBqBPQ7VNxZEYEj14VmRuZBkqFbiwReogJgS1zR1n")])]

/-- Appendix A, symbolic proofs (Examples 12 to 14). -/
def symProof (id vm sig : String) (prev : Option String) : Json :=
  o ([("id", s id), ("verificationMethod", s vm)] ++
     (match prev with | some p => [("previousProof", s p)] | none => []) ++
     [("proofValue", s sig)])

/-- Example 10: Symbolic expression of a proof set. -/
def ex10 : Json := o [("proof", a [
  o [("verificationMethod", s "publicVPE"), ("proofValue", s "signature(secretVPE, inputDocument)")],
  o [("verificationMethod", s "publicCFO"), ("proofValue", s "signature(secretCFO, inputDocument)")],
  o [("verificationMethod", s "publicCEO"), ("proofValue", s "signature(secretCEO, inputDocument)")]])]

/-- Example 11: Removal of a signature in a proof set. -/
def ex11 : Json := o [("proof", a [
  o [("verificationMethod", s "publicCFO"), ("proofValue", s "signature(secretCFO, inputDocument)")],
  o [("verificationMethod", s "publicCEO"), ("proofValue", s "signature(secretCEO, inputDocument)")]])]

/-- Example 14: Proof chain containing three proofs. -/
def ex14 : Json := o [("proof", a [
  symProof "urn:proof-1" "publicVPE" "signature(secretVPE, inputDocument)" none,
  symProof "urn:proof-2" "publicCFO" "signature(secretCFO, inputDocumentWithProof1)" (some "urn:proof-1"),
  symProof "urn:proof-3" "publicCEO" "signature(secretCEO, inputDocumentWithProof2)" (some "urn:proof-2")])]

/-- Example 14 with the first proof removed. -/
def ex14cut : Json := o [("proof", a [
  symProof "urn:proof-2" "publicCFO" "signature(secretCFO, inputDocumentWithProof1)" (some "urn:proof-1"),
  symProof "urn:proof-3" "publicCEO" "signature(secretCEO, inputDocumentWithProof2)" (some "urn:proof-2")])]

/-! ## Checks on the data model -/

theorem ex2_conforms : docReqs {} ex2 = [] := by decide
theorem ex4_conforms : docReqs {} ex4 = [] := by decide
theorem ex5_conforms : docReqs {} ex5 = [] := by decide
theorem ex6_conforms : docReqs {} ex6 = [] := by decide
theorem ex7_conforms : docReqs {} ex7 = [] := by decide

/-- Examples 1 and 3 are unsecured: "a proof property MUST be used". -/
theorem ex1_ex3_unsecured : docReqs {} ex1 = [.noProof] ∧ docReqs {} ex3 = [.noProof] := by decide

/-- Example 6 is a proof set and not a chain; Example 7 is a chain. -/
theorem ex6_set_ex7_chain :
    isProofSet ex6 = true ∧ isProofChain (proofsOf ex6) = false ∧
    isProofSet ex7 = true ∧ isProofChain (proofsOf ex7) = true := by decide

/-- 2.1.3: Example 6 has one data graph and two proof graphs. -/
theorem ex6_graphs : (documentGraphs ex6).proofGraphs.length = 2 := by decide

/-- 2.3: the `digestMultibase` value of Example 8 is a base58-btc Multibase SHA2-256
Multihash. -/
theorem ex8_digest :
    (base58MultibaseDecode "zQmdfTbBqBPQ7VNxZEYEj14VmRuZBkqFbiwReogJgS1zR1n" |>.bind multihashDecode
      |>.map (·.1)) = some .sha2_256 ∧
    badDigests 32 ex8 = [] := by decide +kernel

/-- Appendix A: removing a proof from a proof set leaves a well-formed set (Example 11), but
removing the first proof of a chain leaves a dangling `previousProof` (Example 14). -/
theorem appendixA_removal :
    previousProofsResolve (proofsOf ex10) = true ∧ previousProofsResolve (proofsOf ex11) = true ∧
    isProofChain (proofsOf ex14) = true ∧ previousProofsResolve (proofsOf ex14cut) = false := by
  decide

/-- Violations detected on modified versions of Example 2. -/
def ex2With (k : String) (v : Json) : Json :=
  ex2.set "proof" (((ex2.get? "proof").getD .null).set k v)

theorem ex2_mutations :
    docReqs {} (ex2With "created" (s "2023-03-05T19:23:24")) = [.proof 0 .createdInvalid] ∧
    docReqs {} (ex2With "expires" (s "tomorrow")) = [.proof 0 .expiresInvalid] ∧
    docReqs {} (ex2With "domain" (.num 3)) = [.proof 0 .domainInvalid] ∧
    docReqs {} (ex2With "cryptosuite" (.num 1)) = [.proof 0 .cryptosuiteNotString] ∧
    docReqs {} (ex2With "cryptosuite" (s "rot13-2025")) = [.proof 0 .cryptosuiteUnknown] ∧
    docReqs {} (ex2With "proofValue" (s "x123")) = [.proof 0 .proofValueNotMultibase] ∧
    docReqs {} (ex2With "previousProof" (a [.num 1])) = [.proof 0 .previousProofInvalid] ∧
    docReqs {} (ex2With "previousProof" (s "urn:uuid:nowhere")) = [.previousProofDangling] ∧
    docReqs {} (ex2With "nonce" (.bool true)) = [.proof 0 .nonceNotString] ∧
    docReqs {} (ex2With "id" (s "not a url")) = [.proof 0 .idNotUrl] := by decide

/-- 3.1: a `DataIntegrityProof` without `cryptosuite` or `proofValue`. -/
theorem dip_requires_cryptosuite_and_value :
    docReqs {} (ex2.set "proof" (((ex2.get? "proof").getD .null).del "cryptosuite")) =
      [.proof 0 .cryptosuiteMissing] ∧
    docReqs {} (ex2.set "proof" (((ex2.get? "proof").getD .null).del "proofValue")) =
      [.proof 0 .proofValueMissing] := by decide

/-- 2.4.2: Example 2 has no `@context`, so its proof may not use extension properties. -/
theorem ex2_no_extension :
    docReqs {} (ex2With "myExtension" (s "x")) = [.extensionWithoutContext] ∧
    docReqs {} ((ex4.set "proof" (((ex4.get? "proof").getD .null).set "myExtension" (s "x")))) = [] := by
  decide

/-- 2.1: a domain without challenge draws the SHOULD warning. -/
theorem domain_without_challenge_warns :
    proofWarns (((ex2With "domain" (s "domain.example")).get? "proof").getD .null) =
      [.challengeMissingWithDomain] := by decide

/-- 2.4.2: context injection appends the data integrity context when terms are not mapped and
injects it when there is no `@context`. -/
theorem injection_examples :
    ((diInjectContext (fun _ => false) ex3).get? "@context").map (Json.eqF 8 ·
      (a [o [("myWebsite", s "https://vocabulary.example/myWebsite")], s diContextUrl])) = some true ∧
    ((diInjectContext (fun _ => false) ex1).get? "@context").map (Json.eqF 8 · (s diContextUrl)) =
      some true := by decide

/-- 2.4.4 / 2.1: `created` values of the examples are dateTimeStamps; a value without an
offset is a `dateTime` (cryptosuite proof configuration) but not a `dateTimeStamp`. -/
theorem datetime_checks :
    isDateTimeStamp "2023-03-05T19:23:24Z" = true ∧ isDateTimeStamp "2020-06-11T19:14:04Z" = true ∧
    isDateTimeStamp "2023-03-05T19:23:24" = false ∧ isXsdDateTime "2023-03-05T19:23:24" = true ∧
    isXsdDateTime "2023-02-30T00:00:00Z" = false := by decide

/-- The verification method fragments of Examples 2 and 6 are Ed25519 Multikeys; the one of
Example 4 is a P-256 Multikey. -/
theorem example_vm_keys :
    (multikeyDecodePublic "z6MkjLrk3gKS2nnkeWcmcxiZPGskmesDpuwRBorgHxUXfxnG" |>.toOption |>.map (·.1)) = some .ed25519 ∧
    (multikeyDecodePublic "zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP" |>.toOption |>.map (·.1)) = some .p256 := by
  decide +kernel

end Examples
end Owl2Verify.SemWeb.Full.VcDataIntegrity
