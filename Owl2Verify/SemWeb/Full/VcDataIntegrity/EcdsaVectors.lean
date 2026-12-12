import Owl2Verify.SemWeb.Full.VcDataIntegrity.Ecdsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectors

/-!
# ECDSA cryptosuites: test vectors of Appendix A.1 and A.3

Example 5 (P-256 keys), Examples 6 to 15 (`ecdsa-rdfc-2019` with P-256; the credential and
its canonical form are those of EdDSA Examples 8 and 9) and Examples 27, 34 to 36 (P-384).  As
for EdDSA, hashing, canonicalization and ECDSA are answered from the examples' tables.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EcdsaVectors

open EddsaVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- Example 5. -/
def p256Public : String := "zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP"
def p256Secret : String := "z42twTcNeSYcnqg1FLuSFs2bsGH3ZqbRHFmvS9XMsYhjxvHN"
/-- Example 27. -/
def p384Public : String := "z82LkuBieyGShVBhvtE2zoiD6Kma4tJGFtkAhxR5pfkp5QPw4LutoYWhvQCnGjdVn14kujQ"
def p384Secret : String := "z2fanyY7zgwNpZGxX5fXXibvScNaUWNprHU9dKx7qpVj7mws9J8LLt4mDB5TyH2GLHWkUc"

def vm256 : String :=
  "did:key:zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP#zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP"

/-- Example 9 without `@context`. -/
def ex9opts : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "ecdsa-rdfc-2019"),
  ("created", s "2023-02-24T23:36:38Z"),
  ("verificationMethod", s vm256),
  ("proofPurpose", s "assertionMethod")]

/-- Example 9: Proof Options Document. -/
def ex9 : Json := ex9opts.set "@context" (a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"])

/-- Example 10: Canonical Proof Options Document. -/
def ex10 : String := "_:c14n0 <http://purl.org/dc/terms/created> \"2023-02-24T23:36:38Z\"^^<http://www.w3.org/2001/XMLSchema#dateTime> .\n_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://w3id.org/security#DataIntegrityProof> .\n_:c14n0 <https://w3id.org/security#cryptosuite> \"ecdsa-rdfc-2019\"^^<https://w3id.org/security#cryptosuiteString> .\n_:c14n0 <https://w3id.org/security#proofPurpose> <https://w3id.org/security#assertionMethod> .\n_:c14n0 <https://w3id.org/security#verificationMethod> <did:key:zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP#zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP> .\n"

def ex11 : String := "3a8a522f689025727fb9d1f0fa99a618da023e8494ac74f51015d009d35abc2e"
def ex12 : String := "3a8a522f689025727fb9d1f0fa99a618da023e8494ac74f51015d009d35abc2e517744132ae165a5349155bef0bb0cf2258fff99dfe1dbd914b938d775a36017"
def ex13 : String := "1cb4290918ffb04a55ff7ae1e55e316a9990fda8eec67325eac7fcbf2ddf9dd2b06716a657e72b284c9604df3a172ecbf06a1a475b49ac807b1d9162df855636"
def ex14 : String := "zaHXrr7AQdydBk3ahpCDpWbxfLokDqmCToYm2dyWvpcFVyWooC2he63w1f7UNQoAMKdhaRtcnaE2KTo5o5vTCcfw"
def ex34 : String := "e32805a26492eac777aa7a138f6d8da3c74e0c7be7b296dcaccf97420c3b92eaad7be6449ca565e165031567f5c7cbc18bf6e01df72c5b62f91b685231915ac4b8c58ea95f002c6b8f6bfafa1b251df476b56b8e01518e317dab099d3ecbff96"
def ex35 : String := "177ac088806c2506d49f0bfec16056a6a80ace62cd029888ad561aba22a59d192d77d9b1fc28df80dea5ee6c8bceb16f1b8bff6bd6ff2d8f8778bdde48bafa7b6cc1f914c0168b5c04499882f632deea9cb7d977e888bb0e1ee9fb20ff03b025"
def ex36 : String := "z967Mvv5bxtmLNqTzPZ8KmJjFmFXaAKeQNzq7GWnQkMcLtaGSSmuozE5WtJ8PipMe178B1tE28K1vsJur9bGVJhz6jgSJsRHFSQeqgH8hhjcg8gZDFJC1b9FsR5ggNmDBqHv"

/-- Example 15: the signed credential (Example 6 with the proof). -/
def ex15 : Json := EddsaVectors.ex8.set "proof" (ex9opts.set "proofValue" (s ex14))

/-- The hexadecimal examples as byte lists (checked by the `hex_` theorems). -/
def ex11b : Bytes := [58, 138, 82, 47, 104, 144, 37, 114, 127, 185, 209, 240, 250, 153, 166, 24, 218, 2, 62, 132, 148, 172, 116, 245, 16, 21, 208, 9, 211, 90, 188, 46]
def ex12b : Bytes := [58, 138, 82, 47, 104, 144, 37, 114, 127, 185, 209, 240, 250, 153, 166, 24, 218, 2, 62, 132, 148, 172, 116, 245, 16, 21, 208, 9, 211, 90, 188, 46, 81, 119, 68, 19, 42, 225, 101, 165, 52, 145, 85, 190, 240, 187, 12, 242, 37, 143, 255, 153, 223, 225, 219, 217, 20, 185, 56, 215, 117, 163, 96, 23]
def ex13b : Bytes := [28, 180, 41, 9, 24, 255, 176, 74, 85, 255, 122, 225, 229, 94, 49, 106, 153, 144, 253, 168, 238, 198, 115, 37, 234, 199, 252, 191, 45, 223, 157, 210, 176, 103, 22, 166, 87, 231, 43, 40, 76, 150, 4, 223, 58, 23, 46, 203, 240, 106, 26, 71, 91, 73, 172, 128, 123, 29, 145, 98, 223, 133, 86, 54]

theorem hex_ex11 : hex ex11 = ex11b := by decide +kernel
theorem hex_ex12 : hex ex12 = ex12b := by decide +kernel
theorem hex_ex13 : hex ex13 = ex13b := by decide +kernel

def sigTable (c : Curve) (m : Bytes) : Bytes :=
  padTo c.sigLen (if c == .p256 && m == ex12b then ex13b else [])

/-- As for EdDSA, canonicalization returns short names of the canonical forms (`"ex7"` for
Example 7, `"ex10"` for Example 10) and the SHA-256 table maps them to the hashes of Examples 8
and 11. -/
def vecEnv : EcdsaEnv where
  sha256 b := padTo 32 (if b == utf8 "ex7" then EddsaVectors.ex10b
    else if b == utf8 "ex10" then ex11b else [])
  sha256_len _ := padTo_len 32 _
  sha384 _ := List.replicate 48 0
  sha384_len _ := by simp
  utf8 := utf8
  rdfc c j :=
    if c == .p256 && (j.get? "name") == some (s "Alumni Credential") && (j.get? "proof").isNone then some "ex7"
    else if c == .p256 && (j.get? "cryptosuite") == some (s "ecdsa-rdfc-2019") && (j.get? "@context").isSome &&
      (j.get? "proofValue").isNone then some "ex10"
    else none
  jcs _ := ""
  ecdsaSign c _ m := sigTable c m
  ecdsaSign_len c _ _ := padTo_len _ _
  ecdsaVerify c pk m sig := pk.length == 33 && c == .p256 && m == ex12b && sig == ex13b
  privateKey vm := if vm == vm256 then (ecdsaSecretKey p256Secret).toOption else none
  retrieve vm pp :=
    if vm == vm256 && pp == "assertionMethod" then
      .ok (o [("id", s vm256), ("type", s "Multikey"),
              ("controller", s "did:key:zDnaepBuvsQ8cpsWrVKw8fbpGpvPeNSjVPTWoq6cRqaYzBKVP"),
              ("publicKeyMultibase", s p256Public)])
    else .error .INVALID_VERIFICATION_METHOD

/-- 2.1.1: the keys of Examples 5 and 27 decode to P-256 (33-byte compressed public key,
32-byte secret) and P-384 (49 and 48 bytes) Multikeys. -/
theorem example_keys :
    ((ecdsaPublicKey p256Public).toOption.map (fun ck => (ck.1, ck.2.length))) = some (.p256, 33) ∧
    ((ecdsaSecretKey p256Secret).toOption.map (fun ck => (ck.1, ck.2.length))) = some (.p256, 32) ∧
    ((ecdsaPublicKey p384Public).toOption.map (fun ck => (ck.1, ck.2.length))) = some (.p384, 49) ∧
    ((ecdsaSecretKey p384Secret).toOption.map (fun ck => (ck.1, ck.2.length))) = some (.p384, 48) := by
  decide +kernel

/-- 3.2.4: the P-256 hash data of Example 12 is Example 11 followed by EdDSA Example 10 (the
credential hash), 64 bytes; the P-384 hash data of Example 34 has 96 bytes. -/
theorem hash_data_lengths :
    hex ex11 ++ hex EddsaVectors.ex10 = hex ex12 ∧ (hex ex12).length = 2 * Curve.p256.hashLen ∧
    (hex ex34).length = 2 * Curve.p384.hashLen := by decide +kernel

/-- 3.2.6: signature sizes of Examples 13 (P-256) and 35 (P-384). -/
theorem signature_sizes :
    (hex ex13).length = Curve.p256.sigLen ∧ (hex ex35).length = Curve.p384.sigLen := by
  decide +kernel

/-- 3.1: the three suites are dispatched; the `ecdsa-sd-2023` instance is the one passed in. -/
theorem instantiate_checks :
    (ecdsaInstantiate vecEnv .empty (proofOf ex15)).createProof.isSome = true ∧
    (ecdsaInstantiate vecEnv .empty (o [("type", s "DataIntegrityProof"), ("cryptosuite", s "ecdsa-jcs-2019")])).verifyProof.isSome = true ∧
    (ecdsaInstantiate vecEnv .empty (o [("type", s "DataIntegrityProof"), ("cryptosuite", s "eddsa-rdfc-2022")])).createProof.isSome = false := by
  decide


end EcdsaVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
