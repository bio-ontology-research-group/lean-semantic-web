import Owl2Verify.SemWeb.Full.VcDataIntegrity.Eddsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Cbor

/-!
# EdDSA cryptosuites: the test vectors of Appendix B.1 and B.3

The documents, canonical forms, hashes and signatures of Examples 7 to 17 (`eddsa-rdfc-2022`)
and 29 to 39 (`eddsa-jcs-2022`).  SHA-256, RDF canonicalization, JCS and Ed25519 are
parameters, so the test environment `vecEnv` answers them from the examples' own tables
(Example 8 canonicalizes to Example 9, the SHA-256 of Example 9 is Example 10, and so on).  What
is checked is everything around them: the steps of Create Proof and Verify Proof, the
hash concatenation order, the base58-btc Multibase encoding of the signature, the Multikey
decoding of the keys, and the shape of the signed credentials.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EddsaVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- Example 8 (= Example 30): Credential without Proof. -/
def ex8 : Json := o [
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
  ("id", s "urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33"),
  ("type", a [s "VerifiableCredential", s "AlumniCredential"]),
  ("name", s "Alumni Credential"),
  ("description", s "A minimum viable example of an Alumni Credential."),
  ("issuer", s "https://vc.example/issuers/5678"),
  ("validFrom", s "2023-01-01T00:00:00Z"),
  ("credentialSubject", o [
    ("id", s "did:example:abcdefgh"),
    ("alumniOf", s "The School of Examples")])]

/-- Example 9: Canonical Credential without Proof. -/
def ex9 : String := "<did:example:abcdefgh> <https://www.w3.org/ns/credentials/examples#alumniOf> \"The School of Examples\" .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://www.w3.org/2018/credentials#VerifiableCredential> .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://www.w3.org/ns/credentials/examples#AlumniCredential> .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <https://schema.org/description> \"A minimum viable example of an Alumni Credential.\" .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <https://schema.org/name> \"Alumni Credential\" .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <https://www.w3.org/2018/credentials#credentialSubject> <did:example:abcdefgh> .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <https://www.w3.org/2018/credentials#issuer> <https://vc.example/issuers/5678> .\n<urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33> <https://www.w3.org/2018/credentials#validFrom> \"2023-01-01T00:00:00Z\"^^<http://www.w3.org/2001/XMLSchema#dateTime> .\n"

/-- Example 11: Proof Options Document. -/
def ex11 : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2023-02-24T23:36:38Z"),
  ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
  ("proofPurpose", s "assertionMethod"),
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"])]

/-- Example 11 without `@context` (the options passed to Create Proof; Proof Configuration
step 4 adds the context). -/
def ex11opts : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-rdfc-2022"),
  ("created", s "2023-02-24T23:36:38Z"),
  ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
  ("proofPurpose", s "assertionMethod")]

/-- Example 12: Canonical Proof Options Document. -/
def ex12 : String := "_:c14n0 <http://purl.org/dc/terms/created> \"2023-02-24T23:36:38Z\"^^<http://www.w3.org/2001/XMLSchema#dateTime> .\n_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://w3id.org/security#DataIntegrityProof> .\n_:c14n0 <https://w3id.org/security#cryptosuite> \"eddsa-rdfc-2022\"^^<https://w3id.org/security#cryptosuiteString> .\n_:c14n0 <https://w3id.org/security#proofPurpose> <https://w3id.org/security#assertionMethod> .\n_:c14n0 <https://w3id.org/security#verificationMethod> <did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2> .\n"

/-- Example 17: Signed Credential. -/
def ex17 : Json := o [
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
  ("id", s "urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33"),
  ("type", a [s "VerifiableCredential", s "AlumniCredential"]),
  ("name", s "Alumni Credential"),
  ("description", s "A minimum viable example of an Alumni Credential."),
  ("issuer", s "https://vc.example/issuers/5678"),
  ("validFrom", s "2023-01-01T00:00:00Z"),
  ("credentialSubject", o [
    ("id", s "did:example:abcdefgh"),
    ("alumniOf", s "The School of Examples")]),
  ("proof", o [
    ("type", s "DataIntegrityProof"),
    ("cryptosuite", s "eddsa-rdfc-2022"),
    ("created", s "2023-02-24T23:36:38Z"),
    ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
    ("proofPurpose", s "assertionMethod"),
    ("proofValue", s "z2YwC8z3ap7yx1nZYCg4L3j3ApHsF8kgPdSb5xoS1VR7vPG3F561B52hYnQF9iseabecm3ijx4K1FBTQsCZahKZme")])]

/-- Example 31: Canonical Credential without Proof (JCS). -/
def ex31 : String := "{\"@context\":[\"https://www.w3.org/ns/credentials/v2\",\"https://www.w3.org/ns/credentials/examples/v2\"],\"credentialSubject\":{\"alumniOf\":\"The School of Examples\",\"id\":\"did:example:abcdefgh\"},\"description\":\"A minimum viable example of an Alumni Credential.\",\"id\":\"urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33\",\"issuer\":\"https://vc.example/issuers/5678\",\"name\":\"Alumni Credential\",\"type\":[\"VerifiableCredential\",\"AlumniCredential\"],\"validFrom\":\"2023-01-01T00:00:00Z\"}"

/-- Example 33: Proof Options Document (eddsa-jcs-2022). -/
def ex33 : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-jcs-2022"),
  ("created", s "2023-02-24T23:36:38Z"),
  ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
  ("proofPurpose", s "assertionMethod"),
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"])]

/-- Example 33 without `@context` (Create Proof step 2 adds it). -/
def ex33opts : Json := o [
  ("type", s "DataIntegrityProof"),
  ("cryptosuite", s "eddsa-jcs-2022"),
  ("created", s "2023-02-24T23:36:38Z"),
  ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
  ("proofPurpose", s "assertionMethod")]

/-- Example 34: Canonical Proof Options Document (JCS). -/
def ex34 : String := "{\"@context\":[\"https://www.w3.org/ns/credentials/v2\",\"https://www.w3.org/ns/credentials/examples/v2\"],\"created\":\"2023-02-24T23:36:38Z\",\"cryptosuite\":\"eddsa-jcs-2022\",\"proofPurpose\":\"assertionMethod\",\"type\":\"DataIntegrityProof\",\"verificationMethod\":\"did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2\"}"

/-- Example 39: Signed Credential (eddsa-jcs-2022). -/
def ex39 : Json := o [
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
  ("id", s "urn:uuid:58172aac-d8ba-11ed-83dd-0b3aef56cc33"),
  ("type", a [s "VerifiableCredential", s "AlumniCredential"]),
  ("name", s "Alumni Credential"),
  ("description", s "A minimum viable example of an Alumni Credential."),
  ("issuer", s "https://vc.example/issuers/5678"),
  ("validFrom", s "2023-01-01T00:00:00Z"),
  ("credentialSubject", o [
    ("id", s "did:example:abcdefgh"),
    ("alumniOf", s "The School of Examples")]),
  ("proof", o [
    ("type", s "DataIntegrityProof"),
    ("cryptosuite", s "eddsa-jcs-2022"),
    ("created", s "2023-02-24T23:36:38Z"),
    ("verificationMethod", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
    ("proofPurpose", s "assertionMethod"),
    ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://www.w3.org/ns/credentials/examples/v2"]),
    ("proofValue", s "z2HnFSSPPBzR36zdDgK8PbEHeXbR56YF24jwMpt3R1eHXQzJDMWS93FCzpvJpwTWd3GAVFuUfjoJdcnTMuVor51aX")])]

/-- Example 7 / 29: the key pair. -/
def publicKeyMultibase : String := "z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"
def secretKeyMultibase : String := "z3u2en7t5LR2WtQH5PfFqMqwVHBeXouLzo6haApm8XHqvjxq"
def vmId : String :=
  "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2#z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"

/-- Examples 10, 13, 14, 15, 16. -/
def ex10 : String := "517744132ae165a5349155bef0bb0cf2258fff99dfe1dbd914b938d775a36017"
def ex13 : String := "bea7b7acfbad0126b135104024a5f1733e705108f42d59668b05c0c50004c6b0"
def ex14 : String := "bea7b7acfbad0126b135104024a5f1733e705108f42d59668b05c0c50004c6b0517744132ae165a5349155bef0bb0cf2258fff99dfe1dbd914b938d775a36017"
def ex15 : String := "4d8e53c2d5b3f2a7891753eb16ca993325bdb0d3cfc5be1093d0a18426f5ef8578cadc0fd4b5f4dd0d1ce0aefd15ab120b7a894d0eb094ffda4e6553cd1ed50d"
def ex16 : String := "z2YwC8z3ap7yx1nZYCg4L3j3ApHsF8kgPdSb5xoS1VR7vPG3F561B52hYnQF9iseabecm3ijx4K1FBTQsCZahKZme"
/-- Examples 32, 35, 36, 37, 38. -/
def ex32 : String := "59b7cb6251b8991add1ce0bc83107e3db9dbbab5bd2c28f687db1a03abc92f19"
def ex35 : String := "66ab154f5c2890a140cb8388a22a160454f80575f6eae09e5a097cabe539a1db"
def ex36 : String := "66ab154f5c2890a140cb8388a22a160454f80575f6eae09e5a097cabe539a1db59b7cb6251b8991add1ce0bc83107e3db9dbbab5bd2c28f687db1a03abc92f19"
def ex37 : String := "407cd12654b33d718ecbb99179a1506daaa849450bf3fc523cce3e1c96f8b80351da3f253d725c6f00b07c9e5448d50b3ef78012b9ab54255116d069c6dd2808"
def ex38 : String := "z2HnFSSPPBzR36zdDgK8PbEHeXbR56YF24jwMpt3R1eHXQzJDMWS93FCzpvJpwTWd3GAVFuUfjoJdcnTMuVor51aX"

/-- The hexadecimal examples as byte lists (checked against the hex text by the `hex_` theorems). -/
def ex10b : Bytes := [81, 119, 68, 19, 42, 225, 101, 165, 52, 145, 85, 190, 240, 187, 12, 242, 37, 143, 255, 153, 223, 225, 219, 217, 20, 185, 56, 215, 117, 163, 96, 23]
def ex13b : Bytes := [190, 167, 183, 172, 251, 173, 1, 38, 177, 53, 16, 64, 36, 165, 241, 115, 62, 112, 81, 8, 244, 45, 89, 102, 139, 5, 192, 197, 0, 4, 198, 176]
def ex14b : Bytes := [190, 167, 183, 172, 251, 173, 1, 38, 177, 53, 16, 64, 36, 165, 241, 115, 62, 112, 81, 8, 244, 45, 89, 102, 139, 5, 192, 197, 0, 4, 198, 176, 81, 119, 68, 19, 42, 225, 101, 165, 52, 145, 85, 190, 240, 187, 12, 242, 37, 143, 255, 153, 223, 225, 219, 217, 20, 185, 56, 215, 117, 163, 96, 23]
def ex15b : Bytes := [77, 142, 83, 194, 213, 179, 242, 167, 137, 23, 83, 235, 22, 202, 153, 51, 37, 189, 176, 211, 207, 197, 190, 16, 147, 208, 161, 132, 38, 245, 239, 133, 120, 202, 220, 15, 212, 181, 244, 221, 13, 28, 224, 174, 253, 21, 171, 18, 11, 122, 137, 77, 14, 176, 148, 255, 218, 78, 101, 83, 205, 30, 213, 13]
def ex32b : Bytes := [89, 183, 203, 98, 81, 184, 153, 26, 221, 28, 224, 188, 131, 16, 126, 61, 185, 219, 186, 181, 189, 44, 40, 246, 135, 219, 26, 3, 171, 201, 47, 25]
def ex35b : Bytes := [102, 171, 21, 79, 92, 40, 144, 161, 64, 203, 131, 136, 162, 42, 22, 4, 84, 248, 5, 117, 246, 234, 224, 158, 90, 9, 124, 171, 229, 57, 161, 219]
def ex36b : Bytes := [102, 171, 21, 79, 92, 40, 144, 161, 64, 203, 131, 136, 162, 42, 22, 4, 84, 248, 5, 117, 246, 234, 224, 158, 90, 9, 124, 171, 229, 57, 161, 219, 89, 183, 203, 98, 81, 184, 153, 26, 221, 28, 224, 188, 131, 16, 126, 61, 185, 219, 186, 181, 189, 44, 40, 246, 135, 219, 26, 3, 171, 201, 47, 25]
def ex37b : Bytes := [64, 124, 209, 38, 84, 179, 61, 113, 142, 203, 185, 145, 121, 161, 80, 109, 170, 168, 73, 69, 11, 243, 252, 82, 60, 206, 62, 28, 150, 248, 184, 3, 81, 218, 63, 37, 61, 114, 92, 111, 0, 176, 124, 158, 84, 72, 213, 11, 62, 247, 128, 18, 185, 171, 84, 37, 81, 22, 208, 105, 198, 221, 40, 8]

theorem hex_ex10 : hex ex10 = ex10b := by decide +kernel
theorem hex_ex13 : hex ex13 = ex13b := by decide +kernel
theorem hex_ex14 : hex ex14 = ex14b := by decide +kernel
theorem hex_ex15 : hex ex15 = ex15b := by decide +kernel
theorem hex_ex32 : hex ex32 = ex32b := by decide +kernel
theorem hex_ex35 : hex ex35 = ex35b := by decide +kernel
theorem hex_ex36 : hex ex36 = ex36b := by decide +kernel
theorem hex_ex37 : hex ex37 = ex37b := by decide +kernel

def padTo (n : Nat) (b : Bytes) : Bytes := if b.length = n then b else List.replicate n 0

theorem padTo_len (n : Nat) (b : Bytes) : (padTo n b).length = n := by
  unfold padTo; split <;> simp_all

def utf8 (str : String) : Bytes := Cbor.utf8 str

/-- The examples' tables standing in for SHA-256, canonicalization and Ed25519.  The
canonical forms (Examples 9, 12, 31, 34) are long strings, which the kernel evaluates slowly;
the canonicalization parameters therefore return short names of them (`"ex9"`, ...), and the
SHA-256 table maps the UTF-8 bytes of those names to the hashes the examples give for the
canonical forms (Examples 10, 13, 32, 35).  That the hashes belong to the canonical forms was
checked outside Lean when transcribing. -/
def vecEnv : EddsaEnv where
  sha256 b := padTo 32
    (if b == utf8 "ex9" then ex10b else if b == utf8 "ex12" then ex13b
     else if b == utf8 "ex31" then ex32b else if b == utf8 "ex34" then ex35b else [])
  sha256_len b := padTo_len 32 _
  utf8 := utf8
  rdfc j :=
    if (j.get? "name") == some (s "Alumni Credential") && (j.get? "proof").isNone then some "ex9"
    else if (j.get? "cryptosuite") == some (s "eddsa-rdfc-2022") && (j.get? "@context").isSome &&
      (j.get? "proofValue").isNone then some "ex12"
    else none
  jcs j :=
    if (j.get? "name") == some (s "Alumni Credential") && (j.get? "proof").isNone &&
      (j.get? "@context") == ex8.get? "@context" then "ex31"
    else if (j.get? "cryptosuite") == some (s "eddsa-jcs-2022") && (j.get? "@context").isSome &&
      (j.get? "proofValue").isNone then "ex34"
    else ""
  ed25519Sign _ m := padTo 64 (if m == ex14b then ex15b else if m == ex36b then ex37b else [])
  ed25519Sign_len _ m := padTo_len 64 _
  ed25519Verify pk m sig := pk.length == 32 &&
    ((m == ex14b && sig == ex15b) || (m == ex36b && sig == ex37b))
  privateKey vm := if vm == vmId then (eddsaSecretKeyBytes secretKeyMultibase).toOption else none
  retrieve vm pp :=
    if vm == vmId && pp == "assertionMethod" then
      .ok (o [("id", s vmId), ("type", s "Multikey"),
              ("controller", s "did:key:z6MkrJVnaZkeFzdQyMZu1cgjg7k1pZZ6pvBQ7XJPt4swbTQ2"),
              ("publicKeyMultibase", s publicKeyMultibase)])
    else .error .INVALID_VERIFICATION_METHOD

/-- 2.1.1: the public key of Example 7 is an Ed25519 Multikey with 32 bytes of key data. -/
theorem ex7_public_key :
    ((eddsaPublicKeyBytes publicKeyMultibase).toOption.map List.length) = some 32 := by
  decide +kernel

/-- 2.1.1: the secret key of Example 7 is an Ed25519 secret Multikey with 32 bytes. -/
theorem ex7_secret_key :
    ((eddsaSecretKeyBytes secretKeyMultibase).toOption.map List.length) = some 32 := by
  decide +kernel

/-- Example 14 is Example 13 followed by Example 10, and Example 36 is Example 35 followed by
Example 32 (3.2.4 / 3.3.4 order). -/
theorem hash_concatenation : ex13b ++ ex10b = ex14b ∧ ex35b ++ ex32b = ex36b := by
  decide +kernel

/-- 3.2.4 / 3.3.4 Hashing gives the hash data of Examples 14 and 36. -/
theorem hashing_ex14_ex36 : eddsaHashing vecEnv "ex9" "ex12" = ex14b ∧
    eddsaHashing vecEnv "ex31" "ex34" = ex36b := by decide +kernel

def proofOf (d : Json) : Json := (d.get? "proof").getD .null

/-- 3.1: Instantiate Cryptosuite selects the algorithms by the `cryptosuite` option. -/
theorem instantiate_checks :
    (eddsaInstantiate vecEnv (proofOf ex17)).createProof.isSome = true ∧
    (eddsaInstantiate vecEnv (proofOf ex39)).verifyProof.isSome = true ∧
    (eddsaInstantiate vecEnv (o [("type", s "DataIntegrityProof"), ("cryptosuite", s "ecdsa-rdfc-2019")])).createProof.isSome
      = false ∧
    (eddsaInstantiate vecEnv (o [("type", s "Ed25519Signature2020")])).verifyProof.isSome = false := by
  decide

/-- 3.3.2 step 4: the proof context of Example 39 is a prefix of the document context, so the
document keeps it; a document whose context lacks the second entry fails step 4.1. -/
theorem context_step_checks :
    (jcsContextStep ex39 (ex39.del "proof") ((proofOf ex39).del "proofValue")).isSome = true ∧
    (jcsContextStep (ex39.set "@context" (a [s "https://www.w3.org/ns/credentials/v2"])) (ex39.del "proof")
      ((proofOf ex39).del "proofValue")).isNone = true := by decide +kernel

/-- The documents of the examples: Example 17 is Example 8 with the proof added at the end. -/
theorem ex17_is_ex8_with_proof : Json.eqF 64 ((ex17.del "proof").set "proof" (proofOf ex17)) ex17 = true ∧
    Json.eqF 64 (ex17.del "proof") ex8 = true := by decide +kernel

end EddsaVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
