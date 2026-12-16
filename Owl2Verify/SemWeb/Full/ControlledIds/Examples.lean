import Owl2Verify.SemWeb.Full.ControlledIds.ExampleData
/-!
# Controlled Identifiers v1.0: checks against the document's examples

* Multikey values: every Multikey of the examples decodes to the key type its example names,
  with the prefix and length of the 2.2.2 table; one value round-trips through 3.2 and 3.1.
* 3.1 with the `u` row is not RFC 4648 base64url (RFC 4648 section 10 test vectors).
* The examples the document calls valid conform (Section 2); constructed variants that break
  a MUST are rejected with the expected violation.
* 3.3 Retrieve Verification Method on Examples 1, 2, 20, 21, 29 and on a cache-poisoning
  attempt; 3.4 Fragment Resolution with both fragment forms.
* 2.2 `expires` / `revoked` on Example 7; 4.2.1 context injection on Example 22.
Expected values come from the document's text (labels of the examples, the table, the
prose around the examples) or from RFC 4648's test vectors.
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds.Ex

open Owl2Verify.SemWeb.Full.ControlledIds

/-! ## Multikey values (2.2.2, 2.4, 3.2) -/

/-- The key type a Multikey string decodes to with the public key table. -/
def keyTypeOf (k : String) : Option KeyType :=
  match checkMultikeyWith publicKeyTable k with
  | .ok (r, _) => some r.keyType
  | .error _ => none

/-- Example 9 "Multikey encoding of a Ed25519 public key". -/
theorem ex9_key_ed25519 : keyTypeOf mk123 = some .ed25519 := by decide +kernel

/-- Example 25 "A P-256 public key encoded as a Multikey" (also Example 15). -/
theorem ex25_key_p256 : keyTypeOf mkP256 = some .p256 := by decide +kernel

/-- Example 26 "A P-384 public key encoded as a Multikey". -/
theorem ex26_key_p384 : keyTypeOf mkP384 = some .p384 := by decide +kernel

/-- Example 27 "An Ed25519 public key encoded as a Multikey". -/
theorem ex27_key_ed25519 : keyTypeOf mkEd25519 = some .ed25519 := by decide +kernel

/-- Example 28 "A BLS12-381 G2 group public key, encoded as a Multikey". -/
theorem ex28_key_bls : keyTypeOf mkBls = some .bls12381g2 := by decide +kernel

/-- Example 30 "An SM2 public key encoded as a Multikey". -/
theorem ex30_key_sm2 : keyTypeOf mkSm2 = some .sm2 := by decide +kernel

/-- The decoded lengths are the table's "resulting 34-byte / 35-byte / 51-byte / 98-byte
value" and the first two bytes its prefixes. -/
theorem multikey_lengths_and_prefixes :
    [mk123, mkP256, mkP384, mkBls, mkSm2].map
      (fun k => (multibaseDecode k).map (fun b => (b.length, b.take 2))) =
    [some (34, [0xed, 0x01]), some (35, [0x80, 0x24]), some (51, [0x81, 0x24]),
     some (98, [0xeb, 0x01]), some (35, [0x86, 0x24])] := by decide +kernel

/-- 3.2 then 3.1 (with the `z` row) gives back the Multikey string. -/
theorem mk123_roundtrip :
    ((multibaseDecode mk123).map (multibaseEncode .z)) = some mk123 := by decide +kernel

theorem mkBls_roundtrip :
    ((multibaseDecode mkBls).map (multibaseEncode .z)) = some mkBls := by decide +kernel

/-- `encodeMultikey` with the Ed25519 row re-encodes the key data of Example 9. -/
theorem ex9_encodeMultikey :
    (match checkMultikeyWith publicKeyTable mk123 with
     | .ok (r, keyData) => some (encodeMultikey r keyData)
     | .error _ => none) = some mk123 := by decide +kernel

/-- 3.1 step 6: leading zero bytes become leading first-alphabet characters. -/
theorem baseEncode_leading_zeroes :
    baseEncode [0, 0, 1] 58 base58BtcAlphabet = "112".toList ∧
    baseDecode "112".toList 58 base58BtcAlphabet = some [0, 0, 1] := by decide +kernel

/-! ## 2.4 / 3.1: the `u` row and RFC 4648 base64url -/

/-- RFC 4648 section 10: BASE64("f") = "Zg==", BASE64("foobar") = "Zm9vYmFy" (no padding in
the url-no-pad variant; these characters are the same in both alphabets).  3.1 Base Encode
with base 64 gives "Bm" for "f" (0x66), so a `u`-header Multibase string produced as 2.4
directs is not base64url; on "foobar" (6 bytes, a multiple of 3, first sextet non-zero)
the two agree.  See Observations. -/
theorem base64_u_not_rfc4648 :
    baseEncode [0x66] 64 base64UrlNoPadAlphabet = "Bm".toList ∧
    baseEncode [0x66] 64 base64UrlNoPadAlphabet ≠ "Zg".toList ∧
    baseEncode [0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72] 64 base64UrlNoPadAlphabet =
      "Zm9vYmFy".toList := by decide +kernel

/-- Decoding the RFC 4648 base64url text "Zg" (which is 0x66) with 3.2 gives a different
byte array. -/
theorem base64_u_decode_differs :
    baseDecode "Zg".toList 64 base64UrlNoPadAlphabet ≠ some [0x66] := by decide +kernel

/-! ## Section 2: conformance of the examples -/

def P : Params := defaultParams

theorem ex1_conforms : conformingCid P ex1 = true := by decide +kernel
theorem ex2_conforms : conformingCid P ex2 = true := by decide +kernel
theorem ex4_conforms : conformingCid P ex4 = true := by decide +kernel
theorem ex5_conforms : conformingCid P ex5 = true := by decide +kernel
theorem ex6_conforms : conformingCid P ex6 = true := by decide +kernel
theorem ex7_conforms : conformingCid P ex7 = true := by decide +kernel
theorem ex12_conforms : conformingCid P ex12 = true := by decide +kernel
theorem ex13_conforms : conformingCid P ex13 = true := by decide +kernel
theorem ex14_conforms : conformingCid P ex14 = true := by decide +kernel
theorem ex15_conforms : conformingCid P ex15 = true := by decide +kernel
theorem ex16_conforms : conformingCid P ex16 = true := by decide +kernel
theorem ex17_conforms : conformingCid P ex17 = true := by decide +kernel
theorem ex20_conforms : conformingCid P ex20 = true := by decide +kernel
theorem ex21_conforms : conformingCid P ex21 = true := by decide +kernel
theorem ex22_conforms : conformingCid P ex22 = true := by decide +kernel
theorem ex29_conforms : conformingCid P ex29 = true := by decide +kernel
theorem ex35_conforms : conformingCid P ex35 = true := by decide +kernel

/-- The verification methods of Examples 9, 10, 25 to 28, 30 to 34 conform. -/
theorem vm_examples_conform :
    [ex9, ex10, ex25, ex26, ex27, ex30, ex31, ex32, ex33, ex34].all (conformingVm P) = true := by
  decide +kernel

theorem ex28_vm_conforms : conformingVm P ex28 = true := by decide +kernel

/-- Example 11 (a secret key) is a conforming method only in a document that is not public
(2.2.3 secretKeyJwk "MUST NOT be used if the data structure containing it is public"). -/
theorem ex11_secret :
    checkVm P ex11 = [.secretKeyJwkPublic "https://controller.example/123456789abcdefghi#key-1"] ∧
    conformingVm { P with isPublic := false } ex11 = true := by decide +kernel

/-- Example 6 has a service without `id`: it conforms under "The id property is OPTIONAL"
and not under "Each service map MUST contain id" (see Observations). -/
theorem ex6_service_id_readings :
    checkDocumentWith P true (VerificationRelationship.defined.map (·.name)) ex6 =
      [.serviceMissingId 0] := by decide +kernel

/-! ## Section 2: rejected variants -/

/-- 2.1.1: no `id`. -/
theorem no_id_rejected :
    checkDocument P (o [("authentication", a [s "https://x.example#k"])]) = [.missingId] := by
  decide

/-- 2.2.1: `publicKeyJwk` and `publicKeyMultibase` together ("is prohibited"). -/
def bothMaterials : Value :=
  o [("id", s "https://controller.example#k"), ("type", s "JsonWebKey"),
     ("controller", s "https://controller.example"), ("publicKeyJwk", jwk20240828),
     ("publicKeyMultibase", s mk123)]

theorem both_materials_rejected :
    checkVm P bothMaterials = [.vmMultipleMaterial "https://controller.example#k"] := by
  decide +kernel

/-- 2.2.3: a private member `d` in `publicKeyJwk`. -/
theorem private_member_rejected :
    checkVm P (jwkVm (o [("kty", s "OKP"), ("crv", s "Ed25519"), ("x", s "abc"), ("d", s "def")])) =
      [.jwkPrivateMember "https://jsonwebkey.example/issuer/123#key-0" "d"] := by decide

/-- 2.2.2: a `u`-header (not base-58-btc) or an unknown header in `publicKeyMultibase`. -/
theorem bad_multikey_rejected :
    checkVm P (mkVm false "uAAAA") =
      [.multikeyBad "https://multikey.example/issuer/123#key-0" "publicKeyMultibase"] ∧
    checkVm P (mkVm false "z111") =
      [.multikeyBad "https://multikey.example/issuer/123#key-0" "publicKeyMultibase"] := by
  decide +kernel

/-- 2.3.x: an empty relationship ("a set of one or more"); 2.2: an unknown method type. -/
theorem empty_relationship_and_unknown_type :
    checkDocument P (o [("id", s "https://x.example"), ("keyAgreement", a [])]) =
      [.relationshipNotSet "keyAgreement"] ∧
    checkVm P (o [("id", s "https://x.example#k"), ("type", s "Ed25519VerificationKey2020"),
      ("controller", s "https://x.example")]) = [.vmTypeBad "https://x.example#k"] := by decide

/-- 2.1.4: two services with the same id. -/
theorem duplicate_service_rejected :
    checkDocument P (o [("id", s "https://x.example"), ("service", a [
      o [("id", s "https://x.example#s"), ("type", s "T"), ("serviceEndpoint", s "https://e.example")],
      o [("id", s "https://x.example#s"), ("type", s "U"), ("serviceEndpoint", s "https://f.example")]])]) =
      [.duplicateServiceId "https://x.example#s"] := by decide

/-- A conforming processor rejects a non-conforming document. -/
theorem refProcessor_rejects_no_id :
    ∃ e, (refProcessor P).consume (o [("authentication", a [s "https://x.example#k"])]) = .error e :=
  refProcessor_conforming P _ (by decide)

/-! ## SHOULD-level warnings -/

/-- Example 10 follows the JWK advice; Example 31 has no `alg`; the `kid` of Example 13's
embedded JWK (a thumbprint, as RECOMMENDED) is not part of the method's id. -/
theorem jwk_warnings :
    vmWarnings ex10 = [] ∧
    vmWarnings ex31 = [.jwkNoAlg "https://jsonwebkey.example/issuer/123#key-0"] ∧
    documentWarnings ex13 =
      [.jwkNoAlg "https://controller.example/123456789abcdefghi#keys-2",
       .jwkKidNotInId "https://controller.example/123456789abcdefghi#keys-2"] := by decide

/-! ## 2.2 expires and revoked (Example 7) -/

def epochOf (t : String) : Int := ((parseDateTimeStamp t.toList).map (·.epochSeconds)).getD 0

theorem ex7_expiry :
    vmUsableAt expiringKey (epochOf "2025-11-30T23:59:59Z") = true ∧
    vmUsableAt expiringKey (epochOf "2025-12-01T00:00:00Z") = false ∧
    vmUsableAt revokedKey (epochOf "2024-12-10T15:28:31Z") = true ∧
    vmUsableAt revokedKey (epochOf "2024-12-10T16:28:32+01:00") = false := by decide

/-! ## 3.4 Fragment Resolution and 3.3 Retrieve Verification Method -/

/-- 3.4 on Example 20: with the fragment `#key-456` the method is found (step 3 builds the
method's id); with the bare RFC 3986 fragment `key-456` step 3 builds
`https://controller.example/123key-456` and nothing is found. -/
theorem ex20_fragment_forms :
    (fragmentResolution ex20 "#key-456" == some key456) = true ∧
    (fragmentResolution ex20 "key-456").isNone = true := by decide

/-- 2.3.1 "can only be used to authenticate on behalf of the controlled identifier document's
base identifier". -/
theorem ex20_authenticates :
    authenticatesFor P ex20 "https://controller.example/123" "https://controller.example/123#key-456" = true ∧
    authenticatesFor P ex20 "https://other.example" "https://controller.example/123#key-456" = false ∧
    usableFor P ex20 .keyAgreement "https://controller.example/123"
      "https://controller.example/123#key-456" = false := by decide

/-- A store holding some example documents at their ids, plus an external document for
Example 21 (constructed: it lists `key-789` under `capabilityInvocation`). -/
def external : Value :=
  o [("id", s "https://external.example/xyz"),
     ("verificationMethod", a [o [("id", s "https://external.example/xyz#key-789"),
        ("type", s "Multikey"), ("controller", s "https://external.example/xyz"),
        ("publicKeyMultibase", s mkEd25519)]]),
     ("capabilityInvocation", a [s "#key-789"])]

def store : Store := fun u =>
  if u == "https://controller.example/123" then some ex20
  else if u == "https://controller.example" then some ex1
  else if u == "https://controller.example/101" then some ex2
  else if u == "https://external.example/xyz" then some external
  else none

def DH : Dereferencer := storeDereferencer store .withHash
def DB : Dereferencer := storeDereferencer store .bare

/-- 3.3 on Example 20 with `#` kept: the method is returned for `authentication` and
refused for `assertionMethod`. -/
theorem ex20_retrieve :
    (retrieveVm P DH "https://controller.example/123#key-456" .authentication [] == .ok key456) = true ∧
    (retrieveVm P DH "https://controller.example/123#key-456" .assertionMethod [] ==
      .error .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD) = true := by decide +kernel

/-- 3.3 with the bare fragment handed to 3.4: Example 20, the document's "minimum conformant"
example, fails at step 8 (see Observations). -/
theorem ex20_retrieve_bare :
    (retrieveVm P DB "https://controller.example/123#key-456" .authentication [] ==
      .error .INVALID_VERIFICATION_METHOD) = true := by decide +kernel

/-- 3.3 on Example 1 (embedded method) and Example 2 (relative reference `#key-20240828`). -/
theorem ex1_ex2_retrieve :
    (retrieveVm P DH "https://controller.example#authn-key-123" .authentication [] == .ok authnKey123) = true ∧
    (retrieveVm P DH "https://controller.example/101#key-20240828" .authentication []).toBool = true := by
  decide +kernel

/-- 3.3 step 1: a relative reference is not accepted as `vmIdentifier`. -/
theorem relative_vmIdentifier :
    (retrieveVm P DH "#key-20240828" .authentication [] == .error .INVALID_VERIFICATION_METHOD_URL) = true := by
  decide

/-- Example 21: the external method is retrieved from the external document, which must
itself list it under `capabilityInvocation`. -/
theorem ex21_retrieve :
    (retrieveVm P DH "https://external.example/xyz#key-789" .capabilityInvocation []).toBool = true ∧
    (retrieveVm P DH "https://external.example/xyz#key-789" .authentication [] ==
      .error .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD) = true := by decide +kernel

/-- Example 29: the relationships reference `https://controller.example/123#key-1` etc., but
the methods have ids under `https://multikey.example/issuer/123`; neither identifier can be
retrieved with 3.3 (see Observations). -/
def store29 : Store := fun u => if u == "https://controller.example/123" then some ex29 else none

theorem ex29_retrieve_fails :
    (retrieveVm P (storeDereferencer store29 .withHash) "https://controller.example/123#key-1"
      .authentication [] == .error .INVALID_VERIFICATION_METHOD) = true ∧
    (retrieveVm P (storeDereferencer store29 .withHash) "https://multikey.example/issuer/123#key-1"
      .authentication [] == .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT) = true := by decide +kernel

/-- Cache poisoning (note after 3.3): an attacker's document embeds a method that names the
victim as controller.  Retrieval fails at step 10. -/
def attacker : Value :=
  o [("id", s "https://attacker.example"),
     ("authentication", a [o [("id", s "https://attacker.example#k"), ("type", s "Multikey"),
        ("controller", s "https://victim.example"), ("publicKeyMultibase", s mkEd25519)]])]

theorem cache_poisoning_refused :
    (retrieveVm P (storeDereferencer (fun u => if u == "https://attacker.example" then some attacker
      else none) .withHash) "https://attacker.example#k" .authentication [] ==
      .error .INVALID_VERIFICATION_METHOD) = true := by decide +kernel

/-- 2.1.1 a document served at a URL other than its id is not authoritative. -/
theorem not_authoritative :
    (authoritativeDoc (fun _ => some ex20) "https://controller.example/123" == some ex20) = true ∧
    (authoritativeDoc (fun _ => some ex20) "https://mirror.example/123").isNone = true := by decide

/-- A problem type that starts and ends as 3.5 requires but has extra text between. -/
def junkProblem : ProblemDetails :=
  ⟨"https://w3id.org/security#junk/INVALID_VERIFICATION_METHOD", none, none⟩

/-- 3.5: the problem type of an error; the "starts with ... and ends with" rule also admits
`junkProblem` (see Observations). -/
theorem problem_type :
    (ProcessingError.INVALID_VERIFICATION_METHOD.toProblem none none).type =
      "https://w3id.org/security#INVALID_VERIFICATION_METHOD" ∧
    problemTypeOk junkProblem .INVALID_VERIFICATION_METHOD = true := by decide

/-! ## 4.2.1 context injection (Example 22) -/

theorem ex22_injection :
    ((injectContext (fun _ => []) ex22).get? "@context" == some (s cidContextUrl)) = true ∧
    termsMapped (fun _ => []) (injectContext (fun _ => []) ex22) = true ∧
    termsMapped (fun _ => []) ex1 = true := by decide

/-- A document whose `@context` does not map a term gets the context appended. -/
theorem injection_appends :
    ((injectContext (fun _ => []) (o [("@context", s "https://example.org/other"),
       ("id", s "https://x.example")])).get? "@context" ==
      some (a [s "https://example.org/other", s cidContextUrl])) = true := by decide

/-! ## Advice with delegated registries and hash (2.1.4, 2.3, 2.2.3) -/

/-- Example 6's service type is unregistered under an empty registry and fine under a full one. -/
theorem ex6_registry :
    registryWarnings (fun _ => false) (fun _ => false)
        (VerificationRelationship.defined.map (·.name)) ex6 =
      [.serviceTypeUnregistered "https://social.example/ExampleSocialMediaService"] ∧
    registryWarnings (fun _ => true) (fun _ => false)
        (VerificationRelationship.defined.map (·.name)) ex6 = [] ∧
    registryWarnings (fun _ => true) (fun _ => false) ["authentication", "myRel"]
        (o [("myRel", a [])]) = [.relationshipUnregistered "myRel"] := by decide

/-- 2.2.3 kid advice on Example 10, with a stand-in hash function (no thumbprint can match
an empty digest, so only the fragment advice can be satisfied). -/
theorem ex10_kid_advice :
    (kidAdvice (fun _ => []) ex10).filter (fun w => match w with
      | .jwkKidNotFragment _ => true | _ => false) = [] := by decide +kernel

end Owl2Verify.SemWeb.Full.ControlledIds.Ex
