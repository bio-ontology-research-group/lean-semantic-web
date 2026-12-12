import Owl2Verify.SemWeb.Full.VcDataIntegrity.Examples

/-!
# Data Integrity 1.0: checks of Controlled Identifiers 3.3 on the CID examples
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace Examples

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-! ## Controlled identifier examples and 3.3 Retrieve Verification Method -/

def mkVm (id ctrl key : String) : Json :=
  o [("id", s id), ("type", s "Multikey"), ("controller", s ctrl), ("publicKeyMultibase", s key)]

/-- CID Example 20: Minimum conformant controlled identifier document. -/
def cid20 : Json := o [
  ("@context", s "https://www.w3.org/ns/cid/v1"),
  ("id", s "https://controller.example/123"),
  ("verificationMethod", a [mkVm "https://controller.example/123#key-456" "https://controller.example/123"
      "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("authentication", a [s "https://controller.example/123#key-456"])]

/-- CID Example 21: Referencing an external verification method for `capabilityInvocation`. -/
def cid21 : Json := o [
  ("id", s "https://controller.example/123"),
  ("capabilityInvocation", a [s "https://external.example/xyz#key-789"])]

/-- An external document for Example 21 (not in the specification): it defines the method
and lists it under `capabilityInvocation`. -/
def cid21ext : Json := o [
  ("id", s "https://external.example/xyz"),
  ("verificationMethod", a [mkVm "https://external.example/xyz#key-789" "https://external.example/xyz"
      "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("capabilityInvocation", a [s "https://external.example/xyz#key-789"])]

/-- CID Example 22: A controlled identifier document without an @context property. -/
def cid22 : Json := o [
  ("id", s "https://controller.example/101"),
  ("verificationMethod", a [o [
    ("id", s "https://controller.example/101#key-203947"),
    ("type", s "JsonWebKey"),
    ("controller", s "https://controller.example/101"),
    ("publicKeyJwk", o [("kid", s "key-203947"), ("kty", s "EC"), ("crv", s "P-256"),
      ("alg", s "ES256"), ("x", s "f83OJ3D2xF1Bg8vub9tLe1gHMzV76e8Tus9uPHvRVEU"),
      ("y", s "x_FEzRu9m36HLN_tue659LNpXW6pCyStikYjKIWI5a0")])]]),
  ("authentication", a [s "#key-203947"])]

/-- CID Example 4: a document with a `controller` property. -/
def cid4 : Json := o [
  ("@context", s "https://www.w3.org/ns/cid/v1"),
  ("id", s "https://controllerA.example"),
  ("controller", s "https://controllerB.example/abc"),
  ("authentication", a [mkVm "https://controllerA.example#authn-key-123" "https://controllerA.example"
      "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"])]

/-- CID Example 6: a service without `id`. -/
def cid6 : Json := o [
  ("id", s "https://controller.example"),
  ("authentication", a [mkVm "https://controller.example#authn-key-123" "https://controller.example"
      "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"]),
  ("service", a [o [("type", s "https://social.example/ExampleSocialMediaService"),
                    ("serviceEndpoint", s "https://warbler.example/sal674")]])]

def cidEnv : CidEnv :=
  { dereference := fun u _ =>
      if u == "https://controller.example/123" then some cid20
      else if u == "https://external.example/xyz" then some cid21ext
      else if u == "https://controller.example/101" then some cid22
      else none }

theorem cid_examples_conform :
    isConformingCid cidEnv cid20 = true ∧ isConformingCid cidEnv cid21 = true ∧
    isConformingCid cidEnv cid22 = true ∧ isConformingCid cidEnv cid4 = true ∧
    isConformingCid cidEnv cid6 = true := by decide

/-- A secret JWK member in `publicKeyJwk`, a missing `id`, and a duplicate service id are
rejected. -/
theorem cid_violations :
    cidReqs cidEnv (cid22.set "verificationMethod" (a [o [
      ("id", s "https://controller.example/101#k"), ("type", s "JsonWebKey"),
      ("controller", s "https://controller.example/101"),
      ("publicKeyJwk", o [("kty", s "EC"), ("d", s "secret")])]])) = [.vmInvalid] ∧
    cidReqs cidEnv (cid20.del "id") = [.idMissing] ∧
    cidReqs cidEnv (cid6.set "service" (a [
      o [("id", s "https://a.example#s"), ("type", s "T"), ("serviceEndpoint", s "https://e.example")],
      o [("id", s "https://a.example#s"), ("type", s "T"), ("serviceEndpoint", s "https://e.example")]]))
      = [.serviceIdDuplicate] := by decide

/-- 3.3 on Example 20: the key is found for `authentication` and refused for
`assertionMethod`; a non-URL identifier and an unknown document are refused. -/
theorem retrieve_cid20 :
    ((retrieveVerificationMethod cidEnv fragmentResolution "https://controller.example/123#key-456"
        "authentication" .null).toOption.map (fun vm => (vm.get? "id").bind Json.asStr?)) =
      some (some "https://controller.example/123#key-456") ∧
    (match retrieveVerificationMethod cidEnv fragmentResolution "https://controller.example/123#key-456"
        "assertionMethod" .null with
      | .error e => e == .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD | .ok _ => false) = true ∧
    (match retrieveVerificationMethod cidEnv fragmentResolution "not a url" "authentication" .null with
      | .error e => e == .INVALID_VERIFICATION_METHOD_URL | .ok _ => false) = true ∧
    (match retrieveVerificationMethod cidEnv fragmentResolution "https://unknown.example/1#k"
        "authentication" .null with
      | .error e => e == .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT | .ok _ => false) = true := by
  decide

/-- 3.3 on Example 21: the external method is retrieved from the external document. -/
theorem retrieve_cid21_external :
    (retrieveVerificationMethod cidEnv fragmentResolution "https://external.example/xyz#key-789"
        "capabilityInvocation" .null).toOption.isSome = true := by decide

/-- 3.3 on Example 22: the relative reference `#key-203947` under `authentication` is
associated with the method. -/
theorem retrieve_cid22_relative :
    (retrieveVerificationMethod cidEnv fragmentResolution "https://controller.example/101#key-203947"
        "authentication" .null).toOption.isSome = true := by decide

/-- 3.3 step 10: a method whose `controller` is another document is refused even if listed
(the cache-poisoning case of the note after Example 20). -/
theorem retrieve_foreign_controller :
    (match retrieveVerificationMethod
        { cidEnv with dereference := fun _ _ => some (cid20.set "verificationMethod"
            (a [mkVm "https://controller.example/123#key-456" "https://attacker.example"
              "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"])) }
        fragmentResolution "https://controller.example/123#key-456" "authentication" .null with
      | .error e => e == .INVALID_VERIFICATION_METHOD | .ok _ => false) = true := by decide

/-- CID 4.2.1: Example 22 gets the CID context injected. -/
theorem cid22_injection :
    ((cidInjectContext (fun _ => true) cid22).get? "@context").map (Json.eqF 4 · (s cidContextUrl)) =
      some true := by decide

end Examples
end Owl2Verify.SemWeb.Full.VcDataIntegrity
