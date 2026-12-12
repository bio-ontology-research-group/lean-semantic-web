import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectors

/-!
# EdDSA test vectors, part 4: eddsa-jcs-2022 Create and Verify Proof

(Split from `EddsaVectors` so that each file's kernel checks stay within memory: each check runs the base58-btc algorithm of CID 3.1 or 3.2 on a 64-byte signature.)
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EddsaVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- 3.3.1: Create Proof (eddsa-jcs-2022) on Example 30 with the options of Example 33 (without
`@context`, which step 2 copies from the document) gives the proof of Example 39. -/
theorem create_ex39 :
    (match eddsaJcsCreateProof vecEnv ex8 ex33opts with
     | .ok p => Json.eqF 64 p (proofOf ex39)
     | .error _ => false) = true := by decide +kernel

/-- 3.3.2: Verify Proof (eddsa-jcs-2022) accepts Example 39 and returns Example 30. -/
theorem verify_ex39 :
    (eddsaJcsVerifyProof vecEnv ex39).verified = true ∧
    ((eddsaJcsVerifyProof vecEnv ex39).verifiedDocument.map (Json.eqF 64 · ex8)) = some true := by
  decide +kernel


end EddsaVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
