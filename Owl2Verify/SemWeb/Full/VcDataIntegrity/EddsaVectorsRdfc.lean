import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectors

/-!
# EdDSA test vectors, part 3: eddsa-rdfc-2022 Create and Verify Proof

(Split from `EddsaVectors` so that each file's kernel checks stay within memory: each check runs the base58-btc algorithm of CID 3.1 or 3.2 on a 64-byte signature.)
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EddsaVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- 3.2.1: Create Proof on Example 8 with the options of Example 11 gives the proof of
Example 17. -/
theorem create_ex17 :
    (match eddsaRdfcCreateProof vecEnv ex8 ex11opts with
     | .ok p => Json.eqF 64 p (proofOf ex17)
     | .error _ => false) = true := by decide +kernel

/-- 3.2.2: Verify Proof accepts Example 17 and returns Example 8. -/
theorem verify_ex17 :
    (eddsaRdfcVerifyProof vecEnv ex17).verified = true ∧
    ((eddsaRdfcVerifyProof vecEnv ex17).verifiedDocument.map (Json.eqF 64 · ex8)) = some true := by
  decide +kernel


end EddsaVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
