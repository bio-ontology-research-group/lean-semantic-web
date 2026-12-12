import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaVectors

/-!
# ECDSA test vectors, part 2: Example 14 and ecdsa-rdfc-2019 Create and Verify Proof

(Split from `EcdsaVectors` so that each file's kernel checks stay within memory.)
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EcdsaVectors

open EddsaVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- 3.2.1: Create Proof on Example 6 with the options of Example 9 gives the proof of
Example 15. -/
theorem create_ex15 :
    (match ecdsaRdfcCreateProof vecEnv EddsaVectors.ex8 ex9opts with
     | .ok p => Json.eqF 64 p (proofOf ex15)
     | .error _ => false) = true := by decide +kernel

/-- 3.2.2: Verify Proof accepts Example 15. -/
theorem verify_ex15 : (ecdsaRdfcVerifyProof vecEnv ex15).verified = true := by decide +kernel


end EcdsaVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
