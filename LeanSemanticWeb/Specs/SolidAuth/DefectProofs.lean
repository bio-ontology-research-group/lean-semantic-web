import LeanSemanticWeb.Specs.SolidAuth

/-!
  Defect statements for the Solid authorization module (batch d14).
-/

namespace LeanSemanticWeb.Specs.SolidAuth.DefectProofs
open LeanSemanticWeb.Specs.SolidAuth LeanSemanticWeb.Specs.SolidAuth.AcpEx

/-- A Policy with one `acp:allOf` Matcher (agent Bob) and no `acp:anyOf` Matchers, the shape of
    ACP 4.3.1 "Policy A". Own helper. -/
def policyAllOnly : Policy :=
  ⟨E "policyA", [I V.aclRead], [], [⟨E "matcherB", [(V.agent, E "Bob")]⟩], [], []⟩

/-- SOLID-AUTH-O2, ACP 6.4.2 pseudocode, last line: for a Policy whose only Matcher is an
    `acp:allOf` Matcher that is satisfied, the pseudocode as written
    (`policy.anyOfMatchers === 0`, always false) returns false, while its own comment's reading
    (`.size === 0`) returns true; the two versions of the pseudocode differ on a concrete
    input, and the version as written does not grant the prose example of 4.3.1. -/
theorem solid_auth_o2_pseudocode_last_line :
    isSatisfiedPolicyPC true env0 policyAllOnly [(V.agent, E "Bob")] = false ∧
    isSatisfiedPolicyPC false env0 policyAllOnly [(V.agent, E "Bob")] = true := by
  decide +kernel

end LeanSemanticWeb.Specs.SolidAuth.DefectProofs
