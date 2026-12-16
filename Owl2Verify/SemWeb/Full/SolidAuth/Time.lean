import Owl2Verify.SemWeb.Full.SolidAuth.Oidc

/-!
# Solid-OIDC 8.1: the time claims `iat` and `exp`

"iat: The issued-at claim is the time at which the DPoP-bound OIDC ID Token was issued."
"exp: The expiration claim is the time at which the DPoP-bound OIDC ID Token becomes invalid."
Times are seconds since the epoch (the example uses 1311280970 and 1311281970).
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-- The token was issued at time `n`. -/
def IdToken.issuedAt (t : IdToken) (n : Nat) : Prop := t.iat = some n

/-- The token becomes invalid at time `n`. -/
def IdToken.expiresAt (t : IdToken) (n : Nat) : Prop := t.exp = some n

/-- The token is valid at time `now`: it has been issued (`iat <= now`) and has not yet become
invalid (`now < exp`; at `exp` it "becomes invalid"). -/
def IdToken.validAt (t : IdToken) (now : Nat) : Prop :=
  ∃ i e, t.iat = some i ∧ t.exp = some e ∧ i ≤ now ∧ now < e

/-- A token without `exp` or `iat` is never valid. -/
theorem IdToken.not_validAt_of_exp_none (t : IdToken) (h : t.exp = none) (now : Nat) :
    ¬ t.validAt now := by
  rintro ⟨i, e, _, h2, _⟩; rw [h] at h2; cases h2

/-- The token of the reference OP, issued at `now` with `exp = now + 3600`, is valid exactly
from `now` for 3600 seconds. -/
theorem refOp_validAt (k : Crypto) (registered : List Uri) (proper : Uri → Bool)
    (opUrl : String) (now : Nat) (q : TokenRequest) (t : IdToken)
    (h : refOp k registered proper opUrl now q = some t) (u : Nat) :
    t.validAt u ↔ now ≤ u ∧ u < now + 3600 := by
  unfold refOp at h
  split at h
  · cases h
    simp [IdToken.validAt]
  · cases h

/-- The example of 8.1: `iat` 1311280970, `exp` 1311281970, so valid for 1000 seconds. -/
example : ({ iat := some 1311280970, exp := some 1311281970 } : IdToken).validAt 1311281000 :=
  ⟨1311280970, 1311281970, rfl, rfl, by decide, by decide⟩

example : ¬ ({ iat := some 1311280970, exp := some 1311281970 } : IdToken).validAt 1311281970 := by
  rintro ⟨i, e, h1, h2, _, h4⟩
  simp at h2; omega

end Owl2Verify.SemWeb.Full.SolidAuth
