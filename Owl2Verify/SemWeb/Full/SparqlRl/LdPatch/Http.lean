import Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Http

  LD Patch 4.3.8, the part delegated to RFC 5789: "In the case LD Patch operations fail to be
  applied, Error Handling, Section 2 of [RFC5789] specifies the error codes to be used."  The
  failures of RFC 5789 §2 that depend on the HTTP request and the resource (malformed patch
  document, unsupported patch document, unprocessable request, resource not found, conflicting
  state, precondition failed, ...) are an argument: a function from the patch and the target to the
  status code RFC 5789 prescribes, if any.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.LdPatch

/-- 4.3.8 with the error codes of RFC 5789 §2 as the argument `rfc5789` (`some code` when the
request fails for a reason of that section).  Such a failure leaves the target unchanged (an
RFC 5789 failure applies none of the changes); otherwise the LD Patch behaviour `serve`. -/
def serveWith (rfc5789 : Graph → Patch → Option Nat) (G : Graph) (p : Patch)
    (usedPrefixes : List String) : Nat × Graph :=
  match rfc5789 G p with
  | some c => (c, G)
  | none => serve G p usedPrefixes

/-- "MUST NOT apply any of the changes": whatever the argument `rfc5789` is, a response other
than 200 leaves the graph unchanged. -/
theorem serveWith_atomic (rfc5789 : Graph → Patch → Option Nat) (G : Graph) (p : Patch)
    (u : List String) (h : (serveWith rfc5789 G p u).1 ≠ 200) :
    (serveWith rfc5789 G p u).2 = G := by
  unfold serveWith at *
  cases r : rfc5789 G p with
  | some c => simp
  | none => simp only [r] at h ⊢; exact serve_atomic G p u h

/-- Without an RFC 5789 failure the codes are those of `serve`: 200, 400 or 422; with one, the
code of the argument. -/
theorem serveWith_codes (rfc5789 : Graph → Patch → Option Nat) (G : Graph) (p : Patch)
    (u : List String) :
    (serveWith rfc5789 G p u).1 = 200 ∨ (serveWith rfc5789 G p u).1 = 400 ∨
    (serveWith rfc5789 G p u).1 = 422 ∨ rfc5789 G p = some (serveWith rfc5789 G p u).1 := by
  unfold serveWith
  cases r : rfc5789 G p with
  | some c => simp
  | none =>
    simp only
    rcases serve_codes G p u with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

end Owl2Verify.SemWeb.Full.SparqlRl.LdPatch
