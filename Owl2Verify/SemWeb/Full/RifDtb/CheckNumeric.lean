import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckNumeric
  Executable checks of numeric functions and predicates (Sec. 4.5): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.5 Numeric functions and predicates (F&O Section 6 examples and corner cases) -/

example : okF "numeric-add" [oi 1, oi 2] (oi 3) = true := by decide +kernel
example : okF "numeric-add" [lx .decimal "1.5", oi 2] (lx .decimal "3.5") = true := by decide +kernel
/-- integer + double is computed in double (type promotion) -/
example : okF "numeric-add" [oi 1, lx .double "1.5"] (lx .double "2.5") = true := by decide +kernel
example : okF "numeric-add" [oi 1, lx .float "1.5"] (lx .float "2.5") = true := by decide +kernel
/-- IEEE: 0.1 + 0.2 = 0.30000000000000004 -/
example : okF "numeric-add" [lx .double "0.1", lx .double "0.2"] (lx .double "0.30000000000000004") = true := by decide +kernel
example : okF "numeric-add" [lx .double "0.1", lx .double "0.2"] (lx .double "0.3") = false := by decide +kernel
example : okF "numeric-subtract" [oi 1, oi 5] (oi (-4)) = true := by decide +kernel
example : okF "numeric-multiply" [oi 6, oi 7] (oi 42) = true := by decide +kernel
example : okF "numeric-divide" [oi 1, oi 4] (lx .decimal "0.25") = true := by decide +kernel
/-- division by zero is outside the domain (FOAR0001) -/
example : unspecF "numeric-divide" [oi 1, oi 0] = true := by decide +kernel
example : unspecF "numeric-mod" [oi 1, oi 0] = true := by decide +kernel
/-- but for xs:double, 1 div 0 = INF (IEEE) -/
example : okF "numeric-divide" [lx .double "1", lx .double "0"] (lx .double "INF") = true := by decide +kernel
example : okF "numeric-integer-divide" [oi 7, oi 2] (oi 3) = true := by decide +kernel
example : okF "numeric-integer-divide" [oi (-7), oi 2] (oi (-3)) = true := by decide +kernel
example : okF "numeric-integer-divide" [lx .double "10", lx .double "3"] (oi 3) = true := by decide +kernel
example : okF "numeric-mod" [oi (-7), oi 2] (oi (-1)) = true := by decide +kernel
example : okF "numeric-mod" [oi 7, oi (-2)] (oi 1) = true := by decide +kernel
example : okF "numeric-mod" [lx .double "10.5", lx .double "3"] (lx .double "1.5") = true := by decide +kernel
/-- overflow of double arithmetic gives INF, not an error -/
example : okF "numeric-multiply" [lx .double "1e300", lx .double "1e300"] (lx .double "INF") = true := by decide +kernel
/-- results needing more than 16 digits are outside the domain (Observation 3) -/
example : unspecF "numeric-multiply" [oi 10000000000, oi 10000000000] = true := by decide +kernel
example : unspecF "numeric-add" [os "a", oi 1] = true := by decide +kernel
example : unspecF "numeric-add" [oi 1] = true := by decide +kernel
example : okP "numeric-equal" [oi 1, lx .decimal "1.0"] true = true := by decide +kernel
example : okP "numeric-equal" [oi 1, lx .double "1"] true = true := by decide +kernel
example : okP "numeric-equal" [lx .double "NaN", lx .double "NaN"] false = true := by decide +kernel
example : okP "numeric-not-equal" [lx .double "NaN", lx .double "NaN"] true = true := by decide +kernel
example : okP "numeric-equal" [lx .double "0", lx .double "-0"] true = true := by decide +kernel
example : okP "numeric-less-than" [oi 1, lx .float "1.5"] true = true := by decide +kernel
example : okP "numeric-greater-than" [lx .double "INF", oi 1] true = true := by decide +kernel
example : okP "numeric-less-than-or-equal" [oi 2, oi 2] true = true := by decide +kernel
example : okP "numeric-greater-than-or-equal" [oi 1, oi 2] false = true := by decide +kernel
example : okP "numeric-less-than-or-equal" [lx .double "NaN", oi 2] false = true := by decide +kernel
example : unspecP "numeric-equal" [oi 1, os "1"] = true := by decide +kernel

/-- `pred:numeric-not-equal` is true exactly when `pred:numeric-equal` is false (Sec. 4.5.2.4). -/
theorem numeric_not_equal_spec (P : Params) (args : List Obj) :
    (numericPred "numeric-not-equal" (· != some .eq)).eval P args =
      ((numericPred "numeric-equal" (· == some .eq)).eval P args).map not := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [numericPred]
  cases h1 : argNum P a <;> cases h2 : argNum P b <;> simp [h1, h2, bne]


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
