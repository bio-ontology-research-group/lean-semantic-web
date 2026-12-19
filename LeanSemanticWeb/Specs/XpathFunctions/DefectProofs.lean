import LeanSemanticWeb.Specs.XpathFunctions.ToString
import LeanSemanticWeb.Specs.XpathFunctions.Numeric
/-!
  Defect statements for XPath Functions and Operators 3.1 (batch d13): XPATH-FUNCTIONS-O1, -O3.
  (XPATH-FUNCTIONS-O12 is the existing `convertTZ_negative_half_hour` and
  `literal_recipe_differences`.)
-/

namespace LeanSemanticWeb.Specs.XpathFunctions.DefectProofs

open LeanSemanticWeb.Specs.XpathFunctions

/-- Own helper: the Note of §4.8.9 as a function: "If $θ is positive or negative zero, the result
is $θ." -/
def cosNoteAtZero (θ : FVal) : FVal := θ

/-- XPATH-FUNCTIONS-O1, §4.8.9 math:cos: for both zeros the Note's result ($θ itself) differs from
the result of the transcribed function, which follows the Rules and the examples (1.0e0).  Depends
on the own helper `cosNoteAtZero` (the Note's sentence). -/
theorem xpath_functions_o1_cos_note :
    some (cosNoteAtZero (.zero false)) ≠ mathCos testNum (some (.zero false)) ∧
    some (cosNoteAtZero (.zero true)) ≠ mathCos testNum (some (.zero true)) ∧
    mathCos testNum (some (.zero true)) = some (.finite 1) := by
  decide +kernel

/-- Own helper: §8.4.10 Rules read literally: "The result is the xs:dayTimeDuration whose length in
seconds is" the quotient of the lengths. -/
def divideByDurationLiteral (a b : Duration) : Duration := ⟨0, a.seconds / b.seconds⟩

/-- XPATH-FUNCTIONS-O3, §8.4.9 and §8.4.10: (a) the §8.4.9 Summary, read literally as "the result of
multiplying", would give for the §8.4.9 example input a value different from the printed
PT17H40M7S that op:divide-dayTimeDuration returns; (b) the §8.4.10 Rules, read literally, give a
dayTimeDuration of length 175991 s for the example, whereas the transcribed function (following
the signature) returns the decimal 175991.0.  Depends on the own helper
`divideByDurationLiteral`. -/
theorem xpath_functions_o3_divide_daytime :
    multiplyDayTimeDuration (du "P1DT2H30M10.5S") (.finite (3/2)) ≠ .ok (du "PT17H40M7S") ∧
    divideDayTimeDuration testNum (du "P1DT2H30M10.5S") (.finite (3/2)) = .ok (du "PT17H40M7S") ∧
    divideByDurationLiteral (du "P2DT53M11S") (du "PT1S") = ⟨0, 175991⟩ ∧
    divideDayTimeDurationByDayTimeDuration testNum (du "P2DT53M11S") (du "PT1S")
      = .ok (.dec 175991) := by
  decide +kernel

end LeanSemanticWeb.Specs.XpathFunctions.DefectProofs
