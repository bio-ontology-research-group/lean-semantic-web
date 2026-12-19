import LeanSemanticWeb.Specs.XsdDatatypes

/-!
# XSD 1.1 Part 2: defect statements (batch d8, entries NRDFM-28 to NRDFM-35)

Each theorem states a defect of Appendix E of "XML Schema Definition Language (XSD) 1.1 Part 2:
Datatypes" over the transcription of the module `XsdDatatypes`. Helpers defined here (readings of
an unclear passage) are named in the doc comment of the theorem that uses them.
-/

namespace LeanSemanticWeb.Specs.XsdDatatypes.DefectProofs

open LeanSemanticWeb.Specs.XsdDatatypes

/-- NRDFM-29, E.1 ·scientificMap·: the printed algorithm multiplies by
`10 ^ ·unsignedDecimalPtMap·(E)`, where E is a `noDecimalPtNumeral` (production [52]). A signed
exponent such as `-3` (and even an unsigned `3`) is not an `unsignedDecimalPtNumeral` (production
[49], which needs a '.'), so the function cannot be applied to it; applied anyway, the transcribed
·unsignedDecimalPtMap· reads `-3` as `3`, so `1E-3` would denote 1000 instead of 1/1000. Uses only
the module's own definitions (no helper of mine). -/
theorem nrdfm_29_scientificMap_exponent :
    scientificNotationNumeral "1E-3".toList = true ∧
    noDecimalPtNumeral "-3".toList = true ∧
    unsignedDecimalPtNumeral "-3".toList = false ∧
    unsignedDecimalPtNumeral "3".toList = false ∧
    unsignedDecimalPtMap "-3".toList = 3 ∧
    noDecimalMap "-3".toList = -3 ∧
    scientificMap "1E-3".toList = 1 / 1000 := by
  decide +kernel

/-- Reading B of the printed canonical-map expression in E.1 ·unsignedScientificCanonicalMap·,
`·unsignedDecimalPtCanonicalMap·(n / 10^log(n) ·div· 1)`: the `·div· 1` binds to the whole quotient
`n / 10^k` (k the floor of the decimal logarithm), instead of to `log(n)` (reading A, the
module's `unsignedScientificCanonicalMap`). Helper defined here. -/
def unsignedScientificCanonicalMapB (n : Rat) : Str :=
  let k := ilog 10 n
  unsignedDecimalPtCanonicalMap ((div (n / zpow10 k) 1 : Int) : Rat) ++ 'E' :: noDecimalPtCanonicalMap k

/-- NRDFM-30, E.1 ·unsignedScientificCanonicalMap·: the printed expression
"n / 10^log(n) ·div· 1" has two readings. Reading A (the module) gives `1.23E2` for 123; reading B
(the `·div· 1` applied to the quotient) loses the fraction digits and gives `1.0E2`. Reading B
is the helper `unsignedScientificCanonicalMapB`. (The unbound `i` and the index slip in
·lastSignificantDigit· are not stated: they have no counterpart in typed Lean.) -/
theorem nrdfm_30_canonical_precedence :
    unsignedScientificCanonicalMap 123 = "1.23E2".toList ∧
    unsignedScientificCanonicalMapB 123 = "1.0E2".toList ∧
    unsignedScientificCanonicalMap 123 ≠ unsignedScientificCanonicalMapB 123 := by
  decide +kernel

/-- NRDFM-35, E.3.6 ·gMonthCanonicalMap·: the printed text
"'--' & ·monthCanonicalFragmentMap·(gM's ·day·)" (the module's `gMonthCanonicalMapLiteral`) is
undefined on every value that the lexical mapping gives for a gMonth literal, because such a value
has no `day` (the property is absent). The reading with ·month· gives `--11Z`. -/
theorem nrdfm_35_gMonth_canonical_uses_day :
    ((DTKind.gMonth.lexicalMap "--11Z".toList).map gMonthCanonicalMapLiteral = some none) ∧
    ((DTKind.gMonth.lexicalMap "--11Z".toList).map gMonthCanonicalMap = some "--11Z".toList) := by
  decide +kernel

end LeanSemanticWeb.Specs.XsdDatatypes.DefectProofs
