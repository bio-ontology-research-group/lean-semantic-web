import LeanSemanticWeb.Specs.OwlProfilesFull.Rules
/-!
  Defect statements for OWL 2 Profiles (batch d13): NPROF-12.
  (NPROF-6, a garbled phrase in prose, is not formalisable.)
-/

namespace LeanSemanticWeb.Specs.OwlProfilesFull.DefectProofs

open LeanSemanticWeb.Specs.OwlProfilesFull

/-- Own helper: the rules in "Tables 3-8" as the proof sketch of 4.3 cites them.  Table 3 is the
expansion `IsList` of `LIST[...]`, which contains no rules, so the cited range holds the rules of
Tables 4 to 8 only. -/
def citedRules : List Rule := table4 ++ table5 ++ table6 ++ table7 ++ table8

/-- NPROF-12, Profiles 4.3 proof sketch: the rules of the OWL RL rule set are exactly those of
Tables 4-9 (78 rules); the range "Tables 3-8" misses the 20 rules of Table 9.  Depends on the own
helper `citedRules` (Table 3 read as containing no rules, since the translation defines it as the
list expansion `IsList`, not as a rule list). -/
theorem nprof_12_tables_3_to_8 :
    rlRules = table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9 ∧
    citedRules.length = 58 ∧ rlRules.length = 78 ∧ table9.length = 20 := by
  decide

end LeanSemanticWeb.Specs.OwlProfilesFull.DefectProofs
