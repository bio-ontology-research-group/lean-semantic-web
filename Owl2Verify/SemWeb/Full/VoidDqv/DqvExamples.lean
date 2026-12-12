import Owl2Verify.SemWeb.Full.VoidDqv.Dqv

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.DqvExamples
  Every DQV example against domains and ranges (file and document) and against the prose checks
  of `Dqv`, one theorem per example (one theorem for all of them needs more memory than the
  machine grants).  Expected values from reading the examples:
  * the only hard findings are the values of `dqv:expectedDataType`: its range is
    `xsd:anySimpleType` (document 4.2.1 and file), so values must be literals, but every example
    gives a datatype IRI: 2 in 6.1, 1 in 6.3, 3 in 6.8, 2 in 6.9, 1 in 6.10, 4 in 6.13, 9 in 7.4,
    4 in D.1;
  * prose checks (`proseChecks`: dimensions without metric, annotations without
    `dqv:qualityAssessment`, feedback without a second motivation, several categories /
    dimensions, measured resources typed otherwise than dataset or distribution, unknown
    expected datatypes): 6.10 defines `:completenessGain` but puts its metric in `:completeness`
    (1); 7.2 lists four ISO dimensions and 7.3 three Linked Data dimensions without metrics (4
    and 3); `xsd:interger` twice in 6.9; everything else 0.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Dqv

open Owl2Verify.SemWeb.Full.VoidDqv

/-- Is a finding a non-literal value of `dqv:expectedDataType`? -/
def isExpectedDataTypeFinding : Finding → Bool
  | .resourceForDatatype t "xsd:anySimpleType" => t.p == "dqv:expectedDataType"
  | _ => false

/-- Per example: number of hard findings, whether all are of that kind, the prose checks. -/
def exampleSummary (g : Graph) : Nat × Bool × List Nat :=
  let h := hardCheck basicDatatypes dqvAll g
  (h.length, h.all isExpectedDataTypeFinding, proseChecks g)

theorem example_5 : exampleSummary dqvEx_5 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_1a : exampleSummary dqvEx_6_1a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_1b : exampleSummary dqvEx_6_1b = (2, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_3 : exampleSummary dqvEx_6_3 = (1, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_5 : exampleSummary dqvEx_6_5 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_6 : exampleSummary dqvEx_6_6 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_7 : exampleSummary dqvEx_6_7 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_8a : exampleSummary dqvEx_6_8a = (3, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_8b : exampleSummary dqvEx_6_8b = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_8c : exampleSummary dqvEx_6_8c = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_9a : exampleSummary dqvEx_6_9a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_9b : exampleSummary dqvEx_6_9b = (2, true, [0, 0, 0, 0, 0, 2]) := by decide +kernel

theorem example_6_9c : exampleSummary dqvEx_6_9c = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_10a : exampleSummary dqvEx_6_10a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_10b : exampleSummary dqvEx_6_10b = (1, true, [1, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_10c : exampleSummary dqvEx_6_10c = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_10d : exampleSummary dqvEx_6_10d = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_11 : exampleSummary dqvEx_6_11 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_12 : exampleSummary dqvEx_6_12 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_13a : exampleSummary dqvEx_6_13a = (1, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_13b : exampleSummary dqvEx_6_13b = (1, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_13c : exampleSummary dqvEx_6_13c = (1, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_13d : exampleSummary dqvEx_6_13d = (1, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_7_2 : exampleSummary dqvEx_7_2 = (0, true, [4, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_7_3 : exampleSummary dqvEx_7_3 = (0, true, [3, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_7_3_1a : exampleSummary dqvEx_7_3_1a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_7_3_1b : exampleSummary dqvEx_7_3_1b = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_7_4 : exampleSummary dqvEx_7_4 = (9, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_D_1a : exampleSummary dqvEx_D_1a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_D_1b : exampleSummary dqvEx_D_1b = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_D_1c : exampleSummary dqvEx_D_1c = (4, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_D_2a : exampleSummary dqvEx_D_2a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_D_2b : exampleSummary dqvEx_D_2b = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_E_a : exampleSummary dqvEx_E_a = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_E_b : exampleSummary dqvEx_E_b = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_E_c : exampleSummary dqvEx_E_c = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem example_6_2 : exampleSummary dqvEx_6_2 = (0, true, [0, 0, 0, 0, 0, 0]) := by decide +kernel

end Owl2Verify.SemWeb.Full.VoidDqv.Dqv
