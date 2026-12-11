import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
/-!
# SHOULD-level violations of the model's examples

How many SHOULD clauses each of the 44 examples violates (Example 38 none; creator, created and
motivation recommendations are the most frequent).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

set_option maxHeartbeats 0 in
/-- Number of SHOULD-level clauses each of the 44 examples violates (Examples 1 to 41 are the
model's normative-looking examples; the creator, created and motivation recommendations are the
most frequent). -/
theorem should_counts :
    modelExamples.map (fun e => (shouldOf (checkJson PT e)).length) =
      [5, 5, 7, 6, 5, 4, 6, 4, 7, 6, 3, 5, 5, 6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6,
       0, 5, 7, 7, 8, 8, 6] := by decide +kernel


end Owl2Verify.SemWeb.Full.WebAnnotation
