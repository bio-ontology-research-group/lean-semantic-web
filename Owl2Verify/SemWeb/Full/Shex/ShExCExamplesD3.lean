import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD3

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`): the
  Import examples of Sec. 5.6.  Split into small files because the kernel evaluation of each
  check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.6 Import example 3, schema2 (the ignored start). -/
theorem ex_L2214_s2 : agree
  r##"start=@<http://schema.example/schema1#S2>
<http://schema.example/schema1#S2> {
  <http://schema.example/#p2> .
}"##
  r##"{ "type": "Schema",
  "start": "http://schema.example/schema1#S2",
  "shapes": [
  { "id": "http://schema.example/schema1#S2",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p2"
    } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 4 (document line 2259), schema1. -/
theorem ex_L2259_s1 : agree
  r##"IMPORT <http://schema.example/schema2>
<http://schema.example/schema1#S1> {
  <http://schema.example/#p1> @<http://schema.example/schema1#S2>
}"##
  r##"{ "type": "Schema",
  "imports": ["http://schema.example/schema2"],
  "shapes": [
  { "id": "http://schema.example/schema1#S1",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p1",
      "valueExpr": "http://schema.example/schema1#S2"
    } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 4, schema2: the printed start action `%@<http://schema.example/schema1#A1>%` has a `@` that [60] codeDecl does not allow, and the printed ShExJ has `"type": "semAct"` (Appendix A: SemAct) (Observation 46). -/
theorem ex_L2259_s2_printed_invalid : parseShExCWith none exPre r##"%@<http://schema.example/schema1#A1>%
<http://schema.example/schema1#S1> {
  <http://schema.example/#p1> @<http://schema.example/schema1#S2>
}
<http://schema.example/schema1#S2> {
  <http://schema.example/#p2> @<http://schema.example/schema1#S3>
}"## = none ∧ parseShExJ r##"{ "type": "Schema",
"startActs": [ { "type": "semAct",
                 "name": "http://schema.example/schema1#A1" } ],
  "shapes": [
  { "id": "http://schema.example/schema1#S1",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p1",
      "valueExpr": "http://schema.example/schema1#S2"
    } },
  { "id": "http://schema.example/schema1#S2",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p2",
      "valueExpr": "http://schema.example/schema1#S3"
    } } ] }"## = none := by decide +kernel

/-- Sec. 5.6 Import example 4, schema2, with `%@<...>%` read as `%<...>%` and `"semAct"` as `"SemAct"`. -/
theorem ex_L2259_s2 : agree
  r##"%<http://schema.example/schema1#A1>%
<http://schema.example/schema1#S1> {
  <http://schema.example/#p1> @<http://schema.example/schema1#S2>
}
<http://schema.example/schema1#S2> {
  <http://schema.example/#p2> @<http://schema.example/schema1#S3>
}"##
  r##"{ "type": "Schema",
"startActs": [ { "type": "SemAct",
                 "name": "http://schema.example/schema1#A1" } ],
  "shapes": [
  { "id": "http://schema.example/schema1#S1",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p1",
      "valueExpr": "http://schema.example/schema1#S2"
    } },
  { "id": "http://schema.example/schema1#S2",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p2",
      "valueExpr": "http://schema.example/schema1#S3"
    } } ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
