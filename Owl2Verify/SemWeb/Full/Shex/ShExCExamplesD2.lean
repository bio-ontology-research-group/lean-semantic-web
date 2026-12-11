import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD2

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`): the
  Import examples of Sec. 5.6.  Split into small files because the kernel evaluation of each
  check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.6 Import example 2, schema2, with the closing brace. -/
theorem ex_L2152_s2 : agree
  r##"IMPORT <http://schema.example/schema3>
<http://schema.example/schema1#S2> {
  <http://schema.example/#p2> @<http://schema.example/schema1#S3>
}"##
  r##"{ "type": "Schema",
  "imports": ["http://schema.example/schema3"],
  "shapes": [
  { "id": "http://schema.example/schema1#S2",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p2",
      "valueExpr": "http://schema.example/schema1#S3"
    } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 2, schema3: the printed ShExJ has a trailing comma after `"min": 0` and is not JSON (Observation 46). -/
theorem ex_L2152_s3_json_printed_invalid : parseJson r##"{ "type": "Schema",
  "imports": ["http://schema.example/schema1"],
  "shapes": [
  { "id": "http://schema.example/schema1#S3",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p3",
      "valueExpr": "http://schema.example/schema1#S1", "min": 0,
    } } ] }"## = none := by decide +kernel

/-- Sec. 5.6 Import example 2, schema3, with the trailing comma removed and the closing brace added. -/
theorem ex_L2152_s3 : agree
  r##"IMPORT <http://schema.example/schema1>
<http://schema.example/schema1#S3> {
  <http://schema.example/#p3> @<http://schema.example/schema1#S1>?
}"##
  r##"{ "type": "Schema",
  "imports": ["http://schema.example/schema1"],
  "shapes": [
  { "id": "http://schema.example/schema1#S3",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p3",
      "valueExpr": "http://schema.example/schema1#S1", "min": 0
    } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 3 (document line 2214), schema1. -/
theorem ex_L2214_s1 : agree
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

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
