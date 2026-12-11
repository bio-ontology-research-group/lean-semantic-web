import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`): the
  Import examples of Sec. 5.6.  Split into small files because the kernel evaluation of each
  check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.6 Import example 1, schema1: with the missing `IMPORT <http://schema.example/schema2>` line added, the ShExC and ShExJ forms agree. -/
theorem ex_L2105_s1 : agree
  r##"IMPORT <http://schema.example/schema2>
<http://schema.example/#EmployeeShape> {
    &<http://schema.example/#nameExpr> ;
    <http://schema.example/#empID>
          <http://www.w3.org/2001/XMLSchema#integer>
}"##
  r##"{ "type": "Schema", "imports": ["http://schema.example/schema2"], "shapes": [
  { "id": "http://schema.example/#EmployeeShape",
    "type": "Shape", "expression": {
      "type": "EachOf", "expressions": [
        "http://schema.example/#nameExpr",
        { "type": "TripleConstraint",
          "predicate": "http://schema.example/#empID",
          "valueExpr": { "type": "NodeConstraint",
            "datatype": "http://www.w3.org/2001/XMLSchema#integer" } } ] } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 1, schema2: the printed triple constraint `<http://xmlns.com/foaf/0.1/name> ;` has no value expression, which [45] requires (Observation 45). -/
theorem ex_L2105_s2_printed_invalid : parseShExCWith none exPre r##"<http://schema.example/#PersonShape> {
  $<http://schema.example/#nameExpr>
    <http://xmlns.com/foaf/0.1/name> ;
}"## = none := by decide +kernel

/-- Sec. 5.6 Import example 1, schema2, with the missing `.` added. -/
theorem ex_L2105_s2 : agree
  r##"<http://schema.example/#PersonShape> {
  $<http://schema.example/#nameExpr>
    <http://xmlns.com/foaf/0.1/name> . ;
}"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#PersonShape",
    "type": "Shape", "expression": {
      "id": "http://schema.example/#nameExpr",
      "type": "TripleConstraint",
      "predicate": "http://xmlns.com/foaf/0.1/name" } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 2 (document line 2152): the printed schema1 has `IMPORT <s2> <s3>` (one IMPORT keyword, two IRIs, but [4½] has one IRIREF) and no closing brace (Observation 46). -/
theorem ex_L2152_s1_printed_invalid : parseShExCWith none exPre r##"IMPORT <http://schema.example/schema2> <http://schema.example/schema3>
<http://schema.example/schema1#S1> {
  <http://schema.example/#p1> @<http://schema.example/schema1#S2>"## = none := by decide +kernel

/-- Sec. 5.6 Import example 2, schema1, with one IMPORT per IRI and the closing brace. -/
theorem ex_L2152_s1 : agree
  r##"IMPORT <http://schema.example/schema2> IMPORT <http://schema.example/schema3>
<http://schema.example/schema1#S1> {
  <http://schema.example/#p1> @<http://schema.example/schema1#S2>
}"##
  r##"{ "type": "Schema",
  "imports": ["http://schema.example/schema2", "http://schema.example/schema3"],
  "shapes": [
  { "id": "http://schema.example/schema1#S1",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#p1",
      "valueExpr": "http://schema.example/schema1#S2"
    } } ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
