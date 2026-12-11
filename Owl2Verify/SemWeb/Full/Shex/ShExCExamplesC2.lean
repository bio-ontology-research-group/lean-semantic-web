import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC2

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).  The
  document's examples are spread over several small files because the kernel evaluation of
  each check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.7.4 (document line 3063): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3063 : agree
  r##"ex:S EXTRA ex:p {
    ex:p @ex:S
  }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#S",
      "type": "Shape",
      "extra": [ "http://schema.example/#p" ], "expression":
      { "type": "TripleConstraint",
        "predicate": "http://schema.example/#p",
        "valueExpr": "http://schema.example/#S"
} } ] }"## = true := by decide +kernel

/-- Sec. 5.7.4 (document line 3084): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3084 : agree
  r##"ex:S EXTRA ex:p {
      ex:p NOT @ex:S
    }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#S",
      "type": "Shape",
      "extra": [ "http://schema.example/#p" ],
      "expression": {
        "type": "TripleConstraint",
        "predicate": "http://schema.example/#p",
        "valueExpr": {
          "type": "ShapeNot", "shapeExpr": "http://schema.example/#S"
} } } ] }"## = true := by decide +kernel

/-- Sec. 5.8.2 (document line 3141): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3141 : agree
  r##"ex:S1 {
      ex:p1 .+ %Test:{ print(s) %} %Test:{ print(o) %}
    }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#S1",
      "type": "Shape", "expression": {
        "type": "TripleConstraint", "predicate": "http://schema.example/#p1",
        "min": 1, "max": -1,
        "semActs": [
          { "type": "SemAct", "code": " print(s) ",
            "name": "http://shex.io/extensions/Test/" },
          { "type": "SemAct", "code": " print(o) ",
            "name": "http://shex.io/extensions/Test/" } ] } } ] }"## = true := by decide +kernel

/-- Sec. 5.6 Import example 1, schema1 (document line 2105): the printed ShExC of schema1 has no IMPORT line although its ShExJ form has `imports` (Observation 45), so the two forms do not denote the same schema. -/
theorem ex_L2105_s1_printed_differs : agree
  r##"<http://schema.example/#EmployeeShape> {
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
            "datatype": "http://www.w3.org/2001/XMLSchema#integer" } } ] } } ] }"## = false := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
