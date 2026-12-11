import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC5

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).  The
  document's examples are spread over several small files because the kernel evaluation of
  each check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.10.6 (document line 4005): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L4005 : agree
  r##"ex:IssueShape {
  ex:reproducedBy
    @ex:TesterShape;
  ex:reproducedBy
    @ex:ProgrammerShape
}
ex:TesterShape {
  ex:role
    [ex:testingRole]
}
ex:ProgrammerShape {
  ex:department
    [ex:ProgrammingDepartment]
}"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression":
    { "type": "EachOf", "expressions": [
        { "type": "TripleConstraint",
          "predicate": "http://schema.example/#reproducedBy",
          "valueExpr":
          "http://schema.example/#TesterShape" },
        { "type": "TripleConstraint",
          "predicate": "http://schema.example/#reproducedBy",
          "valueExpr":
          "http://schema.example/#ProgrammerShape" }
      ] } },
  { "id": "http://schema.example/#TesterShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint",
      "predicate": "http://schema.example/#role",
      "valueExpr":
      { "type": "NodeConstraint",
        "values": [ "http://schema.example/#testingRole" ] } } },
  { "id": "http://schema.example/#ProgrammerShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint",
      "predicate": "http://schema.example/#department",
      "valueExpr":
      { "type": "NodeConstraint",
        "values": [ "http://schema.example/#ProgrammingDepartment" ] } } }
  ] }"## = true := by decide +kernel

/-- Sec. 5.10.3 (document line 3642): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3642 : agree
  r##"ex:IssueShape
  {
    ex:reproducedBy
     @ex:TesterShape }
ex:TesterShape
 {
    ex:role
     [ex:testingRole] }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint",
      "predicate": "http://schema.example/#reproducedBy",
      "valueExpr":
      "http://schema.example/#TesterShape" } },
  { "id": "http://schema.example/#TesterShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint",
      "predicate": "http://schema.example/#role",
      "valueExpr":
      { "type": "NodeConstraint",
        "values": [ "http://schema.example/#testingRole" ] } } }
  ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
