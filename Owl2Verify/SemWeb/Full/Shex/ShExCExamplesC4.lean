import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC4

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).  The
  document's examples are spread over several small files because the kernel evaluation of
  each check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.10.5 (document line 3836): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3836 : agree
  r##"<http://schema.example/#TestResultsShape>
{
                         <http://schema.example/#val>
                         ["a" "b" "c"]+ ;
                         <http://schema.example/#val>
                         ["b" "c" "d"]+
}"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#TestResultsShape",
      "type": "Shape", "expression": {
        "type": "EachOf", "expressions": [
          { "type": "TripleConstraint", "min": 1, "max": -1,
            "predicate": "http://schema.example/#val",
            "valueExpr":
            { "type": "NodeConstraint",
              "values": [ {"value": "a"}, {"value": "b"}, {"value": "c"} ] } },
          { "type": "TripleConstraint", "min": 1, "max": -1,
            "predicate": "http://schema.example/#val",
            "valueExpr":
            { "type": "NodeConstraint",
              "values": [ {"value": "b"}, {"value": "c"}, {"value": "d"} ] } }
        ] } } ] }"## = true := by decide +kernel

/-- Sec. 5.10.4 (document line 3735): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3735 : agree
  r##"ex:IssueShape {
    ex:related
      @ex:IssueShape*
}"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint", "min": 0, "max": -1,
      "predicate": "http://schema.example/#related",
      "valueExpr":
      "http://schema.example/#IssueShape"
    } } ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
