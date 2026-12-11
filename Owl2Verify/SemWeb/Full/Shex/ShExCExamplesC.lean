import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).  The
  document's examples are spread over several small files because the kernel evaluation of
  each check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.9.1 (document line 3195): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3195 : agree
  r##"ex:IssueShape {
      ex:status .
          // rdfs:comment "Represents reported software issues."
          // rdfs:label "software issue"
    }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#IssueShape",
      "type": "Shape", "expression": {
        "type": "TripleConstraint",
        "predicate": "http://schema.example/#status",
        "annotations": [
           { "type": "Annotation",
             "predicate": "http://www.w3.org/2000/01/rdf-schema#comment",
             "object": {"value": "Represents reported software issues."} },
           { "type": "Annotation",
             "predicate": "http://www.w3.org/2000/01/rdf-schema#label",
             "object": {"value": "software issue"} } ] } } ] }"## = true := by decide +kernel

/-- Sec. 5.10.1 (document line 3238): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3238 : agree
  r##"ex:IntConstraint
      xsd:integer"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#IntConstraint",
      "type": "NodeConstraint",
      "datatype": "http://www.w3.org/2001/XMLSchema#integer"
    } ] }"## = true := by decide +kernel

/-- Sec. 5.10.1 (document line 3278): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3278 : agree
  r##"ex:UserShape {
    ex:shoeSize .
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#UserShape",
    "type": "Shape", "expression":
    { "type": "TripleConstraint",
      "predicate": "http://schema.example/#shoeSize"
      } } ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
