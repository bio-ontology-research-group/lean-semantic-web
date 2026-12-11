import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC3

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).  The
  document's examples are spread over several small files because the kernel evaluation of
  each check needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.10.2 (document line 3411): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3411 : agree
  r##"ex:UserShape
  {
   (              # extra ()s to clarify alignment with ShExJ
    foaf:name
            LITERAL |
    (             # extra ()s to clarify alignment with ShExJ
     foaf:givenName
             LITERAL+ ;
     foaf:familyName
             LITERAL
    )
   )
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#UserShape",
    "type": "Shape", "expression":
     {"type": "OneOf", "expressions": [
        { "type": "TripleConstraint",
          "predicate": "http://xmlns.com/foaf/0.1/name",
          "valueExpr":
            { "type": "NodeConstraint", "nodeKind": "literal" } },
        { "type": "EachOf", "expressions": [
            { "type": "TripleConstraint", "min": 1, "max": -1 ,
              "predicate": "http://xmlns.com/foaf/0.1/givenName",
              "valueExpr":
                { "type": "NodeConstraint", "nodeKind": "literal" } },
            { "type": "TripleConstraint",
              "predicate": "http://xmlns.com/foaf/0.1/familyName",
              "valueExpr":
                { "type": "NodeConstraint", "nodeKind": "literal" } }
        ] }
     ] }
 } ] }"## = true := by decide +kernel

/-- Sec. 5.10.1 (document line 3329): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L3329 : agree
  r##"ex:UserShape EXTRA a {
    a
      [ex:Teacher]
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#UserShape",
    "type": "Shape",
    "extra": ["http://www.w3.org/1999/02/22-rdf-syntax-ns#type"],
    "expression": {
      "type": "TripleConstraint",
      "predicate": "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
      "valueExpr":
      { "type": "NodeConstraint",
        "values": ["http://schema.example/#Teacher"]
      } } } ] }"## = true := by decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
