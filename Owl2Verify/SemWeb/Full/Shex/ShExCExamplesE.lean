import Owl2Verify.SemWeb.Full.Shex.ShExCExamples

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamplesE

  Continuation of `ShExCExamples.lean` (helpers `exPre`, `agree`, `agreeWith`, `sch`).
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 5.10.7 (document line 4166): the printed ShExJ gives the member names `min` and `max` twice in one TripleConstraint, so it is not a ShExJ object (Observation 47). -/
theorem ex_L4166_json_printed_invalid : parseShExJ r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#TestResultsShape",
      "type": "Shape", "expression": {
        "type": "EachOf", "expressions": [
          { "type": "TripleConstraint", "min": 1, "max": -1,
            "predicate": "http://schema.example/#p1",
            "valueExpr":
            { "type": "NodeConstraint",
              "values": [ {"value": "a"}, {"value": "b"} ] } },
          { "type": "TripleConstraint", "min": 1, "max": -1,
            "predicate": "http://schema.example/#p2", "min": 0, "max": 0 }
        ] } } ] }"## = none := by decide +kernel

/-- Sec. 5.10.7 (document line 4166): with the duplicated `min`/`max` of p2 read as the values 0 and 0 (the ShExC says `{0}`), ShExC and ShExJ agree. -/
theorem ex_L4166 : agree
  r##"<http://schema.example/#TestResultsShape>
{
                         <http://schema.example/#p1>
                         ["a" "b"] + ;
                         <http://schema.example/#p2> . {0}
}"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#TestResultsShape",
      "type": "Shape", "expression": {
        "type": "EachOf", "expressions": [
          { "type": "TripleConstraint", "min": 1, "max": -1,
            "predicate": "http://schema.example/#p1",
            "valueExpr":
            { "type": "NodeConstraint",
              "values": [ {"value": "a"}, {"value": "b"} ] } },
          { "type": "TripleConstraint", "min": 0, "max": 0,
            "predicate": "http://schema.example/#p2" }
        ] } } ] }"## = true := by decide +kernel

/-- Sec. 2.2 (document line 861): the circular-reference example; the ShExJ has `"min": 0`
    for `?`, as the mapping of `?` here (Observation 41). -/
theorem ex_L861 : agree
  r##"ex:IssueShape { ex:related @ex:IssueShape ? }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#IssueShape",
      "type": "Shape", "expression": {
        "type": "TripleConstraint", "predicate": "http://schema.example/#related",
        "valueExpr": "http://schema.example/#IssueShape", "min": 0 } } ] }"## = true := by decide +kernel

/-- Sec. 2.2 (document line 873): the nested-shape example. -/
theorem ex_L873 : agree
  r##"ex:IssueShape { ex:submittedBy { ex:name LITERAL } }"##
  r##"{ "type": "Schema", "shapes": [
    { "id": "http://schema.example/#IssueShape",
      "type": "Shape", "expression": {
        "type": "TripleConstraint", "predicate": "http://schema.example/#submittedBy",
        "valueExpr": {
          "type": "Shape", "expression": {
            "type": "TripleConstraint", "predicate": "http://schema.example/#name",
            "valueExpr": {
              "type": "NodeConstraint", "nodeKind": "literal"
            } } } } } ] }"## = true := by decide +kernel

/-! ### The triple expression fragments of Sec. 5.5.2

The printed ShExJ of these fragments uses the type name `TripleExpression` and the member
`shapeExprs` of EachOf, neither of which is in Appendix A (Observation 48); they are checked
here inside a shape with the names of Appendix A. -/

/-- Sec. 5.5.2 (document line 1919): `<foaf:name> . +`, min 1 and max -1. -/
theorem ex_L1919 : agree
  r##"<http://a.example/S> { <http://xmlns.com/foaf/0.1/name> . + }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"TripleConstraint","min":1,"max":-1,"predicate":"http://xmlns.com/foaf/0.1/name"}}"##) = true := by decide +kernel

/-- Sec. 5.5.2 (document line 1933): the EachOf of two triple constraints. -/
theorem ex_L1933 : agree
  r##"<http://a.example/S> { <http://xmlns.com/foaf/0.1/givenName> . ; <http://xmlns.com/foaf/0.1/familyName> . }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://xmlns.com/foaf/0.1/givenName"},{"type":"TripleConstraint","predicate":"http://xmlns.com/foaf/0.1/familyName"}]}}"##) = true := by decide +kernel

/-- Sec. 5.5.2 (document line 1993): a single triple constraint with a trailing `;` is that
    constraint ([41] singleElementGroup). -/
theorem ex_L1993 : agree
  r##"<http://a.example/S> { <http://xmlns.com/foaf/0.1/givenName> . ; }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"TripleConstraint","predicate":"http://xmlns.com/foaf/0.1/givenName"}}"##) = true := by decide +kernel

/-- Sec. 5.5.2 (document line 2012): the inverse triple constraint. -/
theorem ex_L2012 : agree
  r##"<http://a.example/S> { ^<http://purl.org/dc/elements/1.1/author> @<http://schema.example/#IssueShape> }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"TripleConstraint","inverse":true,"predicate":"http://purl.org/dc/elements/1.1/author","valueExpr":"http://schema.example/#IssueShape"}}"##) = true := by decide +kernel

/-- Sec. 5.5.2 (document line 1895): `(te3 ; te4) | <foaf:name> . +` is a OneOf whose first
    alternative is a bracketed EachOf. -/
theorem ex_L1895 : agree
  r##"<http://a.example/S> { ( <http://a.example/p3> . ; <http://a.example/p4> . ) | <http://xmlns.com/foaf/0.1/name> . + }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"OneOf","expressions":[{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a.example/p3"},{"type":"TripleConstraint","predicate":"http://a.example/p4"}]},{"type":"TripleConstraint","min":1,"max":-1,"predicate":"http://xmlns.com/foaf/0.1/name"}]}}"##) = true := by decide +kernel

/-- Sec. 5.5.2 (document line 1843): a bracketed OneOf with a cardinality and semantic actions
    (the printed `(te1 | te2 ...) {2,3} %<SemAct1>% %<SemAct2>%`). -/
theorem ex_L1843 : agree
  r##"<http://a.example/S> { ( <http://a.example/p1> . | <http://a.example/p2> . ) {2,3} %<http://a.example/A1>% %<http://a.example/A2>% }"##
  (sch r##"{"id":"http://a.example/S","type":"Shape","expression":{"type":"OneOf","expressions":[{"type":"TripleConstraint","predicate":"http://a.example/p1"},{"type":"TripleConstraint","predicate":"http://a.example/p2"}],"min":2,"max":3,"semActs":[{"type":"SemAct","name":"http://a.example/A1"},{"type":"SemAct","name":"http://a.example/A2"}]}}"##) = true := by decide +kernel



end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
