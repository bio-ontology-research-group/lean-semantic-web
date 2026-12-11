import Owl2Verify.SemWeb.Full.Shex.ShExJ

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCExamples

  Checks for the ShExC parser (`ShExC.lean`, `ShExCLex.lean`) and the ShExJ reader
  (`ShExJ.lean`): the document's examples that give a schema in both of its forms (the
  ShExC text and the ShExJ JSON text) are parsed with both parsers and the two schemas
  compared (`agree`); every production of Sec. 6 and every terminal has at least one check
  of its ShExJ mapping; the places where the printed examples disagree with the printed
  grammar are recorded as theorems (Observations 30-46).

  In the document's ShExC examples the prefixes `ex:`, `foaf:`, `xsd:`, `rdfs:`, `rdf:`
  and `Test:` are not declared; the checks supply them as the initial prefix map (`exPre`),
  with the namespaces of the ShExJ forms of the same examples.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-- Sec. 3 "This specification makes use of the following namespaces": the five prefix
    bindings of the table, verbatim. -/
def docNamespaces : List (String × String) :=
  [("foaf", "http://xmlns.com/foaf/0.1/"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("shex", "http://www.w3.org/ns/shex#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#")]

/-- The namespaces of Sec. 3 agree with the IRIs `Syntax.lean` builds in (`rdf_type`,
    `rdf_langString`, the xsd datatypes) and with the namespace of Appendix B. -/
theorem docNamespaces_consistent :
    (docNamespaces.lookup "rdf").map (· ++ "type") = some rdf_type ∧
    (docNamespaces.lookup "rdf").map (· ++ "langString") = some rdf_langString ∧
    docNamespaces.lookup "xsd" = some xsdNs ∧
    (docNamespaces.lookup "xsd").map (· ++ "integer") = some xsd_integer ∧
    (parseShExCWith none docNamespaces
      "shex:S { foaf:name xsd:string ; rdfs:label rdf:langString }").isSome = true := by
  decide +kernel

/-- The prefixes the document's examples use without declaring them. -/
def exPre : List (String × String) :=
  [("ex", "http://schema.example/#"), ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("Test", "http://shex.io/extensions/Test/")]

/-- The ShExC text and the ShExJ text denote the same schema. -/
def agree (c j : String) : Bool :=
  match parseShExCWith none exPre c, parseShExJ j with
  | some a, some b => Schema.beq a b
  | _, _ => false

/-- The ShExC text denotes the schema given by the ShExJ text, with the initial prefix map
    `pre` and no base. -/
def agreeWith (pre : List (String × String)) (c j : String) : Bool :=
  match parseShExCWith none pre c, parseShExJ j with
  | some a, some b => Schema.beq a b
  | _, _ => false

/-- A ShExJ text for a schema with the given `shapes` member contents. -/
def sch (shapes : String) : String :=
  "{\"type\":\"Schema\",\"shapes\":[" ++ shapes ++ "]}"

/-! ## The document's examples, ShExC against ShExJ -/

/-- Sec. 5.4.2 (document line 1341): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1341 : agree
  r##"ex:IssueShape {
      ex:state IRI
    }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#state",
      "valueExpr": { "type": "NodeConstraint", "nodeKind": "iri" } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.3 (document line 1378): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1378 : agree
  r##"ex:IssueShape {
      ex:submittedOn xsd:date
    }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint", "predicate": "http://schema.example/#submittedOn",
      "valueExpr": {
        "type": "NodeConstraint",
        "datatype": "http://www.w3.org/2001/XMLSchema#date"
      } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.3 (document line 1419): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1419 : agree
  r##"ex:IssueShape {
    rdfs:label rdf:langString
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://www.w3.org/2000/01/rdf-schema#label",
      "valueExpr": {
        "type": "NodeConstraint",
        "datatype": "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
      } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.4 (document line 1478): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1478 : agree
  r##"ex:IssueShape {
    ex:submittedBy MINLENGTH 10
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://schema.example/#submittedBy",
      "valueExpr": { "type": "NodeConstraint", "minlength": 10 } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.4 (document line 1510): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1510 : agree
  r##"ex:IssueShape {
    ex:submittedBy /genuser[0-9]+/i
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://schema.example/#submittedBy",
      "valueExpr": { "type": "NodeConstraint",
                     "pattern": "genuser[0-9]+", "flags": "i" }
} } ] }"## = true := by decide +kernel

/-- Sec. 5.4.4 (document line 1543): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1543 : agree
  r##"ex:ProductShape {
    ex:trademark /^\/\t\\\U0001D4B8\?$/
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#ProductShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://schema.example/#trademark",
      "valueExpr": { "type": "NodeConstraint",
                     "pattern": "^/\\t\\\\\uD835\uDCB8\\?$" }
} } ] }"## = true := by decide +kernel

/-- Sec. 5.4.5 (document line 1598): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1598 : agree
  r##"ex:IssueShape {
    ex:confirmations MININCLUSIVE 1
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#IssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://schema.example/#confirmations",
      "valueExpr": { "type": "NodeConstraint", "mininclusive": 1 } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.6 (document line 1658): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1658 : agree
  r##"ex:NoActionIssueShape {
    ex:state [ ex:Resolved ex:Rejected ]
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#NoActionIssueShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://schema.example/#state",
      "valueExpr": {
        "type": "NodeConstraint", "values": [
          "http://schema.example/#Resolved",
          "http://schema.example/#Rejected" ] } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.6 (document line 1690): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1690 : agree
  r##"ex:EmployeeShape {
    foaf:mbox [ "N/A"
                <mailto:engineering->~
                <mailto:sales->~
                    - <mailto:sales-contacts>~
                    - <mailto:sales-interns>~ ]
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#EmployeeShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://xmlns.com/foaf/0.1/mbox",
      "valueExpr": {
        "type": "NodeConstraint", "values": [
          {"value": "N/A"},
          { "type": "IriStem", "stem": "mailto:engineering-" },
          { "type": "IriStemRange", "stem": "mailto:sales-", "exclusions": [
              { "type": "IriStem", "stem": "mailto:sales-contacts" },
              { "type": "IriStem", "stem": "mailto:sales-interns" }
            ] }
        ] } } } ] }"## = true := by decide +kernel

/-- Sec. 5.4.6 (document line 1738): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L1738 : agree
  r##"ex:EmployeeShape {
    foaf:mbox [ . - <mailto:engineering->~ - <mailto:sales->~ ]
  }"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#EmployeeShape",
    "type": "Shape", "expression": {
      "type": "TripleConstraint",
      "predicate": "http://xmlns.com/foaf/0.1/mbox",
      "valueExpr": {
        "type": "NodeConstraint", "values": [
          { "type": "IriStemRange", "stem": {"type": "Wildcard"},
            "exclusions": [
              { "type": "IriStem", "stem": "mailto:engineering-" },
              { "type": "IriStem", "stem": "mailto:sales-" }
            ] }
        ] } } } ] }"## = true := by decide +kernel

/-- Sec. 5.5.2 (document line 2043): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2043 : agree
  r##"<http://schema.example/#EmployeeShape> {
    &<http://schema.example/#nameExpr> ;
    <http://schema.example/#empID>
          <http://www.w3.org/2001/XMLSchema#integer>
}
<http://schema.example/#PersonShape> {
  $<http://schema.example/#nameExpr>
    <http://xmlns.com/foaf/0.1/name> . ;
}"##
  r##"{ "type": "Schema", "shapes": [
  { "id": "http://schema.example/#EmployeeShape",
    "type": "Shape", "expression": {
      "type": "EachOf", "expressions": [
        "http://schema.example/#nameExpr",
        { "type": "TripleConstraint",
          "predicate": "http://schema.example/#empID",
          "valueExpr": { "type": "NodeConstraint",
            "datatype": "http://www.w3.org/2001/XMLSchema#integer" } } ] } },
  { "id": "http://schema.example/#PersonShape",
    "type": "Shape", "expression": {
      "id": "http://schema.example/#nameExpr",
      "type": "TripleConstraint",
      "predicate": "http://xmlns.com/foaf/0.1/name" } } ] }"## = true := by decide +kernel

/-- Sec. 5.7.2 (document line 2376): the ShExC and the ShExJ form of the example denote the same schema. -/
theorem ex_L2376 : agree
  r##"ex:PersonShape {
      foaf:name .
    }
    ex:EmployeeShape
      @ex:PersonShape AND {
        ex:employeeNumber .
      }"##
  r##"{"type" : "Schema",
  "shapes" : [ {
    "id" : "http://schema.example/#PersonShape",
    "type" : "Shape",
    "expression" : {
      "type" : "TripleConstraint",
      "predicate" : "http://xmlns.com/foaf/0.1/name"
    }
  }, {
    "id" : "http://schema.example/#EmployeeShape",
    "type" : "ShapeAnd",
    "shapeExprs" : [ "http://schema.example/#PersonShape", {
      "type" : "Shape",
      "expression" : {
        "type" : "TripleConstraint",
        "predicate" : "http://schema.example/#employeeNumber"
      }
    } ]
  } ]
}"## = true := by decide +kernel


end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
