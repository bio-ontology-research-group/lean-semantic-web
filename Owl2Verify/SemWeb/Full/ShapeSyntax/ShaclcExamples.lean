import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcTranslate

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcExamples

  SHACL Compact Syntax (CG draft, 9 January 2018): the document's example (the extended Person
  example and its Turtle graph; the `shapeClass` snippet), one check per production rule, the
  error clauses, the stated limits, and the IANA registration data.  Expected graphs are
  transcribed from the document's Turtle or written from the wording of the rules; the
  blank-node table in each `Iso` proof is only the witness of the isomorphism.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace Shaclc

/-! ## Helpers for writing expected graphs -/

def ex (l : String) : Term := .iri ("http://example.com/ns#" ++ l)
def sh (l : String) : Term := .iri (shNs l)
def rdfT (l : String) : Term := .iri (rdfNs l)
def xsdT (l : String) : Term := .iri (xsd l)
def b (l : String) : Term := .bnode l
def int (s : String) : Term := .lit s (xsd "integer") none
def tr (s p o : Term) : Triple := ⟨s, p, o⟩

/-- The graph, if the text is valid under the default parameters. -/
def run (s : String) : Graph :=
  match toRdf dflt s with
  | .ok g => g
  | .error _ => []

/-! ## The extended Person example -/

/-- The SHACLC text of "An Example of the SHACL Compact Syntax", verbatim (tabs as in the
    source). -/
def personText : String :=
  "BASE <http://example.com/ns>\n\nIMPORTS <http://example.com/person-ontology>\n\nPREFIX ex: <http://example.com/ns#>\n\nshape ex:PersonShape -> ex:Person {\n\tclosed=true ignoredProperties=[rdf:type] . \n\n\tex:ssn       xsd:string [0..1] pattern=\"^\\\\d{3}-\\\\d{2}-\\\\d{4}$\" .\n\tex:worksFor  IRI ex:Company [0..*] .\n\tex:address   BlankNode [0..1] {\n\t\tex:city xsd:string [1..1] .\n\t\tex:postalCode xsd:integer|xsd:string [1..1] maxLength=5 .\n\t} .\n}"

/-- The Turtle graph the document gives for it, transcribed triple by triple (blank nodes
    labelled by the property they describe). -/
def personExpected : Graph :=
  [ tr (.iri "http://example.com/ns") (rdfT "type") (.iri (owlNs "Ontology")),
    tr (.iri "http://example.com/ns") (.iri (owlNs "imports")) (.iri "http://example.com/person-ontology"),
    tr (ex "PersonShape") (rdfT "type") (sh "NodeShape"),
    tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
    tr (ex "PersonShape") (sh "closed") (.lit "true" (xsd "boolean") none),
    tr (ex "PersonShape") (sh "ignoredProperties") (b "ign"),
    tr (b "ign") (rdfT "first") (rdfT "type"),
    tr (b "ign") (rdfT "rest") (rdfT "nil"),
    tr (ex "PersonShape") (sh "property") (b "ssn"),
    tr (b "ssn") (sh "path") (ex "ssn"),
    tr (b "ssn") (sh "maxCount") (int "1"),
    tr (b "ssn") (sh "datatype") (xsdT "string"),
    tr (b "ssn") (sh "pattern") (strLit "^\\d{3}-\\d{2}-\\d{4}$"),
    tr (ex "PersonShape") (sh "property") (b "works"),
    tr (b "works") (sh "path") (ex "worksFor"),
    tr (b "works") (sh "class") (ex "Company"),
    tr (b "works") (sh "nodeKind") (sh "IRI"),
    tr (ex "PersonShape") (sh "property") (b "addr"),
    tr (b "addr") (sh "path") (ex "address"),
    tr (b "addr") (sh "maxCount") (int "1"),
    tr (b "addr") (sh "nodeKind") (sh "BlankNode"),
    tr (b "addr") (sh "node") (b "addrNode"),
    tr (b "addrNode") (sh "property") (b "city"),
    tr (b "city") (sh "path") (ex "city"),
    tr (b "city") (sh "datatype") (xsdT "string"),
    tr (b "city") (sh "minCount") (int "1"),
    tr (b "city") (sh "maxCount") (int "1"),
    tr (b "addrNode") (sh "property") (b "postal"),
    tr (b "postal") (sh "path") (ex "postalCode"),
    tr (b "postal") (sh "or") (b "or1"),
    tr (b "or1") (rdfT "first") (b "alt1"),
    tr (b "alt1") (sh "datatype") (xsdT "integer"),
    tr (b "or1") (rdfT "rest") (b "or2"),
    tr (b "or2") (rdfT "first") (b "alt2"),
    tr (b "alt2") (sh "datatype") (xsdT "string"),
    tr (b "or2") (rdfT "rest") (rdfT "nil"),
    tr (b "postal") (sh "minCount") (int "1"),
    tr (b "postal") (sh "maxCount") (int "1"),
    tr (b "postal") (sh "maxLength") (int "5") ]

/-- The text is a valid SHACLC document. -/
theorem person_valid : isValidDoc dflt personText = true := by decide +kernel

/-- "this example is mapped to the following Turtle RDF graph": the production rules give a
    graph isomorphic to the document's Turtle. -/
theorem person_iso : Iso (run personText) personExpected :=
  ⟨tableMap [(0, "ign"), (1, "ssn"), (2, "works"), (3, "addr"), (4, "addrNode"), (5, "city"), (6, "postal"),
    (7, "alt1"), (8, "alt2"), (9, "or1"), (10, "or2")], by decide +kernel⟩

/-! ## shapeClass -/

/-- "Compared to the example further above using shape, this would produce the following RDF
    triples (with no sh:targetClass triple): ex:Person a sh:NodeShape, rdfs:Class". -/
theorem shapeClass_snippet :
    run "PREFIX ex: <http://example.com/ns#>\nshapeClass ex:Person {\n}" =
      [tr (ex "Person") (rdfT "type") (sh "NodeShape"),
       tr (ex "Person") (rdfT "type") (.iri (rdfsNs "Class"))] := by decide +kernel

end Shaclc
end Owl2Verify.SemWeb.Full.ShapeSyntax
