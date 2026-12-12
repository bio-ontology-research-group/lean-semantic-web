import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples
import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleLiteral

/-!
# The examples of RDF 1.2 N-Triples, N-Quads, Turtle and TriG, as checks

Every example of the four documents (except the HTTP messages N-Triples Example 4, N-Quads
Example 4, Turtle Example 9, and the HTML/XHTML embeddings of the non-normative Turtle
Appendix A) is transcribed literally from the saved documents (a script copied the text of each
example's `pre` block from the saved HTML, removing markup, entity escapes and the common
indentation; nothing was retyped).  The expected outcomes come from the documents: an example
followed by "is the same set of triples as" / "expanded" / "is syntactic sugar for" is checked by
graph isomorphism with the expansion the document prints; claims in comments of an example
("prefixed name, e.g., http://one.example/path/subject4") are checked against N-Triples written
from those comments.  All checks run in the kernel (`decide +kernel`).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.Examples

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- N-Triples parse with the test parameters. -/
def nt (d : Text) : Except Err (List Triple) := NTriples.parse testParams d
/-- Turtle parse with the test parameters. -/
def ttl (d : Text) : Except Err (List Triple) := TurtleEval.parseTurtle testParams d
/-- The two parses are isomorphic graphs. -/
def isoE (a b : Except Err (List Triple)) : Bool :=
  match a, b with
  | .ok x, .ok y => isoTriples x y
  | _, _ => false
def isoQ (a b : Except Err (List Quad)) : Bool :=
  match a, b with
  | .ok x, .ok y => isoQuads x y
  | _, _ => false
/-- Number of distinct triples. -/
def size (a : Except Err (List Triple)) : Nat :=
  match a with
  | .ok x => x.eraseDups.length
  | .error _ => 0
def has (a : Except Err (List Triple)) (t : Triple) : Bool :=
  match a with
  | .ok x => x.contains t
  | .error _ => false

/-! ## N-Triples examples -/

/-- NT Example 1, transcribed from the saved document. -/
def ntEx1 : Text := cps! "<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> . # comments here\n# or on a line by themselves\n_:subject1 <http://an.example/predicate1> \"object1\" .\n_:subject2 <http://an.example/predicate2> \"object2\" .\n"

/-- NT Example 2, transcribed from the saved document. -/
def ntEx2 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> .\n"

/-- NT Example 3, transcribed from the saved document. -/
def ntEx3 : Text := cps! "VERSION \"1.2\"\n<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> .\n"

/-- NT Example 5, transcribed from the saved document. -/
def ntEx5 : Text := cps! "VERSION                                                     \"1.2\"\n_:e38  <ex:familyName>                                      \"Smith\" .\n_:anno <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:e38 <http://example.com/jobTitle> \"Designer\" )>> .\n_:anno <http://example.com/accordingTo>                     _:e22 .\n"

/-- NT Example 6, transcribed from the saved document. -/
def ntEx6 : Text := cps! "VERSION     \"1.2\"\n<http://example.org/show/218> <http://www.w3.org/2000/01/rdf-schema#label> \"That Seventies Show\"^^<http://www.w3.org/2001/XMLSchema#string> . # literal with XML Schema string datatype\n<http://example.org/show/218> <http://www.w3.org/2000/01/rdf-schema#label> \"That Seventies Show\" . # same as above\n<http://example.org/show/218> <http://example.org/show/localName> \"That Seventies Show\"@en . # literal with a language tag\n<http://example.org/show/218> <http://example.org/show/localName> \"That Seventies Show\"@en-ltr . # literal with a language tag and an initial text direction\n<http://example.org/show/218> <http://example.org/show/localName> \"Cette Série des Années Septante\"@fr-be .  # literal outside of ASCII range with a region subtag\n<http://example.org/#spiderman> <http://example.org/text> \"This is a multi-line literal with many quotation marks (\"\"\"\"\") and two apostrophes ('').\" .\n<http://en.wikipedia.org/wiki/Helium> <http://example.org/elements/atomicNumber> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> . # xsd:integer\n<http://en.wikipedia.org/wiki/Helium> <http://example.org/elements/specificGravity> \"1.663E-4\"^^<http://www.w3.org/2001/XMLSchema#double> .     # xsd:double\n"

/-- NT Example 7, transcribed from the saved document. -/
def ntEx7 : Text := cps! "_:alice <http://xmlns.com/foaf/0.1/knows> _:bob .\n_:bob   <http://xmlns.com/foaf/0.1/knows> _:alice .\n"

/-! ## N-Quads examples -/

/-- NQ Example 1, transcribed from the saved document. -/
def nqEx1 : Text := cps! "<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> <http://example.org/graph3> . # comments here\n# or on a line by themselves\n_:subject1 <http://an.example/predicate1> \"object1\" <http://example.org/graph1> .\n_:subject2 <http://an.example/predicate2> \"object2\" <http://example.org/graph5> .\n"

/-- NQ Example 2, transcribed from the saved document. -/
def nqEx2 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> <http://example.org/graphs/spiderman> .\n"

/-- NQ Example 3, transcribed from the saved document. -/
def nqEx3 : Text := cps! "VERSION \"1.2\"\n<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> <http://example.org/#graph> .\n"

/-- NQ Example 5, transcribed from the saved document. -/
def nqEx5 : Text := cps! "_:e38  <ex:familyName>                                      \"Smith\" .\n_:anno <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:e38 <http://example.com/jobTitle> \"Designer\" )>> .\n_:anno <http://example.com/accordingTo>                     _:e22 .\n"

/-- NQ Example 6, transcribed from the saved document. -/
def nqEx6 : Text := cps! "_:alice <http://xmlns.com/foaf/0.1/knows> _:bob .\n_:bob   <http://xmlns.com/foaf/0.1/knows> _:alice .\n"

/-! ## Turtle examples -/

/-- TTL Example 1, transcribed from the saved document. -/
def ttlEx1 : Text := cps! "BASE <http://example.org/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>\nPREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX rel: <http://www.perceive.net/schemas/relationship/>\nPREFIX dct: <http://purl.org/dc/terms/>\n\n<#green-goblin>\n  rel:enemyOf <#spiderman> ;\n  a foaf:Person ;    # in the context of the Marvel universe\n  foaf:name \"Green Goblin\" .\n\n<#spiderman>\n  rel:enemyOf <#green-goblin> ;\n  a foaf:Person ;\n  foaf:name \"Spiderman\",\n   \"الرجل العنكبوت\"@ar--rtl {| dct:source <https://www.wikidata.org/> |}.\n"

/-- TTL Example 2, transcribed from the saved document. -/
def ttlEx2 : Text := cps! "<http://example.org/#spiderman>\n  <http://www.perceive.net/schemas/relationship/enemyOf>\n    <http://example.org/#green-goblin> .\n"

/-- TTL Example 3, transcribed from the saved document. -/
def ttlEx3 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> ;\n  <http://xmlns.com/foaf/0.1/name> \"Spiderman\" .\n"

/-- TTL Example 4, transcribed from the saved document. -/
def ttlEx4 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> .\n<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> \"Spiderman\" .\n"

/-- TTL Example 5, transcribed from the saved document. -/
def ttlEx5 : Text := cps! "<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> \"Spiderman\", \"Человек-паук\"@ru .\n"

/-- TTL Example 6, transcribed from the saved document. -/
def ttlEx6 : Text := cps! "<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> \"Spiderman\" .\n<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> \"Человек-паук\"@ru .\n"

/-- TTL Example 7, transcribed from the saved document. -/
def ttlEx7 : Text := cps! "VERSION \"1.2\"\nPREFIX : <http://example.com/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n:a :name \"Alice\" ~ :t {| :statedBy :bob ; :recorded \"2021-07-07\"^^xsd:date |} .\n"

/-- TTL Example 8, transcribed from the saved document. -/
def ttlEx8 : Text := cps! "@version \"1.2\" .\n@prefix : <http://example.com/> .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n:a :name \"Alice\" ~ :t {| :statedBy :bob ; :recorded \"2021-07-07\"^^xsd:date |} .\n"

/-- TTL Example 10, transcribed from the saved document. -/
def ttlEx10 : Text := cps! "PREFIX somePrefix: <http://www.perceive.net/schemas/relationship/>\n\n<http://example.org/#green-goblin> somePrefix:enemyOf <http://example.org/#spiderman> .\n"

/-- TTL Example 11, transcribed from the saved document. -/
def ttlEx11 : Text := cps! "@prefix somePrefix: <http://www.perceive.net/schemas/relationship/> .\n\n<http://example.org/#green-goblin> somePrefix:enemyOf <http://example.org/#spiderman> .\n"

/-- TTL Example 12, transcribed from the saved document. -/
def ttlEx12 : Text := cps! "# A triple with all resolved IRIs\n<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> .\n\n@base <http://one.example/> .\n<subject2> <predicate2> <object2> .     # relative IRI references, e.g., http://one.example/subject2\n\nBASE <http://one.example/>\n<subject2> <predicate2> <object2> .     # relative IRI references, e.g., http://one.example/subject2\n\n@prefix p: <http://two.example/> .\np:subject3 p:predicate3 p:object3 .     # prefixed name, e.g., http://two.example/subject3\n\nPREFIX p: <http://two.example/>\np:subject3 p:predicate3 p:object3 .     # prefixed name, e.g., http://two.example/subject3\n\n@prefix p: <path/> .                    # prefix p: now stands for http://one.example/path/\np:subject4 p:predicate4 p:object4 .     # prefixed name, e.g., http://one.example/path/subject4\n\nPrEfIx : <http://another.example/>       # empty prefix\n:subject5 :predicate5 :object5 .        # prefixed name, e.g., http://another.example/subject5\n\n:subject6 a :subject7 .                 # same as :subject6 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> :subject7 .\n\n<http://伝言.example/?user=أ&channel=R%26D> a :subject8 . # a multi-script subject IRI .\n"

/-- TTL Example 13, transcribed from the saved document. -/
def ttlEx13 : Text := cps! "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n<http://example.org/#green-goblin> foaf:name \"Green Goblin\" .\n\n<http://example.org/#spiderman> foaf:name \"Spiderman\" .\n"

/-- TTL Example 14, transcribed from the saved document. -/
def ttlEx14 : Text := cps! "VERSION \"1.2\"\nPREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>\nPREFIX show: <http://example.org/vocab/show/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\nshow:218 rdfs:label \"That Seventies Show\"^^xsd:string .                # literal with XML Schema string datatype\nshow:218 rdfs:label \"That Seventies Show\"^^<http://www.w3.org/2001/XMLSchema#string> . # same as above\nshow:218 rdfs:label \"That Seventies Show\" .                                            # same again\nshow:218 show:localName \"That Seventies Show\"@en .                     # literal with a language tag\nshow:218 show:localName \"HTML היא שפת סימון.\"@he--rtl .                # literal with a language tag and initial text direction\nshow:218 show:localName \"That Seventies Show\"@en-us--ltr .             # literal with a language tag, region subtag, and initial text direction\nshow:218 show:localName 'Cette Série des Années Soixante-dix'@fr .     # literal delimited by single quote\nshow:218 show:localName \"Cette Série des Années Septante\"@fr-be .      # literal with a region subtag\nshow:218 show:blurb '''This is a multi-line\n                       literal with many quotes (\"\"\"\"\")\n                       and up to two sequential apostrophes ('').''' . # literal with embedded new lines and quotes\n"

/-- TTL Example 15, transcribed from the saved document. -/
def ttlEx15 : Text := cps! "PREFIX : <http://example.org/elements/>\n<http://en.wikipedia.org/wiki/Helium>\n    :atomicNumber 2 ;               # xsd:integer\n    :atomicMass 4.002602 ;          # xsd:decimal\n    :specificGravity 1.663E-4 .     # xsd:double\n"

/-- TTL Example 16, transcribed from the saved document. -/
def ttlEx16 : Text := cps! "PREFIX : <http://example.org/stats/>\n<http://somecountry.example/census2007>\n    :isLandlocked false .           # xsd:boolean\n"

/-- TTL Example 17, transcribed from the saved document. -/
def ttlEx17 : Text := cps! "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n_:alice foaf:knows _:bob .\n_:bob foaf:knows _:alice .\n"

/-- TTL Example 18, transcribed from the saved document. -/
def ttlEx18 : Text := cps! "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n# Someone knows someone else, who has the name \"Bob\".\n[] foaf:knows [ foaf:name \"Bob\" ] .\n"

/-- TTL Example 19, transcribed from the saved document. -/
def ttlEx19 : Text := cps! "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n[ foaf:name \"Alice\" ] foaf:knows [\n    foaf:name \"Bob\" ;\n    foaf:knows [\n        foaf:name \"Eve\" ] ;\n    foaf:mbox <mailto:bob@example.com> ] .\n"

/-- TTL Example 20, transcribed from the saved document. -/
def ttlEx20 : Text := cps! "_:a <http://xmlns.com/foaf/0.1/name> \"Alice\" .\n_:a <http://xmlns.com/foaf/0.1/knows> _:b .\n_:b <http://xmlns.com/foaf/0.1/name> \"Bob\" .\n_:b <http://xmlns.com/foaf/0.1/knows> _:c .\n_:c <http://xmlns.com/foaf/0.1/name> \"Eve\" .\n_:b <http://xmlns.com/foaf/0.1/mbox> <mailto:bob@example.com> .\n"

/-- TTL Example 21, transcribed from the saved document. -/
def ttlEx21 : Text := cps! "PREFIX : <http://example.org/foo/>\n# the object of this triple is the RDF collection blank node\n:subject :predicate ( :a :b :c ) .\n\n# an empty collection value - rdf:nil\n:subject :predicate2 () .\n"

/-- TTL Example 22, transcribed from the saved document. -/
def ttlEx22 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://www.example.org/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n\n_:e38  :familyName                     \"Smith\" .\n_:anno rdf:reifies <<( _:e38 :jobTitle \"Designer\" )>> .\n_:anno :accordingTo                     _:e22 .\n"

/-- TTL Example 23, transcribed from the saved document. -/
def ttlEx23 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://www.example.org/>\n\n:employee38 :familyName \"Smith\" .\n<< :employee38 :jobTitle \"Assistant Designer\" >> :accordingTo :employee22 .\n"

/-- TTL Example 24, transcribed from the saved document. -/
def ttlEx24 : Text := cps! "PREFIX :    <http://www.example.org/>\n\n:employee38 :familyName \"Smith\" .\n<< :employee38 :jobTitle \"Assistant Designer\" ~ _:id >> :accordingTo :employee22 .\n"

/-- TTL Example 25, transcribed from the saved document. -/
def ttlEx25 : Text := cps! "PREFIX :    <http://www.example.org/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n\n:employee38 :familyName \"Smith\" .\n_:id rdf:reifies <<( :employee38 :jobTitle \"Assistant Designer\" )>> .\n_:id :accordingTo :employee22 .\n"

/-- TTL Example 26, transcribed from the saved document. -/
def ttlEx26 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" ~ :t {| :statedBy :bob ; :recorded \"2021-07-07\"^^xsd:date |} .\n"

/-- TTL Example 27, transcribed from the saved document. -/
def ttlEx27 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" .\n<< :alice :name \"Alice\" ~ :t >> :statedBy :bob ;\n                                :recorded \"2021-07-07\"^^xsd:date .\n"

/-- TTL Example 28, transcribed from the saved document. -/
def ttlEx28 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" .\n:t rdf:reifies <<( :alice :name \"Alice\" )>> .\n:t :statedBy :bob .\n:t :recorded \"2021-07-07\"^^xsd:date .\n"

/-- TTL Example 29, transcribed from the saved document. -/
def ttlEx29 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" {| :statedBy :bob ; :recorded \"2021-07-07\"^^xsd:date |} .\n"

/-- TTL Example 30, transcribed from the saved document. -/
def ttlEx30 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" .\n_:b0 rdf:reifies <<( :alice :name \"Alice\" )>> .\n_:b0 :statedBy :bob .\n_:b0 :recorded \"2021-07-07\"^^xsd:date .\n"

/-- TTL Example 31, transcribed from the saved document. -/
def ttlEx31 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\"\n  {| :statedBy :alice ; :recorded \"2017-02-01\"^^xsd:date |}\n  {| :statedBy :bob ; :recorded \"2021-07-07\"^^xsd:date |} .\n"

/-- TTL Example 32, transcribed from the saved document. -/
def ttlEx32 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\n:alice :name \"Alice\" .\n_:b0 rdf:reifies <<( :alice :name \"Alice\" )>> .\n_:b0 :statedBy :alice .\n_:b0 :recorded \"2017-02-01\"^^xsd:date .\n_:b1 rdf:reifies <<( :alice :name \"Alice\" )>> .\n_:b1 :statedBy :bob .\n_:b1 :recorded \"2021-07-07\"^^xsd:date .\n"

/-- TTL Example 33, transcribed from the saved document. -/
def ttlEx33 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n\n:alice :name \"Alice\" ~ :stmt1 ~ :stmt2 .\n"

/-- TTL Example 34, transcribed from the saved document. -/
def ttlEx34 : Text := cps! "VERSION     \"1.2\"\nPREFIX :    <http://example.com/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n\n:alice :name \"Alice\" .\n:stmt1 rdf:reifies <<( :alice :name \"Alice\" )>> .\n:stmt2 rdf:reifies <<( :alice :name \"Alice\" )>> .\n"

/-- TTL Example 35, transcribed from the saved document. -/
def ttlEx35 : Text := cps! "PREFIX dc: <http://purl.org/dc/elements/1.1/>\nPREFIX ex: <http://example.org/stuff/1.0/>\n\n<https://www.w3.org/TR/rdf12-xml/>\n  dc:title \"RDF 1.2 XML Syntax\" ;\n  ex:editor [\n    ex:fullName \"Gregg Kellogg\" ;\n    ex:homePage <https://greggkellogg.net/>\n  ] .\n"

/-- TTL Example 36, transcribed from the saved document. -/
def ttlEx36 : Text := cps! "PREFIX : <http://example.org/stuff/1.0/>\n:a :b ( \"apple\" \"banana\" ) .\n"

/-- TTL Example 37, transcribed from the saved document. -/
def ttlEx37 : Text := cps! "PREFIX : <http://example.org/stuff/1.0/>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n:a :b\n  [ rdf:first \"apple\";\n    rdf:rest [ rdf:first \"banana\";\n               rdf:rest rdf:nil ]\n  ] .\n"

/-- TTL Example 38, transcribed from the saved document. -/
def ttlEx38 : Text := cps! "PREFIX : <http://example.org/stuff/1.0/>\n\n:a :b \"The first line\\nThe second line\\n  more\" .\n\n:a :b \"\"\"The first line\nThe second line\n  more\"\"\" .\n"

/-- TTL Example 39, transcribed from the saved document. -/
def ttlEx39 : Text := cps! "PREFIX : <http://example.org/stuff/1.0/>\n(1 2.0 3E1) :p \"w\" .\n"

/-- TTL Example 40, transcribed from the saved document. -/
def ttlEx40 : Text := cps! "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX : <http://example.org/stuff/1.0/>\n_:b0  rdf:first  1 ;\n      rdf:rest   _:b1 .\n_:b1  rdf:first  2.0 ;\n      rdf:rest   _:b2 .\n_:b2  rdf:first  3E1 ;\n      rdf:rest   rdf:nil .\n_:b0  :p         \"w\" .\n"

/-- TTL Example 41, transcribed from the saved document. -/
def ttlEx41 : Text := cps! "PREFIX : <http://example.org/stuff/1.0/>\n(1 [:p :q] ( 2 ) ) :p2 :q2 .\n"

/-- TTL Example 42, transcribed from the saved document. -/
def ttlEx42 : Text := cps! "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX : <http://example.org/stuff/1.0/>\n_:b0  :p2  :q2 .\n_:b0  rdf:first  1 ;\n      rdf:rest   _:b1 .\n_:b1  rdf:first  _:b2 .\n_:b2  :p         :q .\n_:b1  rdf:rest   _:b3 .\n_:b3  rdf:first  _:b4 .\n_:b4  rdf:first  2 ;\n      rdf:rest   rdf:nil .\n_:b3  rdf:rest   rdf:nil .\n"

/-- TTL Example 43, transcribed from the saved document. -/
def ttlEx43 : Text := cps! "PREFIX ericFoaf: <http://www.w3.org/People/Eric/ericP-foaf.rdf#>\nPREFIX : <http://xmlns.com/foaf/0.1/>\nericFoaf:ericP :givenName \"Eric\" ;\n  :knows <http://norman.walsh.name/knows/who/dan-brickley> ,\n          [ :mbox <mailto:timbl@w3.org> ] ,\n          <http://getopenid.com/amyvdh> .\n"

/-! ## TriG examples -/

/-- TG Example 1, transcribed from the saved document. -/
def tgEx1 : Text := cps! "# This document encodes one graph.\nPREFIX ex: <http://www.example.org/vocabulary#>\nPREFIX : <http://www.example.org/exampleDocument#>\n\n:G1 { :Monica a ex:Person ;\n    ex:name \"Monica Murphy\" ;\n    ex:homepage <http://www.monicamurphy.org> ;\n    ex:email <mailto:monica@monicamurphy.org> ;\n    ex:hasSkill ex:Management ,\n                ex:Programming .\n}\n"

/-- TG Example 2, transcribed from the saved document. -/
def tgEx2 : Text := cps! "# This document contains a default graph and two named graphs.\n\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX dc: <http://purl.org/dc/terms/>\nPREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n# default graph\n{\n  <http://example.org/bob> dc:publisher \"Bob\" .\n  <http://example.org/alice> dc:publisher \"Alice\" .\n}\n\n<http://example.org/bob> {\n   _:a foaf:name \"Bob\" .\n   _:a foaf:mbox <mailto:bob@oldcorp.example.org> .\n   _:a foaf:knows _:b .\n}\n\n<http://example.org/alice> {\n   _:b foaf:name \"Alice\" .\n   _:b foaf:mbox <mailto:alice@work.example.org> .\n}\n"

/-- TG Example 3, transcribed from the saved document. -/
def tgEx3 : Text := cps! "# This document contains a same data as the previous example.\n\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX dc: <http://purl.org/dc/terms/>\nPREFIX foaf: <http://xmlns.com/foaf/0.1/>\n\n# default graph - no {} used.\n<http://example.org/bob> dc:publisher \"Bob\" .\n<http://example.org/alice> dc:publisher \"Alice\" .\n\n# GRAPH keyword to highlight a named graph\n# Abbreviation of triples using ;\nGRAPH <http://example.org/bob>\n{\n   [] foaf:name \"Bob\" ;\n      foaf:mbox <mailto:bob@oldcorp.example.org> ;\n      foaf:knows _:b .\n}\n\nGRAPH <http://example.org/alice>\n{\n    _:b foaf:name \"Alice\" ;\n        foaf:mbox <mailto:alice@work.example.org>\n}\n"

/-! ## Checks: N-Triples and N-Quads -/

/-- N-Triples Examples 1, 2, 3, 5, 7 are conforming N-Triples documents; Example 1 has three
triples, Example 5 three (one with a triple term object), Example 7 two. -/
theorem nt_examples_conform :
    NTriples.conforms testParams ntEx1 = true ∧ size (nt ntEx1) = 3 ∧
    NTriples.conforms testParams ntEx2 = true ∧
    NTriples.conforms testParams ntEx3 = true ∧
    size (nt ntEx5) = 3 ∧ size (nt ntEx7) = 2 := by
  decide +kernel

/-- N-Triples Example 5: the second triple has a triple term as object. -/
theorem nt_ex5_triple_term :
    (match nt ntEx5 with
     | .ok [_, ⟨_, p, .tt (.bnode _) (.iri j) (.lit d _ none none)⟩, _] =>
         p == iri! "http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies" &&
         j == cps! "http://example.com/jobTitle" && d == cps! "Designer"
     | _ => false) = true := by
  decide +kernel

/-- N-Triples Example 6 is not an N-Triples document: its sixth line contains unescaped `"`
inside `STRING_LITERAL_QUOTE` (`"... quotation marks (""""") ..."`), which [16] forbids
(Observation 3).  With the quotes escaped the line conforms. -/
theorem nt_ex6_not_conforming :
    NTriples.conforms testParams ntEx6 = false ∧
    NTriples.conforms testParams (cps! "<http://example.org/#spiderman> <http://example.org/text> \"This is a multi-line literal with many quotation marks (\"\"\"\"\") and two apostrophes ('').\" .\n") = false ∧
    NTriples.conforms testParams (cps! "<http://example.org/#spiderman> <http://example.org/text> \"This is a multi-line literal with many quotation marks (\\\"\\\"\\\"\\\"\\\") and two apostrophes ('').\" .\n") = true := by
  decide +kernel

/-- N-Triples Example 6, line 4 ("literal with a language tag and an initial text direction"):
`@en-ltr` has a single hyphen, so `LANG_DIR` gives the language tag `en-ltr` (a well-formed
BCP 47 tag: language `en`, extlang `ltr`) and no direction; the datatype is `rdf:langString`,
not `rdf:dirLangString` (Observation 4).  `@en--ltr` gives the direction. -/
theorem nt_ex6_en_ltr_is_not_directional :
    (nt (cps! "<http://example.org/show/218> <http://example.org/show/localName> \"That Seventies Show\"@en-ltr .")).toOption
      = some [⟨iri! "http://example.org/show/218", iri! "http://example.org/show/localName",
              .lit (cps! "That Seventies Show") rdfLangString (some (cps! "en-ltr")) none⟩] ∧
    (nt (cps! "<http://example.org/show/218> <http://example.org/show/localName> \"That Seventies Show\"@en--ltr .")).toOption
      = some [⟨iri! "http://example.org/show/218", iri! "http://example.org/show/localName",
              .lit (cps! "That Seventies Show") rdfDirLangString (some (cps! "en")) (some .ltr)⟩] := by
  decide +kernel

/-- N-Triples 1: "When parsed by a Turtle parser, data in the N-Triples format will produce
exactly the same triples as a parser for the N-Triples language" — on the N-Triples
examples. -/
theorem nt_examples_same_in_turtle :
    isoE (nt ntEx1) (ttl ntEx1) = true ∧ isoE (nt ntEx2) (ttl ntEx2) = true ∧
    isoE (nt ntEx3) (ttl ntEx3) = true ∧ isoE (nt ntEx5) (ttl ntEx5) = true ∧
    isoE (nt ntEx7) (ttl ntEx7) = true := by
  decide +kernel

/-- N-Triples 2.2: "In contrast to Turtle, the version declaration is case-sensitive". -/
theorem nt_version_case_sensitive :
    NTriples.conforms testParams (cps! "VERSION \"1.2\"\n") = true ∧
    NTriples.conforms testParams (cps! "version \"1.2\"\n") = false ∧
    TurtleEval.conformsTurtle testParams (cps! "version \"1.2\"\n") = true := by
  decide +kernel

/-- N-Triples 3: the canonical form of Example 5 (single spaces, no `VERSION`, `<<(` followed
by one space, final LF); Example 5 itself is not canonical, its canonical form is. -/
theorem nt_ex5_canonical :
    NTriples.canonicalize testParams false ntEx5 =
      some (cps! "_:e38 <ex:familyName> \"Smith\" .\n_:anno <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:e38 <http://example.com/jobTitle> \"Designer\" )>> .\n_:anno <http://example.com/accordingTo> _:e22 .\n") ∧
    NTriples.isCanonical testParams false ntEx5 = false ∧
    NTriples.isCanonical testParams false
      (cps! "_:e38 <ex:familyName> \"Smith\" .\n_:anno <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:e38 <http://example.com/jobTitle> \"Designer\" )>> .\n_:anno <http://example.com/accordingTo> _:e22 .\n") = true := by
  decide +kernel

/-- N-Triples 3, literal rules: `^^xsd:string` dropped, `ECHAR` for TAB, `UCHAR` with uppercase
hex for U+0007 and DEL, native characters otherwise, language tag lowercased. -/
theorem nt_canonical_literals :
    NTriples.canonicalize testParams false
      (cps! "<http://a/s> <http://a/p> \"x\"^^<http://www.w3.org/2001/XMLSchema#string> .\n<http://a/s> <http://a/p> \"\\u0041\\u0009\\u0007\\u007f\\u00E9\"@EN-us--rtl .") =
      some (cps! "<http://a/s> <http://a/p> \"x\" .\n<http://a/s> <http://a/p> \"A\\t\\u0007\\u007Fé\"@en-us--rtl .\n") := by
  decide +kernel

/-- N-Quads Examples 1, 2, 3, 5, 6 conform; Example 2's quad is in the named graph. -/
theorem nq_examples :
    NTriples.conformsQuads testParams nqEx1 = true ∧ NTriples.conformsQuads testParams nqEx2 = true ∧
    NTriples.conformsQuads testParams nqEx3 = true ∧ NTriples.conformsQuads testParams nqEx5 = true ∧
    NTriples.conformsQuads testParams nqEx6 = true ∧
    (NTriples.parseQuads testParams nqEx2).toOption.map (List.map Quad.g) =
      some [some (iri! "http://example.org/graphs/spiderman")] := by
  decide +kernel

/-- N-Quads: a fourth term is accepted only by the N-Quads grammar. -/
theorem nq_not_nt : NTriples.conforms testParams nqEx2 = false := by decide +kernel

/-! ## Checks: Turtle -/

/-- Turtle Example 1: conforming; nine triples (seven asserted, one reifying triple for the
annotation and the annotation's `dct:source`). -/
theorem ttl_ex1 :
    TurtleEval.conformsTurtle testParams ttlEx1 = true ∧ size (ttl ttlEx1) = 9 := by
  decide +kernel

/-- "These two examples are equivalent": Examples 3/4, 5/6, 10/11 (same triples). -/
theorem ttl_lists_equivalent :
    isoE (ttl ttlEx3) (ttl ttlEx4) = true ∧ isoE (ttl ttlEx5) (ttl ttlEx6) = true ∧
    isoE (ttl ttlEx10) (ttl ttlEx11) = true := by
  decide +kernel

/-- Examples 7 and 8 (the two version announcement forms) give the same triples and announce
"1.2". -/
theorem ttl_version_examples :
    isoE (ttl ttlEx7) (ttl ttlEx8) = true ∧
    TurtleEval.turtleVersions testParams ttlEx7 = some [cps! "1.2"] ∧
    TurtleEval.turtleVersions testParams ttlEx8 = some [cps! "1.2"] := by
  decide +kernel

/-- Example 12 ("Different ways of writing IRIs"): the IRIs given in its comments. -/
def ttlEx12Expected : Text := cps! "<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> .
<http://one.example/subject2> <http://one.example/predicate2> <http://one.example/object2> .
<http://two.example/subject3> <http://two.example/predicate3> <http://two.example/object3> .
<http://one.example/path/subject4> <http://one.example/path/predicate4> <http://one.example/path/object4> .
<http://another.example/subject5> <http://another.example/predicate5> <http://another.example/object5> .
<http://another.example/subject6> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://another.example/subject7> .
<http://伝言.example/?user=أ&channel=R%26D> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://another.example/subject8> .
"

theorem ttl_ex12 : isoE (ttl ttlEx12) (nt ttlEx12Expected) = true := by decide +kernel

/-- Examples 13-16: literals.  In Example 14 the first three lines are the same triple ("same as
above", "same again"), `@he--rtl` and `@en-us--ltr` give directional language-tagged strings;
Examples 15 and 16 give `xsd:integer`, `xsd:decimal`, `xsd:double`, `xsd:boolean`. -/
theorem ttl_literals :
    TurtleEval.conformsTurtle testParams ttlEx13 = true ∧
    size (ttl ttlEx14) = 7 ∧
    has (ttl ttlEx14) ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/localName",
      .lit (cps! "HTML היא שפת סימון.") rdfDirLangString (some (cps! "he")) (some .rtl)⟩ = true ∧
    has (ttl ttlEx14) ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/localName",
      .lit (cps! "That Seventies Show") rdfDirLangString (some (cps! "en-us")) (some .ltr)⟩ = true ∧
    has (ttl ttlEx15) ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elements/atomicNumber",
      typed! "2" "http://www.w3.org/2001/XMLSchema#integer"⟩ = true ∧
    has (ttl ttlEx15) ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elements/atomicMass",
      typed! "4.002602" "http://www.w3.org/2001/XMLSchema#decimal"⟩ = true ∧
    has (ttl ttlEx15) ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elements/specificGravity",
      typed! "1.663E-4" "http://www.w3.org/2001/XMLSchema#double"⟩ = true ∧
    has (ttl ttlEx16) ⟨iri! "http://somecountry.example/census2007", iri! "http://example.org/stats/isLandlocked",
      typed! "false" "http://www.w3.org/2001/XMLSchema#boolean"⟩ = true := by
  decide +kernel

/-- Examples 17-21: blank nodes, nesting, collections ("Its corresponding simple triples"). -/
theorem ttl_blank_nodes :
    size (ttl ttlEx17) = 2 ∧ size (ttl ttlEx18) = 2 ∧
    isoE (ttl ttlEx19) (ttl ttlEx20) = true ∧ size (ttl ttlEx21) = 8 ∧
    has (ttl ttlEx21) ⟨iri! "http://example.org/foo/subject", iri! "http://example.org/foo/predicate2",
      iri! "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"⟩ = true := by
  decide +kernel

/-- Examples 22-25: triple terms and reified triples.  "the syntactic sugar of the above example
is equivalent to" Example 25; "Each of the examples above asserts that :employee38 has a
:familyName of "Smith".  None of the examples asserts that :employee38 has a :jobTitle". -/
theorem ttl_reified_triples :
    size (ttl ttlEx22) = 3 ∧
    isoE (ttl ttlEx24) (ttl ttlEx25) = true ∧
    isoE (ttl ttlEx23) (ttl ttlEx25) = true ∧
    [ttlEx23, ttlEx24, ttlEx25].all (fun d =>
      has (ttl d) ⟨iri! "http://www.example.org/employee38", iri! "http://www.example.org/familyName", str! "Smith"⟩ &&
      !has (ttl d) ⟨iri! "http://www.example.org/employee38", iri! "http://www.example.org/jobTitle",
        str! "Assistant Designer"⟩) = true := by
  decide +kernel

/-- Examples 26-34: annotations.  26 "is the same set of triples as" 27, and fully expanded is
28 ("the graph contains four triples"); 29/30, 31/32, 33/34 likewise. -/
theorem ttl_annotations :
    isoE (ttl ttlEx26) (ttl ttlEx27) = true ∧ isoE (ttl ttlEx26) (ttl ttlEx28) = true ∧
    size (ttl ttlEx28) = 4 ∧
    isoE (ttl ttlEx29) (ttl ttlEx30) = true ∧ isoE (ttl ttlEx31) (ttl ttlEx32) = true ∧
    isoE (ttl ttlEx33) (ttl ttlEx34) = true ∧ size (ttl ttlEx34) = 3 := by
  decide +kernel

/-- Section 3 examples: 36 "is short for" 37; 38 has "two identical triples"; 39 "is syntactic
sugar for" 40; 41 for 42; 35 conforms. -/
theorem ttl_section3 :
    TurtleEval.conformsTurtle testParams ttlEx35 = true ∧
    isoE (ttl ttlEx36) (ttl ttlEx37) = true ∧ size (ttl ttlEx38) = 1 ∧
    isoE (ttl ttlEx39) (ttl ttlEx40) = true ∧ isoE (ttl ttlEx41) (ttl ttlEx42) = true := by
  decide +kernel

/-- Example 43 (7.4): the triples emitted by the narrated parse. -/
def ttlEx43Expected : Text := cps! "<http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP> <http://xmlns.com/foaf/0.1/givenName> \"Eric\" .
<http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP> <http://xmlns.com/foaf/0.1/knows> <http://norman.walsh.name/knows/who/dan-brickley> .
<http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP> <http://xmlns.com/foaf/0.1/knows> _:1 .
_:1 <http://xmlns.com/foaf/0.1/mbox> <mailto:timbl@w3.org> .
<http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP> <http://xmlns.com/foaf/0.1/knows> <http://getopenid.com/amyvdh> .
"

theorem ttl_ex43 : isoE (ttl ttlEx43) (nt ttlEx43Expected) = true := by decide +kernel

/-- Section 4 and grammar notes: `true`/`false` are case-sensitive ("TrUe is not a valid boolean
value in Turtle"), `@prefix` is case-sensitive while `PREFIX` is not, and "In signed numbers,
no white space is allowed between the sign and the number". -/
theorem ttl_keywords :
    TurtleEval.conformsTurtle testParams (cps! "<http://a/s> <http://a/p> TrUe .") = false ∧
    TurtleEval.conformsTurtle testParams (cps! "<http://a/s> <http://a/p> true .") = true ∧
    TurtleEval.conformsTurtle testParams (cps! "@PREFIX p: <http://a/> .") = false ∧
    TurtleEval.conformsTurtle testParams (cps! "pReFiX p: <http://a/>") = true ∧
    TurtleEval.conformsTurtle testParams (cps! "<http://a/s> <http://a/p> - 5 .") = false ∧
    TurtleEval.conformsTurtle testParams (cps! "<http://a/s> <http://a/p> -5 .") = true := by
  decide +kernel

/-! ## Checks: the word-for-word reading of Turtle 7.3 (`TurtleLiteral`) -/

def ttlL (d : Text) : Except Err (List Triple) := TurtleLiteral.parseTurtleLiteral testParams d

/-- Where only annotations are involved, the global-state reading of 7.3 gives the documents'
expansions (Examples 26, 29, 31, 33), and also for a reified triple in subject position
(Examples 23, 24). -/
theorem literal_reading_agrees :
    isoE (ttlL ttlEx26) (ttl ttlEx28) = true ∧ isoE (ttlL ttlEx29) (ttl ttlEx30) = true ∧
    isoE (ttlL ttlEx31) (ttl ttlEx32) = true ∧ isoE (ttlL ttlEx33) (ttl ttlEx34) = true ∧
    isoE (ttlL ttlEx23) (ttl ttlEx25) = true ∧ isoE (ttlL ttlEx24) (ttl ttlEx25) = true := by
  decide +kernel

/-- Observation 7: with one global state, a triple term in object position (Example 22) leaves
`curSubject` and `curPredicate` bound to its own `ttSubject` and `verb` (7.1: "curSubject is
bound to the ... ttSubject ... productions"; 7.3: "The verb production sets the curPredicate"),
and nothing restores them, so "Each object N ... produces an RDF triple: curSubject
curPredicate N" emits `_:e38 :jobTitle <<( _:e38 :jobTitle "Designer" )>>` instead of
`_:anno rdf:reifies <<( ... )>>`. -/
theorem literal_reading_differs_triple_term :
    isoE (ttlL ttlEx22) (ttl ttlEx22) = false ∧
    has (ttlL ttlEx22) ⟨.bnode 0, iri! "http://www.example.org/jobTitle",
      .tt (.bnode 0) (iri! "http://www.example.org/jobTitle") (str! "Designer")⟩ = true := by
  decide +kernel

/-- Observation 7, reified triples: in object position the same happens (`rtSubject`, `verb`);
nested without reifier, the inner reified triple leaves `curReifier` set (7.3.2 assigns it and
never clears it), so the outer one reuses the inner reifier. -/
def nestedDoc : Text := cps! "PREFIX : <http://example/>\n:s :p :o .\n<<:s :p :o >> :r :z .\n<< <<:s :p :o >> :r :z >> :q 1 .\n"
def objectRtDoc : Text := cps! "PREFIX : <http://example/>\n:x :p << :s :p :o >> .\n"

theorem literal_reading_differs_reified :
    isoE (ttlL nestedDoc) (ttl nestedDoc) = false ∧
    isoE (ttlL objectRtDoc) (ttl objectRtDoc) = false ∧
    has (ttlL objectRtDoc) ⟨iri! "http://example/s", iri! "http://example/p", .bnode 0⟩ = true := by
  decide +kernel

/-! ## Checks: TriG -/

def trig (d : Text) : Except Err (List Quad) := TurtleEval.parseTrig testParams d

/-- TriG Example 1: one named graph `:G1` holding all six triples; Example 2 and Example 3
("This document contains a same data as the previous example") are isomorphic datasets with a
default graph of two triples and two named graphs. -/
theorem trig_examples :
    (match trig tgEx1 with
     | .ok qs => qs.length == 6 && qs.all (fun q => q.g == some (iri! "http://www.example.org/exampleDocument#G1"))
     | .error _ => false) = true ∧
    isoQ (trig tgEx2) (trig tgEx3) = true ∧
    (match trig tgEx2 with
     | .ok qs => (qs.filter (fun q => q.g.isNone)).length == 2
     | .error _ => false) = true := by
  decide +kernel

/-- TriG 2.4.1: "Blank nodes sharing the same identifier in differently labeled graph statements
are considered to be the same blank node" (Example 2: `_:b` in two graphs). -/
theorem trig_shared_bnode :
    (match trig tgEx2 with
     | .ok qs => (qs.filter (fun q => q.t.s == .bnode 1 || q.t.o == .bnode 1)).map (·.g) ==
         [some (iri! "http://example.org/bob"), some (iri! "http://example.org/alice"),
          some (iri! "http://example.org/alice")]
     | .error _ => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.Examples
