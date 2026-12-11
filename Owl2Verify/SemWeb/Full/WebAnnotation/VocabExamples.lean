import Owl2Verify.SemWeb.Full.WebAnnotation.Tables
/-!
# Examples of the vocabulary document, as RDF graphs

The vocabulary document gives its examples in Turtle. A selection (Examples 1, 2, 3, 5, 7, 10, 11, 15,
16, 19, 26, 66, 67), written as graphs exactly as printed: a bare integer in Turtle is an
`xsd:integer`, a quoted string is an `xsd:string`. The checks `checkGraph` (the model's clauses) and
`rangeIssues` (the vocabulary's ranges) are run on them.

Result: Examples 1 and 16 (dates written as plain strings) and 5, 66, 67 (integers written bare) violate a
datatype clause, because the model requires `xsd:dateTime` and `xsd:nonNegativeInteger` (Observation).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- IRI-to-IRI triple. -/
def tI (s p o : String) : Triple := ⟨.iri s, p, .iri o⟩
/-- IRI-to-plain-string triple. -/
def tS (s p o : String) : Triple := ⟨.iri s, p, Term.str o⟩
/-- IRI-to-blank-node triple. -/
def tB (s p b : String) : Triple := ⟨.iri s, p, .bnode b⟩
/-- Blank-node-to-IRI triple. -/
def bI (b p o : String) : Triple := ⟨.bnode b, p, .iri o⟩
/-- Blank-node-to-plain-string triple. -/
def bS (b p o : String) : Triple := ⟨.bnode b, p, Term.str o⟩
/-- Blank-node-to-blank-node triple. -/
def bB (b p c : String) : Triple := ⟨.bnode b, p, .bnode c⟩
/-- Blank-node-to-integer triple (a bare Turtle integer). -/
def bN (b p : String) (n : Nat) : Triple := ⟨.bnode b, p, .lit (toString n) (xsd "integer") none⟩
/-- Type triple of an IRI. -/
def tT (s c : String) : Triple := ⟨.iri s, rdfType, .iri c⟩
/-- Type triple of a blank node. -/
def bT (b c : String) : Triple := ⟨.bnode b, rdfType, .iri c⟩

def vex1 : Graph := [tT "http://example.org/anno1" (oa "Annotation"),
  tI "http://example.org/anno1" (oa "hasBody") "http://example.org/post1",
  tI "http://example.org/anno1" (oa "hasTarget") "http://example.com/page1",
  tI "http://example.org/anno1" (oa "motivatedBy") (oa "commenting"),
  tI "http://example.org/anno1" (dcterms "creator") "http://example.org/person1",
  tS "http://example.org/anno1" (dcterms "created") "2015-11-18T12:00:00Z"]

def vex2 : Graph := [tT "http://example.org/anno2" (oa "Annotation"),
  tI "http://example.org/anno2" (oa "hasTarget") "http://example.org/site1",
  tB "http://example.org/anno2" (oa "hasBody") "c",
  bT "c" (oa "Choice"), bB "c" (asv "items") "l0",
  ⟨.bnode "l0", rdfFirst, .iri "http://example.org/note1"⟩, bB "l0" rdfRest "l1",
  ⟨.bnode "l1", rdfFirst, .iri "http://example.org/note2"⟩, bI "l1" rdfRest rdfNil,
  tS "http://example.org/note1" (dce "language") "en", tS "http://example.org/note2" (dce "language") "fr"]

def vex3 : Graph := [tT "http://example.org/anno3" (oa "Annotation"),
  tI "http://example.org/anno3" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno3" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/page1", bB "t" (oa "hasSelector") "s",
  bT "s" (oa "CssSelector"), bS "s" rdfValue "#elemid > .elemclass + p"]

def vex5 : Graph := [tT "http://example.org/anno5" (oa "Annotation"),
  tI "http://example.org/anno5" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno5" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/diskimg1", bB "t" (oa "hasSelector") "s",
  bT "s" (oa "DataPositionSelector"), bN "s" (oa "start") 4096, bN "s" (oa "end") 4104]

def vex7 : Graph := [tT "http://example.org/anno7" (oa "Annotation"),
  tI "http://example.org/anno7" (oa "hasBody") "http://example.org/image1",
  tB "http://example.org/anno7" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/video1", bB "t" (oa "hasSelector") "s",
  bT "s" (oa "FragmentSelector"), bI "s" (dcterms "conformsTo") "http://www.w3.org/TR/media-frags/",
  bS "s" rdfValue "t=30,60"]

def vex10 : Graph := [tT "http://example.org/anno10" (oa "Annotation"),
  tI "http://example.org/anno10" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno10" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/page1", bB "t" (oa "hasSelector") "s",
  bT "s" (oa "RangeSelector"), bB "s" (oa "hasStartSelector") "a", bB "s" (oa "hasEndSelector") "b",
  bT "a" (oa "XPathSelector"), bS "a" rdfValue "//table[1]/tr[1]/td[2]",
  bT "b" (oa "XPathSelector"), bS "b" rdfValue "//table[1]/tr[1]/td[4]"]

def vex11 : Graph := [tT "http://example.org/anno11" (oa "Annotation"),
  tI "http://example.org/anno11" (oa "hasBody") "http://example.org/comment1",
  tI "http://example.org/anno11" (oa "hasTarget") "http://example.org/region1",
  tT "http://example.org/region1" (oa "SpecificResource"),
  tI "http://example.org/region1" (oa "hasSource") "http://example.org/image1"]

def vex15 : Graph := [tT "http://example.org/anno15" (oa "Annotation"),
  tI "http://example.org/anno15" (oa "hasTarget") "http://example.org/photo1",
  tB "http://example.org/anno15" (oa "hasBody") "b",
  bT "b" (oa "TextualBody"), bS "b" rdfValue "<p>Comment text</p>", bS "b" (dce "language") "en",
  bS "b" (dce "format") "text/html"]

def vex16 : Graph := [tT "http://example.org/anno16" (oa "Annotation"),
  tI "http://example.org/anno16" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno16" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/page1", bB "t" (oa "hasState") "s",
  bT "s" (oa "TimeState"), bI "s" (oa "cachedSource") "http://example.org/copy1",
  bS "s" (oa "sourceDate") "2015-07-20T13:30:00Z"]

def vex19 : Graph := [tT "http://example.org/anno18" (oa "Annotation"),
  tS "http://example.org/anno18" (oa "bodyValue") "Comment text",
  tI "http://example.org/anno18" (oa "hasTarget") "http://example.org/target1"]

def vex26 : Graph := [tT "http://example.org/anno25" (oa "Annotation"),
  tI "http://example.org/anno25" (oa "motivatedBy") (oa "bookmarking"),
  tB "http://example.org/anno25" (oa "hasBody") "b",
  bT "b" (oa "TextualBody"), bS "b" rdfValue "readme", bI "b" (oa "hasPurpose") (oa "tagging"),
  tI "http://example.org/anno25" (oa "hasTarget") "http://example.org/page1"]

def vex66 : Graph := [tT "http://example.org/collection1" (asv "OrderedCollection"),
  tS "http://example.org/collection1" (rdfsv "label") "Example Collection",
  ⟨.iri "http://example.org/collection1", asv "totalItems", .lit "42023" (xsd "integer") none⟩,
  tI "http://example.org/collection1" (asv "first") "http://example.org/collection1/page1",
  tI "http://example.org/collection1" (asv "last") "http://example.org/collection1/page42"]

def vex67 : Graph := [tT "http://example.org/collection1/page1" (asv "OrderedCollectionPage"),
  tI "http://example.org/collection1/page1" (asv "partOf") "http://example.org/collection1",
  tI "http://example.org/collection1/page1" (asv "next") "http://example.org/collection1/page2",
  ⟨.iri "http://example.org/collection1/page1", asv "startIndex", .lit "0" (xsd "integer") none⟩,
  tB "http://example.org/collection1/page1" (asv "items") "l0",
  ⟨.bnode "l0", rdfFirst, .iri "http://example.org/anno1"⟩, bB "l0" rdfRest "l1",
  ⟨.bnode "l1", rdfFirst, .iri "http://example.org/anno2"⟩, bB "l1" rdfRest "l2",
  ⟨.bnode "l2", rdfFirst, .iri "http://example.org/anno3"⟩, bI "l2" rdfRest rdfNil]

/-- The graphs, in order. -/
def vocabExamples : List Graph := [vex1, vex2, vex3, vex5, vex7, vex10, vex11, vex15, vex16, vex19, vex26, vex66, vex67]

/-- Model clauses on the vocabulary's Turtle examples: only the datatype clauses are violated. -/
theorem vex_model_must :
    vocabExamples.map (fun g => (mustOf (checkGraph Params.toy g)).map (·.what)) =
      [["created:lexical-or-datatype"], [], [], ["start:lexical-or-datatype", "end:lexical-or-datatype"], [], [], [],
       [], ["sourceDate:lexical-or-datatype"], [], [], ["totalItems:lexical-or-datatype"],
       ["startIndex:lexical-or-datatype", "hasTarget:min", "type:Annotation"]] := by decide +kernel

/-- The vocabulary's own range lines flag the same literals (datatype of the literal against the range). -/
theorem vex_ranges :
    vocabExamples.map (fun g => (rangeIssues g).map (·.what)) =
      [["range-datatype:xsd:dateTime"], [], [], ["range-datatype:xsd:nonNegativeInteger", "range-datatype:xsd:nonNegativeInteger"], [], [], [], [],
       ["range-datatype:xsd:dateTime"], [], [], ["range-datatype:xsd:nonNegativeInteger"],
       ["range-datatype:xsd:nonNegativeInteger"]] := by decide +kernel

/-- The profile lines ("Required Predicates") hold on all these examples except Example 67 of the
vocabulary does satisfy the page profile; `oa:Choice` of Example 2 has `as:items`. -/
theorem vex_profile_required :
    vocabExamples.map (fun g => (mustOf (graphProfileIssues g)).length) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- Example 11 and RDFS: from `region1 a oa:SpecificResource` the subclass line entails
`oa:ResourceSelection`, and `oa:hasBody` entails `oa:Annotation` for the subject. -/
theorem vex11_entailed :
    (entailedTypes vex11 (.iri "http://example.org/region1")).contains (oa "ResourceSelection") = true ∧
    (entailedTypes vex11 (.iri "http://example.org/anno11")).contains (oa "Annotation") = true := by decide +kernel

/-- Example 26: `oa:tagging` is entailed to be a `oa:Motivation` by the range of `oa:hasPurpose`. -/
theorem vex26_entailed :
    (entailedTypes vex26 (.iri (oa "tagging"))).contains (oa "Motivation") = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
