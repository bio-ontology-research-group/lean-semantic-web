import Owl2Verify.SemWeb.Full.RdfXml.Harness

/-!
# RDF 1.1 XML Syntax: the examples of section 2

Every example (1–20) of section 2, transcribed by hand as an Information Set from the RDF 1.1
text (not from the 2004 files the document links to; see observation RDFXML-1).  Expected
graphs: Examples 7–20 from the linked N-Triples outputs, with the literal strings changed to
the ones in the RDF 1.1 example text; Examples 1–6 (fragments without linked output) from the
prose of 2.2–2.5.  The `ex:` and `dc:` prefixes of the fragments are taken to be bound as in
Example 7.  Element content white space is that of the printed documents, normalised to the
`ind` layout (white space only matters through production ws, 7.2.12).
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-- IRIs used in the examples. -/
def grammarIRI : String := "http://www.w3.org/TR/rdf-syntax-grammar"
def dajobe : String := "http://purl.org/net/dajobe/"
def title11 : String := "RDF 1.1 XML Syntax"

/-- The two parses have the same graph (as sets of triples). -/
def sameGraph (d1 d2 : DocumentII) : Bool :=
  match parse testParams d1, parse testParams d2 with
  | .ok a, .ok b => a.triples.all (b.triples.contains ·) && b.triples.all (a.triples.contains ·)
  | _, _ => false

/-! ## 2.2 Node elements and property elements (Examples 1–3) -/

/-- Example 1 "Striped RDF/XML (nodes and predicate arcs)". -/
def example01 : DocumentII := mkDoc "http://example.org/doc" [
  rE "Description" [] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "homePage" [] (ind [
          rE "Description" [] [tx "\n"]])])])])]

/-- Example 1: three blank nodes on one path, `editor` then `homePage`. -/
theorem example01_graph : checkPos example01 [("a", G 0), ("b", G 1), ("c", G 2)] [
    T (B "a") (exNS ++ "editor") (B "b"),
    T (B "b") (exNS ++ "homePage") (B "c")] = true := by decide +kernel

/-- Example 2 "Node Elements with IRIs added". -/
def example02 : DocumentII := mkDoc "http://example.org/doc" [
  rE "Description" [rA "about" grammarIRI] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "homePage" [] (ind [
          rE "Description" [rA "about" dajobe] [tx "\n"]])])])])]

theorem example02_graph : checkPos example02 [("a", G 0)] [
    T (I grammarIRI) (exNS ++ "editor") (B "a"),
    T (B "a") (exNS ++ "homePage") (I dajobe)] = true := by decide +kernel

/-- Example 3 "Complete description of all graph paths": three node elements in sequence (not
a single XML document, so the grammar is started at nodeElementList, 7.2.1). -/
def example03 : List Item := [
  rE "Description" [rA "about" grammarIRI] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "homePage" [] (ind [
          rE "Description" [rA "about" dajobe] [tx "\n"]])])])]),
  tx "\n\n",
  rE "Description" [rA "about" grammarIRI] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "fullName" [] [tx "Dave Beckett"]])])]),
  tx "\n\n",
  rE "Description" [rA "about" grammarIRI] (ind [dcE "title" [] [tx title11]])]

/-- Example 3: "this example fails to show that the blank node is shared between the two
paths" — two distinct blank nodes. -/
theorem example03_graph :
    (match parseEmbeddedNodeElementList testParams "" "http://example.org/doc"
        (Items.withBase rfc3986Resolve "http://example.org/doc" example03) with
     | .ok o => isoWith [("a", G 0), ("b", G 1)] [
          T (I grammarIRI) (exNS ++ "editor") (B "a"),
          T (B "a") (exNS ++ "homePage") (I dajobe),
          T (I grammarIRI) (exNS ++ "editor") (B "b"),
          T (B "b") (exNS ++ "fullName") (L "Dave Beckett"),
          T (I grammarIRI) (dcNS ++ "title") (L title11)] o.triples
     | .error _ => false) = true := by decide +kernel

/-! ## 2.3 – 2.5 Multiple property elements, empty property elements, property attributes -/

/-- The graph of Figure 1 as written in Examples 4–6 (blank node `a`). -/
def figure1 : List Triple := [
  T (I grammarIRI) (exNS ++ "editor") (B "a"),
  T (B "a") (exNS ++ "homePage") (I dajobe),
  T (B "a") (exNS ++ "fullName") (L "Dave Beckett"),
  T (I grammarIRI) (dcNS ++ "title") (L title11)]

/-- Example 4 "Using multiple property elements on a node element". -/
def example04 : DocumentII := mkDoc "http://example.org/doc" [
  rE "Description" [rA "about" grammarIRI] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "homePage" [] (ind [
          rE "Description" [rA "about" dajobe] [tx "\n"]]),
        exE "fullName" [] [tx "Dave Beckett"]])]),
    dcE "title" [] [tx title11]])]

theorem example04_graph : checkPos example04 [("a", G 0)] figure1 = true := by decide +kernel

/-- Example 5 "Empty property elements". -/
def example05 : DocumentII := mkDoc "http://example.org/doc" [
  rE "Description" [rA "about" grammarIRI] (ind [
    exE "editor" [] (ind [
      rE "Description" [] (ind [
        exE "homePage" [rA "resource" dajobe] [],
        exE "fullName" [] [tx "Dave Beckett"]])]),
    dcE "title" [] [tx title11]])]

theorem example05_graph : checkPos example05 [("a", G 0)] figure1 = true := by decide +kernel

/-- Example 6 "Replacing property elements with string literal content into property
attributes". -/
def example06 : DocumentII := mkDoc "http://example.org/doc" [
  rE "Description" [rA "about" grammarIRI, dcA "title" title11] (ind [
    exE "editor" [] (ind [
      rE "Description" [exA "fullName" "Dave Beckett"] (ind [
        exE "homePage" [rA "resource" dajobe] []])])])]

theorem example06_graph : checkPos example06 [("a", G 0)] figure1 = true := by decide +kernel

/-- The abbreviations of 2.3 – 2.5 do not change the graph: Examples 4, 5, 6 give the same
triples. -/
theorem examples_4_5_6_same : sameGraph example04 example05 = true ∧
    sameGraph example05 example06 = true := by
  constructor <;> decide +kernel

/-! ## 2.6 Complete document (Example 7) -/

/-- The namespace declarations of the `rdf:RDF` element of Examples 7, 11, 12, 13. -/
def declsRdfDcEx : List (Option String × String) :=
  [(some "rdf", rdfNS), (some "dc", dcNS), (some "ex", exNS)]

/-- Example 7 "Complete RDF/XML description of Figure 1 graph" (the title is printed as
"RDF1.1 XML Syntax" in this example). -/
def example07 : DocumentII := mkDoc "http://example.org/example07.rdf" [
  nsEd "rdf" rdfNS "RDF" declsRdfDcEx [] (ind [
    rE "Description" [rA "about" grammarIRI, dcA "title" "RDF1.1 XML Syntax"] (ind [
      exE "editor" [] (ind [
        rE "Description" [exA "fullName" "Dave Beckett"] (ind [
          exE "homePage" [rA "resource" dajobe] []])])])])]

/-- Example 7 against example07.nt (title as printed in the RDF 1.1 example). -/
theorem example07_graph : checkPos example07 [("genid1", G 0)] [
    T (I grammarIRI) (dcNS ++ "title") (L "RDF1.1 XML Syntax"),
    T (B "genid1") (exNS ++ "fullName") (L "Dave Beckett"),
    T (B "genid1") (exNS ++ "homePage") (I dajobe),
    T (I grammarIRI) (exNS ++ "editor") (B "genid1")] = true := by decide +kernel

/-- The N-Triples text produced for Example 7 (§6: "an RDF graph represented in the
N-Triples language"). -/
theorem example07_ntriples :
    (match parse testParams example07 with
     | .ok o => o.triples.map Triple.toNTriples
     | .error _ => []) =
    ["<http://www.w3.org/TR/rdf-syntax-grammar> <http://purl.org/dc/elements/1.1/title> \"RDF1.1 XML Syntax\" .",
     "_:g0 <http://example.org/stuff/1.0/fullName> \"Dave Beckett\" .",
     "_:g0 <http://example.org/stuff/1.0/homePage> <http://purl.org/net/dajobe/> .",
     "<http://www.w3.org/TR/rdf-syntax-grammar> <http://example.org/stuff/1.0/editor> _:g0 ."] := by
  decide +kernel

/-! ## 2.7 xml:lang (Example 8) -/

/-- Example 8 "Complete example of xml:lang". -/
def example08 : DocumentII := mkDoc "http://example.org/example08.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" grammarIRI] (ind [
      dcE "title" [] [tx title11],
      dcE "title" [xA "lang" "en"] [tx title11],
      dcE "title" [xA "lang" "en-US"] [tx title11]]),
    rE "Description" [rA "about" "http://example.org/buecher/baum", xA "lang" "de"] (ind [
      dcE "title" [] [tx "Der Baum"],
      dcE "description" [] [tx "Das Buch ist außergewöhnlich"],
      dcE "title" [xA "lang" "en"] [tx "The Tree"]])])]

/-- Example 8 against example08.nt (with the RDF 1.1 title and the tag `en-US` as written;
the 2004 output lower-cases it). -/
theorem example08_graph : checkPos example08 [] [
    T (I grammarIRI) (dcNS ++ "title") (L title11),
    T (I grammarIRI) (dcNS ++ "title") (LL title11 "en"),
    T (I grammarIRI) (dcNS ++ "title") (LL title11 "en-US"),
    T (I "http://example.org/buecher/baum") (dcNS ++ "title") (LL "Der Baum" "de"),
    T (I "http://example.org/buecher/baum") (dcNS ++ "description")
      (LL "Das Buch ist außergewöhnlich" "de"),
    T (I "http://example.org/buecher/baum") (dcNS ++ "title") (LL "The Tree" "en")] = true := by
  decide +kernel

/-- N-Triples string escaping of Example 8's non-ASCII literal: none is needed (the 2004 output
uses `ß` escapes, which N-Triples allows but RDF 1.1 does not require). -/
theorem example08_escape :
    (LL "Das Buch ist außergewöhnlich" "de").stringValue = "\"Das Buch ist außergewöhnlich\"@de" := by
  decide +kernel

/-! ## 2.8 XML literals (Example 9) -/

/-- Example 9 "Complete example of rdf:parseType="Literal"". -/
def example09 : DocumentII := mkDoc "http://example.org/example09.rdf" [
  nsEd "rdf" rdfNS "RDF" [(some "rdf", rdfNS), (some "ex", exNS)] [] (ind [
    rE "Description" [rA "about" "http://example.org/item01"] [
      tx "\n    ",
      nsEd "ex" exNS "prop" [(some "a", "http://example.org/a#")] [rA "parseType" "Literal"] [
        tx "\n      ",
        nsE "a" "http://example.org/a#" "Box" [bareA "required" "true"] [
          tx "\n        ",
          nsE "a" "http://example.org/a#" "widget" [bareA "size" "10"] [],
          tx "\n        ",
          nsE "a" "http://example.org/a#" "grommit" [bareA "id" "23"] [],
          tx "\n      "],
        tx "\n    "],
      tx "\n  "]])]

/-- Example 9: one triple whose object is an XML literal; the lexical form is whatever the
serialisation parameter gives (here the sample serialiser, which declares all in-scope
namespaces on `a:Box`; the 2004 output, made by exclusive canonicalisation, declares only
`xmlns:a`). -/
theorem example09_graph : checkPos example09 [] [
    T (I "http://example.org/item01") (exNS ++ "prop")
      (TL ("\n      <a:Box xmlns:a=\"http://example.org/a#\" xmlns:rdf=\"" ++ rdfNS ++
           "\" xmlns:ex=\"" ++ exNS ++ "\" required=\"true\">\n        <a:widget size=\"10\"></a:widget>" ++
           "\n        <a:grommit id=\"23\"></a:grommit>\n      </a:Box>\n    ")
        (rdf "XMLLiteral"))] = true := by decide +kernel

/-! ## 2.9 Typed literals (Example 10) -/

/-- Example 10 "Complete example of rdf:datatype". -/
def example10 : DocumentII := mkDoc "http://example.org/example10.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" "http://example.org/item01"] (ind [
      exE "size" [rA "datatype" (xsdNS ++ "int")] [tx "123"]])])]

theorem example10_graph : checkPos example10 [] [
    T (I "http://example.org/item01") (exNS ++ "size") (TL "123" (xsdNS ++ "int"))] = true := by
  decide +kernel

/-! ## 2.10 rdf:nodeID (Example 11) -/

/-- Example 11 "Complete RDF/XML description of graph using rdf:nodeID identifying the blank
node". -/
def example11 : DocumentII := mkDoc "http://example.org/example11.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" grammarIRI, dcA "title" title11] (ind [
      exE "editor" [rA "nodeID" "abc"] []]),
    rE "Description" [rA "nodeID" "abc", exA "fullName" "Dave Beckett"] (ind [
      exE "homePage" [rA "resource" dajobe] []])])]

theorem example11_graph : checkPos example11 [("a", .named "abc")] figure1 = true := by
  decide +kernel

/-! ## 2.11 rdf:parseType="Resource" (Example 12) -/

/-- Example 12 "Complete example using rdf:parseType="Resource"". -/
def example12 : DocumentII := mkDoc "http://example.org/example12.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" grammarIRI, dcA "title" title11] (ind [
      exE "editor" [rA "parseType" "Resource"] (ind [
        exE "fullName" [] [tx "Dave Beckett"],
        exE "homePage" [rA "resource" dajobe] []])])])]

theorem example12_graph : checkPos example12 [("a", G 0)] figure1 = true := by decide +kernel

/-! ## 2.12 Property attributes on an empty property element (Example 13) -/

/-- Example 13 "Complete example of property attributes on an empty property element". -/
def example13 : DocumentII := mkDoc "http://example.org/example13.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" grammarIRI, dcA "title" title11]
      (ind [exE "editor" [exA "fullName" "Dave Beckett"] [],
            .comment " Note the ex:homePage property has been ignored for this example "])])]

theorem example13_graph : checkPos example13 [("genid1", G 0)] [
    T (I grammarIRI) (dcNS ++ "title") (L title11),
    T (B "genid1") (exNS ++ "fullName") (L "Dave Beckett"),
    T (I grammarIRI) (exNS ++ "editor") (B "genid1")] = true := by decide +kernel

/-! ## 2.13 Typed node elements (Examples 14, 15) -/

/-- Example 14 "Complete example with rdf:type". -/
def example14 : DocumentII := mkDoc "http://example.org/example14.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" "http://example.org/thing"] (ind [
      rE "type" [rA "resource" (exNS ++ "Document")] [],
      dcE "title" [] [tx "A marvelous thing"]])])]

/-- Example 15 "Complete example using a typed node element to replace an rdf:type". -/
def example15 : DocumentII := mkDoc "http://example.org/example15.rdf" [
  rE "RDF" [] (ind [
    exE "Document" [rA "about" "http://example.org/thing"] (ind [
      dcE "title" [] [tx "A marvelous thing"]])])]

def graph14 : List Triple := [
  T (I "http://example.org/thing") (rdf "type") (I (exNS ++ "Document")),
  T (I "http://example.org/thing") (dcNS ++ "title") (L "A marvelous thing")]

theorem example14_graph : checkPos example14 [] graph14 = true := by decide +kernel
theorem example15_graph : checkPos example15 [] graph14 = true := by decide +kernel

/-! ## 2.14 rdf:ID and xml:base (Example 16) -/

/-- Example 16 "Complete example using rdf:ID and xml:base for shortening URIs". -/
def example16 : DocumentII := mkDoc "http://example.org/example16.rdf" [
  rE "RDF" [xA "base" "http://example.org/here/"] (ind [
    rE "Description" [rA "ID" "snack"] (ind [
      exE "prop" [rA "resource" "fruit/apple"] []])])]

theorem example16_graph : checkPos example16 [] [
    T (I "http://example.org/here/#snack") (exNS ++ "prop")
      (I "http://example.org/here/fruit/apple")] = true := by decide +kernel

/-! ## 2.15 Container membership (Examples 17, 18) -/

/-- Example 17 "Complex example using RDF list properties". -/
def example17 : DocumentII := mkDoc "http://example.org/example17.rdf" [
  rE "RDF" [] (ind [
    rE "Seq" [rA "about" "http://example.org/favourite-fruit"] (ind [
      rE "_1" [rA "resource" "http://example.org/banana"] [],
      rE "_2" [rA "resource" "http://example.org/apple"] [],
      rE "_3" [rA "resource" "http://example.org/pear"] []])])]

/-- Example 18 "Complete example using rdf:li property element for list properties". -/
def example18 : DocumentII := mkDoc "http://example.org/example18.rdf" [
  rE "RDF" [] (ind [
    rE "Seq" [rA "about" "http://example.org/favourite-fruit"] (ind [
      rE "li" [rA "resource" "http://example.org/banana"] [],
      rE "li" [rA "resource" "http://example.org/apple"] [],
      rE "li" [rA "resource" "http://example.org/pear"] []])])]

def graph17 : List Triple := [
  T (I "http://example.org/favourite-fruit") (rdf "type") (I (rdf "Seq")),
  T (I "http://example.org/favourite-fruit") (rdf "_1") (I "http://example.org/banana"),
  T (I "http://example.org/favourite-fruit") (rdf "_2") (I "http://example.org/apple"),
  T (I "http://example.org/favourite-fruit") (rdf "_3") (I "http://example.org/pear")]

theorem example17_graph : checkPos example17 [] graph17 = true := by decide +kernel
/-- rdf:li is "equivalent to rdf:_1, rdf:_2 in order" (2.15, 7.4). -/
theorem example18_graph : checkPos example18 [] graph17 = true := by decide +kernel

/-! ## 2.16 Collections (Example 19) -/

/-- Example 19 "Complete example of a RDF collection of nodes using
rdf:parseType="Collection"". -/
def example19 : DocumentII := mkDoc "http://example.org/example19.rdf" [
  rE "RDF" [] (ind [
    rE "Description" [rA "about" "http://example.org/basket"] (ind [
      exE "hasFruit" [rA "parseType" "Collection"] (ind [
        rE "Description" [rA "about" "http://example.org/banana"] [],
        rE "Description" [rA "about" "http://example.org/apple"] [],
        rE "Description" [rA "about" "http://example.org/pear"] []])])])]

theorem example19_graph :
    checkPos example19 [("genid1", G 0), ("genid2", G 1), ("genid3", G 2)] [
      T (B "genid1") (rdf "first") (I "http://example.org/banana"),
      T (B "genid2") (rdf "first") (I "http://example.org/apple"),
      T (B "genid1") (rdf "rest") (B "genid2"),
      T (B "genid3") (rdf "first") (I "http://example.org/pear"),
      T (B "genid2") (rdf "rest") (B "genid3"),
      T (B "genid3") (rdf "rest") (I (rdf "nil")),
      T (I "http://example.org/basket") (exNS ++ "hasFruit") (B "genid1")] = true := by
  decide +kernel

/-! ## 2.17 Reifying statements (Example 20) -/

/-- Example 20 "Complete example of rdf:ID reifying a property element". -/
def example20 : DocumentII := mkDoc "http://example.org/example20.rdf" [
  rE "RDF" [xA "base" "http://example.org/triples/"] (ind [
    rE "Description" [rA "about" "http://example.org/"] (ind [
      exE "prop" [rA "ID" "triple1"] [tx "blah"]])])]

theorem example20_graph : checkPos example20 [] [
    T (I "http://example.org/") (exNS ++ "prop") (L "blah"),
    T (I "http://example.org/triples/#triple1") (rdf "type") (I (rdf "Statement")),
    T (I "http://example.org/triples/#triple1") (rdf "subject") (I "http://example.org/"),
    T (I "http://example.org/triples/#triple1") (rdf "predicate") (I (exNS ++ "prop")),
    T (I "http://example.org/triples/#triple1") (rdf "object") (L "blah")] = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfXml
