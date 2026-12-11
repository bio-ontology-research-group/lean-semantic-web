import Owl2Verify.SemWeb.Full.RdfXml.Harness

/-!
# RDF 1.1 XML Syntax: a sample of the official test suite

Test cases of <https://www.w3.org/2013/RDFXMLTests/> (manifest of 2014, saved under
`semweb-audit-scratch/full/rdf-xml/src/tests/`), hand-transcribed as Information Sets: the
XML parser's work (entity and character references, attribute value normalisation, namespace
resolution, `xml:base`) is done by hand, comments of the files' headers are dropped (they are
outside the document element).  The base URI of each document is the test file's URL (the
manifest's convention).  Expected graphs are the test's `.nt` file, with an explicit blank-node
renaming (`checkPos`).  Negative syntax tests must be rejected (`checkNeg`).

The theorem name gives the test: directory and file name.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-- Test base URI. -/
def tb (path : String) : String := "http://www.w3.org/2013/RDFXMLTests/" ++ path ++ ".rdf"

/-- A test document `<rdf:RDF> cs </rdf:RDF>` at the test's URL. -/
def rdfT (path : String) (cs : List Item) : DocumentII := rdfDoc (tb path) [] cs

/-- Positive test that should also give at least one warning (§5.1 "SHOULD generate a
warning"). -/
def checkWarn (d : DocumentII) : Bool :=
  match parse testParams d with
  | .ok o => !o.warnings.isEmpty
  | .error _ => false

def randNS : String := "http://random.ioctl.org/#"
def rndE (l : String) (as : List AttrII) (cs : List Item) : Item := nsE "random" randNS l as cs
def rndA (l v : String) : AttrII := nsA "random" randNS l v
def fooNS : String := "http://foo/"

/-! ## Positive parser tests (TestXMLEval) -/

/-- amp-in-url/test001: `&#38;` in an attribute value (resolved by the XML parser). -/
theorem amp_in_url_test001 : checkPos (rdfT "amp-in-url/test001" [
    rE "Description" [rA "about" "http://example/q?abc=1&def=2"] (ind [
      rE "value" [] [tx "xxx"]])]) [] [
    T (I "http://example/q?abc=1&def=2") (rdf "value") (L "xxx")] = true := by decide +kernel

/-- datatypes/test001: a datatyped literal, and one with both datatype and xml:lang (the
language is ignored). -/
theorem datatypes_test001 : checkPos (rdfT "datatypes/test001" [
    rE "Description" [rA "about" "http://example.org/foo"] (ind [
      egE "bar" [rA "datatype" (xsdNS ++ "integer")] [tx "10"],
      egE "baz" [rA "datatype" (xsdNS ++ "integer"), xA "lang" "fr"] [tx "10"]])]) [] [
    T (I "http://example.org/foo") (egNS ++ "bar") (TL "10" (xsdNS ++ "integer")),
    T (I "http://example.org/foo") (egNS ++ "baz") (TL "10" (xsdNS ++ "integer"))] = true := by
  decide +kernel

/-- datatypes/test002: ill-typed lexical forms are kept. -/
theorem datatypes_test002 : checkPos (rdfT "datatypes/test002" [
    rE "Description" [rA "about" "http://example.org/foo"] (ind [
      egE "bar" [rA "datatype" (xsdNS ++ "integer")] [tx "flargh"]])]) [] [
    T (I "http://example.org/foo") (egNS ++ "bar") (TL "flargh" (xsdNS ++ "integer"))] = true := by
  decide +kernel

/-- rdf-containers-syntax-vs-schema/test001: rdf:li in an rdf:Bag. -/
theorem containers_test001 : checkPos (rdfT "rdf-containers-syntax-vs-schema/test001" [
    rE "Bag" [] (ind [rE "li" [] [tx "1"], rE "li" [] [tx "2"]])]) [("bag", G 0)] [
    T (B "bag") (rdf "type") (I (rdf "Bag")),
    T (B "bag") (rdf "_1") (L "1"),
    T (B "bag") (rdf "_2") (L "2")] = true := by decide +kernel

/-- rdf-containers-syntax-vs-schema/test004: rdf:li with rdf:ID (reification with predicate
rdf:_1), with parseType Literal and Resource, and with property attributes. -/
theorem containers_test004 :
    let p := "rdf-containers-syntax-vs-schema/test004"
    checkPos (rdfT p [
      nsE "foo" fooNS "Bar" [] (ind [
        rE "li" [rA "ID" "e1"] [tx "1"],
        rE "li" [rA "parseType" "Literal"] [tx "2"],
        rE "li" [rA "parseType" "Resource"] (ind [
          rE "type" [rA "resource" "http://foo/Bar"] []]),
        rE "li" [rA "ID" "e4", nsA "foo" fooNS "bar" "foobar"] []])])
      [("bar", G 0), ("res", G 1), ("res2", G 2)] [
      T (B "bar") (rdf "type") (I "http://foo/Bar"),
      T (B "bar") (rdf "_1") (L "1"),
      T (I (tb p ++ "#e1")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#e1")) (rdf "subject") (B "bar"),
      T (I (tb p ++ "#e1")) (rdf "predicate") (I (rdf "_1")),
      T (I (tb p ++ "#e1")) (rdf "object") (L "1"),
      T (B "bar") (rdf "_2") (TL "2" (rdf "XMLLiteral")),
      T (B "bar") (rdf "_3") (B "res"),
      T (B "res") (rdf "type") (I "http://foo/Bar"),
      T (B "bar") (rdf "_4") (B "res2"),
      T (I (tb p ++ "#e4")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#e4")) (rdf "subject") (B "bar"),
      T (I (tb p ++ "#e4")) (rdf "predicate") (I (rdf "_4")),
      T (I (tb p ++ "#e4")) (rdf "object") (B "res2"),
      T (B "res2") (fooNS ++ "bar") (L "foobar")] = true := by decide +kernel

/-- rdf-containers-syntax-vs-schema/test006: rdf:_n as property attributes. -/
theorem containers_test006 :
    let p := "rdf-containers-syntax-vs-schema/test006"
    checkPos (rdfT p [
      rE "Seq" [rA "ID" "e1", rA "_3" "3", rA "value" "foobar"] [],
      rE "Alt" [rA "about" "#e2", rA "_2" "2", rA "value" "foobar"] (ind [
        rE "value" [] [tx "barfoo"]]),
      rE "Bag" [] []]) [("bag", G 0)] [
      T (I (tb p ++ "#e1")) (rdf "type") (I (rdf "Seq")),
      T (I (tb p ++ "#e1")) (rdf "_3") (L "3"),
      T (I (tb p ++ "#e1")) (rdf "value") (L "foobar"),
      T (I (tb p ++ "#e2")) (rdf "type") (I (rdf "Alt")),
      T (I (tb p ++ "#e2")) (rdf "_2") (L "2"),
      T (I (tb p ++ "#e2")) (rdf "value") (L "foobar"),
      T (I (tb p ++ "#e2")) (rdf "value") (L "barfoo"),
      T (B "bag") (rdf "type") (I (rdf "Bag"))] = true := by decide +kernel

/-- rdf-element-not-mandatory/test001: the grammar starts at nodeElement (7.2.1). -/
theorem element_not_mandatory_test001 : checkPos
    (mkDoc (tb "rdf-element-not-mandatory/test001") [
      dE "http://example.org/terms#" "Book" [] (ind [
        dE "http://example.org/terms#" "title" [] [tx "Dogs in Hats"]])]) [("a", G 0)] [
    T (B "a") (rdf "type") (I "http://example.org/terms#Book"),
    T (B "a") "http://example.org/terms#title" (L "Dogs in Hats")] = true := by decide +kernel

/-- rdf-ns-prefix-confusion/test0010: RDF names through the default namespace. -/
theorem ns_prefix_confusion_test0010 : checkPos
    (mkDoc (tb "rdf-ns-prefix-confusion/test0010") [
      dE rdfNS "RDF" [] (ind [
        dE rdfNS "Description" [rA "about" "http://example.org/resource/",
          egA "property" "bar"] []])]) [] [
    T (I "http://example.org/resource/") (egNS ++ "property") (L "bar")] = true := by
  decide +kernel

/-- rdf-ns-prefix-confusion/test0014: an unprefixed `li` element in the RDF namespace. -/
theorem ns_prefix_confusion_test0014 :
    let p := "rdf-ns-prefix-confusion/test0014"
    checkPos (mkDoc (tb p) [
      dE rdfNS "RDF" [] (ind [
        dE rdfNS "Seq" [rA "ID" "container"] (ind [dE rdfNS "li" [] [tx "bar"]])])]) [] [
      T (I (tb p ++ "#container")) (rdf "type") (I (rdf "Seq")),
      T (I (tb p ++ "#container")) (rdf "_1") (L "bar")] = true := by decide +kernel

/-- rdf-ns-prefix-confusion/test0005: parseType Resource. -/
theorem ns_prefix_confusion_test0005 : checkPos (rdfT "rdf-ns-prefix-confusion/test0005" [
    rE "Description" [rA "about" "http://example.org/resource1/"] (ind [
      egE "property" [rA "parseType" "Resource"] (ind [
        egE "property2" [] [tx "bar"]])])]) [("genid", G 0)] [
    T (I "http://example.org/resource1/") (egNS ++ "property") (B "genid"),
    T (B "genid") (egNS ++ "property2") (L "bar")] = true := by decide +kernel

/-- rdf-charmod-uris/test001: a non-ASCII IRI is kept as is (the `.nt` file's `é` is an
N-Triples escape of the same character). -/
theorem charmod_uris_test001 : checkPos (rdfDoc (tb "rdf-charmod-uris/test001") [] [
    rE "Description" [rA "about" "http://example.org/#André"] (ind [
      nsE "eg" "http://example.org/#" "owes" [] [tx "2000"]])]) [] [
    T (I "http://example.org/#André") "http://example.org/#owes" (L "2000")] = true := by
  decide +kernel

/-- The `string-value` of that IRI: N-Triples needs no escape for `é`. -/
theorem charmod_uris_stringValue :
    (I "http://example.org/#André").stringValue = "<http://example.org/#André>" := by decide

/-- rdf-charmod-literals/test001: property attribute on an empty property element. -/
theorem charmod_literals_test001 : checkPos (rdfT "rdf-charmod-literals/test001" [
    rE "Description" [rA "about" "http://www.w3.org/TR/2002/WD-charmod-20020220"] (ind [
      egE "Creator" [egA "named" "Dürst"] []])]) [("a", G 0)] [
    T (B "a") (egNS ++ "named") (L "Dürst"),
    T (I "http://www.w3.org/TR/2002/WD-charmod-20020220") (egNS ++ "Creator") (B "a")] = true := by
  decide +kernel

/-- rdfms-difference-between-ID-and-about/test1. -/
theorem id_and_about_test1 :
    let p := "rdfms-difference-between-ID-and-about/test1"
    checkPos (rdfT p [rE "Description" [rA "ID" "foo"] (ind [rE "value" [] [tx "abc"]])]) [] [
      T (I (tb p ++ "#foo")) (rdf "value") (L "abc")] = true := by decide +kernel

/-- rdfms-duplicate-member-props/test001: duplicate rdf:_1 arcs are kept. -/
theorem duplicate_member_props_test001 : checkPos (rdfT "rdfms-duplicate-member-props/test001" [
    rE "Bag" [rA "about" "http://example.org/foo"] (ind [
      rE "_1" [rA "resource" "http://example.org/a"] [],
      rE "_1" [rA "resource" "http://example.org/b"] []])]) [] [
    T (I "http://example.org/foo") (rdf "type") (I (rdf "Bag")),
    T (I "http://example.org/foo") (rdf "_1") (I "http://example.org/a"),
    T (I "http://example.org/foo") (rdf "_1") (I "http://example.org/b")] = true := by
  decide +kernel

/-! ### rdfms-empty-property-elements -/

/-- The node element `random:bar` with one property element `e`. -/
def emptyPropDoc (path : String) (e : Item) : DocumentII :=
  rdfT path [rE "Description" [rA "about" (randNS ++ "bar")] (ind [e])]

theorem empty_property_elements_test001 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test001"
      (rndE "someProperty" [rA "resource" (randNS ++ "foo")] [])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (I (randNS ++ "foo"))] = true := by
  decide +kernel

theorem empty_property_elements_test002 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test002" (rndE "someProperty" [] [])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (L "")] = true := by decide +kernel

theorem empty_property_elements_test004 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test004"
      (rndE "someProperty" [rA "parseType" "Resource"] [])) [("a1", G 0)] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (B "a1")] = true := by decide +kernel

theorem empty_property_elements_test012 :
    let p := "rdfms-empty-property-elements/test012"
    checkPos (emptyPropDoc p (rndE "someProperty" [rA "ID" "foo", rA "parseType" "Resource"] []))
      [("a1", G 0)] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (B "a1"),
      T (I (tb p ++ "#foo")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#foo")) (rdf "subject") (I (randNS ++ "bar")),
      T (I (tb p ++ "#foo")) (rdf "predicate") (I (randNS ++ "someProperty")),
      T (I (tb p ++ "#foo")) (rdf "object") (B "a1")] = true := by decide +kernel

theorem empty_property_elements_test013 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test013"
      (rndE "someProperty" [rA "resource" (randNS ++ "foo"), rndA "prop2" "baz"] [])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (I (randNS ++ "foo")),
    T (I (randNS ++ "foo")) (randNS ++ "prop2") (L "baz")] = true := by decide +kernel

/-- test016: a processing instruction as the only content leaves the element empty. -/
theorem empty_property_elements_test016 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test016"
      (rndE "someProperty" [rA "resource" (randNS ++ "foo")]
        [.pi "a" "processing    instruction"])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (I (randNS ++ "foo"))] = true := by
  decide +kernel

/-- test017: a comment as the only content leaves the element empty. -/
theorem empty_property_elements_test017 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test017"
      (rndE "someProperty" [rA "resource" (randNS ++ "foo")] [.comment " A comment "])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (I (randNS ++ "foo"))] = true := by
  decide +kernel

/-! ### rdfms-syntax-incomplete (rdf:nodeID) -/

theorem syntax_incomplete_test001 : checkPos (rdfT "rdfms-syntax-incomplete/test001" [
    rE "Description" [rA "nodeID" "a"] (ind [egE "property" [rA "nodeID" "a"] []])])
    [("j0", .named "a")] [T (B "j0") (egNS ++ "property") (B "j0")] = true := by decide +kernel

theorem syntax_incomplete_test002 : checkPos (rdfT "rdfms-syntax-incomplete/test002" [
    rE "Description" [rA "nodeID" "a"] (ind [egE "property1" [rA "nodeID" "a"] []]),
    rE "Description" [] (ind [
      egE "property2" [] (ind [
        rE "Description" [rA "nodeID" "b"] (ind [egE "property3" [rA "nodeID" "a"] []])])])])
    [("j0A", .named "a"), ("j1B", .named "b"), ("j2", G 0)] [
    T (B "j0A") (egNS ++ "property1") (B "j0A"),
    T (B "j2") (egNS ++ "property2") (B "j1B"),
    T (B "j1B") (egNS ++ "property3") (B "j0A")] = true := by decide +kernel

theorem syntax_incomplete_test003 : checkPos (rdfT "rdfms-syntax-incomplete/test003" [
    rE "Description" [rA "nodeID" "a", egA "property1" "value"] []])
    [("j0A", .named "a")] [T (B "j0A") (egNS ++ "property1") (L "value")] = true := by
  decide +kernel

theorem syntax_incomplete_test004 :
    let p := "rdfms-syntax-incomplete/test004"
    checkPos (rdfT p [
      rE "Description" [] (ind [egE "property1" [rA "ID" "reify", rA "nodeID" "a"] []]),
      rE "Description" [] (ind [egE "property2" [rA "nodeID" "a"] []])])
      [("j0", G 0), ("j1A", .named "a"), ("j2", G 1)] [
      T (B "j0") (egNS ++ "property1") (B "j1A"),
      T (I (tb p ++ "#reify")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#reify")) (rdf "subject") (B "j0"),
      T (I (tb p ++ "#reify")) (rdf "predicate") (I (egNS ++ "property1")),
      T (I (tb p ++ "#reify")) (rdf "object") (B "j1A"),
      T (B "j2") (egNS ++ "property2") (B "j1A")] = true := by decide +kernel

/-! ### rdfms-rdf-names-use (positive and warning cases) -/

theorem names_use_test010 : checkPos (rdfT "rdfms-rdf-names-use/test-010" [
    rE "object" [rA "about" "http://example.org/node"] []]) [] [
    T (I "http://example.org/node") (rdf "type") (I (rdf "object"))] = true := by decide +kernel

theorem names_use_test015 : checkPos (rdfT "rdfms-rdf-names-use/test-015" [
    rE "_1" [rA "about" "http://example.org/node"] []]) [] [
    T (I "http://example.org/node") (rdf "type") (I (rdf "_1"))] = true := by decide +kernel

theorem names_use_test034 : checkPos (rdfT "rdfms-rdf-names-use/test-034" [
    rE "Description" [rA "about" "http://example.org/node1", rA "Alt" "string"] []]) [] [
    T (I "http://example.org/node1") (rdf "Alt") (L "string")] = true := by decide +kernel

/-- warn-001: `rdf:foo` as a node element: accepted, with a warning (§5.1). -/
theorem names_use_warn001 :
    let d := rdfT "rdfms-rdf-names-use/warn-001" [rE "foo" [rA "about" "http://example.org/node"] []]
    checkPos d [] [T (I "http://example.org/node") (rdf "type") (I (rdf "foo"))] = true ∧
    checkWarn d = true := by
  constructor <;> decide +kernel

/-- warn-003: `rdf:foo` as a property attribute: accepted, with a warning. -/
theorem names_use_warn003 :
    let d := rdfT "rdfms-rdf-names-use/warn-003"
      [rE "Description" [rA "about" "http://example.org/node1", rA "foo" "string"] []]
    checkPos d [] [T (I "http://example.org/node1") (rdf "foo") (L "string")] = true ∧
    checkWarn d = true := by
  constructor <;> decide +kernel

/-- rdfms-seq-representation/test001: parseType Resource around parseType Collection. -/
theorem seq_representation_test001 :
    let eg := "http://example.org/eg#"
    checkPos (rdfT "rdfms-seq-representation/test001" [
      rE "Description" [rA "about" (eg ++ "eric")] (ind [
        rE "type" [rA "parseType" "Resource"] (ind [
          nsE "eg" eg "intersectionOf" [rA "parseType" "Collection"] (ind [
            rE "Description" [rA "about" (eg ++ "Person")] [],
            rE "Description" [rA "about" (eg ++ "Male")] []])])])])
      [("a0", G 0), ("a1", G 1), ("a2", G 2)] [
      T (I (eg ++ "eric")) (rdf "type") (B "a0"),
      T (B "a0") (eg ++ "intersectionOf") (B "a1"),
      T (B "a1") (rdf "first") (I (eg ++ "Person")),
      T (B "a1") (rdf "rest") (B "a2"),
      T (B "a2") (rdf "first") (I (eg ++ "Male")),
      T (B "a2") (rdf "rest") (I (rdf "nil"))] = true := by decide +kernel

/-- rdfms-para196/test001: namespaces that merely resemble the RDF namespace are allowed. -/
theorem para196_test001 : checkPos (rdfT "rdfms-para196/test001" [
    rE "Description" [rA "about" "http://example.org/"] (ind [
      nsE "a" "http://www.w3.org/TR/REC-rdf-syntax" "foo" [] [tx "permitted"],
      nsE "b" "http://www.w3.org/TR/REC-rdf-syntax-blah-blah" "bar" [] [tx "also permitted"],
      nsE "c" "http://www.w3.org/TR/REC-rdf-syntax#" "baz" [] [tx "this one also permitted"]])])
    [] [
    T (I "http://example.org/") "http://www.w3.org/TR/REC-rdf-syntaxfoo" (L "permitted"),
    T (I "http://example.org/") "http://www.w3.org/TR/REC-rdf-syntax-blah-blahbar"
      (L "also permitted"),
    T (I "http://example.org/") "http://www.w3.org/TR/REC-rdf-syntax#baz"
      (L "this one also permitted")] = true := by decide +kernel

/-- rdfms-identity-anon-resources/test001. -/
theorem identity_anon_resources_test001 : checkPos (rdfT "rdfms-identity-anon-resources/test001" [
    rE "Description" [] (ind [egE "property" [] [tx "property value"]])]) [("j0", G 0)] [
    T (B "j0") (egNS ++ "property") (L "property value")] = true := by decide +kernel

/-- rdfms-not-id-and-resource-attr/test001: rdf:ID and a property attribute on an empty
property element. -/
theorem not_id_and_resource_attr_test001 :
    let p := "rdfms-not-id-and-resource-attr/test001"
    checkPos (rdfT p [
      rE "Description" [] (ind [egE "prop1" [rA "ID" "reify", egA "prop2" "val"] []])])
      [("j88090", G 0), ("j88091", G 1)] [
      T (B "j88091") (egNS ++ "prop2") (L "val"),
      T (B "j88090") (egNS ++ "prop1") (B "j88091"),
      T (I (tb p ++ "#reify")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#reify")) (rdf "subject") (B "j88090"),
      T (I (tb p ++ "#reify")) (rdf "predicate") (I (egNS ++ "prop1")),
      T (I (tb p ++ "#reify")) (rdf "object") (B "j88091")] = true := by decide +kernel

theorem not_id_and_resource_attr_test002 : checkPos (rdfT "rdfms-not-id-and-resource-attr/test002" [
    rE "Description" [] (ind [
      egE "prop1" [rA "resource" "http://example.org/object#uriRef", egA "prop2" "val"] []])])
    [("j88093", G 0)] [
    T (I "http://example.org/object#uriRef") (egNS ++ "prop2") (L "val"),
    T (B "j88093") (egNS ++ "prop1") (I "http://example.org/object#uriRef")] = true := by
  decide +kernel

/-- rdfms-reification-required/test001. -/
theorem reification_required_test001 : checkPos (rdfT "rdfms-reification-required/test001" [
    rE "Description" [rA "about" "http://example.org/", nsA "eg" "http://example.org#" "prop" "10"]
      []]) [] [
    T (I "http://example.org/") "http://example.org#prop" (L "10")] = true := by decide +kernel

/-! ### xmlbase -/

/-- `<rdf:RDF xml:base="b"> cs </rdf:RDF>` at the test URL. -/
def baseT (path b : String) (cs : List Item) : DocumentII := rdfDoc (tb path) [xA "base" b] cs

theorem xmlbase_test001 : checkPos (baseT "xmlbase/test001" "http://example.org/dir/file" [
    rE "Description" [rA "ID" "frag", egA "value" "v"] []]) [] [
    T (I "http://example.org/dir/file#frag") (egNS ++ "value") (L "v")] = true := by decide +kernel

theorem xmlbase_test002 : checkPos (baseT "xmlbase/test002" "http://example.org/dir/file" [
    rE "Description" [] (ind [egE "value" [rA "resource" "relFile"] []])]) [("j0", G 0)] [
    T (B "j0") (egNS ++ "value") (I "http://example.org/dir/relFile")] = true := by decide +kernel

theorem xmlbase_test004 : checkPos (baseT "xmlbase/test004" "http://example.org/dir/file" [
    rE "Description" [] (ind [egE "value" [rA "ID" "frag"] [tx "v"]])]) [("j0", G 0)] [
    T (B "j0") (egNS ++ "value") (L "v"),
    T (I "http://example.org/dir/file#frag") (rdf "type") (I (rdf "Statement")),
    T (I "http://example.org/dir/file#frag") (rdf "subject") (B "j0"),
    T (I "http://example.org/dir/file#frag") (rdf "predicate") (I (egNS ++ "value")),
    T (I "http://example.org/dir/file#frag") (rdf "object") (L "v")] = true := by decide +kernel

/-- xmlbase/test008: `rdf:about=""` is the base (§5.3). -/
theorem xmlbase_test008 : checkPos (baseT "xmlbase/test008" "http://example.org/dir/file" [
    egE "type" [rA "about" ""] []]) [] [
    T (I "http://example.org/dir/file") (rdf "type") (I (egNS ++ "type"))] = true := by
  decide +kernel

/-- xmlbase/test011: base without a path (§5.3 implementation note). -/
theorem xmlbase_test011 : checkPos (baseT "xmlbase/test011" "http://example.org" [
    egE "type" [rA "about" "relfile"] []]) [] [
    T (I "http://example.org/relfile") (rdf "type") (I (egNS ++ "type"))] = true := by
  decide +kernel

/-- xmlbase/test013: the base's fragment is ignored (§5.3 note). -/
theorem xmlbase_test013 : checkPos (baseT "xmlbase/test013" "http://example.org/dir/file#frag" [
    egE "type" [rA "about" ""] [],
    rE "Description" [rA "ID" "foo"] (ind [egE "value" [rA "resource" "relpath"] []])]) [] [
    T (I "http://example.org/dir/file") (rdf "type") (I (egNS ++ "type")),
    T (I "http://example.org/dir/file#foo") (egNS ++ "value") (I "http://example.org/dir/relpath")] =
    true := by decide +kernel

/-- xmlbase/test014: the same rdf:ID under two different bases (constraint-id is about the
pair). -/
theorem xmlbase_test014 :
    let p := "xmlbase/test014"
    checkPos (rdfT p [
      rE "Description" [xA "base" "http://example.org/dir/file", rA "ID" "frag", egA "value" "v"] [],
      rE "Description" [rA "ID" "frag", egA "value" "v"] []]) [] [
      T (I "http://example.org/dir/file#frag") (egNS ++ "value") (L "v"),
      T (I (tb p ++ "#frag")) (egNS ++ "value") (L "v")] = true := by decide +kernel

/-! ### xml:lang, unrecognised xml attributes, XML literals -/

theorem xmllang_test004 : checkPos (rdfT "rdfms-xmllang/test004" [
    rE "Description" [rA "about" "http://example.org/node"] (ind [
      egE "property" [xA "lang" "fr"] [tx "chat"]])]) [] [
    T (I "http://example.org/node") (egNS ++ "property") (LL "chat" "fr")] = true := by
  decide +kernel

theorem xmllang_test006 : checkPos (rdfT "rdfms-xmllang/test006" [
    rE "Description" [rA "about" "http://example.org/node", xA "lang" "fr",
      egA "property" "chat"] []]) [] [
    T (I "http://example.org/node") (egNS ++ "property") (LL "chat" "fr")] = true := by
  decide +kernel

/-- rdfms-xmllang/test001: an XML literal ignores xml:lang (none here); value "chat". -/
theorem xmllang_test001 : checkPos (rdfT "rdfms-xmllang/test001" [
    rE "Description" [rA "about" "http://example.org/node"] (ind [
      egE "property" [rA "parseType" "Literal"] [tx "chat"]])]) [] [
    T (I "http://example.org/node") (egNS ++ "property") (TL "chat" (rdf "XMLLiteral"))] = true := by
  decide +kernel

/-- unrecognised-xml-attributes/test001: `xml:space`, `xml:foo` are removed (§6.1.2). -/
theorem unrecognised_xml_attributes_test001 :
    let s := "http://example.org/schema#"
    checkPos (rdfT "unrecognised-xml-attributes/test001" [
      rE "Description" [rA "about" "http://example.org/thing"] (ind [
        nsE "ex" s "prop1" [xA "space" "default"] [tx "blah"],
        nsE "ex" s "prop2" [xA "foo" "anything"] [tx "more"]])]) [] [
      T (I "http://example.org/thing") (s ++ "prop1") (L "blah"),
      T (I "http://example.org/thing") (s ++ "prop2") (L "more")] = true := by decide +kernel

/-- unrecognised-xml-attributes/test002: an unprefixed attribute whose name begins with `xml`
is removed. -/
theorem unrecognised_xml_attributes_test002 :
    let s := "http://example.org/schema#"
    checkPos (rdfT "unrecognised-xml-attributes/test002" [
      rE "Description" [rA "about" "http://example.org/thing"] (ind [
        nsE "ex" s "prop1" [bareA "xmlnewthing" "anything"] [tx "stuff"]])]) [] [
      T (I "http://example.org/thing") (s ++ "prop1") (L "stuff")] = true := by decide +kernel

/-- xml-canon/test001: `<br />` gives the literal `<br></br>` (with the sample serialiser). -/
theorem xml_canon_test001 : checkPos (rdfT "xml-canon/test001" [
    rE "Description" [rA "about" "http://www.example.org/a"] (ind [
      egE "prop" [rA "parseType" "Literal"] [.element none "br" none [] [] "" []]])]) [] [
    T (I "http://www.example.org/a") (egNS ++ "prop") (TL "<br></br>" (rdf "XMLLiteral"))] =
    true := by decide +kernel

/-! ## Negative parser tests (TestXMLNegativeSyntax) -/

/-- rdf-containers-syntax-vs-schema/error001: rdf:li as a property attribute. -/
theorem containers_error001 : checkNeg (rdfT "rdf-containers-syntax-vs-schema/error001" [
    nsE "foo" fooNS "bar" [rA "li" "1"] []]) = true := by decide +kernel

/-- rdfms-abouteach/error001: rdf:aboutEach (oldTerms). -/
theorem abouteach_error001 : checkNeg (rdfT "rdfms-abouteach/error001" [
    rE "Bag" [rA "ID" "node"] (ind [rE "li" [rA "resource" "http://example.org/node2"] []]),
    rE "Description" [rA "aboutEach" "#node"] [tx "\n  "]]) = true := by decide +kernel

/-- rdfms-abouteach/error002: rdf:aboutEachPrefix (oldTerms). -/
theorem abouteach_error002 : checkNeg (rdfT "rdfms-abouteach/error002" [
    rE "Description" [rA "about" "http://example.org/node"] (ind [egE "property" [] [tx "foo"]]),
    rE "Description" [rA "aboutEachPrefix" "http://example.org/"] (ind [
      nsE "dc" dcNS "creator" [] [tx "me"]])]) = true := by decide +kernel

/-- rdfms-difference-between-ID-and-about/error1: the same rdf:ID twice under one base
(constraint-id). -/
theorem id_and_about_error1 : checkNeg (rdfT "rdfms-difference-between-ID-and-about/error1" [
    rE "Description" [rA "ID" "foo"] (ind [rE "value" [] [tx "abc"]]),
    rE "Description" [rA "ID" "foo"] (ind [rE "value" [] [tx "abc"]])]) = true := by
  decide +kernel

/-- rdfms-empty-property-elements/error001 and error002 (the same Infoset: they differ only
in the empty-element tag): parseType Literal with rdf:resource. -/
theorem empty_property_elements_error001_002 : checkNeg
    (emptyPropDoc "rdfms-empty-property-elements/error001"
      (rndE "someProperty" [rA "parseType" "Literal", rA "resource" (randNS ++ "foo")] [])) =
    true := by decide +kernel

/-- rdfms-empty-property-elements/error003: parseType Literal with a property attribute. -/
theorem empty_property_elements_error003 : checkNeg
    (emptyPropDoc "rdfms-empty-property-elements/error003"
      (rndE "someProperty" [rndA "prop2" "baz", rA "parseType" "Literal"] [])) = true := by
  decide +kernel

/-- rdfms-syntax-incomplete/error001 – error006: rdf:nodeID values that are not NCNames, and
rdf:nodeID together with rdf:ID, rdf:about or rdf:resource. -/
theorem syntax_incomplete_errors :
    checkNeg (rdfT "rdfms-syntax-incomplete/error001" [
      rE "Description" [rA "nodeID" "333-555-666"] []]) = true ∧
    checkNeg (rdfT "rdfms-syntax-incomplete/error002" [
      rE "Description" [rA "nodeID" "_:bnode"] []]) = true ∧
    checkNeg (rdfT "rdfms-syntax-incomplete/error003" [
      rE "Description" [] (ind [egE "prop" [rA "nodeID" "q:name"] []])]) = true ∧
    checkNeg (rdfT "rdfms-syntax-incomplete/error004" [
      rE "Description" [rA "nodeID" "a", rA "ID" "b"] []]) = true ∧
    checkNeg (rdfT "rdfms-syntax-incomplete/error005" [
      rE "Description" [rA "nodeID" "a", rA "about" "http://example.org/"] []]) = true ∧
    checkNeg (rdfT "rdfms-syntax-incomplete/error006" [
      rE "Description" [] (ind [
        egE "prop" [rA "nodeID" "a", rA "resource" "http://www.example.org/"] []])]) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- rdfms-rdf-id/error001 – error007: rdf:ID values that are not NCNames (including one that
starts with the combining character U+0301), and rdf:bagID (oldTerms). -/
theorem rdf_id_errors :
    checkNeg (rdfT "rdfms-rdf-id/error001" [rE "Description" [rA "ID" "333-555-666"] []]) = true ∧
    checkNeg (rdfT "rdfms-rdf-id/error002" [rE "Description" [rA "ID" "_:xx"] []]) = true ∧
    checkNeg (rdfT "rdfms-rdf-id/error003" [
      rE "Description" [] (ind [egE "prop" [rA "ID" "q:name"] []])]) = true ∧
    checkNeg (rdfT "rdfms-rdf-id/error004" [
      rE "Description" [rA "ID" "a/b", egA "prop" "val"] []]) = true ∧
    checkNeg (rdfT "rdfms-rdf-id/error005" [
      rE "Description" [rA "ID" (String.ofList [Char.ofNat 0x301, 'b', 'b']), egA "prop" "val"] []]) =
      true ∧
    checkNeg (rdfT "rdfms-rdf-id/error006" [rE "Description" [rA "bagID" "333-555-666"] []]) = true ∧
    checkNeg (rdfT "rdfms-rdf-id/error007" [
      rE "Description" [] (ind [egE "prop" [rA "bagID" "q:name"] []])]) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- rdfms-rdf-names-use/error-001 – error-010: forbidden node element names (RDF, ID, about,
bagID, parseType, resource, nodeID, li, aboutEach, aboutEachPrefix). -/
theorem names_use_node_element_errors :
    (["RDF", "ID", "about", "bagID", "parseType", "resource", "nodeID", "li", "aboutEach",
      "aboutEachPrefix"].all fun n =>
      checkNeg (rdfT "rdfms-rdf-names-use/error-0xx" [rE n [] []])) = true := by decide +kernel

/-- rdfms-rdf-names-use/error-011 – error-020: forbidden property element names
(Description, RDF, ID, about, bagID, parseType, resource, nodeID, aboutEach, aboutEachPrefix). -/
theorem names_use_property_element_errors :
    (["Description", "RDF", "ID", "about", "bagID", "parseType", "resource", "nodeID",
      "aboutEach", "aboutEachPrefix"].all fun n =>
      checkNeg (rdfT "rdfms-rdf-names-use/error-0xx" [
        rE "Description" [rA "about" "http://example.org/node1"] (ind [
          rE n [rA "resource" "http://example.org/node2"] []])])) = true := by decide +kernel

/-! ## Further checks of rules the sample does not exercise (own cases, not from the suite) -/

/-- §5.1: a namespace name extending the RDF namespace IRI is rejected. -/
theorem own_forbidden_namespace : checkNeg (rdfT "own/ns" [
    rE "Description" [] (ind [nsE "x" (rdfNS ++ "more") "p" [] [tx "v"]])]) = true := by
  decide +kernel

/-- §6.1.4: an unqualified attribute other than ID, about, resource, parseType, type is
forbidden; the five listed ones are read as RDF names. -/
theorem own_unqualified_attributes :
    checkNeg (rdfT "own/unq" [rE "Description" [bareA "nodeID" "a"] []]) = true ∧
    checkPos (rdfT "own/unq" [rE "Description" [bareA "about" "http://example.org/x",
      bareA "type" "http://example.org/C"] []]) [] [
      T (I "http://example.org/x") (rdf "type") (I "http://example.org/C")] = true := by
  constructor <;> decide +kernel

/-- §6.1.4: `rdf:about` and unqualified `about` together are illegal. -/
theorem own_about_twice : checkNeg (rdfT "own/about2" [
    rE "Description" [rA "about" "http://example.org/x", bareA "about" "http://example.org/x"] []]) =
    true := by decide +kernel

/-- 7.2.9: rdf:RDF has no attributes (other than xml: and namespace declarations). -/
theorem own_rdf_attributes :
    checkNeg (rdfDoc "http://example.org/d" [rA "about" "http://example.org/x"] []) = true ∧
    checkPos (rdfDoc "http://example.org/d" [xA "lang" "en"] [
      rE "Description" [rA "about" "http://example.org/x", egA "p" "v"] []]) [] [
      T (I "http://example.org/x") (egNS ++ "p") (LL "v" "en")] = true := by
  constructor <;> decide +kernel

/-- 7.2.19: an empty collection gives rdf:nil; 7.2.20: an unknown parseType is treated as
"Literal". -/
theorem own_empty_collection_and_other_parseType :
    checkPos (rdfT "own/coll" [rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "parseType" "Collection"] []])]) [] [
      T (I "http://example.org/x") (egNS ++ "p") (I (rdf "nil"))] = true ∧
    checkPos (rdfT "own/other" [rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "parseType" "Weird"] [egE "q" [] [tx "z"]]])]) [] [
      T (I "http://example.org/x") (egNS ++ "p") (TL "<eg:q>z</eg:q>" (rdf "XMLLiteral"))] =
      true := by
  constructor <;> decide +kernel

/-- 7.2.16 / 7.2.13: non-white-space text between property elements is an error; white space
only content is a literal. -/
theorem own_text_cases :
    checkNeg (rdfT "own/t1" [rE "Description" [] [tx "oops", egE "p" [] []]]) = true ∧
    checkPos (rdfT "own/t2" [rE "Description" [rA "about" "http://example.org/x"] [
      egE "p" [] [tx "  "]]]) [] [T (I "http://example.org/x") (egNS ++ "p") (L "  ")] = true := by
  constructor <;> decide +kernel

end Owl2Verify.SemWeb.Full.RdfXml
