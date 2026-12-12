import Owl2Verify.SemWeb.Full.RdfXml.Suite
import Owl2Verify.SemWeb.Full.RdfXml.Examples

/-!
# RDF 1.1 XML Syntax: a second sample of the official test suite (completion pass)

Further cases of <https://www.w3.org/2013/RDFXMLTests/> (saved under
`semweb-audit-scratch/full/rdf-xml/src/tests/`), transcribed by hand as Information Sets in the
same way as `Suite.lean`; expected graphs from the tests' `.nt` files.  Comments inside the
document element are kept as comment items where the file has them between node elements.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## Positive parser tests (TestXMLEval) -/

/-- rdf-charmod-uris/test002: a %-escaped IRI is kept as written. -/
theorem charmod_uris_test002 : checkPos (rdfT "rdf-charmod-uris/test002" [
    .comment " The %C3%A9 below corresponds to é ... ",
    rE "Description" [rA "about" "http://example.org/#Andr%C3%A9"] (ind [
      nsE "eg" "http://example.org/#" "owes" [] [tx "2000"]])]) [] [
    T (I "http://example.org/#Andr%C3%A9") "http://example.org/#owes" (L "2000")] = true := by
  decide +kernel

/-- rdf-containers-syntax-vs-schema/test002: rdf:li counts only rdf:li elements; explicit
rdf:_1 and rdf:_3 do not move the counter. -/
theorem containers_test002 : checkPos (rdfT "rdf-containers-syntax-vs-schema/test002" [
    nsE "foo" fooNS "Bar" [] (ind [
      rE "_1" [] [tx "_1"], rE "li" [] [tx "1"], rE "_3" [] [tx "_3"], rE "li" [] [tx "2"]])])
    [("bag", G 0)] [
    T (B "bag") (rdf "type") (I (fooNS ++ "Bar")),
    T (B "bag") (rdf "_1") (L "_1"),
    T (B "bag") (rdf "_1") (L "1"),
    T (B "bag") (rdf "_3") (L "_3"),
    T (B "bag") (rdf "_2") (L "2")] = true := by decide +kernel

/-- rdf-containers-syntax-vs-schema/test003: rdf:li in a typed node element. -/
theorem containers_test003 : checkPos (rdfT "rdf-containers-syntax-vs-schema/test003" [
    nsE "foo" fooNS "Bar" [] (ind [rE "li" [] [tx "1"], rE "li" [] [tx "2"]])]) [("bar", G 0)] [
    T (B "bar") (rdf "type") (I (fooNS ++ "Bar")),
    T (B "bar") (rdf "_1") (L "1"),
    T (B "bar") (rdf "_2") (L "2")] = true := by decide +kernel

/-- rdf-containers-syntax-vs-schema/test007: nested rdf:li counters are per element. -/
theorem containers_test007 : checkPos (rdfT "rdf-containers-syntax-vs-schema/test007" [
    rE "Description" [] (ind [
      rE "li" [] (ind [
        rE "Description" [] (ind [rE "li" [] [tx "1"], rE "li" [] [tx "2"]])]),
      rE "li" [] [tx "2"]])]) [("d1", G 0), ("d2", G 1)] [
    T (B "d1") (rdf "_1") (B "d2"),
    T (B "d2") (rdf "_1") (L "1"),
    T (B "d2") (rdf "_2") (L "2"),
    T (B "d1") (rdf "_2") (L "2")] = true := by decide +kernel

/-- rdf-containers-syntax-vs-schema/test008: the counter starts again for each node element,
even with the same subject. -/
theorem containers_test008 : checkPos (rdfT "rdf-containers-syntax-vs-schema/test008" [
    rE "Description" [rA "about" "http://desc"] [tx " \n    ", rE "li" [] [tx "1"], tx "\n  "],
    rE "Description" [rA "about" "http://desc"] [tx " \n    ", rE "li" [] [tx "1-again"], tx "\n  "]])
    [] [
    T (I "http://desc") (rdf "_1") (L "1"),
    T (I "http://desc") (rdf "_1") (L "1-again")] = true := by decide +kernel

/-- rdfms-difference-between-ID-and-about/test2: rdf:ID with a non-ASCII character
(`&#xFC;`); the `.nt` file writes it as `ü`. -/
theorem id_and_about_test2 :
    let p := "rdfms-difference-between-ID-and-about/test2"
    checkPos (rdfT p [rE "Description" [rA "ID" "Dürst"] (ind [rE "value" [] [tx "abc"]])]) [] [
      T (I (tb p ++ "#Dürst")) (rdf "value") (L "abc")] = true := by decide +kernel

/-- rdfms-difference-between-ID-and-about/test3: the same with rdf:about="#Dürst". -/
theorem id_and_about_test3 :
    let p := "rdfms-difference-between-ID-and-about/test3"
    checkPos (rdfT p [rE "Description" [rA "about" "#Dürst"] (ind [rE "value" [] [tx "abc"]])]) [] [
      T (I (tb p ++ "#Dürst")) (rdf "value") (L "abc")] = true := by decide +kernel

/-! ### rdfms-empty-property-elements (the rest of the positive cases)

`<p/>` and `<p></p>` have the same Information Set, so test007–011 and test015 repeat the
Infosets of test001–006 and test014 under their own URLs. -/

/-- test003: empty parseType Literal gives the empty XML literal. -/
theorem empty_property_elements_test003 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test003"
      (rndE "someProperty" [rA "parseType" "Literal"] [])) [] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (TL "" (rdf "XMLLiteral"))] = true := by
  decide +kernel

/-- The reification triples of an empty property element with rdf:ID `foo` in test `p`. -/
def reifiedEmpty (p : String) (o : Term) : List Triple := [
  T (I (randNS ++ "bar")) (randNS ++ "someProperty") o,
  T (I (tb p ++ "#foo")) (rdf "type") (I (rdf "Statement")),
  T (I (tb p ++ "#foo")) (rdf "subject") (I (randNS ++ "bar")),
  T (I (tb p ++ "#foo")) (rdf "predicate") (I (randNS ++ "someProperty")),
  T (I (tb p ++ "#foo")) (rdf "object") o]

/-- test005: rdf:ID alone: empty literal, reified. -/
theorem empty_property_elements_test005 :
    let p := "rdfms-empty-property-elements/test005"
    checkPos (emptyPropDoc p (rndE "someProperty" [rA "ID" "foo"] [])) [] (reifiedEmpty p (L "")) =
      true := by decide +kernel

/-- test006: rdf:ID with parseType Resource: blank node, reified. -/
theorem empty_property_elements_test006 :
    let p := "rdfms-empty-property-elements/test006"
    checkPos (emptyPropDoc p (rndE "someProperty" [rA "ID" "foo", rA "parseType" "Resource"] []))
      [("a1", G 0)] (reifiedEmpty p (B "a1")) = true := by decide +kernel

/-- test007 – test011 and test015 (start and end tag instead of an empty-element tag). -/
theorem empty_property_elements_test007_to_015 :
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test007"
      (rndE "someProperty" [rA "resource" (randNS ++ "foo")] [])) [] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (I (randNS ++ "foo"))] = true ∧
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test008" (rndE "someProperty" [] [])) [] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (L "")] = true ∧
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test009"
      (rndE "someProperty" [rA "parseType" "Literal"] [])) [] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (TL "" (rdf "XMLLiteral"))] = true ∧
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test010"
      (rndE "someProperty" [rA "parseType" "Resource"] [])) [("a1", G 0)] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (B "a1")] = true ∧
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test011"
      (rndE "someProperty" [rA "ID" "foo"] [])) []
      (reifiedEmpty "rdfms-empty-property-elements/test011" (L "")) = true ∧
    checkPos (emptyPropDoc "rdfms-empty-property-elements/test015"
      (rndE "someProperty" [rndA "prop2" "baz"] [])) [("a1", G 0)] [
      T (I (randNS ++ "bar")) (randNS ++ "someProperty") (B "a1"),
      T (B "a1") (randNS ++ "prop2") (L "baz")] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- test014: a property attribute alone gives a blank node object. -/
theorem empty_property_elements_test014 : checkPos
    (emptyPropDoc "rdfms-empty-property-elements/test014"
      (rndE "someProperty" [rndA "prop2" "baz"] [])) [("a1", G 0)] [
    T (I (randNS ++ "bar")) (randNS ++ "someProperty") (B "a1"),
    T (B "a1") (randNS ++ "prop2") (L "baz")] = true := by decide +kernel

/-! ### rdfms-identity-anon-resources, rdfms-not-id-and-resource-attr, rdfms-uri-substructure -/

theorem identity_anon_resources_test002_to_005 :
    checkPos (rdfT "rdfms-identity-anon-resources/test002" [
      egE "node" [] (ind [egE "property" [] [tx "property value"]])]) [("j0", G 0)] [
      T (B "j0") (egNS ++ "property") (L "property value"),
      T (B "j0") (rdf "type") (I (egNS ++ "node"))] = true ∧
    checkPos (rdfT "rdfms-identity-anon-resources/test003" [rE "Bag" [] []]) [("j0", G 0)] [
      T (B "j0") (rdf "type") (I (rdf "Bag"))] = true ∧
    checkPos (rdfT "rdfms-identity-anon-resources/test004" [
      rE "Alt" [] (ind [rE "li" [] [tx "some value"]])]) [("j0", G 0)] [
      T (B "j0") (rdf "_1") (L "some value"),
      T (B "j0") (rdf "type") (I (rdf "Alt"))] = true ∧
    checkPos (rdfT "rdfms-identity-anon-resources/test005" [rE "Seq" [] []]) [("j0", G 0)] [
      T (B "j0") (rdf "type") (I (rdf "Seq"))] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- rdfms-not-id-and-resource-attr/test004: rdf:ID with rdf:resource reifies the triple. -/
theorem not_id_and_resource_attr_test004 :
    let p := "rdfms-not-id-and-resource-attr/test004"
    checkPos (rdfT p [rE "Description" [] (ind [
      egE "prop1" [rA "ID" "reify", rA "resource" "http://example.org/object"] []])])
      [("j88101", G 0)] [
      T (B "j88101") (egNS ++ "prop1") (I "http://example.org/object"),
      T (I (tb p ++ "#reify")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#reify")) (rdf "subject") (B "j88101"),
      T (I (tb p ++ "#reify")) (rdf "predicate") (I (egNS ++ "prop1")),
      T (I (tb p ++ "#reify")) (rdf "object") (I "http://example.org/object")] = true := by
  decide +kernel

/-- rdfms-not-id-and-resource-attr/test005: rdf:resource, rdf:ID and a property attribute. -/
theorem not_id_and_resource_attr_test005 :
    let p := "rdfms-not-id-and-resource-attr/test005"
    checkPos (rdfT p [rE "Description" [] (ind [
      egE "prop1" [rA "resource" "http://example.org/object", rA "ID" "reify", egA "prop2" "val"]
        []])])
      [("j88106", G 0)] [
      T (I "http://example.org/object") (egNS ++ "prop2") (L "val"),
      T (B "j88106") (egNS ++ "prop1") (I "http://example.org/object"),
      T (I (tb p ++ "#reify")) (rdf "type") (I (rdf "Statement")),
      T (I (tb p ++ "#reify")) (rdf "subject") (B "j88106"),
      T (I (tb p ++ "#reify")) (rdf "predicate") (I (egNS ++ "prop1")),
      T (I (tb p ++ "#reify")) (rdf "object") (I "http://example.org/object")] = true := by
  decide +kernel

/-- rdfms-uri-substructure/test001: a property element in a namespace ending in `/`. -/
theorem uri_substructure_test001 : checkPos (rdfT "rdfms-uri-substructure/test001" [
    rE "Description" [] (ind [egE "property" [] [tx "10"]])]) [("a", G 0)] [
    T (B "a") (egNS ++ "property") (L "10")] = true := by decide +kernel

/-! ### rdfms-xmllang -/

/-- test002: xml:lang does not apply to XML literals; test003: no xml:lang, plain literal;
test005: property attribute without xml:lang. -/
theorem xmllang_test002_003_005 :
    checkPos (rdfT "rdfms-xmllang/test002" [
      rE "Description" [rA "about" "http://example.org/node"] (ind [
        egE "property" [xA "lang" "fr", rA "parseType" "Literal"] [tx "chat"]])]) [] [
      T (I "http://example.org/node") (egNS ++ "property") (TL "chat" (rdf "XMLLiteral"))] = true ∧
    checkPos (rdfT "rdfms-xmllang/test003" [
      rE "Description" [rA "about" "http://example.org/node"] (ind [
        egE "property" [] [tx "chat"]])]) [] [
      T (I "http://example.org/node") (egNS ++ "property") (L "chat")] = true ∧
    checkPos (rdfT "rdfms-xmllang/test005" [
      rE "Description" [rA "about" "http://example.org/node", egA "property" "chat"] []]) [] [
      T (I "http://example.org/node") (egNS ++ "property") (L "chat")] = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ### rdf-ns-prefix-confusion (the rest) -/

theorem ns_prefix_confusion_more :
    checkPos (rdfT "rdf-ns-prefix-confusion/test0001" [
      .comment " Test rdf:about attribute - expect 1 triple ",
      rE "Description" [rA "about" "http://example.org/resource1/"] (ind [
        egE "property" [] [tx "bar"]])]) [] [
      T (I "http://example.org/resource1/") (egNS ++ "property") (L "bar")] = true ∧
    checkPos (rdfT "rdf-ns-prefix-confusion/test0003" [
      rE "Description" [rA "about" "http://example.org/resource1/"] (ind [
        .comment " 6.12 propertyElt part 4; 6.16 idRefAttr; 6.18 resourceAttr ",
        egE "property" [rA "resource" "http://example.org/resource2/"] []])]) [] [
      T (I "http://example.org/resource1/") (egNS ++ "property")
        (I "http://example.org/resource2/")] = true ∧
    checkPos (rdfT "rdf-ns-prefix-confusion/test0004" [
      rE "Description" [rA "ID" "foo"] (ind [egE "property" [] [tx "bar"]])]) [] [
      T (I (tb "rdf-ns-prefix-confusion/test0004" ++ "#foo")) (egNS ++ "property") (L "bar")] =
      true ∧
    checkPos (rdfT "rdf-ns-prefix-confusion/test0006" [
      rE "Description" [rA "about" "http://example.org/resource/",
        rA "type" "http://example.org/class/"] []]) [] [
      T (I "http://example.org/resource/") (rdf "type") (I "http://example.org/class/")] = true ∧
    checkPos (rdfT "rdf-ns-prefix-confusion/test0009" [
      rE "Description" [rA "about" "http://example.org/resource/", egA "property" "bar"] []]) [] [
      T (I "http://example.org/resource/") (egNS ++ "property") (L "bar")] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- test0011 – test0013: unprefixed RDF elements through a default namespace, with an
unprefixed `RDF` document element and prefixed `rdf:li`. -/
theorem ns_prefix_confusion_test0011_to_0013 :
    (["0011", "0012", "0013"].zip ["Seq", "Bag", "Alt"]).all (fun (n, c) =>
      let p := "rdf-ns-prefix-confusion/test" ++ n
      checkPos (mkDoc (tb p) [
        dE rdfNS "RDF" [] [tx "\n ", .comment " ... ", tx "\n  ",
          dE rdfNS c [rA "ID" "container"] (ind [rE "li" [] [tx "bar"]]), tx "\n"]]) [] [
        T (I (tb p ++ "#container")) (rdf "type") (I (rdf c)),
        T (I (tb p ++ "#container")) (rdf "_1") (L "bar")]) = true := by decide +kernel

/-! ### rdfms-rdf-names-use (the rest of the positive cases) -/

/-- test-001: rdf:Description with rdf:about and nothing else gives no triple. -/
theorem names_use_test001 : checkPos (rdfT "rdfms-rdf-names-use/test-001" [
    rE "Description" [rA "about" "http://example.org/node"] []]) [] [] = true := by decide +kernel

/-- test-002 – test-009, test-011 – test-014, test-016: RDF names as typed node elements. -/
theorem names_use_node_element_tests :
    ([("002", "Seq"), ("003", "Bag"), ("004", "Alt"), ("005", "Statement"), ("006", "Property"),
      ("007", "List"), ("008", "subject"), ("009", "predicate"), ("011", "type"),
      ("012", "value"), ("013", "first"), ("014", "rest"), ("016", "nil")].all fun (n, c) =>
      checkPos (rdfT ("rdfms-rdf-names-use/test-" ++ n) [
        rE c [rA "about" "http://example.org/node"] []]) [] [
        T (I "http://example.org/node") (rdf "type") (I (rdf c))]) = true := by decide +kernel

/-- test-017 – test-030: RDF names as property elements with rdf:resource; test-031: rdf:li
becomes rdf:_1. -/
theorem names_use_property_element_tests :
    ([("017", "Seq", "Seq"), ("018", "Bag", "Bag"), ("019", "Alt", "Alt"),
      ("020", "Statement", "Statement"), ("021", "Property", "Property"), ("022", "List", "List"),
      ("023", "subject", "subject"), ("024", "predicate", "predicate"),
      ("025", "object", "object"), ("026", "type", "type"), ("027", "value", "value"),
      ("028", "first", "first"), ("029", "rest", "rest"), ("030", "_1", "_1"),
      ("031", "li", "_1")].all fun (n, c, q) =>
      checkPos (rdfT ("rdfms-rdf-names-use/test-" ++ n) [
        rE "Description" [rA "about" "http://example.org/node1"] (ind [
          rE c [rA "resource" "http://example.org/node2"] []])]) [] [
        T (I "http://example.org/node1") (rdf q) (I "http://example.org/node2")]) = true := by
  decide +kernel

/-- test-032, 033, 035 – 037: RDF names as property attributes. -/
theorem names_use_property_attribute_tests :
    ([("032", "Seq"), ("033", "Bag"), ("035", "Statement"), ("036", "Property"),
      ("037", "List")].all fun (n, c) =>
      checkPos (rdfT ("rdfms-rdf-names-use/test-" ++ n) [
        rE "Description" [rA "about" "http://example.org/node1", rA c "string"] []]) [] [
        T (I "http://example.org/node1") (rdf c) (L "string")]) = true := by decide +kernel

/-- warn-002: `rdf:foo` as a property element: accepted, with a warning. -/
theorem names_use_warn002 :
    let d := rdfT "rdfms-rdf-names-use/warn-002" [
      rE "Description" [rA "about" "http://example.org/node1"] (ind [
        rE "foo" [rA "resource" "http://example.org/node2"] []])]
    checkPos d [] [T (I "http://example.org/node1") (rdf "foo") (I "http://example.org/node2")] =
      true ∧ checkWarn d = true := by
  constructor <;> decide +kernel

/-! ### xmlbase (the rest) -/

theorem xmlbase_more :
    checkPos (baseT "xmlbase/test003" "http://example.org/dir/file" [
      egE "type" [rA "about" "relfile"] []]) [] [
      T (I "http://example.org/dir/relfile") (rdf "type") (I (egNS ++ "type"))] = true ∧
    checkPos (baseT "xmlbase/test006" "http://example.org/dir/file" [
      rE "Description" [rA "ID" "frag", egA "value" "v", xA "base" "http://example.org/file2"] [],
      egE "type" [rA "about" "relFile"] []]) [] [
      T (I "http://example.org/file2#frag") (egNS ++ "value") (L "v"),
      T (I "http://example.org/dir/relFile") (rdf "type") (I (egNS ++ "type"))] = true ∧
    checkPos (baseT "xmlbase/test007" "http://example.org/dir/file" [
      egE "type" [rA "about" "../relfile"] []]) [] [
      T (I "http://example.org/relfile") (rdf "type") (I (egNS ++ "type"))] = true ∧
    checkPos (baseT "xmlbase/test009" "http://example.org/dir/file" [
      egE "type" [rA "about" "/absfile"] []]) [] [
      T (I "http://example.org/absfile") (rdf "type") (I (egNS ++ "type"))] = true ∧
    checkPos (baseT "xmlbase/test010" "http://example.org/dir/file" [
      egE "type" [rA "about" "//another.example.org/absfile"] []]) [] [
      T (I "http://another.example.org/absfile") (rdf "type") (I (egNS ++ "type"))] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### rdfs-domain-and-range (syntax only) -/

/-- The RDF Schema namespace. -/
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"

theorem domain_and_range_test001_002 :
    (["domain", "range"].zip [["Domain1", "Domain2"], ["Range1", "Range2"]]).all (fun (pr, os) =>
      checkPos (rdfT ("rdfs-domain-and-range/test00" ++ if pr == "domain" then "1" else "2") [
        rE "Property" [rA "about" "http://example.org/bar"] (ind (os.map fun o =>
          nsE "rdfs" rdfsNS pr [rA "resource" ("http://example.org/" ++ o)] []))]) [] (
        T (I "http://example.org/bar") (rdf "type") (I (rdf "Property")) ::
        os.map fun o => T (I "http://example.org/bar") (rdfsNS ++ pr) (I ("http://example.org/" ++ o))))
    = true := by decide +kernel

/-! ## Negative parser tests (TestXMLNegativeSyntax) -/

/-- rdf-containers-syntax-vs-schema/error002: rdf:li as a node element. -/
theorem containers_error002 : checkNeg (rdfT "rdf-containers-syntax-vs-schema/error002" [
    rE "li" [] []]) = true := by decide +kernel

/-! ## XML literals with a second instance of the serialisation parameter

rdfms-xml-literal-namespaces/test001 and test002 expect the form produced by Exclusive XML
Canonicalization (the RDF 2004 definition): each element declares only the namespaces it
visibly uses and that no output ancestor already declares.  This is a second instance of the
parameter `Params.serializeLiteral` (7.2.17 leaves the form to fn:serialize; see RDFXML-14).
Attribute and namespace-declaration sorting of canonical XML is not modelled (the tests have no
attributes inside the literals). -/

/-- Namespaces visibly used by an element: its own (prefix, name) and those of its prefixed
attributes (the `xml` prefix excluded). -/
def visiblyUsed (p : Option String) (n : Option String) (as : List AttrII) :
    List (Option String × String) :=
  (match n with | some ns => [(p, ns)] | none => []) ++
    as.filterMap fun a => match a.pfx, a.namespaceName with
      | some q, some ns => if q == "xml" then none else some (some q, ns)
      | _, _ => none

mutual
/-- Exclusive-canonical serialisation of one item; `rendered` are the declarations in force in
the output. -/
def exclItem (rendered : List (Option String × String)) : Item → String
  | .element p l n _ as _ cs =>
    let new := (visiblyUsed p n as).filter fun d => !rendered.contains d
    let attrs := (as.map fun a => " " ++ qname a.pfx a.localName ++ "=\"" ++
      escAttrVal a.normalizedValue ++ "\"").foldl (· ++ ·) ""
    "<" ++ qname p l ++ (new.map nsDeclText).foldl (· ++ ·) "" ++ attrs ++ ">" ++
      exclItems (new ++ rendered) cs ++ "</" ++ qname p l ++ ">"
  | .chars s => escText s
  | .comment c => "<!--" ++ c ++ "-->"
  | .pi t c => "<?" ++ t ++ " " ++ c ++ "?>"
  | .other => ""
/-- List version of `exclItem`. -/
def exclItems (rendered : List (Option String × String)) : List Item → String
  | [] => ""
  | i :: is => exclItem rendered i ++ exclItems rendered is
end

/-- The exclusive-canonical instance of `Params.serializeLiteral` (in-scope namespaces are not
written unless visibly used). -/
def exclSerialize (_inScope : List (Option String × String)) (cs : List Item) : String :=
  exclItems [] cs

/-- Test parameters with the exclusive-canonical serialiser. -/
def exclParams : Params Item := ⟨rfc3986Resolve, fun _ => true, exclSerialize⟩

/-- `checkPos` with the exclusive-canonical serialiser. -/
def checkPosExcl (d : DocumentII) (m : List (String × BNodeId)) (expected : List Triple) : Bool :=
  match parse exclParams d with
  | .ok o => isoWith m expected o.triples
  | .error _ => false

/-- rdfms-xml-literal-namespaces/test001: visibly used namespaces are declared in the literal. -/
theorem xml_literal_namespaces_test001 :
    let p := "rdfms-xml-literal-namespaces/test001"
    let xhtml := "http://www.w3.org/1999/xhtml"
    let html := "http://NoHTML.example.org"
    checkPosExcl (mkDoc (tb p) [
      nsEd "rdf" rdfNS "RDF" [(none, xhtml), (some "rdf", rdfNS), (some "html", html),
          (some "my", "http://my.example.org/")] [] [
        tx "\n   ",
        rE "Description" [rA "ID" "John_Smith"] [
          tx "\n    ",
          nsE "my" "http://my.example.org/" "Name" [rA "parseType" "Literal"] [
            tx "\n      ",
            nsE "html" html "h1" [] [
              tx "\n        ", .element none "b" (some xhtml) [] [] "" [tx "John"], tx "\n      "],
            tx "\n   "],
          tx "\n  "],
        tx "\n"]]) [] [
      T (I (tb p ++ "#John_Smith")) "http://my.example.org/Name"
        (TL ("\n      <html:h1 xmlns:html=\"http://NoHTML.example.org\">\n        " ++
          "<b xmlns=\"http://www.w3.org/1999/xhtml\">John</b>\n      </html:h1>\n   ")
          (rdf "XMLLiteral"))] = true := by decide +kernel

/-- rdfms-xml-literal-namespaces/test002: a default namespace declared on rdf:Description and
used inside the literal is declared once, on the outermost element using it. -/
theorem xml_literal_namespaces_test002 :
    let p := "rdfms-xml-literal-namespaces/test002"
    let mml := "http://www.w3.org/TR/REC-mathml"
    let dcm := "http://purl.org/metadata/dublin_core#"
    let m (l : String) (cs : List Item) : Item := .element none l (some mml) [] [] "" cs
    checkPosExcl (mkDoc (tb p) [
      nsEd "rdf" rdfNS "RDF" [(some "rdf", rdfNS)] [] [
        tx "\n",
        nsEd "rdf" rdfNS "Description" [(some "dc", dcm), (none, mml)]
            [rA "about" "http://mycorp.example.com/papers/NobelPaper1"] [
          tx "\n  ",
          nsE "dc" dcm "Title" [rA "parseType" "Literal"] [
            tx "\n    Ramifications of\n       ",
            m "apply" [tx "\n      ", m "power" [], tx "\n      ",
              m "apply" [tx "\n\t", m "plus" [], tx "\n\t", m "ci" [tx "a"], tx "\n\t",
                m "ci" [tx "b"], tx "\n      "],
              tx "\n      ", m "cn" [tx "2"], tx "\n    "],
            tx "\n    to World Peace\n  "],
          tx "\n  ",
          nsE "dc" dcm "Creator" [] [tx "David Hume"],
          tx "\n"],
        tx "\n"]]) [] [
      T (I "http://mycorp.example.com/papers/NobelPaper1") (dcm ++ "Title")
        (TL ("\n    Ramifications of\n       <apply xmlns=\"http://www.w3.org/TR/REC-mathml\">" ++
          "\n      <power></power>\n      <apply>\n\t<plus></plus>\n\t<ci>a</ci>\n\t<ci>b</ci>" ++
          "\n      </apply>\n      <cn>2</cn>\n    </apply>\n    to World Peace\n  ")
          (rdf "XMLLiteral")),
      T (I "http://mycorp.example.com/papers/NobelPaper1") (dcm ++ "Creator") (L "David Hume")] =
      true := by decide +kernel

/-- xml-canon/test001 also holds with this instance. -/
theorem xml_canon_test001_excl : checkPosExcl (rdfT "xml-canon/test001" [
    rE "Description" [rA "about" "http://www.example.org/a"] (ind [
      egE "prop" [rA "parseType" "Literal"] [.element none "br" none [] [] "" []]])]) [] [
    T (I "http://www.example.org/a") (egNS ++ "prop") (TL "<br></br>" (rdf "XMLLiteral"))] =
    true := by decide +kernel

/-- Example 9 with this instance: only `xmlns:a` is declared on `a:Box`, as in the linked
2004 output example09.nt (whose white space differs from the 1.1 text, RDFXML-1). -/
theorem example09_excl : checkPosExcl example09 [] [
    T (I "http://example.org/item01") (exNS ++ "prop")
      (TL ("\n      <a:Box xmlns:a=\"http://example.org/a#\" required=\"true\">" ++
        "\n        <a:widget size=\"10\"></a:widget>\n        <a:grommit id=\"23\"></a:grommit>" ++
        "\n      </a:Box>\n    ") (rdf "XMLLiteral"))] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.RdfXml
