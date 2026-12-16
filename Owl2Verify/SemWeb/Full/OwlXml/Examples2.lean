import Owl2Verify.SemWeb.Full.OwlXml.Examples1

/-!
# Validation, part 2: the example of Section 2 and the rules of Section 3.1

* the example ontology of Section 2, as a tree: schema valid, prose constraints, the structural
  object it denotes (`fromXml`), its serialization back (`toXml`), the round trips, the
  functional-style text, and the text of the example parsed by the sample parser;
* IRIs, xml:base, abbreviated IRIs, prefixes (Section 3.1) with positive and negative cases;
* the constraints stated in prose and those in the schema.

Trees are written with `oel` (elements of the OWL namespace); the tree of Section 2 omits the
whitespace between elements, which is insignificant in element-only content.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

set_option maxRecDepth 100000

/-- Shorthand: an OWL element with attributes and children. -/
def N (n : String) (attrs : List (QName × String) := []) (kids : List XNode := []) : XNode :=
  oel n attrs kids

/-- Shorthand: an unqualified attribute. -/
def A (k v : String) : QName × String := (attrName k, v)

/-- Shorthand: `xml:base`. -/
def xbase (v : String) : QName × String := (xmlAttr "base", v)

/-- The result's error kind, or `"ok"`. -/
def errKind {α : Type} : R α → String
  | .ok _ => "ok"
  | .error e => e.kind

/-- The base IRI of the document (where the retrieval IRI is needed). -/
def docBase : IRI := "http://example.com/doc"

/-! ## Section 2: the example ontology -/

/-- The example of Section 2 (with the `Declaration` of `Tabloid` and the two properties
`eats`, `reads`), as a tree. -/
def ex2Tree : XNode :=
  N "Ontology"
    [(⟨xsiNs, "schemaLocation"⟩, "http://www.w3.org/2002/07/owl# http://www.w3.org/2009/09/owl2-xml.xsd"),
     xbase "http://example.com/myOntology", A "ontologyIRI" "http://example.com/myOntology"]
    [ N "Prefix" [A "name" "myOnt", A "IRI" "http://example.com/myOntology#"],
      N "Import" [] [.text "http://example.com/someOtherOntology"],
      N "Declaration" [] [N "Class" [A "IRI" "#Animal"]],
      N "Declaration" [] [N "Class" [A "abbreviatedIRI" "myOnt:Tabloid"]],
      N "Declaration" [] [N "ObjectProperty" [A "IRI" "#eats"]],
      N "Declaration" [] [N "ObjectProperty" [A "IRI" "#reads"]],
      N "SubClassOf" []
        [ N "Class" [A "abbreviatedIRI" "myOnt:Animal"],
          N "ObjectAllValuesFrom" []
            [N "ObjectProperty" [A "IRI" "#reads"], N "Class" [A "IRI" "#Tabloid"]]]]

private def myOnt : String := "http://example.com/myOntology#"

/-- What the example denotes. -/
def ex2Doc : OntologyDocument :=
  ⟨[⟨"myOnt", myOnt⟩],
   ⟨some "http://example.com/myOntology", none, ["http://example.com/someOtherOntology"], [],
    [⟨[], .declaration ⟨.cls, myOnt ++ "Animal"⟩⟩,
     ⟨[], .declaration ⟨.cls, myOnt ++ "Tabloid"⟩⟩,
     ⟨[], .declaration ⟨.objectProperty, myOnt ++ "eats"⟩⟩,
     ⟨[], .declaration ⟨.objectProperty, myOnt ++ "reads"⟩⟩,
     ⟨[], .subClassOf (.cls (myOnt ++ "Animal"))
        (.allValuesFrom (.prop (myOnt ++ "reads")) (.cls (myOnt ++ "Tabloid")))⟩]⟩⟩

theorem ex2_schema_valid : validateDoc sampleParams ex2Tree = [] := by decide +kernel
theorem ex2_prose_ok : proseErrors sampleParams ex2Tree = [] := by decide +kernel
theorem ex2_is_document : treeErrors sampleParams docBase ex2Tree = [] := by decide +kernel

/-- Section 2 maps to the expected structural ontology. -/
theorem ex2_fromXml : (fromXml sampleParams docBase ex2Tree).toOption = some ex2Doc := by decide +kernel

/-- "`<Class IRI="#Animal"/>` and `<Class abbreviatedIRI="myOnt:Animal"/>` denote the same
class": the first resolves against `xml:base`, the second expands. -/
theorem ex2_iri_and_abbreviated_agree :
    (match (fromXml sampleParams docBase ex2Tree).toOption with
     | some d =>
         (d.ontology.axioms.map (·.body)).head? == some (.declaration ⟨.cls, myOnt ++ "Animal"⟩) &&
         (d.ontology.axioms.map (·.body)).getLast? ==
           some (.subClassOf (.cls (myOnt ++ "Animal"))
             (.allValuesFrom (.prop (myOnt ++ "reads")) (.cls (myOnt ++ "Tabloid"))))
     | none => false) = true := by decide +kernel

/-- The inverse direction on the example: structural object to XML and back. -/
theorem ex2_roundtrip : (fromXml sampleParams docBase (toXml ex2Doc)).toOption = some ex2Doc := by
  decide +kernel

/-- The serialization produced by `toXml` is itself schema valid and satisfies Section 3.1. -/
theorem ex2_toXml_valid : treeErrors sampleParams docBase (toXml ex2Doc) = [] := by decide +kernel

/-- Parsing the example, serializing the result and parsing again is idempotent (normal form:
absolute IRIs, no abbreviations). -/
theorem ex2_normal_form_idempotent :
    (match (fromXml sampleParams docBase ex2Tree).toOption with
     | some d => (fromXml sampleParams docBase (toXml d)).toOption == some d
     | none => false) = true := by decide +kernel

/-- The functional-style rendering of the example (the "notational variant" of Section 1). -/
theorem ex2_functional :
    functional ex2Doc =
      "Prefix(myOnt:=<http://example.com/myOntology#>) Ontology(<http://example.com/myOntology> " ++
      "Import(<http://example.com/someOtherOntology>) " ++
      "Declaration(Class(<http://example.com/myOntology#Animal>)) " ++
      "Declaration(Class(<http://example.com/myOntology#Tabloid>)) " ++
      "Declaration(ObjectProperty(<http://example.com/myOntology#eats>)) " ++
      "Declaration(ObjectProperty(<http://example.com/myOntology#reads>)) " ++
      "SubClassOf(<http://example.com/myOntology#Animal> " ++
      "ObjectAllValuesFrom(<http://example.com/myOntology#reads> <http://example.com/myOntology#Tabloid>)))" := by
  decide +kernel

/-! ## Section 3.1: base IRIs -/

/-- An ontology with `xml:base` and one declaration. -/
def declTree (rootAttrs : List (QName × String)) (declAttrs : List (QName × String))
    (clsAttrs : List (QName × String)) : XNode :=
  N "Ontology" rootAttrs [N "Declaration" declAttrs [N "Class" clsAttrs]]

private def declIri (t : XNode) : Option IRI :=
  match (fromXml sampleParams docBase t).toOption with
  | some d => match d.ontology.axioms with
      | [⟨_, .declaration e⟩] => some e.iri
      | _ => none
  | none => none

/-- A relative IRI resolves against the `xml:base` of the root. -/
theorem base_root : declIri (declTree [xbase "http://a.org/dir/file"] [] [A "IRI" "x"]) =
    some "http://a.org/dir/x" := by decide +kernel
/-- Without `xml:base`, the base is the IRI of the document (a parameter of the mapping). -/
theorem base_document : declIri (declTree [] [] [A "IRI" "x"]) = some "http://example.com/x" := by
  decide +kernel
/-- A fragment-only reference. -/
theorem base_fragment : declIri (declTree [xbase "http://a.org/dir/file"] [] [A "IRI" "#c"]) =
    some "http://a.org/dir/file#c" := by decide +kernel
/-- `xml:base` on an inner element overrides the outer one. -/
theorem base_inner_absolute :
    declIri (declTree [xbase "http://a.org/dir/file"] [xbase "http://b.org/z/"] [A "IRI" "c"]) =
      some "http://b.org/z/c" := by decide +kernel
/-- A relative `xml:base` is itself resolved against the base of its parent. -/
theorem base_inner_relative :
    declIri (declTree [xbase "http://a.org/dir/file"] [xbase "sub/"] [A "IRI" "y"]) =
      some "http://a.org/dir/sub/y" := by decide +kernel
/-- An absolute IRI is not changed. -/
theorem base_absolute_unchanged :
    declIri (declTree [xbase "http://a.org/dir/file"] [] [A "IRI" "http://c.org/k"]) =
      some "http://c.org/k" := by decide +kernel
/-- The innermost element's own `xml:base` applies to its own attributes. -/
theorem base_own_element :
    declIri (declTree [xbase "http://a.org/dir/file"] [] [xbase "http://d.org/q/", A "IRI" "w"]) =
      some "http://d.org/q/w" := by decide +kernel
/-- `ontologyIRI`, `versionIRI` and `Import` are `anyURI` values, resolved too. -/
theorem base_header_values :
    (match (fromXml sampleParams docBase
        (N "Ontology" [xbase "http://a.org/dir/file", A "ontologyIRI" "o", A "versionIRI" "o/1"]
          [N "Import" [] [.text "  other  "]])).toOption with
     | some d => d.ontology.ontologyIRI == some "http://a.org/dir/o" &&
         d.ontology.versionIRI == some "http://a.org/dir/o/1" &&
         d.ontology.imports == ["http://a.org/dir/other"]
     | none => false) = true := by decide +kernel

/-- "OWL 2 literals of the xsd:anyURI datatype MUST NOT be resolved against the base IRI": the
lexical form is kept, whereas an `IRI` element is resolved. -/
theorem literal_anyURI_not_resolved :
    (match (fromXml sampleParams docBase
        (N "Ontology" [xbase "http://a.org/dir/file"]
          [N "AnnotationAssertion" []
            [N "AnnotationProperty" [A "IRI" "p"], N "IRI" [] [.text "s"],
             N "Literal" [A "datatypeIRI" "http://www.w3.org/2001/XMLSchema#anyURI"] [.text "rel/path"]]])).toOption with
     | some d => d.ontology.axioms.map (·.body) ==
         [.annotationAssertion "http://a.org/dir/p" (.iri "http://a.org/dir/s")
           (.lit (.typed "rel/path" "http://www.w3.org/2001/XMLSchema#anyURI"))]
     | none => false) = true := by decide +kernel

/-- The `datatypeIRI` of a literal is an `anyURI` and is resolved (it is a value declared as
`xsd:anyURI`). -/
theorem literal_datatypeIRI_resolved :
    (match (fromXml sampleParams docBase
        (N "Ontology" [xbase "http://a.org/dir/file"]
          [N "AnnotationAssertion" []
            [N "AnnotationProperty" [A "IRI" "p"], N "IRI" [] [.text "s"],
             N "Literal" [A "datatypeIRI" "#dt"] [.text "v"]]])).toOption with
     | some d => d.ontology.axioms.map (·.body) ==
         [.annotationAssertion "http://a.org/dir/p" (.iri "http://a.org/dir/s")
           (.lit (.typed "v" "http://a.org/dir/file#dt"))]
     | none => false) = true := by decide +kernel

/-! ## Section 3.1: abbreviated IRIs and prefixes -/

private def withPrefix (ps : List (QName × String)) (c : XNode) : XNode :=
  N "Ontology" [] (ps.map (fun p => N "Prefix" [p, A "IRI" "http://e.org/ns#"]) ++ [N "Declaration" [] [c]])

/-- Expansion with a declared prefix. -/
theorem abbrev_declared :
    declIri (withPrefix [A "name" "p"] (N "Class" [A "abbreviatedIRI" "p:Foo"])) =
      some "http://e.org/ns#Foo" := by decide +kernel
/-- The default (empty) prefix name: `PN_PREFIX|` admits the empty string. -/
theorem abbrev_default_prefix :
    declIri (withPrefix [A "name" ""] (N "Class" [A "abbreviatedIRI" ":Foo"])) =
      some "http://e.org/ns#Foo" := by decide +kernel
/-- `PNAME_NS` alone is an abbreviated IRI: it expands to the prefix IRI. -/
theorem abbrev_prefix_only :
    declIri (withPrefix [A "name" "p"] (N "Class" [A "abbreviatedIRI" "p:"])) =
      some "http://e.org/ns#" := by decide +kernel
/-- "MUST declare all prefixes used": an undeclared prefix is rejected. -/
theorem abbrev_undeclared :
    errKind (fromXml sampleParams docBase (withPrefix [] (N "Class" [A "abbreviatedIRI" "q:Foo"]))) =
      "undeclared-prefix" := by decide +kernel
/-- ... including the standard prefixes of the structural specification (Table 2), which Section
3.1 does not exempt (see the Observations). -/
theorem abbrev_standard_prefix_undeclared :
    errKind (fromXml sampleParams docBase
      (withPrefix [] (N "Datatype" [A "abbreviatedIRI" "xsd:integer"]))) = "undeclared-prefix" := by
  decide +kernel
/-- "a prefix may be defined by only one Prefix element" (`xsd:unique name="prefix"`). -/
theorem prefix_duplicate :
    errKind (fromXml sampleParams docBase
      (withPrefix [A "name" "p", A "name" "p"] (N "Class" [A "IRI" "http://x/y"]))) = "unique-violation" := by
  decide +kernel
/-- Prefix declarations are scoped to the file: a prefix is not inherited from imports (there is
nothing to inherit: the mapping works on one tree). -/
theorem prefix_distinct_names_ok :
    errKind (fromXml sampleParams docBase
      (withPrefix [A "name" "p", A "name" "q"] (N "Class" [A "IRI" "http://x/y"]))) = "ok" := by
  decide +kernel
/-- A malformed prefix name is rejected by the pattern `PN_PREFIX|`. -/
theorem prefix_bad_name :
    errKind (fromXml sampleParams docBase (withPrefix [A "name" "1p"] (N "Class" [A "IRI" "http://x/y"]))) =
      "invalid-attribute-value" := by decide +kernel
/-- A malformed abbreviated IRI is rejected by the pattern `PrefixedName`. -/
theorem abbrev_bad_value :
    errKind (fromXml sampleParams docBase
      (withPrefix [A "name" "p"] (N "Class" [A "abbreviatedIRI" "Foo"]))) = "invalid-attribute-value" := by
  decide +kernel
/-- The prefix IRI is an `anyURI` and is resolved against the base in scope at the `Prefix`. -/
theorem prefix_iri_resolved :
    declIri (N "Ontology" [xbase "http://a.org/dir/file"]
      [N "Prefix" [A "name" "p", A "IRI" "#"],
       N "Declaration" [] [N "Class" [A "abbreviatedIRI" "p:Foo"]]]) = some "http://a.org/dir/file#Foo" := by
  decide +kernel

/-- "On any element, one, and exactly one, of an IRI attribute or an abbreviatedIRI attribute MUST
appear": neither, or both, is an error that the schema does not catch. -/
theorem iri_attr_neither :
    errKind (fromXml sampleParams docBase (declTree [] [] [])) = "iri-attribute-count" := by decide +kernel
theorem iri_attr_both :
    errKind (fromXml sampleParams docBase
      (withPrefix [A "name" "p"] (N "Class" [A "IRI" "http://x/y", A "abbreviatedIRI" "p:y"]))) =
      "iri-attribute-count" := by decide +kernel
theorem iri_attr_neither_schema_valid :
    validateDoc sampleParams (declTree [] [] []) = [] := by decide +kernel
theorem iri_attr_both_schema_valid :
    validateDoc sampleParams
      (withPrefix [A "name" "p"] (N "Class" [A "IRI" "http://x/y", A "abbreviatedIRI" "p:y"])) = [] := by
  decide +kernel

/-- `AbbreviatedIRI` elements (annotation subjects): expanded; the `abbreviatedIRI` type
preserves whitespace (a restriction of `xsd:string`), while the `IRI` element (`xsd:anyURI`)
collapses it. -/
theorem abbreviatedIRI_element :
    (match (fromXml sampleParams docBase
        (N "Ontology" [] [N "Prefix" [A "name" "p", A "IRI" "http://e.org/ns#"],
          N "AnnotationAssertion" []
            [N "AnnotationProperty" [A "abbreviatedIRI" "p:a"], N "AbbreviatedIRI" [] [.text "p:b"],
             N "IRI" [] [.text " http://x/y "]]])).toOption with
     | some d => d.ontology.axioms.map (·.body) ==
         [.annotationAssertion "http://e.org/ns#a" (.iri "http://e.org/ns#b") (.iri "http://x/y")]
     | none => false) = true := by decide +kernel
theorem abbreviatedIRI_element_whitespace :
    errKind (fromXml sampleParams docBase
        (N "Ontology" [] [N "Prefix" [A "name" "p", A "IRI" "http://e.org/ns#"],
          N "AnnotationAssertion" []
            [N "AnnotationProperty" [A "abbreviatedIRI" "p:a"], N "AbbreviatedIRI" [] [.text " p:b "],
             N "IRI" [] [.text "http://x/y"]]])) = "invalid-content" := by decide +kernel

/-! ## Schema constraints -/

private def fromDecl (kids : List XNode) : XNode := N "Ontology" [] [N "Declaration" [] kids]

theorem schema_text_in_element_content :
    errKind (fromXml sampleParams docBase (fromDecl [.text "hi", N "Class" [A "IRI" "http://x/y"]])) =
      "text-in-element-only-content" := by decide +kernel
theorem schema_whitespace_ok :
    errKind (fromXml sampleParams docBase (fromDecl [.text "\n  ", N "Class" [A "IRI" "http://x/y"], .text "\n"])) =
      "ok" := by decide +kernel
theorem schema_unknown_attribute :
    errKind (fromXml sampleParams docBase (fromDecl [N "Class" [A "IRI" "http://x/y", A "foo" "1"]])) =
      "unexpected-attribute" := by decide +kernel
theorem schema_wrong_namespace :
    validateDoc sampleParams (XNode.mk ⟨"http://example.org/other#", "Ontology"⟩ [] []) =
      [⟨"root-namespace", "Ontology"⟩] := by decide +kernel
theorem schema_undeclared_element :
    errKind (fromXml sampleParams docBase (fromDecl [N "Bogus"])) = "content-model" := by decide +kernel
theorem schema_missing_entity :
    errKind (fromXml sampleParams docBase (fromDecl [])) = "content-model" := by decide +kernel
theorem schema_missing_required_attribute :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "Prefix" [A "IRI" "http://e.org/"]])) = "missing-attribute" := by decide +kernel
theorem schema_intersection_arity :
    errKind (fromXml sampleParams docBase
      (fromDecl [N "ObjectIntersectionOf" [] [N "Class" [A "IRI" "http://x/y"]]])) ≠ "ok" := by
  decide +kernel
theorem schema_cardinality_missing :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "SubClassOf" []
        [N "Class" [A "IRI" "http://x/y"],
         N "ObjectMinCardinality" [] [N "ObjectProperty" [A "IRI" "http://x/p"]]]])) = "missing-attribute" := by
  decide +kernel
theorem schema_cardinality_negative :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "SubClassOf" []
        [N "Class" [A "IRI" "http://x/y"],
         N "ObjectMinCardinality" [A "cardinality" "-1"] [N "ObjectProperty" [A "IRI" "http://x/p"]]]])) =
      "invalid-attribute-value" := by decide +kernel
theorem schema_cardinality_zero_ok :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "SubClassOf" []
        [N "Class" [A "IRI" "http://x/y"],
         N "ObjectMinCardinality" [A "cardinality" "0"] [N "ObjectProperty" [A "IRI" "http://x/p"]]]])) = "ok" := by
  decide +kernel
theorem schema_nodeID_ncname :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "ClassAssertion" []
        [N "Class" [A "IRI" "http://x/y"], N "AnonymousIndividual" [A "nodeID" "1x"]]])) =
      "invalid-attribute-value" := by decide +kernel
theorem schema_special_attrs_allowed :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "Declaration" [(xmlAttr "lang", "en"), (xmlAttr "space", "preserve"), (xmlAttr "id", "d1")]
        [N "Class" [A "IRI" "http://x/y"]]])) = "ok" := by decide +kernel
theorem schema_xml_space_bad :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "Declaration" [(xmlAttr "space", "bad")] [N "Class" [A "IRI" "http://x/y"]]])) =
      "invalid-xml-attribute" := by decide +kernel
/-- `Prefix` has no `xml:` attributes in the schema (its type has no `xml:specialAttrs`). -/
theorem schema_prefix_no_special_attrs :
    errKind (fromXml sampleParams docBase
      (N "Ontology" [] [N "Prefix" [A "name" "p", A "IRI" "http://e.org/", xbase "http://z/"]])) =
      "invalid-xml-attribute" := by decide +kernel
/-- Section 4 versus the schema: a schema-valid tree whose root is not an `Ontology` is not an
ontology document. -/
theorem root_not_ontology :
    validateDoc sampleParams (N "Class" [A "IRI" "http://x/y"]) = [] ∧
    errKind (fromXml sampleParams docBase (N "Class" [A "IRI" "http://x/y"])) = "root-not-ontology" := by
  decide +kernel

/-- Section 5: "Not all XML documents which are legal according to this schema correspond to
structural correct OWL ontologies": there is a schema-valid tree that is not mapped to any
ontology document. -/
theorem schema_valid_not_all_ontologies :
    ∃ t : XNode, validateDoc sampleParams t = [] ∧
      errKind (fromXml sampleParams docBase t) = "root-not-ontology" :=
  ⟨N "Class" [A "IRI" "http://x/y"], root_not_ontology.1, root_not_ontology.2⟩

/-! ## Literals -/

private def litOf (attrs : List (QName × String)) (txt : String) : Option Literal :=
  match (fromXml sampleParams docBase
      (N "Ontology" [] [N "DataPropertyAssertion" []
        [N "DataProperty" [A "IRI" "http://x/p"], N "NamedIndividual" [A "IRI" "http://x/i"],
         N "Literal" attrs [.text txt]]])).toOption with
  | some d => match d.ontology.axioms with
      | [⟨_, .dataPropertyAssertion _ _ l⟩] => some l
      | _ => none
  | none => none

theorem literal_plain : litOf [] "abc" = some (.plain "abc") := by decide +kernel
theorem literal_lang : litOf [(xmlAttr "lang", "en")] "abc" = some (.lang "abc" "en") := by decide +kernel
theorem literal_empty_lang : litOf [(xmlAttr "lang", "")] "abc" = some (.plain "abc") := by decide +kernel
theorem literal_typed :
    litOf [A "datatypeIRI" "http://www.w3.org/2001/XMLSchema#integer"] "5" =
      some (.typed "5" "http://www.w3.org/2001/XMLSchema#integer") := by decide +kernel
theorem literal_whitespace_kept : litOf [] "  a  b " = some (.plain "  a  b ") := by decide +kernel
theorem literal_lang_and_datatype :
    litOf [(xmlAttr "lang", "en"), A "datatypeIRI" "http://www.w3.org/2001/XMLSchema#string"] "a" = none := by
  decide +kernel
theorem literal_lang_and_plainliteral :
    litOf [(xmlAttr "lang", "en"), A "datatypeIRI" rdfPlainLiteral] "a" = some (.lang "a" "en") := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlXml
