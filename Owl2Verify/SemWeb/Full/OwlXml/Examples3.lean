import Owl2Verify.SemWeb.Full.OwlXml.Examples2

/-!
# Validation, part 3: every constructor, round trips, text

* three structural ontologies that together use every axiom form (37), every class expression
  constructor (24), every data range constructor (6), every literal form, annotations of
  annotations, anonymous individuals; each is serialized by `toXml`, is schema valid, satisfies
  the prose constraints, and is read back to itself by `fromXml` (the round trip
  structure -> XML -> structure);
* the element name of every axiom is its functional-style keyword (Section 1);
* the sample XML parser on small texts, including the XML text of pieces of the Section 2
  example, and `serialize`/`parse` round trips.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

set_option maxRecDepth 100000

private def u (s : String) : IRI := "http://e.org/" ++ s
private def C (s : String) : ClassExpr := .cls (u s)
private def P (s : String) : OPE := .prop (u s)
private def I (s : String) : Individual := .named (u s)
private def ax (b : AxiomBody) : Axiom := ⟨[], b⟩
private def xsdInt : IRI := "http://www.w3.org/2001/XMLSchema#integer"

/-- Check that a structural ontology serializes to a valid tree and reads back to itself. -/
def RoundTrips (o : OntologyDocument) : Bool :=
  treeErrors sampleParams docBase (toXml o) == [] &&
    (fromXml sampleParams docBase (toXml o)).toOption == some o

/-! ### Class expressions: all 24 constructors -/

def docCE : OntologyDocument :=
  ⟨[⟨"e", "http://e.org/"⟩, ⟨"", "http://e.org/default#"⟩],
   ⟨none, none, [], [],
    ([ ClassExpr.cls (u "A"),
       .intersection (.cons (C "A") (.cons (C "B") .nil)),
       .union (.cons (C "A") (.cons (.complement (C "B")) (.cons (C "C") .nil))),
       .complement (.intersection (.cons (C "A") (.cons (C "B") .nil))),
       .oneOf [I "a", .anon "b1"],
       .someValuesFrom (P "p") (C "A"),
       .someValuesFrom (.inv (u "p")) (.allValuesFrom (P "q") (C "A")),
       .allValuesFrom (P "p") (C "A"),
       .hasValue (P "p") (I "a"),
       .hasSelf (P "p"),
       .minCard 2 (P "p"), .minCardQ 3 (.inv (u "p")) (C "A"),
       .maxCard 0 (P "p"), .maxCardQ 1 (P "p") (C "A"),
       .exactCard 1 (P "p"), .exactCardQ 4 (P "p") (C "A"),
       .dataSomeValuesFrom [u "d"] (.datatype xsdInt),
       .dataSomeValuesFrom [u "d", u "e"] (.datatype xsdInt),
       .dataAllValuesFrom [u "d"] (.complement (.datatype xsdInt)),
       .dataHasValue (u "d") (.typed "5" xsdInt),
       .dataMinCard 1 (u "d"), .dataMinCardQ 2 (u "d") (.datatype xsdInt),
       .dataMaxCard 1 (u "d"), .dataMaxCardQ 2 (u "d") (.datatype xsdInt),
       .dataExactCard 1 (u "d"), .dataExactCardQ 2 (u "d") (.datatype xsdInt)
     ].map (fun c => ax (.subClassOf (C "S") c)))⟩⟩

theorem docCE_roundtrips : RoundTrips docCE = true := by decide +kernel

/-! ### Data ranges and literals -/

def docDR : OntologyDocument :=
  ⟨[], ⟨some (u "o"), some (u "o/1"), [u "imp1", u "imp2"],
    [⟨.cons ⟨.nil, u "ann", .lit (.plain "x")⟩ .nil, u "ann2", .iri (u "v")⟩,
     ⟨.nil, u "ann", .anon "n1"⟩],
    ([ DataRange.datatype xsdInt,
       .intersection (.cons (.datatype xsdInt) (.cons (.datatype (u "dt")) .nil)),
       .union (.cons (.datatype xsdInt) (.cons (.complement (.datatype (u "dt"))) .nil)),
       .complement (.datatype xsdInt),
       .oneOf [.typed "1" xsdInt, .plain "a", .lang "chat" "fr"],
       .restriction xsdInt [⟨"http://www.w3.org/2001/XMLSchema#minInclusive", .typed "0" xsdInt⟩,
                            ⟨"http://www.w3.org/2001/XMLSchema#maxExclusive", .typed "10" xsdInt⟩]
     ].map (fun d => ax (.dataPropertyRange (u "d") d))) ++
    [ ⟨[⟨.nil, u "a", .lit (.lang "x" "en")⟩], .dataPropertyAssertion (u "d") (I "a") (.plain "a & <b> \"q\"")⟩ ]⟩⟩

theorem docDR_roundtrips : RoundTrips docDR = true := by decide +kernel

/-! ### Every axiom form: 37 -/

def docAx : OntologyDocument :=
  ⟨[], ⟨none, none, [], [],
    [ ax (.declaration ⟨.cls, u "A"⟩), ax (.declaration ⟨.datatype, u "dt"⟩),
      ax (.declaration ⟨.objectProperty, u "p"⟩), ax (.declaration ⟨.dataProperty, u "d"⟩),
      ax (.declaration ⟨.annotationProperty, u "ap"⟩), ax (.declaration ⟨.namedIndividual, u "a"⟩),
      ⟨[⟨.nil, u "ap", .iri (u "x")⟩], .subClassOf (C "A") (C "B")⟩,
      ax (.equivalentClasses [C "A", C "B", C "C"]),
      ax (.disjointClasses [C "A", C "B"]),
      ax (.disjointUnion (u "A") [C "B", C "C"]),
      ax (.subObjectPropertyOf (.prop (P "p")) (P "q")),
      ax (.subObjectPropertyOf (.chain [P "p", .inv (u "q")]) (P "r")),
      ax (.equivalentObjectProperties [P "p", P "q"]),
      ax (.disjointObjectProperties [P "p", P "q", P "r"]),
      ax (.inverseObjectProperties (P "p") (.inv (u "q"))),
      ax (.objectPropertyDomain (P "p") (C "A")), ax (.objectPropertyRange (P "p") (C "A")),
      ax (.functionalObjectProperty (P "p")), ax (.inverseFunctionalObjectProperty (P "p")),
      ax (.reflexiveObjectProperty (P "p")), ax (.irreflexiveObjectProperty (P "p")),
      ax (.symmetricObjectProperty (P "p")), ax (.asymmetricObjectProperty (P "p")),
      ax (.transitiveObjectProperty (P "p")),
      ax (.subDataPropertyOf (u "d") (u "e")),
      ax (.equivalentDataProperties [u "d", u "e"]), ax (.disjointDataProperties [u "d", u "e"]),
      ax (.dataPropertyDomain (u "d") (C "A")), ax (.dataPropertyRange (u "d") (.datatype xsdInt)),
      ax (.functionalDataProperty (u "d")),
      ax (.datatypeDefinition (u "dt") (.datatype xsdInt)),
      ax (.hasKey (C "A") [P "p", .inv (u "q")] [u "d"]),
      ax (.hasKey (C "A") [] []),
      ax (.sameIndividual [I "a", I "b"]), ax (.differentIndividuals [I "a", .anon "n", I "c"]),
      ax (.classAssertion (C "A") (I "a")),
      ax (.objectPropertyAssertion (P "p") (I "a") (I "b")),
      ax (.negativeObjectPropertyAssertion (.inv (u "p")) (I "a") (.anon "n")),
      ax (.dataPropertyAssertion (u "d") (I "a") (.typed "1" xsdInt)),
      ax (.negativeDataPropertyAssertion (u "d") (I "a") (.lang "x" "de")),
      ax (.annotationAssertion (u "ap") (.iri (u "a")) (.lit (.plain "v"))),
      ax (.annotationAssertion (u "ap") (.anon "n") (.anon "m")),
      ax (.subAnnotationPropertyOf (u "ap") (u "ap2")),
      ax (.annotationPropertyDomain (u "ap") (u "A")),
      ax (.annotationPropertyRange (u "ap") (u "A")) ]⟩⟩

theorem docAx_roundtrips : RoundTrips docAx = true := by decide +kernel

/-- `docAx` uses each of the 37 axiom forms: every keyword of the schema's `Axiom` group occurs. -/
theorem docAx_covers_all_axiom_forms :
    (axiomKeywords.all fun k => docAx.ontology.axioms.any (fun a => a.body.keyword == k)) = true := by
  decide +kernel

/-- Section 1: the element produced for an axiom has the keyword of the functional syntax as its
local name -- here on the whole document: all children of the root (after the header) are named
by the keywords of the axioms. -/
theorem docAx_element_names :
    ((toXml docAx).elemKids.map (fun k => k.qname.loc)) = docAx.ontology.axioms.map (·.body.keyword) := by
  decide +kernel

/-! ### The functional-style text of a small ontology -/

theorem functional_small :
    functional ⟨[], ⟨none, none, [], [], [⟨[], .subClassOf (C "A") (.someValuesFrom (.inv (u "p")) (C "B"))⟩]⟩⟩ =
      "Ontology(SubClassOf(<http://e.org/A> ObjectSomeValuesFrom(ObjectInverseOf(<http://e.org/p>) <http://e.org/B>)))" := by
  decide +kernel


/-! ### The earlier fragment finding on `EquivalentObjectProperties` (audit/semweb/owl-structural.md)

The fragment module reports that the property hierarchy relation of Syntax 11.1 is defined only for
two-argument `EquivalentObjectProperties`, "while OWL/XML ... input" can supply n-ary axioms.  In
the full model: the schema's content model accepts three arguments (`minOccurs=2
maxOccurs=unbounded`), and the mapping returns the n-ary axiom unchanged. -/

theorem xml_nary_equivalentObjectProperties :
    (match (fromXml sampleParams docBase
        (N "Ontology" [] [N "EquivalentObjectProperties" []
          [N "ObjectProperty" [A "IRI" "http://e.org/p"], N "ObjectProperty" [A "IRI" "http://e.org/q"],
           N "ObjectProperty" [A "IRI" "http://e.org/r"]]])).toOption with
     | some d => d.ontology.axioms.map (·.body) ==
         [.equivalentObjectProperties [.prop "http://e.org/p", .prop "http://e.org/q", .prop "http://e.org/r"]]
     | none => false) = true := by decide +kernel

/-- One argument is rejected by the schema (`minOccurs="2"`). -/
theorem xml_unary_equivalentObjectProperties_rejected :
    errKind (fromXml sampleParams docBase
        (N "Ontology" [] [N "EquivalentObjectProperties" []
          [N "ObjectProperty" [A "IRI" "http://e.org/p"]]])) = "content-model" := by decide +kernel

/-! ### The sample XML parser (a parameter instance) -/

def tinyText : String :=
  "<?xml version=\"1.0\"?>\n<!-- a comment -->\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://e.org/o\"><Declaration><Class IRI=\"#A\"/></Declaration></Ontology>"

/-- The text of a small document parses to the tree built by hand. -/
theorem tiny_parse :
    miniXml.parse tinyText =
      some (N "Ontology" [xbase "http://e.org/o"] [N "Declaration" [] [N "Class" [A "IRI" "#A"]]]) := by
  decide +kernel

/-- ... and denotes a declaration of `http://e.org/o#A`. -/
theorem tiny_denotes :
    documentOf sampleParams miniXml docBase tinyText =
      some ⟨[], ⟨none, none, [], [], [⟨[], .declaration ⟨.cls, "http://e.org/o#A"⟩⟩]⟩⟩ := by
  decide +kernel

/-- `SubClassOf` block of the Section 2 example, as text. -/
def ex2SubClassText : String :=
  "<SubClassOf xmlns=\"http://www.w3.org/2002/07/owl#\"><Class abbreviatedIRI=\"myOnt:Animal\"/><ObjectAllValuesFrom><ObjectProperty IRI=\"#reads\"/><Class IRI=\"#Tabloid\"/></ObjectAllValuesFrom></SubClassOf>"

theorem ex2_subclass_text_parses :
    miniXml.parse ex2SubClassText =
      some (N "SubClassOf" []
        [N "Class" [A "abbreviatedIRI" "myOnt:Animal"],
         N "ObjectAllValuesFrom" []
           [N "ObjectProperty" [A "IRI" "#reads"], N "Class" [A "IRI" "#Tabloid"]]]) := by
  decide +kernel

/-- Entities, escapes and the `xsi` attribute: serialize then parse is the identity on a tree with
special characters. -/
def escTree : XNode :=
  N "Ontology" [(⟨xsiNs, "schemaLocation"⟩, "a b"), xbase "http://e.org/o"]
    [N "AnnotationAssertion" []
      [N "AnnotationProperty" [A "IRI" "http://e.org/p"], N "IRI" [] [.text "http://e.org/s"],
       N "Literal" [(xmlAttr "lang", "en")] [.text "a < b & \"c\" > d"]]]

theorem escTree_roundtrip : miniXml.parse (serialize escTree) = some escTree := by decide +kernel

theorem escTree_denotes :
    documentOf sampleParams miniXml docBase (serialize escTree) =
      some ⟨[], ⟨none, none, [], [],
        [⟨[], .annotationAssertion "http://e.org/p" (.iri "http://e.org/s")
           (.lit (.lang "a < b & \"c\" > d" "en"))⟩]⟩⟩ := by
  decide +kernel

/-- A text that is not well formed is not a document. -/
theorem mismatched_tags : miniXml.parse "<a xmlns=\"http://x/\"><b></a>" = none := by decide +kernel

/-! ### Section 4 and Section 6 -/

theorem tiny_is_document : IsOwlXmlDocument sampleParams miniXml tinyText := by
  refine ⟨N "Ontology" [xbase "http://e.org/o"] [N "Declaration" [] [N "Class" [A "IRI" "#A"]]], ?_, ?_, ?_⟩
  · exact tiny_parse
  · show validateDoc _ _ = []; decide +kernel
  · show proseErrors _ _ = []; decide +kernel

theorem mediaType_is_owl_xml : owlXmlMediaType.mime = "application/owl+xml" := by decide
theorem mediaType_extension : owlXmlMediaType.fileExtensions = [".owx"] := by decide
theorem recommended_extension_yes : hasRecommendedExtension "ontology.owx" = true := by decide
theorem recommended_extension_uppercase : hasRecommendedExtension "ontology.OWX" = false := by decide
theorem recommended_extension_no : hasRecommendedExtension "ontology.owl" = false := by decide

/-! ### Imports closure (Section 5) -/

private def imp (n : String) (is : List IRI) : Ontology := ⟨some n, none, is, [], []⟩

private def loader : IRI → Option Ontology
  | "b" => some (imp "b" ["c", "a"])
  | "c" => some (imp "c" [])
  | "a" => some (imp "a" ["b"])
  | _ => none

/-- Cyclic imports terminate and every document is visited once. -/
theorem importsClosure_cycle :
    (importsClosure loader 10 (imp "a" ["b", "z"])).map (·.ontologyIRI) = [some "b", some "c", some "a"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlXml
