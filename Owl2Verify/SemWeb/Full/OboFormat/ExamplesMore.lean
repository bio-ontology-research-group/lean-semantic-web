import Owl2Verify.SemWeb.Full.OboFormat.ExamplesGuide

/-!
# OBO Flat File Format 1.4: checks for §5.4 typing, §5.11, §6, §7 and §8
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex isOboDoc)

/-! ## §5.1 metadata Typedefs used with the object-property rows -/

/-- §5.1 maps a Typedef with `is_metadata_tag(true)` to `AnnotationProperty(T(Rel-ID))` and then
applies the §5.4 rows, which give object-property axioms: the same IRI is then used as an
annotation property and as an object property (OWL 2 DL typing violation; Observation 37). -/
theorem metadata_typedef_typing :
    run .repaired (obo! "ontology: x\n\n[Typedef]\nid: md\nis_metadata_tag: true\nis_a: other\n") = some [
      obo! "Declaration(AnnotationProperty(<http://purl.obolibrary.org/obo/x.owl#md>))",
      obo! "SubObjectPropertyOf(<http://purl.obolibrary.org/obo/x.owl#md> <http://purl.obolibrary.org/obo/x.owl#other>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> <http://purl.obolibrary.org/obo/x.owl#md> \"example\")"] := by
  decide +kernel

/-! ## §6 Sublanguages -/

/-- Process a document. -/
def proc (t : Text) : Option Doc := (parse t).map (process examplePP)

/-- §6.1.3 example: "if an ontology contains statements using both part_of and has_part
properties, then the ontology is not unidirectional". -/
def partHasPart : Text := obo! "ontology: x

[Term]
id: X:1
name: a
relationship: part_of X:2

[Term]
id: X:2
name: b
relationship: has_part X:1

[Typedef]
id: part_of
name: part of
inverse_of: has_part

[Typedef]
id: has_part
name: has part
"

/-- §6.1.1, §6.1.3: the example is not unidirectional, and it is not a DAG (X:1 → X:2 → X:1). -/
theorem sublanguage_unidirectional :
    (proc partHasPart).map unidirectional = some false ∧
    (proc partHasPart).map isDAG = some false ∧
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\nis_a: X:2\n\n[Term]\nid: X:2\n")).map isDAG = some true := by
  decide +kernel

/-- §6.1.1 "any ontology that contains an EquivalenceAxiom between two named classes is not a DAG"
does not follow from the definition of `E` (only `is_a` and `relationship` edges): a document with
only `equivalent_to` is a DAG by the definition, and its translation has an `EquivalentClasses`
axiom between two named classes (Observation 38). -/
theorem dag_equivalence_claim :
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\nequivalent_to: X:2\n\n[Term]\nid: X:2\n")).map isDAG = some true ∧
    ((run .repaired (obo! "ontology: x\n\n[Term]\nid: X:1\nequivalent_to: X:2\n\n[Term]\nid: X:2\n")).map
      fun l => l.contains (obo! "EquivalentClasses(:X_1 :X_2)")) = some true := by
  decide +kernel

/-- A document with dangling references. -/
def danglingDoc : Text := obo! "ontology: x

[Term]
id: X:1
name: a
is_a: X:9
relationship: part_of X:2

[Term]
id: X:2
name: b
"

/-- §6.1.2 dangling classes and relations; §6.3 "converted to a semantically equivalent ontology
with declarations for all undeclared referenced frames ... the target ontology is no longer
OBO-Fully-Labeled". -/
theorem sublanguage_dangling :
    (proc danglingDoc).map danglingRefs = some [(obo! "X:9", .cls), (obo! "part_of", .rel)] ∧
    (proc danglingDoc).map (fun d => (hasDangling d .cls, hasDangling d .rel, hasDangling d .ind)) =
      some (true, true, false) ∧
    (proc danglingDoc).map fullyLabeled = some true ∧
    (proc danglingDoc).map (fun d => noDangling (declareDangling d)) = some true ∧
    (proc danglingDoc).map (fun d => fullyLabeled (declareDangling d)) = some false := by
  decide +kernel

/-- §6.1.5-§6.1.13 on small documents; §6.2 OBO Basic (decidable part) on a clean document. -/
def cleanDoc : Text := obo! "ontology: x

[Term]
id: X:1
name: a
namespace: n1
is_a: X:2

[Term]
id: X:2
name: b
namespace: n1
"

theorem sublanguage_characteristics :
    (proc cleanDoc).map (oboBasicDecidable (defaultTP .repaired)) = some true ∧
    (proc cleanDoc).map locallyUniquelyLabeled = some true ∧
    ((proc cleanDoc).bind fun d => (proc (obo! "ontology: y\n\n[Term]\nid: Y:1\nname: a\n")).map fun e =>
      uniquelyLabeled d [e]) = some false ∧
    (proc cleanDoc).map noNamespaceCrossing = some true ∧
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\nnamespace: n1\nis_a: X:2\n\n[Term]\nid: X:2\nnamespace: n2\n")).map
      noNamespaceCrossing = some false ∧
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\nis_a: X:2\nrelationship: part_of X:2\n\n[Term]\nid: X:2\n")).map
      singlyLabeledEdges = some false ∧
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\ndisjoint_from: X:2\n\n[Term]\nid: X:2\n")).map
      (fun d => (noDisjointnessOBO d, (translate (defaultTP .repaired) d).map noDisjointnessOWL)) = some (false, some false) ∧
    (proc cleanDoc).map (fun d => (noDisjointnessOBO d, (translate (defaultTP .repaired) d).map noDisjointnessOWL)) =
      some (true, some true) ∧
    (proc (obo! "ontology: x\n\n[Term]\nid: X:1\nis_a: X:2 {source=\"s\"}\n")).map noQualifierLists = some false ∧
    (proc specHeader).map noOwlAxiomsHeader = some false ∧
    (proc (obo! "ontology: x\nimport: http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl\n")).map noImports = some false := by
  decide +kernel

/-! ## §7 OWL macros -/

/-- A Typedef with an `expand_expression_to` template (§7.1: variable `?Y`) and a metadata Typedef
with an `expand_assertion_to` template (variables `?X`, `?Y`). -/
def macroDoc : Text := obo! "ontology: x

[Term]
id: X:1
relationship: lacks_part X:2
relationship: has_soma_location X:3

[Typedef]
id: lacks_part
expand_expression_to: \"<http://purl.obolibrary.org/obo/BFO_0000051> only (not ?Y)\" []

[Typedef]
id: has_soma_location
is_metadata_tag: true
expand_assertion_to: \"?X SubClassOf <http://purl.obolibrary.org/obo/BFO_0000051> some ?Y\" []
"

/-- §7.2 replacement and §7.3 GCI addition with the small Manchester reader. -/
theorem macro_expansion :
    ((runO .repaired macroDoc).bind (expandMacros miniMan)).map (fun o => o.shows.take 3) = some [
      obo! "Declaration(Class(:X_1))",
      obo! "SubClassOf(:X_1 ObjectAllValuesFrom(:BFO_0000051 ObjectComplementOf(:X_2)))",
      obo! "SubClassOf(:X_1 ObjectSomeValuesFrom(:BFO_0000051 :X_3))"] ∧
    ((runO .repaired macroDoc).map fun o => (gciAxioms .repaired miniMan o).map Axiom.show) = some [
      obo! "EquivalentClasses(ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/x.owl#lacks_part> :X_2) ObjectAllValuesFrom(:BFO_0000051 ObjectComplementOf(:X_2)))",
      obo! "SubClassOf(:X_1 ObjectSomeValuesFrom(:BFO_0000051 :X_3))"] ∧
    subst2 (obo! "?X SubClassOf p some ?Y") (obo! "<a>") (obo! "<b>") = obo! "<a> SubClassOf p some <b>" := by
  decide +kernel

/-! ## §5.11 OWL to OBO -/

/-- An ontology with two labels for one class, two comments, an axiom about `owl:Thing`, an import
and an axiom outside the OBO subset. -/
def o2oInput : Ontology :=
  { iri := some (oboNS ++ obo! "x.owl"), version := none,
    imports := [obo! "http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl"], anns := [],
    axioms := [
      .declClass (oboNS ++ obo! "X_1"), .declClass (oboNS ++ obo! "X_2"),
      .subClassOf [] (.cls (oboNS ++ obo! "X_1")) (.cls (oboNS ++ obo! "X_2")),
      .subClassOf [] (.cls (oboNS ++ obo! "X_2")) (.cls (owlNS ++ obo! "Thing")),
      .annAssertion [] (rdfsNS ++ obo! "label") (oboNS ++ obo! "X_1") (strLit (obo! "a")),
      .annAssertion [] (rdfsNS ++ obo! "label") (oboNS ++ obo! "X_1") (strLit (obo! "a2")),
      .annAssertion [] (rdfsNS ++ obo! "comment") (oboNS ++ obo! "X_1") (strLit (obo! "c1")),
      .annAssertion [] (rdfsNS ++ obo! "comment") (oboNS ++ obo! "X_1") (strLit (obo! "c2")),
      .subClassOf [] (.cls (oboNS ++ obo! "X_1")) (.all (oboNS ++ obo! "BFO_0000050") (.cls (oboNS ++ obo! "X_2")))] }

/-- §5.11: one name is selected and a warning is fired; distinct comments are joined with a new
line; the `owl:Thing` axiom is removed; the `ObjectAllValuesFrom` axiom becomes an `owl-axioms`
clause (§5.0.4 writers, normative); the import is kept unchanged (§8.4, normative). -/
theorem owl_to_obo :
    (owlToObo o2oInput).warnings = [obo! "more than one name"] ∧
    (owlToObo o2oInput).doc = ⟨
      [⟨obo! "ontology", [.str (oboNS ++ obo! "x.owl")], []⟩,
       ⟨obo! "import", [.str (obo! "http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl")], []⟩,
       ⟨obo! "owl-axioms", [.str (obo! "SubClassOf(:X_1 ObjectAllValuesFrom(:BFO_0000050 :X_2))")], []⟩],
      [⟨.term, obo! "X:1", [⟨obo! "name", [.str (obo! "a")], []⟩, ⟨obo! "comment", [.str (obo! "c1\nc2")], []⟩,
          ⟨obo! "is_a", [.id (obo! "X:2")], []⟩]⟩,
       ⟨.term, obo! "X:2", []⟩]⟩ := by
  decide +kernel

/-- Round trip OBO → OWL → OBO on the basic rows: the frames, names and logical clauses come back. -/
theorem obo_owl_obo_round_trip :
    ((runO .repaired (obo! "ontology: x\n\n[Term]\nid: X:1\nname: a\nis_a: X:2\nrelationship: BFO:0000050 X:3\n")).map
      fun o => (owlToObo o).doc.frames) = some [
        ⟨.term, obo! "X:1", [⟨obo! "name", [.str (obo! "a")], []⟩, ⟨obo! "is_a", [.id (obo! "X:2")], []⟩,
          ⟨obo! "relationship", [.id (obo! "BFO:0000050"), .id (obo! "X:3")], []⟩]⟩] := by
  decide +kernel

/-! ## §8 Recommendations and the guide's serializer conventions -/

/-- §8.1.2 example document: opaque identifiers get their labels as comments. -/
def commentDoc : Text := obo! "ontology: x

[Term]
id: X:1
relationship: part_of ABC:1234567
relationship: R:9999999 ABC:1234567

[Term]
id: ABC:1234567
name: hand

[Typedef]
id: R:9999999
name: part_of
"

/-- §8.1.2 "relationship: part_of ABC:1234567 ! hand", "relationship: R:9999999 ABC:1234567 !
part_of hand" (in this order: the guide's clause order is case-insensitive); the comments are
dropped again by the parser (`HiddenComment`, §2.3). -/
theorem file_comments :
    ((parse commentDoc).map fun d => (splitOn cLF (serialize d)).filter (isPrefix (obo! "relationship"))) = some [
      obo! "relationship: part_of ABC:1234567 ! hand",
      obo! "relationship: R:9999999 ABC:1234567 ! part_of hand"] ∧
    ((parse commentDoc).map fun d => parse (serialize d) == some (sortDoc d)) = some true := by
  decide +kernel

/-- The serializer follows the §8.1.1 white space conventions and the guide's orders (Typedef
frames first; tags in table order; xrefs alphabetical), and its output parses back to the sorted
document. -/
theorem serializer_conventions :
    ((parse guideMeta).map fun d => followsWhitespaceConventions (serialize d)) = some true ∧
    ((parse guideMeta).map fun d => parse (serialize d) == some (sortDoc d)) = some true ∧
    ((parse partHasPart).map fun d => (sortDoc d).frames.map (·.id)) =
      some [obo! "has_part", obo! "part_of", obo! "X:1", obo! "X:2"] ∧
    ((parse (obo! "ontology: x\n\n[Term]\nid: X:1\ndef: \"d\" [Z:1, A:2]\nis_a: X:2\nname: a\n")).map serialize) =
      some (obo! "ontology: x\n\n[Term]\nid: X:1\nname: a\ndef: \"d\" [A:2, Z:1]\nis_a: X:2\n") := by
  decide +kernel

/-- The guide's alphabetical ordering of clauses with the same tag ("ordered alphabetically ...
then on the tag value") reorders `remark` and `owl-axioms` clauses, whose order carries meaning in
§5.0.4 (axioms broken over clauses) and in the §5.0.4 example (a comment spread over remarks): the
first "Allowed" layout no longer reads as the same axioms after serialisation (Observation 39). -/
theorem serializer_reorders_owl_axioms :
    ((parse owlAxAllowed1).map fun d =>
      ((parse (serialize d)).map (normWs ∘ owlAxiomsText)) == some (normWs (owlAxiomsText d))) = some false ∧
    ((parse owlAxRecommended).map fun d =>
      ((parse (serialize d)).map (normWs ∘ owlAxiomsText)) == some (normWs (owlAxiomsText d))) = some true := by
  decide +kernel

/-- §8.2.1 ID policy; §8.2.2 the `has_part` Typedef example has the recommended BFO xref. -/
theorem identifier_recommendations :
    followsIdPolicy (fun p => p == obo! "GO") (obo! "GO:0005634") = true ∧
    followsIdPolicy (fun p => p == obo! "GO") (obo! "GO:123") = false ∧
    followsIdPolicy (fun p => p == obo! "GO") (obo! "XX:0005634") = false ∧
    followsIdPolicy (fun p => p == obo! "GO") (obo! "part_of") = false ∧
    ((parse (obo! "\n[Typedef]\nid: has_part\nname: has_part\nxref: BFO:0000051\n")).map
      fun d => d.frames.map relationXrefRecommended) = some [true] ∧
    ((parse (obo! "\n[Typedef]\nid: part_of\n")).map fun d => d.frames.map relationXrefRecommended) = some [false] := by
  decide +kernel

/-- §8.4 header example (from the GO editors file): accepted, and the import IRIs pass unchanged
to OWL and back ("The contents of the field MUST not be modified during translation"). -/
def importDoc : Text := obo! "import: http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl
import: http://purl.obolibrary.org/obo/go/extensions/cl_import.owl
import: http://purl.obolibrary.org/obo/go/extensions/po_import.owl
ontology: go
"

theorem imports_unchanged :
    headerLinesOk .printed importDoc = true ∧
    (runO .repaired importDoc).map (·.imports) = some [
      obo! "http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl",
      obo! "http://purl.obolibrary.org/obo/go/extensions/cl_import.owl",
      obo! "http://purl.obolibrary.org/obo/go/extensions/po_import.owl"] ∧
    ((runO .repaired importDoc).map fun o => ((owlToObo o).doc.headerWithTag (obo! "import")).map Clause.text1) = some [
      some (obo! "http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl"),
      some (obo! "http://purl.obolibrary.org/obo/go/extensions/cl_import.owl"),
      some (obo! "http://purl.obolibrary.org/obo/go/extensions/po_import.owl")] := by
  decide +kernel

/-- §8.4.1 catalog example. -/
theorem catalog_example :
    parseCatalog (obo! "# GO imports mappings
http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl ../extensions/chebi_import.obo
http://purl.obolibrary.org/obo/go/extensions/cl_import.owl ../extensions/cl_import.obo
http://purl.obolibrary.org/obo/go/extensions/po_import.owl ../extensions/po_import.obo
") = some [
      (obo! "http://purl.obolibrary.org/obo/go/extensions/chebi_import.owl", obo! "../extensions/chebi_import.obo"),
      (obo! "http://purl.obolibrary.org/obo/go/extensions/cl_import.owl", obo! "../extensions/cl_import.obo"),
      (obo! "http://purl.obolibrary.org/obo/go/extensions/po_import.owl", obo! "../extensions/po_import.obo")] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
