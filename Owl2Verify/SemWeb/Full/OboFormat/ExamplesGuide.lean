import Owl2Verify.SemWeb.Full.OboFormat.ExamplesSpec

/-!
# OBO Flat File Format 1.4: checks from the guide's examples and of the grammar observations

The guide ("The OBO Flat File Format Guide, version 1.4", secondary) gives examples of tags and
of their OWL translation (in Manchester-like syntax).  They are run through the grammar of the
specification (both readings), the parser, §4.4.2 and the translation of §5.  Expected values:
the guide's own expansions where it gives them, otherwise the specification's tables.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex isOboDoc)

/-! ## Guide "OBO and OWL": basic relationships and intersections -/

/-- Guide "Translating basic relationships to OWL" and "Translating intersection_of tags to OWL"
(the three GO:0000085 examples in one frame, with an `ontology` header). -/
def guideG2 : Text := obo! "ontology: go

[Term]
id: GO:0000085
name: G2 phase of mitotic cell cycle
is_a: GO:0051319 ! G2 phase
relationship: part_of GO:0051329 ! interphase of mitotic cell cycle
intersection_of: GO:0051319 ! G2 phase
intersection_of: part_of GO:0000278 ! mitotic cell cycle
"

/-- The guide: "SubClassOf: GO:0051319", "SubClassOf: part_of some GO_0051329", "EquivalentTo:
GO:0051319 and part_of some GO_0000278", "label 'G2 phase of mitotic cell cycle'@en".  The
specification gives the label as a plain string (no `@en`; Observation 33) and `part_of` as
`OntologyIRI#part_of` (§5.9.2). -/
theorem guide_g2_translation :
    run .repaired guideG2 = some [
      obo! "Declaration(Class(:GO_0000085))",
      obo! "SubClassOf(:GO_0000085 :GO_0051319)",
      obo! "SubClassOf(:GO_0000085 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/go.owl#part_of> :GO_0051329))",
      obo! "EquivalentClasses(:GO_0000085 ObjectIntersectionOf(:GO_0051319 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/go.owl#part_of> :GO_0000278)))",
      obo! "AnnotationAssertion(rdfs:label :GO_0000085 \"G2 phase of mitotic cell cycle\")",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/go.owl#namespace> :GO_0000085 \"example\")"] ∧
    isOboDoc .repaired defaultLex guideG2 = true ∧
    Gram.accepts (Gram.termFrame .printed defaultLex) (guideG2.drop 13) = true := by
  decide +kernel

/-- Guide "Translating OBO metadata", GO:0000087 (the `namespace`, `xref` with description, and
the metadata lines; the guide's expected output has `IAO_TODO` placeholders, so the expected
values here are those of §5.6/§5.7: the definition's xrefs are axiom annotations; the xref's
description is not translated). -/
def guideMeta : Text := obo! "ontology: go

[Term]
id: GO:0000087
name: M phase of mitotic cell cycle
namespace: biological_process
def: \"M phase occurring as part of ....\" [GOC:dph, GOC:mah, ISBN:0815316194]
synonym: \"M-phase of mitotic cell cycle\" EXACT []
xref: Reactome:1006743 \"M Phase\"
is_a: GO:0000279 ! M phase
"

theorem guide_metadata_translation :
    run .repaired guideMeta = some [
      obo! "Declaration(Class(:GO_0000087))",
      obo! "SubClassOf(:GO_0000087 :GO_0000279)",
      obo! "AnnotationAssertion(rdfs:label :GO_0000087 \"M phase of mitotic cell cycle\")",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/go.owl#namespace> :GO_0000087 \"biological_process\")",
      obo! "AnnotationAssertion(Annotation(oboInOwl:hasDbXref <http://purl.obolibrary.org/obo/GOC_#dph>) Annotation(oboInOwl:hasDbXref <http://purl.obolibrary.org/obo/GOC_#mah>) Annotation(oboInOwl:hasDbXref :ISBN_0815316194) :IAO_0000115 :GO_0000087 \"M phase occurring as part of ....\")",
      obo! "AnnotationAssertion(oboInOwl:hasExactSynonym :GO_0000087 \"M-phase of mitotic cell cycle\")",
      obo! "AnnotationAssertion(oboInOwl:hasDbXref :GO_0000087 :Reactome_1006743)"] ∧
    -- printed reading: `T(def)` is not in the §5.8 table, which lists `definition` (Observation 21)
    ((runO .printed guideMeta).map Ontology.shows).map (fun l => (l.drop 4).take 1) = some [
      obo! "AnnotationAssertion(Annotation(oboInOwl:hasDbXref <http://purl.obolibrary.org/obo/GOC_#dph>) Annotation(oboInOwl:hasDbXref <http://purl.obolibrary.org/obo/GOC_#mah>) Annotation(oboInOwl:hasDbXref :ISBN_0815316194) <http://purl.obolibrary.org/obo/go.owl#def> :GO_0000087 \"M phase occurring as part of ....\")"] := by
  decide +kernel

/-! ## Guide header macros (§4.4.2) -/

/-- Guide `treat-xrefs-as-equivalent` example. -/
def guideEquiv : Text := obo! "ontology: go
treat-xrefs-as-equivalent: CL

[Term]
id: GO:0005623
name: cell
xref: CL:0000000
"

/-- "This declares CL:0000000 and GO:0005623 to be equivalent": the bridge ontology has the
equivalence; the source ontology keeps the xref only ("the original xref tags are not removed"). -/
theorem guide_treat_xrefs_as_equivalent :
    ((bridgeToOwl (defaultTP .repaired) examplePP defaultLex guideEquiv).map Ontology.shows).map (·.take 2) = some [
      obo! "Declaration(Class(:GO_0005623))", obo! "EquivalentClasses(:GO_0005623 :CL_0000000)"] ∧
    ((run .repaired guideEquiv).map fun l => l.any (isPrefix (obo! "EquivalentClasses"))) = some false := by
  decide +kernel

/-- Guide `treat-xrefs-as-genus-differentia` example. -/
def guideGD : Text := obo! "ontology: zfa
treat-xrefs-as-genus-differentia: CL part_of NCBITaxon:7955

[Term]
id: ZFA:0000134
name: neuron
xref: ZFIN:ZDB-ANAT-010921-563
xref: CL:0000540
"

/-- The guide: "is treated as if it states ... intersection_of: CL:0000540, intersection_of:
part_of NCBITaxon:7955". -/
theorem guide_genus_differentia :
    ((parse guideGD).map fun d => macroClauses .repaired (process examplePP d)) = some [
      ⟨obo! "ZFA:0000134", .term, ⟨obo! "intersection_of", [.id (obo! "CL:0000540")], []⟩⟩,
      ⟨obo! "ZFA:0000134", .term, ⟨obo! "intersection_of", [.id (obo! "part_of"), .id (obo! "NCBITaxon:7955")], []⟩⟩] := by
  decide +kernel

/-- Guide `treat-xrefs-as-relationship: MA homologous_to` and `treat-xrefs-as-is_a: CL`. -/
def guideRelIsa : Text := obo! "ontology: x
treat-xrefs-as-relationship: MA homologous_to
treat-xrefs-as-is_a: CL

[Term]
id: X:1
xref: MA:0000001
xref: CL:0000002
"

/-- The printed header production `treat-xrefs-as-relationship-Tag IDPrefix Rel-ID` has no white
space between the two values, so the guide's line is not a `header-clause` as printed; the
repaired reading accepts it (Observation 6).  The macros add `relationship(homologous_to
MA:0000001)` and `is_a(CL:0000002)`. -/
theorem guide_relationship_is_a :
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "treat-xrefs-as-relationship: MA homologous_to") = false ∧
    Gram.accepts (Gram.headerClause .repaired defaultLex) (obo! "treat-xrefs-as-relationship: MA homologous_to") = true ∧
    isOboDoc .repaired defaultLex guideRelIsa = true ∧
    ((parse guideRelIsa).map fun d => macroClauses .repaired (process examplePP d)) = some [
      ⟨obo! "X:1", .term, ⟨obo! "relationship", [.id (obo! "homologous_to"), .id (obo! "MA:0000001")], []⟩⟩,
      ⟨obo! "X:1", .term, ⟨obo! "is_a", [.id (obo! "CL:0000002")], []⟩⟩] := by
  decide +kernel

/-- `treat-xrefs-as-has-subclass`: printed "is_a(Prefix:A) ∈ Frame[B]" (a new identifier made of
the prefix and `A`, in the frame named by the local part `B`), repaired `is_a(A) ∈ Frame[Prefix:B]`
(Observation 34); `treat-xrefs-as-reverse-genus-differentia` likewise.  The implicit
`treat-xrefs-as-equivalent(BFO)` of §4.4.1 applies without a header line. -/
def subclassDoc : Text := obo! "ontology: x
treat-xrefs-as-has-subclass: CL
treat-xrefs-as-reverse-genus-differentia: ZFA part_of NCBITaxon:7955

[Term]
id: X:1
xref: CL:0000002
xref: ZFA:0000003
xref: BFO:0000040
"

theorem has_subclass_readings :
    ((parse subclassDoc).map fun d => macroClauses .printed (process examplePP d)) = some [
      ⟨obo! "0000002", .term, ⟨obo! "is_a", [.id (obo! "CL:X:1")], []⟩⟩,
      ⟨obo! "0000003", .term, ⟨obo! "intersection_of", [.id (obo! "ZFA:X:1")], []⟩⟩,
      ⟨obo! "0000003", .term, ⟨obo! "intersection_of", [.id (obo! "part_of"), .id (obo! "NCBITaxon:7955")], []⟩⟩,
      ⟨obo! "X:1", .term, ⟨obo! "equivalent_to", [.id (obo! "BFO:0000040")], []⟩⟩] ∧
    ((parse subclassDoc).map fun d => macroClauses .repaired (process examplePP d)) = some [
      ⟨obo! "CL:0000002", .term, ⟨obo! "is_a", [.id (obo! "X:1")], []⟩⟩,
      ⟨obo! "ZFA:0000003", .term, ⟨obo! "intersection_of", [.id (obo! "X:1")], []⟩⟩,
      ⟨obo! "ZFA:0000003", .term, ⟨obo! "intersection_of", [.id (obo! "part_of"), .id (obo! "NCBITaxon:7955")], []⟩⟩,
      ⟨obo! "X:1", .term, ⟨obo! "equivalent_to", [.id (obo! "BFO:0000040")], []⟩⟩] := by
  decide +kernel

/-! ## Guide header lines and frame examples against the grammar -/

/-- Guide header examples: `subsetdef: GO_SLIM "GO Slim"` and the `idspace` line are accepted by
both readings; `synonymtypedef: UK_SPELLING "British spelling" EXACT` only by the repaired one
(the printed production has no white space before the scope, Observation 6). -/
theorem guide_header_lines :
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "subsetdef: GO_SLIM \"GO Slim\"") = true ∧
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "idspace: GO urn:lsid:bioontology.org:GO: \"gene ontology terms\"") = true ∧
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "synonymtypedef: UK_SPELLING \"British spelling\" EXACT") = false ∧
    Gram.accepts (Gram.headerClause .repaired defaultLex) (obo! "synonymtypedef: UK_SPELLING \"British spelling\" EXACT") = true ∧
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "default-relationship-id-prefix: OBO_REL") = true ∧
    Gram.accepts (Gram.headerClause .printed defaultLex) (obo! "id-mapping: part_of OBO_REL:part_of") = true := by
  decide +kernel

/-- Guide `[Instance]` example. -/
def guideJohn : Text := obo! "ontology: x

[Instance]
id: john
name: John Day-Richter
instance_of: boy
property_value: married_to heather
property_value: shoe_size \"8\" xsd:positiveInteger
"

/-- The printed Instance production `property_value-Tag Relation-ID ID` has no white space and
`PropertyValueTagValue` is undefined, so the guide's example is rejected as printed and accepted
in the repaired reading.  Translation (§5.5, §5.6): the typed literal's datatype `xsd:positiveInteger`
is translated by §5.9.2 in the printed reading and by the §5.0.4 prefixes in the repaired one
(Observation 19). -/
theorem guide_instance_john :
    Gram.accepts (Gram.instanceFrame .printed defaultLex) (guideJohn.drop 12) = false ∧
    Gram.accepts (Gram.instanceFrame .repaired defaultLex) (guideJohn.drop 12) = true ∧
    isOboDoc .repaired defaultLex guideJohn = true ∧
    run .repaired guideJohn = some [
      obo! "Declaration(NamedIndividual(<http://purl.obolibrary.org/obo/x.owl#john>))",
      obo! "ClassAssertion(<http://purl.obolibrary.org/obo/x.owl#boy> <http://purl.obolibrary.org/obo/x.owl#john>)",
      obo! "AnnotationAssertion(rdfs:label <http://purl.obolibrary.org/obo/x.owl#john> \"John Day-Richter\")",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#married_to> <http://purl.obolibrary.org/obo/x.owl#john> <http://purl.obolibrary.org/obo/x.owl#heather>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#shoe_size> <http://purl.obolibrary.org/obo/x.owl#john> \"8\"^^xsd:positiveInteger)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> <http://purl.obolibrary.org/obo/x.owl#john> \"example\")"] ∧
    ((runO .printed guideJohn).map Ontology.shows).map (fun l => (l.drop 4).take 1) = some [
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#shoe_size> <http://purl.obolibrary.org/obo/x.owl#john> \"8\"^^<http://purl.obolibrary.org/obo/xsd_#positiveInteger>)"] := by
  decide +kernel

/-- Guide `synonym` with a type and the guide's `{minCardinality=2}` and `definition:` lines. -/
theorem guide_frame_lines :
    -- the Term production prints `[ ws SynonymType-ID ] XrefList` without white space before the list
    Gram.accepts (Gram.termFrameClause .printed defaultLex)
      (obo! "synonym: \"The other white meat\" EXACT MARKETING_SLOGAN [MEAT:00324, BACONBASE:03021]") = false ∧
    Gram.accepts (Gram.termFrameClause .repaired defaultLex)
      (obo! "synonym: \"The other white meat\" EXACT MARKETING_SLOGAN [MEAT:00324, BACONBASE:03021]") = true ∧
    -- `EXACT []` is accepted as printed, through an EMPTY synonym type identifier (Observation 9)
    Gram.accepts (Gram.termFrameClause .printed defaultLex) (obo! "synonym: \"x\" EXACT []") = true ∧
    -- an unquoted qualifier value is not a `QuotedString`
    (parseFrameClause defaultLex .term (obo! "relationship: has_part SO:0000316 {minCardinality=2} ! CDS")).isNone = true ∧
    (parseFrameClause defaultLex .term (obo! "relationship: has_part SO:0000316 {minCardinality=\"2\"} ! CDS")).isSome = true ∧
    -- the guide's `definition:` tag is not a tag of the grammar
    (parseFrameClause defaultLex .term (obo! "definition: \"The breakdown.\" [UM-BBD:pathway \"\"]")).isNone = true ∧
    Gram.accepts (Gram.termFrameClause .repaired defaultLex) (obo! "definition: \"The breakdown.\" [UM-BBD:pathway \"\"]") = false := by
  decide +kernel

/-! ## Grammar observations on whole documents -/

/-- The printed reading of §3.2 has `import-Tag IRI | filepath`, so a bare `filepath` (any token)
is a header clause, and with `UnreservedToken ':' [ws] UnquotedString` starting right after it, a
header can absorb almost any text, frames included (Observation 7): the guide's Instance example
and a CR LF document are accepted as printed as header-only documents. -/
theorem printed_header_absorbs :
    Gram.accepts (Gram.headerFrame .printed defaultLex) guideJohn = true ∧
    Gram.accepts (Gram.headerFrame .repaired defaultLex) guideJohn = false ∧
    Gram.accepts (Gram.headerFrame .printed defaultLex) (obo! "ontology: x\r\n\r\n[Term]\r\nid: A\r\nname: a\r\n") = true := by
  decide +kernel

/-- CR LF line ends: `EOL` ends with ONE `NewLineChar` and `term-frame` has `'[Term]' nl id-Tag`,
so after `[Term] CR` the `LF` would have to be followed by `id:`; it is not: no Term frame with
CR LF line ends is a `term-frame`, the repaired reading and the parser reject the document
(Observation 2).  The same document with LF is accepted. -/
theorem crlf_rejected :
    Gram.accepts (Gram.termFrame .printed defaultLex) (obo! "\r\n[Term]\r\nid: A\r\nname: a\r\n") = false ∧
    isOboDoc .repaired defaultLex (obo! "ontology: x\r\n\r\n[Term]\r\nid: A\r\nname: a\r\n") = false ∧
    (parse (obo! "ontology: x\r\n\r\n[Term]\r\nid: A\r\nname: a\r\n")).isNone = true ∧
    isOboDoc .printed defaultLex (obo! "ontology: x\n\n[Term]\nid: A\nname: a\n") = true ∧
    (parse (obo! "ontology: x\n\n[Term]\nid: A\nname: a\n")).isSome = true := by
  decide +kernel

/-- `term-frame ::= nl* '[Term]' ...` but `typedef-frame ::= [ nl ] '[Typedef]' ...`: two empty
lines are allowed before a Term frame and not before a Typedef frame that follows another frame
(Observation 35).  A form feed (U+000C) is a `NewlineChar` (Observation 3). -/
theorem blank_lines_and_form_feed :
    isOboDoc .printed defaultLex (obo! "\n[Term]\nid: A\n\n\n[Term]\nid: B\n") = true ∧
    isOboDoc .printed defaultLex (obo! "\n[Term]\nid: A\n\n\n[Typedef]\nid: r\n") = false ∧
    (parse (obo! "\n[Term]\nid: A\n\n\n[Typedef]\nid: r\n")).isNone = true ∧
    (parse (obo! "\n[Term]\nid: A\n\n[Typedef]\nid: r\n")).isSome = true ∧
    isOboDoc .printed defaultLex ([12] ++ obo! "[Term]\nid: A\n") = true := by
  decide +kernel

/-- Header clauses have no `EOL` (§3.2), so a `!` comment after a header value is part of the
value: the ontology IRI then is the text with the comment (Observation 36).  In a frame the
comment is dropped.  `is_obsolete` in a Typedef frame is printed `is-obsolete`. -/
theorem header_comment_and_obsolete :
    ((parse (obo! "ontology: go ! the GO\n")).map fun d => (d.headerWithTag (obo! "ontology")).map Clause.text1) =
      some [some (obo! "go ! the GO")] ∧
    isOboDoc .printed defaultLex (obo! "\n[Typedef]\nid: r\nis_obsolete: true\n") = false ∧
    isOboDoc .printed defaultLex (obo! "\n[Typedef]\nid: r\nis-obsolete: true\n") = true ∧
    isOboDoc .repaired defaultLex (obo! "\n[Typedef]\nid: r\nis_obsolete: true\n") = true := by
  decide +kernel

/-- An empty identifier is an `Unprefixed-ID` (§2.5 `{ ... }` allows zero characters): `is_a:`
with nothing after it is a clause of the grammar (Observation 9). -/
theorem empty_identifier :
    isOboDoc .printed defaultLex (obo! "\n[Term]\nid: A\nis_a: \n") = true ∧
    ((parse (obo! "\n[Term]\nid: A\nis_a: \n")).map fun d => d.frames.map (·.clauses)) =
      some [[⟨obo! "is_a", [.id []], []⟩]] := by
  decide +kernel

/-! ## Escapes (§2.2.2, §8.1.4) -/

/-- No `OBOChar` denotes a backslash: the decoded value of any clause never contains `\`, so a
value with a backslash cannot be written (the guide's `\\` escape is not in the grammar;
Observation 12). -/
theorem obochar_never_backslash (t r : Text) (o : OC) (h : lexOC t = some (o, r)) :
    o.decode ≠ cBackslash := by
  match t, h with
  | c :: rest, h =>
    simp only [lexOC] at h
    by_cases hb : c == cBackslash
    · simp only [hb, ite_true] at h
      match rest, h with
      | d :: r', h =>
        by_cases he : escapable d = true
        · simp only [he, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [OC.decode, escapable, isAlphaChar, cColon, cQuote, cBang, cLF, cSpace, cBackslash] at he ⊢
          split <;> (try split) <;> (try split) <;> simp_all <;> omega
        · simp [he] at h
    · simp only [hb] at h
      by_cases hn : isNewlineChar c = true
      · simp [hn] at h
      · simp only [hn, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simpa [OC.decode, cBackslash] using hb

/-- §8.1.4 "When writing solitary 'xref' tags, the comma character should be escaped": `\,` is
not an `OBOChar`, so the escaped form is rejected and the unescaped one accepted. -/
theorem xref_comma_escape :
    Gram.accepts (Gram.termFrameClause .printed defaultLex) (obo! "xref: A\\,B") = false ∧
    Gram.accepts (Gram.termFrameClause .printed defaultLex) (obo! "xref: A,B") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
