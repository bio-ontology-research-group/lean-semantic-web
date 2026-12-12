import Owl2Verify.SemWeb.Full.OboFormat.Serializer

/-!
# OBO Flat File Format 1.4: checks from the specification's own examples and tables (§2-§5)

Every example of the specification is checked here or in `ExamplesMore.lean`.  Expected values
are written from the text of the specification (the tables of §5 applied by hand), never copied
from the output of the code.  Where an example contains `...` placeholders, they were removed
(edits listed at each example).

Abbreviations in the expected texts are those of the printer (§5.0.4 prefixes: `:` is
`http://purl.obolibrary.org/obo/`).
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex isOboDoc)

/-- Parse, process, translate in a reading (no post-processing). -/
def runO (rd : Reading) (t : Text) : Option Ontology :=
  (parse t).bind fun d => translate (defaultTP rd) (process examplePP d)

/-- Printed ontology annotations. -/
def annsShow (o : Ontology) : List Text := o.anns.map fun a => showAnns [a]

/-- Collapse white space runs (spaces, tabs, new lines) to one space and trim: equality of
functional-syntax texts up to white space. -/
def normWs (t : Text) : Text :=
  let ws := fun c => isWhiteSpaceChar c || isNewlineChar c
  let rec go : Text → Bool → Text
    | [], _ => []
    | c :: r, pend => if ws c then go r true else (if pend then [cSpace, c] else [c]) ++ go r false
  go (t.dropWhile ws) false

/-! ## §5.0.4 Untranslatable OWL axioms: the header example -/

/-- §5.0.4 "Example", with the `...` line after `date:` and the `[Term] ...` frame removed. -/
def specHeader : Text := obo! "format-version: 1.2
ontology: go
date: 17:04:2012 15:38
remark: this is an example of what a header in the GO might look like
remark: We have two axioms, the first declares that nothing is part of
remark: both a nucleus and a cytoplasm, the second declares that
remark: nothing is part of both a cytoplasm and a plasma membrane.
remark: (Note we could have chosen to use a single axiom with 3
remark: arguments, which is better as it also gives us the spatial
remark: disjointness between nucleus and PM)
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005634))
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005886))
"

/-- The two axioms of the example. -/
def ax1 : Text := obo! "DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005634))"
def ax2 : Text := obo! "DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005886))"

/-- Every line of a header-only document is a `header-clause` (§3.2) of the reading.  Used instead
of the whole-document recogniser for headers with long lines: there `{ header-clause nl* }` lets a
header clause start in the middle of a line (`nl*` may be empty and `UnquotedString` may stop
anywhere), and exploring all those parses is beyond the kernel's memory for lines of 120
characters (modelling note in the coverage file). -/
def headerLinesOk (rd : Reading) (t : Text) : Bool :=
  ((splitOn cLF t).filter (fun l => !l.isEmpty)).all (Gram.accepts (Gram.headerClause rd defaultLex))

/-- Every line of the header is accepted by both readings of the grammar; the `owl-axioms` values are
concatenated "with newline characters appended"; the ontology IRI is
`http://purl.obolibrary.org/obo/go.owl` (§5.0.2); the remarks are `rdfs:comment` ontology
annotations (§5.0.3, §5.8); `date` is `dc:date` (§5.8); `format-version` has no table entry and
falls to the generic row with the §5.9.2 unprefixed rule (Observation 26). -/
theorem spec_header_example :
    headerLinesOk .printed specHeader = true ∧
    headerLinesOk .repaired specHeader = true ∧
    (parse specHeader).map owlAxiomsText = some (ax1 ++ [cLF] ++ ax2 ++ [cLF]) ∧
    (runO .repaired specHeader).map (·.iri) = some (some (obo! "http://purl.obolibrary.org/obo/go.owl")) ∧
    (runO .repaired specHeader).map annsShow = some [
      obo! "Annotation(<http://purl.obolibrary.org/obo/go.owl#format-version> \"1.2\") ",
      obo! "Annotation(dc:date \"17:04:2012 15:38\") ",
      obo! "Annotation(rdfs:comment \"this is an example of what a header in the GO might look like\") ",
      obo! "Annotation(rdfs:comment \"We have two axioms, the first declares that nothing is part of\") ",
      obo! "Annotation(rdfs:comment \"both a nucleus and a cytoplasm, the second declares that\") ",
      obo! "Annotation(rdfs:comment \"nothing is part of both a cytoplasm and a plasma membrane.\") ",
      obo! "Annotation(rdfs:comment \"(Note we could have chosen to use a single axiom with 3\") ",
      obo! "Annotation(rdfs:comment \"arguments, which is better as it also gives us the spatial\") ",
      obo! "Annotation(rdfs:comment \"disjointness between nucleus and PM)\") "] ∧
    (runO .repaired specHeader).map Ontology.shows = some [ax1 ++ [cLF] ++ ax2 ++ [cLF]] := by
  decide +kernel

/-- §5.0.4 "Recommended". -/
def owlAxRecommended : Text := obo! "ontology: go
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005634))
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005886))
"

/-- §5.0.4 first "Allowed" (axioms broken over clauses; the trailing spaces are as printed). -/
def owlAxAllowed1 : Text := obo! "ontology: go
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737)
owl-axioms:                 ObjectSomeValuesFrom(:BFO_0000050 :GO_0005634))
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737)
owl-axioms:                 ObjectSomeValuesFrom(:BFO_0000050 :GO_0005886))
"

/-- §5.0.4 second "Allowed" (two axioms in one clause). -/
def owlAxAllowed2 : Text := obo! "ontology: go
owl-axioms: DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005634)) DisjointClasses(ObjectSomeValuesFrom(:BFO_0000050 :GO_0005737) ObjectSomeValuesFrom(:BFO_0000050 :GO_0005886))
"

/-- §5.0.4: the three layouts give the same functional-syntax text up to white space ("interpreted
as if they were enclosed within an "Ontology( ... )" production"). -/
theorem spec_owl_axioms_layouts :
    (parse owlAxRecommended).map (normWs ∘ owlAxiomsText) = some (ax1 ++ [cSpace] ++ ax2) ∧
    (parse owlAxAllowed1).map (normWs ∘ owlAxiomsText) = some (ax1 ++ [cSpace] ++ ax2) ∧
    (parse owlAxAllowed2).map (normWs ∘ owlAxiomsText) = some (ax1 ++ [cSpace] ++ ax2) := by
  decide +kernel

/-! ## §5.2.2 Treatment of the gci_relation qualifier -/

/-- §5.2.2 example (frame opener and an ontology header added). -/
def specGci : Text := obo! "ontology: cl

[Term]
id: CL:0000232
name: erythrocyte
relationship: has_part GO:0005634 {gci_relation=\"part_of\", gci_filler=\"NCBITaxon:7955\"} ! nucleus
"

/-- §5.2.2: "SubClassOf( ObjectIntersectionOf( ObjectSomeValuesFrom(T('part_of')
T('NCBITaxon:7955')) T('CL:0000232')) ObjectSomeValuesFrom(T('has_part') T('GO:0005634')) )",
with the operands of the intersection in the order of the rule ("ObjectIntersectionOf(T(Class-ID)
ObjectSomeValuesFrom(T(GCI-Relation) T(GCI-Filler)))"; the example prints them the other way
round, Observation 29).  `part_of` and `has_part` are unprefixed and undeclared, so §5.9.2 gives
`OntologyIRI '#' Unprefixed-ID`.  The gci qualifiers are not translated to annotations (§5.7). -/
theorem spec_gci_example :
    run .repaired specGci = some [
      obo! "Declaration(Class(:CL_0000232))",
      obo! "SubClassOf(ObjectIntersectionOf(:CL_0000232 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/cl.owl#part_of> :NCBITaxon_7955)) ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/cl.owl#has_part> :GO_0005634))",
      obo! "AnnotationAssertion(rdfs:label :CL_0000232 \"erythrocyte\")",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/cl.owl#namespace> :CL_0000232 \"example\")"] := by
  decide +kernel

/-- The same with the §8.2.2 Typedef frames (`xref: BFO:...`): by §5.9.3 the relations translate to
their BFO IRIs, with `oboInOwl:shorthand` annotations. -/
def specGciTypedefs : Text := specGci ++ obo! "
[Typedef]
id: has_part
xref: BFO:0000051

[Typedef]
id: part_of
xref: BFO:0000050
"

theorem spec_gci_with_typedefs :
    ((runO .repaired specGciTypedefs).map Ontology.shows).map (·.take 2) = some [
      obo! "Declaration(Class(:CL_0000232))",
      obo! "SubClassOf(ObjectIntersectionOf(:CL_0000232 ObjectSomeValuesFrom(:BFO_0000050 :NCBITaxon_7955)) ObjectSomeValuesFrom(:BFO_0000051 :GO_0005634))"] ∧
    ((runO .repaired specGciTypedefs).map Ontology.shows).map (fun l => l.drop (l.length - 2)) = some [
      obo! "AnnotationAssertion(oboInOwl:shorthand :BFO_0000051 \"has_part\")",
      obo! "AnnotationAssertion(oboInOwl:shorthand :BFO_0000050 \"part_of\")"] := by
  decide +kernel

/-! ## §5.0.2 Ontology IRIs and §5.9 identifiers -/

/-- §5.0.2: `go` is abbreviated; a full IRI is kept; the guide's `go/gosubset_prok` is not
abbreviated ('/' is not allowed) and is kept as it is, a relative reference (Observation 30). -/
theorem spec_ontology_iris :
    tOntID (obo! "go") = obo! "http://purl.obolibrary.org/obo/go.owl" ∧
    tOntID (obo! "http://purl.obolibrary.org/obo/go/extensions/x.owl") = obo! "http://purl.obolibrary.org/obo/go/extensions/x.owl" ∧
    tOntID (obo! "go/gosubset_prok") = obo! "go/gosubset_prok" := by decide +kernel

/-- A header with the guide's `idspace` example. -/
def idspaceDoc : Text := obo! "ontology: go
idspace: GO urn:lsid:bioontology.org:GO: \"gene ontology terms\"
"

/-- §5.9.2 table, one row each, and §5.9 "Mapping ID Prefixes": with `idspace: GO urn:lsid:...`,
`GO:0005634` expands with the declared prefix; without a declaration the default
`http://purl.obolibrary.org/obo/prefix_` is used; non-canonical IDs get `'#'`; unprefixed IDs are
relative to the ontology IRI; URLs are kept; the implicit RO/BFO ID spaces (§5.9.1) give the same
IRIs as the default rule. -/
theorem spec_identifier_rows :
    ((parse idspaceDoc).bind fun d => mkCtx .repaired (process examplePP d)).map (fun c =>
      [tId c (obo! "GO:0005634"), tId c (obo! "CL:0000000"), tId c (obo! "ZFIN:ZDB-ANAT-010921-563"),
       tId c (obo! "part_of"), tId c (obo! "http://x.org/a"), tId c (obo! "BFO:0000050")]) =
    some [obo! "urn:lsid:bioontology.org:GO:0005634", obo! "http://purl.obolibrary.org/obo/CL_0000000",
      obo! "http://purl.obolibrary.org/obo/ZFIN_#ZDB-ANAT-010921-563",
      obo! "http://purl.obolibrary.org/obo/go.owl#part_of", obo! "http://x.org/a",
      obo! "http://purl.obolibrary.org/obo/BFO_0000050"] := by decide +kernel

/-! ## §5.9.3 Special rules for relations -/

/-- Typedefs exercising the precedence rules. -/
def relDoc (xrefs : List Text) (spaces : Text) : Text :=
  obo! "ontology: x
" ++ spaces ++ obo! "
[Typedef]
id: rel
" ++ xrefs.flatMap (fun x => obo! "xref: " ++ x ++ [cLF])

/-- The formal identifier chosen for `rel` (`none`: document invalid). -/
def relChoice (xrefs : List Text) (spaces : Text) : Option (List (Text × Text)) :=
  (parse (relDoc xrefs spaces)).bind fun d =>
    let d' := process examplePP d
    relMapOf (headerIdspaces d') d'.frames

/-- §5.9.3: "xrefs in the 'BFO' and 'RO' ID-space take priority over all others"; "xrefs for which
there is a corresponding idspace declaration in the header ... take precedence"; "If these rules
produce no clear winner, the source document is invalid". -/
theorem spec_relation_precedence :
    relChoice [obo! "OBO_REL:part_of", obo! "BFO:0000050"] [] = some [(obo! "rel", obo! "BFO:0000050")] ∧
    relChoice [obo! "FOO:1", obo! "BAR:2"] (obo! "idspace: FOO http://foo.org/\n") = some [(obo! "rel", obo! "FOO:1")] ∧
    relChoice [obo! "FOO:1", obo! "BAR:2"] [] = none ∧
    relChoice [obo! "BFO:0000050", obo! "RO:0002202"] [] = none ∧
    relChoice [obo! "FOO:1"] [] = some [(obo! "rel", obo! "FOO:1")] ∧
    relChoice [] [] = some [] := by decide +kernel

/-! ## §5.3 Class expressions: every row, in order of precedence -/

/-- A context with one class-level relation `lacks` (`is_class_level: true`). -/
def ceCtx : Ctx :=
  ⟨.repaired, obo! "http://e.org/o", [], [],
    [⟨.typedef, obo! "lacks", [⟨obo! "is_class_level", [.bool true], []⟩]⟩]⟩

/-- `rel(r C:1 Qualifiers)` printed. -/
def relShow (r : Text) (qs : List (Text × Text)) : Text :=
  showCE (tRel ceCtx r (obo! "C:1") (qs.map fun (a, b) => ⟨a, b⟩))

/-- §5.3, row by row.  `cardinality(0)` is caught by the first row, so the second row applies only
to `maxCardinality(0)` (Observation 31). -/
theorem spec_class_expression_rows :
    relShow (obo! "r") [(obo! "cardinality", obo! "2")] = obo! "ObjectExactCardinality(2 <http://e.org/o#r> :C_1)" ∧
    relShow (obo! "r") [(obo! "cardinality", obo! "0")] = obo! "ObjectExactCardinality(0 <http://e.org/o#r> :C_1)" ∧
    relShow (obo! "r") [(obo! "maxCardinality", obo! "0")] =
      obo! "ObjectAllValuesFrom(<http://e.org/o#r> ObjectComplementOf(:C_1))" ∧
    relShow (obo! "r") [(obo! "minCardinality", obo! "1"), (obo! "maxCardinality", obo! "3")] =
      obo! "ObjectIntersectionOf(ObjectMinCardinality(1 <http://e.org/o#r> :C_1) ObjectMaxCardinality(3 <http://e.org/o#r> :C_1))" ∧
    relShow (obo! "r") [(obo! "minCardinality", obo! "2")] = obo! "ObjectMinCardinality(2 <http://e.org/o#r> :C_1)" ∧
    relShow (obo! "r") [(obo! "maxCardinality", obo! "3")] = obo! "ObjectMaxCardinality(3 <http://e.org/o#r> :C_1)" ∧
    relShow (obo! "r") [(obo! "all_only", obo! "true"), (obo! "all_some", obo! "true")] =
      obo! "ObjectIntersectionOf(ObjectSomeValuesFrom(<http://e.org/o#r> :C_1) ObjectAllValuesFrom(<http://e.org/o#r> :C_1))" ∧
    relShow (obo! "r") [(obo! "all_only", obo! "true")] = obo! "ObjectAllValuesFrom(<http://e.org/o#r> :C_1)" ∧
    relShow (obo! "lacks") [] = obo! "ObjectHasValue(<http://e.org/o#lacks> :C_1)" ∧
    relShow (obo! "r") [] = obo! "ObjectSomeValuesFrom(<http://e.org/o#r> :C_1)" := by decide +kernel

/-! ## §5.2.1, §5.4, §5.5, §5.6 tables on one document -/

/-- A document with one clause for each row of the Term, Typedef and Instance tables. -/
def rowsDoc : Text := obo! "ontology: x

[Term]
id: X:1
is_a: X:2 {source=\"s\"}
disjoint_from: X:3
equivalent_to: X:4
union_of: X:5
union_of: X:6
relationship: md X:7
alt_id: X:0
comment: c
created_by: dph
creation_date: 2009-04-13T01:32:36Z
subset: slim
property_value: md X:8
is_obsolete: false

[Typedef]
id: md
is_metadata_tag: true

[Typedef]
id: r
domain: X:1
range: X:2
inverse_of: s
transitive_over: s
holds_over_chain: s t
disjoint_over: s
is_cyclic: true
is_anti_symmetric: true
is_reflexive: true
is_symmetric: true
is_functional: true
is_inverse_functional: true
is_transitive: false
expand_expression_to: \"?Y\" []
relationship: md s

[Instance]
id: i
instance_of: X:1
relationship: r j
"

/-- Expected translation, row by row from the tables (`x` is abbreviated, so unprefixed IDs are
`http://purl.obolibrary.org/obo/x.owl#...`). -/
theorem spec_table_rows :
    run .repaired rowsDoc = some [
      -- Term frame: §5.1 declaration, §5.2.1 rows, then §5.6 rows
      obo! "Declaration(Class(:X_1))",
      obo! "SubClassOf(Annotation(<http://purl.obolibrary.org/obo/x.owl#source> \"s\") :X_1 :X_2)",
      obo! "DisjointClasses(:X_1 :X_3)",
      obo! "EquivalentClasses(:X_1 :X_4)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#md> :X_1 :X_7)",
      obo! "EquivalentClasses(:X_1 ObjectUnionOf(:X_5 :X_6))",
      obo! "AnnotationAssertion(oboInOwl:hasAlternativeId :X_1 :X_0)",
      obo! "AnnotationAssertion(rdfs:comment :X_1 \"c\")",
      obo! "AnnotationAssertion(dc:creator :X_1 \"dph\")",
      obo! "AnnotationAssertion(dc:date :X_1 \"2009-04-13T01:32:36Z\")",
      obo! "AnnotationAssertion(oboInOwl:inSubset :X_1 <http://purl.obolibrary.org/obo/x.owl#slim>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#md> :X_1 :X_8)",
      obo! "AnnotationAssertion(owl:deprecated :X_1 \"false\"^^xsd:boolean)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> :X_1 \"example\")",
      -- metadata Typedef: §5.1 AnnotationProperty
      obo! "Declaration(AnnotationProperty(<http://purl.obolibrary.org/obo/x.owl#md>))",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> <http://purl.obolibrary.org/obo/x.owl#md> \"example\")",
      -- Typedef: §5.4 rows
      obo! "Declaration(ObjectProperty(<http://purl.obolibrary.org/obo/x.owl#r>))",
      obo! "ObjectPropertyDomain(<http://purl.obolibrary.org/obo/x.owl#r> :X_1)",
      obo! "ObjectPropertyRange(<http://purl.obolibrary.org/obo/x.owl#r> :X_2)",
      obo! "InverseObjectProperties(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#s>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#s>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#s> <http://purl.obolibrary.org/obo/x.owl#t>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#disjoint_over> <http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#s>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#is_cyclic> <http://purl.obolibrary.org/obo/x.owl#r> \"true\"^^xsd:boolean)",
      obo! "AnnotationAssertion(:IAO_0000427 <http://purl.obolibrary.org/obo/x.owl#r> \"true\"^^xsd:boolean)",
      obo! "ReflexiveObjectProperty(<http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SymmetricObjectProperty(<http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "FunctionalObjectProperty(<http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "InverseFunctionalObjectProperty(<http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "AnnotationAssertion(:IAO_0000424 <http://purl.obolibrary.org/obo/x.owl#r> \"?Y\")",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#md> <http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#s>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> <http://purl.obolibrary.org/obo/x.owl#r> \"example\")",
      -- Instance: §5.5 rows
      obo! "Declaration(NamedIndividual(<http://purl.obolibrary.org/obo/x.owl#i>))",
      obo! "ClassAssertion(:X_1 <http://purl.obolibrary.org/obo/x.owl#i>)",
      obo! "ObjectPropertyAssertion(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#i> <http://purl.obolibrary.org/obo/x.owl#j>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#namespace> <http://purl.obolibrary.org/obo/x.owl#i> \"example\")"] := by
  decide +kernel

/-! ## §5.4 typedef intersection, union, chains and the inferred axioms -/

/-- Guide "Relation Tags", `coincides_with` example, plus `union_of`, `equivalent_to_chain` with
transitive components. -/
def chainDoc : Text := obo! "ontology: x

[Typedef]
id: coincides_with
intersection_of: has_same_start_as
intersection_of: has_same_end_as

[Typedef]
id: r
equivalent_to_chain: r1 r2

[Typedef]
id: r1
is_transitive: true

[Typedef]
id: r2
is_transitive: true
"

/-- The `intersection_of` row "SubObjectPropertyOf(T(Qualifiers) T(Rel-ID) (TargetRel-ID))
AnnotationAssertion(T(Qualifiers) T(relation_intersection_of) T(Rel-ID) T(TargetRel-ID))" for both
clauses; the `equivalent_to_chain` row and the two inferred rows (printed: `Chain(Rel Rel1)`;
repaired: `Chain(Rel1 Rel)`, Observation 24). -/
theorem spec_typedef_chains :
    ((runO .printed chainDoc).map Ontology.shows).map (fun l => l.filter fun t => isPrefix (obo! "SubObjectPropertyOf") t || isPrefix (obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#relation") t) = some [
      obo! "SubObjectPropertyOf(<http://purl.obolibrary.org/obo/x.owl#coincides_with> <http://purl.obolibrary.org/obo/x.owl#has_same_start_as>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#relation_intersection_of> <http://purl.obolibrary.org/obo/x.owl#coincides_with> <http://purl.obolibrary.org/obo/x.owl#has_same_start_as>)",
      obo! "SubObjectPropertyOf(<http://purl.obolibrary.org/obo/x.owl#coincides_with> <http://purl.obolibrary.org/obo/x.owl#has_same_end_as>)",
      obo! "AnnotationAssertion(<http://purl.obolibrary.org/obo/x.owl#relation_intersection_of> <http://purl.obolibrary.org/obo/x.owl#coincides_with> <http://purl.obolibrary.org/obo/x.owl#has_same_end_as>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r1> <http://purl.obolibrary.org/obo/x.owl#r2>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#r2>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#r1>) <http://purl.obolibrary.org/obo/x.owl#r>)"] ∧
    ((runO .repaired chainDoc).map Ontology.shows).map (fun l => l.filter fun t => isPrefix (obo! "SubObjectPropertyOf(ObjectPropertyChain") t) = some [
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r1> <http://purl.obolibrary.org/obo/x.owl#r2>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r> <http://purl.obolibrary.org/obo/x.owl#r2>) <http://purl.obolibrary.org/obo/x.owl#r>)",
      obo! "SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/x.owl#r1> <http://purl.obolibrary.org/obo/x.owl#r>) <http://purl.obolibrary.org/obo/x.owl#r>)"] := by
  decide +kernel

/-! ## §5.10 Post-processing -/

/-- A transitive relation with cardinality qualifiers. -/
def ppDoc : Text := obo! "ontology: x

[Term]
id: X:1
relationship: part_of X:2 {minCardinality=\"2\"}
relationship: part_of X:3 {cardinality=\"1\"}
relationship: part_of X:4 {maxCardinality=\"2\"}
relationship: has X:5 {minCardinality=\"2\"}

[Typedef]
id: part_of
is_transitive: true
"

/-- §5.10 rows: exact and min cardinalities (n>0) on a transitive property become
`SomeValuesFrom(P CE)`; the max cardinality axiom is removed; other properties are untouched. -/
theorem spec_post_processing :
    ((run .repaired ppDoc).map fun l => l.filter fun t => isPrefix (obo! "SubClassOf") t) = some [
      obo! "SubClassOf(:X_1 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/x.owl#part_of> :X_2))",
      obo! "SubClassOf(:X_1 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/x.owl#part_of> :X_3))",
      obo! "SubClassOf(:X_1 ObjectMinCardinality(2 <http://purl.obolibrary.org/obo/x.owl#has> :X_5))"] := by
  decide +kernel

/-! ## §5.0.3 subsetdef and synonymtypedef (guide examples) -/

/-- The guide's `subsetdef: GO_SLIM "GO Slim"` and `synonymtypedef: UK_SPELLING "British spelling"
EXACT`. -/
def subsetDoc : Text := obo! "ontology: go
subsetdef: GO_SLIM \"GO Slim\"
synonymtypedef: UK_SPELLING \"British spelling\" EXACT
"

/-- §5.0.3 rows.  `subsetdef(ID String)`: the label is the ID itself ("AnnotationAssertion(T(name)
T(ID) ID)") and the description is the comment.  `synonymtypedef(ID String [Scope])`: printed
`SubAnnotationPropertyOf( T(ID) T(subsetdef) )` (repaired: `T(synonymtypedef)`, Observation 32). -/
theorem spec_subsetdef_synonymtypedef :
    (runO .printed subsetDoc).map Ontology.shows = some [
      obo! "Declaration(AnnotationProperty(<http://purl.obolibrary.org/obo/go.owl#GO_SLIM>))",
      obo! "SubAnnotationPropertyOf(<http://purl.obolibrary.org/obo/go.owl#GO_SLIM> oboInOwl:SubsetProperty)",
      obo! "AnnotationAssertion(rdfs:label <http://purl.obolibrary.org/obo/go.owl#GO_SLIM> \"GO_SLIM\")",
      obo! "AnnotationAssertion(rdfs:comment <http://purl.obolibrary.org/obo/go.owl#GO_SLIM> \"GO Slim\")",
      obo! "Declaration(AnnotationProperty(<http://purl.obolibrary.org/obo/go.owl#UK_SPELLING>))",
      obo! "SubAnnotationPropertyOf(<http://purl.obolibrary.org/obo/go.owl#UK_SPELLING> oboInOwl:SubsetProperty)",
      obo! "AnnotationAssertion(rdfs:label <http://purl.obolibrary.org/obo/go.owl#UK_SPELLING> \"British spelling\")",
      obo! "AnnotationAssertion(oboInOwl:hasScope <http://purl.obolibrary.org/obo/go.owl#UK_SPELLING> \"EXACT\")"] ∧
    ((runO .repaired subsetDoc).map Ontology.shows).map (·.drop 5 |>.take 1) = some [
      obo! "SubAnnotationPropertyOf(<http://purl.obolibrary.org/obo/go.owl#UK_SPELLING> oboInOwl:SynonymTypeProperty)"] := by
  decide +kernel

/-! ## §4 structural constraints -/

/-- Process a document and check §4. -/
def validDoc (rd : Reading) (t : Text) : Option Bool :=
  (parse t).map fun d => structurallyValid rd (process examplePP d)

/-- §4.1 two frames of different types with one id; §4.1.1 combining; §4.2 a metadata tag in
`intersection_of`; §4.4 cardinality (two names; a single `intersection_of`); the printed
`format_version` row does not constrain `format-version` (Observation 18); §4.4.1 overriding. -/
theorem spec_structure_checks :
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\n\n[Typedef]\nid: A\n") = some false ∧
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\nname: a\n\n[Term]\nid: A\nname: a\nis_a: B\n") = some true ∧
    ((parse (obo! "ontology: x\n\n[Term]\nid: A\nname: a\n\n[Term]\nid: A\nname: a\nis_a: B\n")).map fun d =>
      (mergeFrames d.frames).map (·.clauses.length)) = some [2] ∧
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\nintersection_of: B\nintersection_of: md C\n\n[Typedef]\nid: md\nis_metadata_tag: true\n") = some false ∧
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\nname: a\nname: b\n") = some false ∧
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\nintersection_of: B\n") = some false ∧
    validDoc .repaired (obo! "ontology: x\n\n[Term]\nid: A\nintersection_of: B\nintersection_of: part_of C\n") = some true ∧
    validDoc .printed (obo! "format-version: 1.2\nformat-version: 1.4\nontology: x\n") = some true ∧
    validDoc .repaired (obo! "format-version: 1.2\nformat-version: 1.4\nontology: x\n") = some false ∧
    validDoc .repaired (obo! "ontology: x\ntreat-xrefs-as-is_a: BFO\n") = some false := by
  decide +kernel

/-- §4.3 namespaces: the default-namespace is assigned to frames without one; otherwise the
parser's choice (parameter); an explicit namespace is kept.  The ontology tag gets the parser's
default when missing. -/
theorem spec_namespaces :
    ((parse (obo! "default-namespace: gene_ontology\n\n[Term]\nid: A\n\n[Term]\nid: B\nnamespace: cc\n")).map fun d =>
      (process examplePP d).frames.map nsOf) = some [some (obo! "gene_ontology"), some (obo! "cc")] ∧
    ((parse (obo! "\n[Term]\nid: A\n")).map fun d => (process examplePP d).frames.map nsOf) = some [some (obo! "example")] ∧
    ((parse (obo! "\n[Term]\nid: A\n")).map fun d =>
      ((process examplePP d).headerWithTag (obo! "ontology")).map Clause.text1) = some [some (obo! "file:example.obo")] := by
  decide +kernel

/-- §4.4 "genus-differentia definition": the guide's GO:0000085 example. -/
theorem spec_genus_differentia :
    ((parse (obo! "\n[Term]\nid: GO:0000085\nintersection_of: GO:0051319 ! G2 phase\nintersection_of: part_of GO:0000278 ! mitotic cell cycle\n")).map
      fun d => d.frames.map genusDifferentia) = some [true] ∧
    ((parse (obo! "\n[Term]\nid: A\nunion_of: B\nunion_of: C\n")).map fun d => d.frames.map genusDifferentia) = some [false] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
