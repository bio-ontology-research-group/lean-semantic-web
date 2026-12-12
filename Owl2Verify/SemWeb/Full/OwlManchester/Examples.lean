import Owl2Verify.SemWeb.Full.OwlManchester.Documents

/-!
# OWL 2 Manchester Syntax: validation

Every check is proved by `decide` (kernel evaluation of the executable definitions).  Expected
functional-style axioms are written with prefixed names (see `Axiom.show`).

Contents:
* §2.4 the precedence example;
* §2.2 prefix conditions;
* §2.5 the three places where the literal grammar and the intended one differ;
* §3 the Quick Reference (verbatim and with its placeholders filled in);
* §4.2 every table row (Quick Reference plus `rowsDoc`), the three splitting stages, the
  declaration table, the comparison facets;
* the OWL 2 Primer's Manchester-syntax example, including the facet erratum;
* §4.3 round trips and the structural axioms without a Manchester form;
* §2.6 typing constraints; §5 media type constants;
* a re-statement of finding OWLSTRUCT-1 of the earlier audit (`audit/semweb/owl-structural.md`).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-! ## §2.4 Descriptions: precedence -/

/-- A context with `:` bound to `http://example.org/r#` and no typing information. -/
def ctxR : Ctx := ⟨.intended, [(omn! ":", rx [])], {}⟩

/-- Parse a description and print its translation (abbreviated). -/
def descFSS (o : TOpts) (c : Ctx) (t : Text) : Option Text :=
  (parseDescription c defaultLex t).bind fun d =>
    (tDescription o c.prefixes d).map fun ce =>
      let x := ce.print
      abbrevAux (displayPrefixes c.prefixes) x.length x

/-- §2.4: "p some a and p only b is parsed as (p some a) and (p only b)". -/
theorem precedence_example :
    descFSS intOpts ctxR (omn! "p some a and p only b") =
      some (omn! "ObjectIntersectionOf(ObjectSomeValuesFrom(:p :a) ObjectAllValuesFrom(:p :b))") ∧
    descFSS intOpts ctxR (omn! "(p some a) and (p only b)") =
      some (omn! "ObjectIntersectionOf(ObjectSomeValuesFrom(:p :a) ObjectAllValuesFrom(:p :b))") := by
  decide +kernel

/-- `or` binds less tightly than `and`, and `some` takes a `primary`. -/
theorem precedence_or_and :
    descFSS intOpts ctxR (omn! "a or b and p some c or d") =
      some (omn! "ObjectUnionOf(:a ObjectIntersectionOf(:b ObjectSomeValuesFrom(:p :c)) :d)") := by
  decide +kernel

/-- The `that` form: `classIRI 'that' [ 'not' ] restriction { 'and' [ 'not' ] restriction }`. -/
theorem that_form :
    descFSS intOpts ctxR (omn! "a that p some b and not q value i") =
      some (omn! "ObjectIntersectionOf(:a ObjectSomeValuesFrom(:p :b) ObjectComplementOf(ObjectHasValue(:q :i)))") := by
  decide +kernel

/-- The table has no row for `not restriction`: literally untranslatable (Observation 6). -/
theorem not_restriction_literal :
    descFSS litOpts ctxR (omn! "not p some b") = none ∧
    descFSS intOpts ctxR (omn! "not p some b") =
      some (omn! "ObjectComplementOf(ObjectSomeValuesFrom(:p :b))") := by
  decide +kernel

/-- Typing decides between object and data restrictions: with `p` a data property the same
text `p some b` is a `DataSomeValuesFrom` over the datatype `:b`. -/
theorem typing_decides_restriction :
    descFSS intOpts ⟨.intended, [(omn! ":", rx [])], { dataProps := [rx (omn! "p")] }⟩
      (omn! "p some b") = some (omn! "DataSomeValuesFrom(:p :b)") ∧
    descFSS intOpts ctxR (omn! "p some b") = some (omn! "ObjectSomeValuesFrom(:p :b)") := by
  decide +kernel

/-- The three cardinality rows not used by the Quick Reference or `rowsDoc`: object `min`
without filler, object `max` with filler, data `max` with filler. -/
theorem remaining_cardinality_rows :
    descFSS intOpts ⟨.intended, [(omn! ":", rx [])], { dataProps := [rx (omn! "d")] }⟩
      (omn! "r min 1 and r max 2 B and d max 2 integer") =
      some (omn! "ObjectIntersectionOf(ObjectMinCardinality(1 :r) ObjectMaxCardinality(2 :r :B) DataMaxCardinality(2 :d xsd:integer))") := by
  decide +kernel

/-! ## §2.2 Prefixes -/

/-- §2.2: the four fixed prefixes. -/
theorem fixed_prefixes :
    lookupPrefix fixedPrefixes (omn! "owl:") = some (omn! "http://www.w3.org/2002/07/owl#") ∧
    lookupPrefix fixedPrefixes (omn! "xsd:") = some (omn! "http://www.w3.org/2001/XMLSchema#") ∧
    lookupPrefix fixedPrefixes (omn! "rdfs:") = some (omn! "http://www.w3.org/2000/01/rdf-schema#") ∧
    lookupPrefix fixedPrefixes (omn! "rdf:") = some (omn! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") := by
  decide

/-- §2.2: a fixed prefix "cannot be changed"; a prefix may not be declared twice. -/
theorem prefix_conditions :
    prefixDeclsOK [(omn! ":", rx []), (omn! "g:", fam2 [])] = true ∧
    prefixDeclsOK [(omn! "owl:", omn! "http://other.example/")] = false ∧
    prefixDeclsOK [(omn! "g:", rx []), (omn! "g:", fam2 [])] = false := by
  decide

/-- A prefix that is used but not declared makes the translation fail. -/
theorem undeclared_prefix :
    (manchesterToFSS intOpts defaultLex {} (omn! "Ontology: Class: zz:A")).isNone = true := by
  decide +kernel

/-! ## §2.5 Literal versus intended grammar (Observations 1-3) -/

/-- Observation 1: `'EquivalentTo:' annotations dataRange` requires `Annotations:` as printed. -/
theorem datatype_equivalentTo_needs_annotations :
    (parseDocument .literal defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Datatype: D EquivalentTo: integer")).isNone = true ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Datatype: D EquivalentTo: integer")).isSome = true ∧
    (parseDocument .literal defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Datatype: D EquivalentTo: Annotations: rdfs:comment \"c\" integer")).isSome = true := by
  decide +kernel

/-- A small document with a key. -/
def keyDoc : Text := omn! "Prefix: : <http://example.org/r#> Ontology: Class: C HasKey: Annotations: rdfs:comment \"k\" p"

/-- Observation 2: read literally, `| 'HasKey:' ...` is outside the braces of `classFrame`, so
`HasKey:` starts a frame of its own with no class, for which §4.2 has no row. -/
theorem hasKey_literal_vs_intended :
    (parseDocument .literal defaultLex {} keyDoc).map (fun d => d.ontology.frames.length) = some 2 ∧
    (manchesterToFSS litOpts defaultLex {} keyDoc).isNone = true ∧
    (manchesterToFSS intOpts defaultLex {} keyDoc).map Ontology.shows =
      some [omn! "Declaration(Class(:C))", omn! "HasKey(Annotation(rdfs:comment \"k\") :C (:p) ())"] := by
  decide +kernel

/-- A small document with an annotation property domain. -/
def annDomDoc : Text := omn! "Prefix: : <http://example.org/r#> Ontology: AnnotationProperty: a Domain: C"

/-- Observation 2: likewise `Domain:` of an annotation property frame. -/
theorem annProp_literal_vs_intended :
    (parseDocument .literal defaultLex {} annDomDoc).map (fun d => d.ontology.frames.length) = some 2 ∧
    (manchesterToFSS litOpts defaultLex {} annDomDoc).isNone = true ∧
    (manchesterToFSS intOpts defaultLex {} annDomDoc).map Ontology.shows =
      some [omn! "Declaration(AnnotationProperty(:a))", omn! "AnnotationPropertyDomain(:a :C)"] := by
  decide +kernel

/-- A small document with a chain carrying annotations. -/
def chainDoc : Text := omn! "Prefix: : <http://example.org/r#> Ontology: ObjectProperty: p SubPropertyChain: Annotations: rdfs:comment \"c\" q o r"

/-- Observation 7: the `SubPropertyChain:` row has no `T(annotations)`, so the literal table
drops the annotations the grammar requires. -/
theorem chain_annotations_dropped :
    (manchesterToFSS litOpts defaultLex {} chainDoc).map Ontology.shows =
      some [omn! "Declaration(ObjectProperty(:p))",
            omn! "SubObjectPropertyOf(ObjectPropertyChain(:q :r) :p)"] ∧
    (manchesterToFSS intOpts defaultLex {} chainDoc).map Ontology.shows =
      some [omn! "Declaration(ObjectProperty(:p))",
            omn! "SubObjectPropertyOf(Annotation(rdfs:comment \"c\") ObjectPropertyChain(:q :r) :p)"] := by
  decide +kernel

/-- `HasKey:` lists have no commas in the grammar as printed (Observation 9): the literal reading
accepts `p q` and rejects `p, q`.  Completion pass (review NOWLS-9): the intended reading now
takes a comma-separated list, like every other list of the grammar and like the OWL API, so it
accepts `p, q` and rejects `p q`.  (Before the completion pass the intended reading also kept
the juxtaposition.) -/
theorem hasKey_no_commas :
    (parseDocument .literal defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Class: C HasKey: Annotations: rdfs:comment \"k\" p q")).isSome = true ∧
    (parseDocument .literal defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Class: C HasKey: Annotations: rdfs:comment \"k\" p, q")).isNone = true ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Class: C HasKey: p, q")).map Ontology.shows =
      some [omn! "Declaration(Class(:C))", omn! "HasKey(:C (:p :q) ())"] ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Class: C HasKey: p q")).isNone = true := by
  decide +kernel

/-! ## §3 Quick Reference -/

/-- The Quick Reference as printed is not a document of the grammar (its `...` placeholders);
it does tokenize.  This is not a defect: the Note calls it "a made-up partial ontology" whose
lists are "sometimes indicated by ',...'" (review NOWLS-18). -/
theorem quickRef_verbatim_rejected :
    (tokenize defaultLex quickRefVerbatim).isSome = true ∧
    (parseDocument .intended defaultLex quickRefImports quickRefVerbatim).isNone = true ∧
    (parseDocument .literal defaultLex quickRefImports quickRefVerbatim).isNone = true := by
  decide +kernel

/-- The filled-in Quick Reference: rejected by the grammar as printed, accepted by the intended
reading, with 14 frames, translated to 68 axioms. -/
theorem quickRef_parses :
    (parseDocument .literal defaultLex quickRefImports quickRef).isNone = true ∧
    (parseDocument .intended defaultLex quickRefImports quickRef).map
      (fun d => d.ontology.frames.length) = some 14 ∧
    (manchesterToFSS intOpts defaultLex quickRefImports quickRef).map
      (fun o => o.axioms.length) = some 68 := by
  decide +kernel

/-- `Range: integer` in an annotation property frame is not in the grammar (`integer` is a
keyword, the range is an `IRI`): Observation 10. -/
theorem annProp_range_integer_rejected :
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: AnnotationProperty: creator Range: integer")).isNone = true ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: AnnotationProperty: creator Range: xsd:integer")).isSome = true := by
  decide +kernel

/-- The translated Quick Reference. -/
def quickRefFSS : Option Ontology := manchesterToFSS intOpts defaultLex quickRefImports quickRef

/-- Selected axioms of the translated Quick Reference, one per kind of frame piece. -/
theorem quickRef_axioms :
    (quickRefFSS.map fun o =>
      [ omn! "ObjectPropertyDomain(Annotation(rdfs:comment \"General domain\") Annotation(:creator :John) :hasWife :Person)",
        omn! "InverseObjectProperties(:hasWife ObjectInverseOf(:hasSpouse))",
        omn! "SubObjectPropertyOf(Annotation(rdfs:comment \"...\") ObjectPropertyChain(:hasChild :hasParent) :hasWife)",
        omn! "DatatypeDefinition(:NegInt DatatypeRestriction(xsd:integer xsd:maxExclusive \"0\"^^xsd:integer))",
        omn! "SubClassOf(:Person ObjectIntersectionOf(owl:Thing DataExactCardinality(1 :hasFirstName) DataAllValuesFrom(:hasFirstName DatatypeRestriction(xsd:string xsd:minLength \"1\"^^xsd:integer))))",
        omn! "SubClassOf(:Person ObjectComplementOf(ObjectHasSelf(:hates)))",
        omn! "HasKey(Annotation(rdfs:comment \"...\") :Person () (:hasSSN))",
        omn! "DisjointUnion(Annotation(rdfs:comment \"...\") :Person :Child :Adult)",
        omn! "ClassAssertion(ObjectUnionOf(DataHasValue(:hasFirstName \"John\") DataHasValue(:hasFirstName \"Jack\"^^xsd:string)) :John)",
        omn! "NegativeObjectPropertyAssertion(:hasChild :John :Susan)",
        omn! "DataPropertyAssertion(:hasAge :John \"33\"^^xsd:integer)",
        omn! "ObjectPropertyAssertion(:hasChild :John _:child1)",
        omn! "AnnotationAssertion(rdfs:comment _:child1 \"...\")",
        omn! "EquivalentDataProperties(Annotation(rdfs:comment \"...\") :favoriteNumber g:favouriteNumber g:favouriteInteger)",
        omn! "DisjointObjectProperties(Annotation(rdfs:comment \"...\") :hates :loves :indifferent)",
        omn! "SameIndividual(Annotation(rdfs:comment \"...\") :John :Jack :Joe :Jim)"
      ].all (o.shows.elem ·)) = some true := by
  decide +kernel

/-- The ontology annotations: `creationYear 2008` is read as an integer literal, although `2008`
also matches `simpleIRI` (Observation 11). -/
theorem quickRef_ontology_annotations :
    quickRefFSS.map (fun o => o.anns.map fun a =>
      let t := a.print; abbrevAux (displayPrefixes o.prefixes) t.length t) =
    some [omn! "Annotation(:creator :John)",
          omn! "Annotation(Annotation(rdfs:comment \"Creation Year\") :creationYear \"2008\"^^xsd:integer)",
          omn! "Annotation(:mainClass :Person)"] := by
  decide +kernel

/-- Observation 4: with the comparison facets as the table prints them, `NegInt` (`integer[< 0]`)
is `xsd:minExclusive 0`, i.e. the positive integers: `1` satisfies it and `-1` does not. -/
theorem negInt_table_reading :
    ((manchesterToFSS ⟨.intended, .table⟩ defaultLex quickRefImports quickRef).map fun o =>
      o.shows.elem (omn! "DatatypeDefinition(:NegInt DatatypeRestriction(xsd:integer xsd:minExclusive \"0\"^^xsd:integer))")) = some true ∧
    boundFacetHolds (tFacet ⟨.intended, .table⟩ .lt) 0 1 = true ∧
    boundFacetHolds (tFacet ⟨.intended, .table⟩ .lt) 0 (-1) = false ∧
    boundFacetHolds (tFacet intOpts .lt) 0 (-1) = true := by
  decide +kernel

/-- §2.6 typing constraints fail for the Quick Reference ("Not all of the ontology makes logical
sense"): e.g. `Man` and `Woman` are used as classes without a `Class:` frame. -/
theorem quickRef_typing_fails :
    quickRefFSS.map (fun o => typingOK quickRefImports o.axioms) = some false := by
  decide +kernel

/-! ## §4.2 Every table row -/

/-- `rowsDoc` translated with the repaired reading: the expected axioms, in order (declarations
first, then one axiom per split frame). -/
theorem rowsDoc_translation :
    (manchesterToFSS intOpts defaultLex {} rowsDoc).map Ontology.shows = some [
      omn! "Declaration(Datatype(:D1))",
      omn! "Declaration(Datatype(:D2))",
      omn! "Declaration(Datatype(:D3))",
      omn! "Declaration(Class(:A))",
      omn! "Declaration(ObjectProperty(:r))",
      omn! "Declaration(ObjectProperty(:s))",
      omn! "Declaration(DataProperty(:d))",
      omn! "Declaration(Class(:B))",
      omn! "Declaration(Class(:C))",
      omn! "Declaration(NamedIndividual(:i1))",
      omn! "Declaration(NamedIndividual(:i2))",
      omn! "AnnotationAssertion(rdfs:label :D1 \"d\"@en)",
      omn! "DatatypeDefinition(Annotation(rdfs:comment \"def\") :D1 DataUnionOf(DatatypeRestriction(xsd:string xsd:length \"5\"^^xsd:integer xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"9\"^^xsd:integer xsd:pattern \"a*\") DataIntersectionOf(DataComplementOf(xsd:integer) DataOneOf(\"1\"^^xsd:integer \"2.5\"^^xsd:decimal \"1.5e3f\"^^xsd:float \"x\"))))",
      omn! "DatatypeDefinition(:D2 DatatypeRestriction(xsd:decimal xsd:maxInclusive \"1.5\"^^xsd:decimal xsd:maxExclusive \"2\"^^xsd:integer xsd:minInclusive \"-1.0\"^^xsd:decimal xsd:minExclusive \"-2\"^^xsd:integer))",
      omn! "DatatypeDefinition(:D3 DatatypeRestriction(rdf:PlainLiteral rdf:langRange \"en\"))",
      omn! "SubClassOf(:A ObjectIntersectionOf(:B ObjectComplementOf(ObjectSomeValuesFrom(:r :C)) ObjectAllValuesFrom(:r ObjectOneOf(:i1 :i2))))",
      omn! "SubClassOf(:A ObjectIntersectionOf(ObjectHasValue(:r :i1) ObjectHasSelf(:r) ObjectMinCardinality(2 ObjectInverseOf(:r) :C) ObjectMaxCardinality(3 :r) ObjectExactCardinality(1 :r ObjectUnionOf(:C :B))))",
      omn! "SubClassOf(:A DataSomeValuesFrom(:d xsd:float))",
      omn! "SubClassOf(:A DataAllValuesFrom(:d DataComplementOf(:D1)))",
      omn! "SubClassOf(:A DataHasValue(:d \"3.5\"^^xsd:decimal))",
      omn! "SubClassOf(:A DataMinCardinality(1 :d :D2))",
      omn! "SubClassOf(:A DataMaxCardinality(2 :d))",
      omn! "SubClassOf(:A DataExactCardinality(1 :d xsd:decimal))",
      omn! "EquivalentClasses(:A ObjectComplementOf(ObjectIntersectionOf(:B :C)))",
      omn! "DisjointClasses(Annotation(rdfs:comment \"dw\") :A :B)",
      omn! "HasKey(:A (:r) (:d))",
      omn! "SymmetricObjectProperty(:r)",
      omn! "SubObjectPropertyOf(:r ObjectInverseOf(:s))",
      omn! "DataPropertyRange(:d DatatypeRestriction(xsd:integer xsd:minExclusive \"0\"^^xsd:integer))",
      omn! "NegativeDataPropertyAssertion(:d :i1 \"x\"@en)",
      omn! "DataPropertyAssertion(:d :i1 \"1.5f\"^^xsd:float)",
      omn! "AnnotationAssertion(Annotation(rdfs:comment \"nested\") rdfs:label :i1 \"i\")",
      omn! "EquivalentClasses(:A :B :C)",
      omn! "DisjointClasses(:A :B)"] := by
  decide +kernel

/-- `rowsDoc` satisfies the typing constraints of §2.6 (all entities have frames or are
built in). -/
theorem rowsDoc_typing :
    (manchesterToFSS intOpts defaultLex {} rowsDoc).map (fun o => typingOK {} o.axioms) = some true := by
  decide +kernel

/-- A document whose data property ranges over a defined datatype. -/
def dtDoc : Text := omn! "Prefix: : <http://example.org/r#> Ontology: Datatype: D EquivalentTo: Annotations: rdfs:comment \"c\" integer DataProperty: d Range: D"

/-- Observation 5: the declaration table has no row for `Datatype:` frames, so the literal
translation of a document using its own datatype fails the typing constraints of §2.6. -/
theorem datatype_declaration_missing :
    (manchesterToFSS litOpts defaultLex {} dtDoc).map (fun o => typingOK {} o.axioms) = some false ∧
    (manchesterToFSS intOpts defaultLex {} dtDoc).map (fun o => typingOK {} o.axioms) = some true := by
  decide +kernel

/-! ### The three splitting stages and the declaration table -/

/-- A frame with two pieces, the first an annotated list of two elements, and a trivial frame. -/
def splitDocFrames : Option (List Frame) :=
  (parseDocument .intended defaultLex {}
    (omn! "Prefix: : <http://example.org/r#> Ontology: Class: A SubClassOf: B, C EquivalentTo: D Class: Z")).map
    (·.ontology.frames)

/-- Which single characters can be names.  Completion pass (review NOWLS-17): `E`, like `e`,
`f`, `F` and the digits, is only a character of the lexical productions of §2.1, not a keyword,
so `Class: E` parses; `o`, the chain operator of `SubPropertyChain:`, is a keyword, so
`Class: o` does not.  (Before the completion pass this theorem, under the same name, stated
that `Class: E` does not parse; the name is kept because reports link to it.) -/
theorem keyword_E_not_a_name :
    (parseDocument .intended defaultLex {}
      (omn! "Prefix: : <http://example.org/r#> Ontology: Class: E")).isSome = true ∧
    (parseDocument .intended defaultLex {}
      (omn! "Prefix: : <http://example.org/r#> Ontology: Class: o")).isNone = true := by
  decide +kernel

/-- Stage 1 gives one frame per piece (the trivial frame stays), stage 2 one frame per list
element, stage 3 removes the frame containing only an IRI.  (The trivial class is called `Z`,
a choice made when `E` was still treated as a keyword; see `keyword_E_not_a_name`.) -/
theorem split_stages :
    splitDocFrames.map (fun fs => (fs.flatMap stage1).length) = some 3 ∧
    splitDocFrames.map (fun fs => ((fs.flatMap stage1).flatMap stage2).length) = some 4 ∧
    splitDocFrames.map (fun fs => (splitFrames fs).length) = some 3 := by
  decide +kernel

/-- Declaration table: `Individual: nodeID` gives no declaration; a `Datatype:` frame gives none
in the literal reading. -/
theorem declaration_table :
    (frameDecls intOpts [] (.individual (.node (omn! "_:x")) [])).map List.length = some 0 ∧
    (frameDecls litOpts [] (.datatype (.iri (.full [1])) [])).map List.length = some 0 ∧
    (frameDecls intOpts [] (.datatype (.iri (.full [1])) [])).map List.length = some 1 := by
  decide

/-! ## The OWL 2 Primer's example in the Manchester syntax -/

/-- The Primer imports `otherOnt:age` as a data property (it is equated to `:hasAge`). -/
def primerImports : Sig := { dataProps := [omn! "http://example.org/otherOntologies/families/age"] }

/-- The Primer's Manchester appendix parses (intended reading; its `Datatype: personAge
EquivalentTo: integer[...]` has no `Annotations:`), and with the facet table as printed gives
the Primer's own functional-style `DatatypeDefinition` for `:personAge`; the comparison reading
gives the converter output reported in OWL errata no. 2 (public-owl-comments, March 2013). -/
theorem primer_personAge :
    (manchesterToFSS ⟨.intended, .table⟩ defaultLex primerImports primerExample).map
      (fun o => o.shows.elem (omn! "DatatypeDefinition(:personAge DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"150\"^^xsd:integer))")) = some true ∧
    (manchesterToFSS intOpts defaultLex primerImports primerExample).map
      (fun o => o.shows.elem (omn! "DatatypeDefinition(:personAge DatatypeRestriction(xsd:integer xsd:maxInclusive \"0\"^^xsd:integer xsd:minInclusive \"150\"^^xsd:integer))")) = some true ∧
    (parseDocument .literal defaultLex primerImports primerExample).isNone = true := by
  decide +kernel

/-- The Primer example: 124 axioms, 57 of them declarations from its 57 frames (some repeated,
because `Datatype: minorAge`, `Class: Father` and `Individual: Jack` have two frames each). -/
theorem primer_counts :
    (manchesterToFSS ⟨.intended, .table⟩ defaultLex primerImports primerExample).map
      (fun o => (o.axioms.length,
        (o.axioms.filter fun a => match a.body with | .declaration _ => true | _ => false).length)) =
    some (124, 57) := by
  decide +kernel

/-! ## §4.3 The reverse mapping and round trips -/

/-- §4.3 fresh names, checked against the Primer: the Primer's functional-style version of the
ontology has `SubClassOf( ObjectIntersectionOf( ObjectOneOf( :Mary :Bill :Meg ) :Female )
ObjectIntersectionOf( :Parent ObjectMaxCardinality( 1 :hasChild ) ObjectAllValuesFrom( :hasChild
:Female ) ) )`, and its Manchester version writes it with a new class `X`.  The reverse mapping
with fresh name `:X`, printed, parsed and translated again, gives exactly the two axioms of the
Primer's `Class: X` frame. -/
theorem primer_fresh_name :
    (roundTrip intOpts defaultLex {} (fun _ => pfam (omn! "X"))
      ⟨[(omn! ":", pfam [])], none, none, [], [],
       [⟨[], .subClassOf
          (.intersectionOf [.oneOf [.named (pfam (omn! "Mary")), .named (pfam (omn! "Bill")),
                                    .named (pfam (omn! "Meg"))], .cls (pfam (omn! "Female"))])
          (.intersectionOf [.cls (pfam (omn! "Parent")), .objMax 1 (.obj (pfam (omn! "hasChild"))) none,
                            .objAll (.obj (pfam (omn! "hasChild"))) (.cls (pfam (omn! "Female")))])⟩]⟩).map
      Ontology.shows =
    some [omn! "Declaration(Class(:X))",
          omn! "EquivalentClasses(:X ObjectIntersectionOf(ObjectOneOf(:Mary :Bill :Meg) :Female))",
          omn! "SubClassOf(:X ObjectIntersectionOf(:Parent ObjectMaxCardinality(1 :hasChild) ObjectAllValuesFrom(:hasChild :Female)))"] ∧
    (manchesterToFSS ⟨.intended, .table⟩ defaultLex primerImports primerExample).map (fun o =>
      o.shows.elem (omn! "EquivalentClasses(:X ObjectIntersectionOf(ObjectOneOf(:Mary :Bill :Meg) :Female))") &&
      o.shows.elem (omn! "SubClassOf(:X ObjectIntersectionOf(:Parent ObjectMaxCardinality(1 :hasChild) ObjectAllValuesFrom(:hasChild :Female)))")) =
    some true := by
  decide +kernel

/-- Texts of the first list missing from the second. -/
def missingFrom (a b : List Text) : List Text := a.filter fun x => !b.elem x

/-- Round trip of the translated Quick Reference (structural → Manchester text → structural):
no axiom is lost, and six declarations are added: five `NamedIndividual` declarations, because
§4.3 puts every entity annotation into an `Individual:` frame (Observation 12), and one
`DataProperty` declaration for an imported property that became a frame subject. -/
theorem quickRef_round_trip :
    (quickRefFSS.bind fun o => (roundTrip intOpts defaultLex quickRefImports freshName o).map
      fun o2 => (missingFrom o.shows o2.shows, missingFrom o2.shows o.shows)) =
    some ([], [omn! "Declaration(NamedIndividual(:hasWife))",
               omn! "Declaration(NamedIndividual(:hasAge))",
               omn! "Declaration(NamedIndividual(:creator))",
               omn! "Declaration(NamedIndividual(:NegInt))",
               omn! "Declaration(NamedIndividual(:Person))",
               omn! "Declaration(DataProperty(:favoriteInteger))"]) := by
  decide +kernel

/-- A second round trip reaches a fixpoint (as sets of axioms). -/
theorem quickRef_round_trip_fixpoint :
    (quickRefFSS.bind fun o => (roundTrip intOpts defaultLex quickRefImports freshName o).bind fun o2 =>
      (roundTrip intOpts defaultLex quickRefImports freshName o2).map
        fun o3 => (missingFrom o2.shows o3.shows, missingFrom o3.shows o2.shows)) = some ([], []) := by
  decide +kernel

/-- Round trip of `rowsDoc`: nothing lost; the annotation on datatype `:D1` adds a
`NamedIndividual` declaration. -/
theorem rowsDoc_round_trip :
    ((manchesterToFSS intOpts defaultLex {} rowsDoc).bind fun o =>
      (roundTrip intOpts defaultLex {} freshName o).map
        fun o2 => (missingFrom o.shows o2.shows, missingFrom o2.shows o.shows)) =
    some ([], [omn! "Declaration(NamedIndividual(:D1))"]) := by
  decide +kernel

/-- Round trip of a Manchester document through structural syntax "can lose some non-logical
information": the annotation written in the `Class:` frame of `A` comes back in an
`Individual:` frame, and the two `SubClassOf:` elements come back as two pieces. -/
theorem manchester_round_trip_text :
    ((manchesterToFSS intOpts defaultLex {}
        (omn! "Prefix: : <http://example.org/r#> Ontology: Class: A Annotations: rdfs:comment \"x\" SubClassOf: B, C Class: B Class: C")).bind
      (fssToText .comparison freshName)) =
    some (omn! "Prefix: : <http://example.org/r#>\nOntology:\n  Class: <http://example.org/r#A>\n    SubClassOf: <http://example.org/r#B>\n    SubClassOf: <http://example.org/r#C>\n  Class: <http://example.org/r#B>\n  Class: <http://example.org/r#C>\n  Individual: <http://example.org/r#A>\n    Annotations: <http://www.w3.org/2000/01/rdf-schema#comment> \"x\"\n") := by
  decide +kernel

/-- An ontology with subjects that are not names (complex classes, inverse properties). -/
def oFresh : Ontology := ⟨[(omn! ":", rx [])], some (rx (omn! "o")), none, [], [],
  [⟨[], .declaration ⟨.class, rx (omn! "A")⟩⟩, ⟨[], .declaration ⟨.class, rx (omn! "B")⟩⟩,
   ⟨[], .declaration ⟨.objectProperty, rx (omn! "p")⟩⟩, ⟨[], .declaration ⟨.dataProperty, rx (omn! "d")⟩⟩,
   ⟨[], .declaration ⟨.namedIndividual, rx (omn! "a")⟩⟩, ⟨[], .declaration ⟨.namedIndividual, rx (omn! "b")⟩⟩,
   ⟨[], .subClassOf (.unionOf [.cls (rx (omn! "A")), .objSome (.obj (rx (omn! "p"))) (.cls (rx (omn! "B")))])
          (.cls (rx (omn! "B")))⟩,
   ⟨[], .objectPropertyDomain (.inv (rx (omn! "p"))) (.cls (rx (omn! "A")))⟩,
   ⟨[], .objectPropertyAssertion (.inv (rx (omn! "p"))) (.named (rx (omn! "a"))) (.named (rx (omn! "b")))⟩,
   ⟨[.mk [] (rdfs (omn! "comment")) (.lit (.noLang (omn! "k")))],
     .hasKey (.complementOf (.cls (rx (omn! "A")))) [.obj (rx (omn! "p"))] [rx (omn! "d")]⟩,
   ⟨[], .annotationAssertion (rdfs (omn! "label")) (.iri (rx (omn! "A"))) (.lit (.lang (omn! "A") (omn! "en")))⟩,
   ⟨[], .equivalentObjectProperties [.obj (rx (omn! "p")), .inv (rx (omn! "p"))]⟩,
   ⟨[], .dataPropertyRange (rx (omn! "d")) (.unionOf [.datatype (xsd (omn! "integer")),
      .intersectionOf [.datatype (xsd (omn! "string")),
        .complementOf (.complementOf (.datatype (xsd (omn! "string"))))]])⟩]⟩

/-- §4.3 on `oFresh`: the four axioms whose subject is not a name are replaced by the fresh-name
pairs ("one that makes the new name equivalent to the first piece of the axiom and the other
the axiom with the sub-construct replaced by the new name"), with declarations of the fresh
names; every other axiom survives (including a double data complement and an equivalence of a
property with its own inverse). -/
theorem fresh_names_round_trip :
    (roundTrip intOpts defaultLex {} freshName oFresh).map
      (fun o2 => (missingFrom oFresh.shows o2.shows, missingFrom o2.shows oFresh.shows)) =
    some ([omn! "SubClassOf(ObjectUnionOf(:A ObjectSomeValuesFrom(:p :B)) :B)",
           omn! "ObjectPropertyDomain(ObjectInverseOf(:p) :A)",
           omn! "ObjectPropertyAssertion(ObjectInverseOf(:p) :a :b)",
           omn! "HasKey(Annotation(rdfs:comment \"k\") ObjectComplementOf(:A) (:p) (:d))"],
          [omn! "Declaration(Class(<http://example.org/fresh#X0>))",
           omn! "Declaration(ObjectProperty(<http://example.org/fresh#X1>))",
           omn! "Declaration(ObjectProperty(<http://example.org/fresh#X2>))",
           omn! "Declaration(Class(<http://example.org/fresh#X3>))",
           omn! "Declaration(NamedIndividual(:A))",
           omn! "ObjectPropertyAssertion(<http://example.org/fresh#X2> :a :b)",
           omn! "EquivalentClasses(<http://example.org/fresh#X0> ObjectUnionOf(:A ObjectSomeValuesFrom(:p :B)))",
           omn! "SubClassOf(<http://example.org/fresh#X0> :B)",
           omn! "EquivalentObjectProperties(<http://example.org/fresh#X1> ObjectInverseOf(:p))",
           omn! "ObjectPropertyDomain(<http://example.org/fresh#X1> :A)",
           omn! "EquivalentObjectProperties(<http://example.org/fresh#X2> ObjectInverseOf(:p))",
           omn! "EquivalentClasses(<http://example.org/fresh#X3> ObjectComplementOf(:A))",
           omn! "HasKey(Annotation(rdfs:comment \"k\") <http://example.org/fresh#X3> (:p) (:d))"]) := by
  decide +kernel

/-- §1: "there is a simple transform that will take any OWL 2 ontology that does not overload
between object, data, and annotation properties ... into a form that can be written in the
Manchester syntax".  With `:p` declared both an object and a data property the round trip
changes `ObjectSomeValuesFrom(:p :B)` into `DataSomeValuesFrom(:p :B)`. -/
theorem overloading_breaks_round_trip :
    (roundTrip intOpts defaultLex {} freshName
      ⟨[(omn! ":", rx [])], none, none, [], [],
       [⟨[], .declaration ⟨.class, rx (omn! "A")⟩⟩, ⟨[], .declaration ⟨.class, rx (omn! "B")⟩⟩,
        ⟨[], .declaration ⟨.objectProperty, rx (omn! "p")⟩⟩,
        ⟨[], .declaration ⟨.dataProperty, rx (omn! "p")⟩⟩,
        ⟨[], .subClassOf (.cls (rx (omn! "A"))) (.objSome (.obj (rx (omn! "p"))) (.cls (rx (omn! "B"))))⟩]⟩).map
      (fun o => o.shows.getLast?) =
    some (some (omn! "SubClassOf(:A DataSomeValuesFrom(:p :B))")) := by
  decide +kernel

/-! ### Structural axioms without a Manchester form -/

/-- `DataSomeValuesFrom` / `DataAllValuesFrom` over two or more data properties: the grammar's
data restrictions have one `dataPropertyExpression`. -/
theorem inexpressible_nary_data_restriction :
    inexpressible .comparison ⟨[], .subClassOf (.cls [1])
      (.dataSome [[2], [3]] (.datatype (xsd (omn! "integer"))))⟩ = true := by
  decide

/-- Annotated declarations: frames have no place for annotations of the declaration itself. -/
theorem inexpressible_annotated_declaration :
    inexpressible .comparison ⟨[.mk [] (rdfs (omn! "comment")) (.lit (.noLang [120]))],
      .declaration ⟨.class, [1]⟩⟩ = true := by
  decide

/-- Facets outside the nine keywords of `facet` (here `xsd:totalDigits`). -/
theorem inexpressible_other_facet :
    inexpressible .comparison ⟨[], .datatypeDefinition [1]
      (.restriction (xsd (omn! "decimal")) [(xsd (omn! "totalDigits"), .typed [51] (xsd (omn! "integer")))])⟩ = true := by
  decide

/-- Axioms with a complex subject are expressible (through fresh names). -/
theorem expressible_with_fresh_name :
    inexpressible .comparison ⟨[], .subClassOf (.complementOf (.cls [1])) (.cls [2])⟩ = false ∧
    inexpressible .comparison ⟨[], .objectPropertyDomain (.inv [1]) (.cls [2])⟩ = false := by
  decide

/-! ## Re-statement of an earlier finding (OWLSTRUCT-1, `audit/semweb/owl-structural.md`)

The earlier audit found that "functional-style, OWL/XML and Manchester input" can contain an
`EquivalentObjectProperties` axiom with three arguments (which the RDF mapping would split).  In
the full translation, the misc axiom `EquivalentProperties: r, s, t` gives one ternary axiom,
while the frame form `ObjectProperty: r EquivalentTo: s, t` gives two binary ones. -/
theorem owlstruct1_ternary_equivalence :
    (manchesterToFSS intOpts defaultLex {}
      (omn! "Prefix: : <http://example.org/r#> Ontology: EquivalentProperties: r, s, t")).map Ontology.shows =
      some [omn! "EquivalentObjectProperties(:r :s :t)"] ∧
    (manchesterToFSS intOpts defaultLex {}
      (omn! "Prefix: : <http://example.org/r#> Ontology: ObjectProperty: r EquivalentTo: s, t")).map Ontology.shows =
      some [omn! "Declaration(ObjectProperty(:r))", omn! "EquivalentObjectProperties(:r :s)",
            omn! "EquivalentObjectProperties(:r :t)"] := by
  decide +kernel

/-! ## §5 Appendix: Internet media type, file extension, Macintosh file type -/

/-- §5 "The Internet Media Type / MIME Type for the OWL Manchester Syntax is
"text/owl-manchester"". -/
def mediaType : String := "text/owl-manchester"
/-- §5 "files have the extension ".omn" (all lowercase)". -/
def fileExtension : String := ".omn"
/-- §5 "a file type of "TEXT"". -/
def macFileType : String := "TEXT"
/-- §5 Encoding considerations: "The encoding is always UTF-8"; optional `charset` parameter
"always UTF-8". -/
def charset : String := "UTF-8"
/-- §5 Magic numbers: documents "may have the strings 'Prefix:' or 'Ontology:' (case dependent)
near the beginning".  Taken here as: the first token is one of those keywords. -/
def magicNumber (ts : List Tok) : Bool :=
  match ts with
  | .word w :: _ => w == omn! "Prefix:" || w == omn! "Ontology:"
  | _ => false

theorem magic_quickRef : (tokenize defaultLex quickRef).map magicNumber = some true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlManchester
