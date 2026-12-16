# OWL 2 Web Ontology Language: Mapping to RDF Graphs (Second Edition): Lean translation coverage

## Documents

- **OWL 2 Web Ontology Language: Mapping to RDF Graphs (Second Edition)**, W3C Recommendation
  11 December 2012, https://www.w3.org/TR/owl2-mapping-to-rdf/ (saved:
  `$DATA/semweb-audit-scratch/full/owl-mapping-rdf/src/owl2-mapping-to-rdf.html`, text version
  `owl2-mapping-to-rdf.txt`). Read in full: Sections 1, 2 (2.1, 2.2, 2.3.1-2.3.3, Tables 1-2),
  3 (3.1.1, 3.1.2, 3.2.1-3.2.5, Tables 3-18), 4 (change log, informative), 5-6.
- **OWL 2 errata** https://www.w3.org/2007/OWL/errata (saved: `owl2-errata.html`): no entry
  concerns the Mapping.
- For delegated items only: **OWL 2 Structural Specification and Functional-Style Syntax (Second
  Edition)**, https://www.w3.org/TR/owl2-syntax/ (saved: `owl2-syntax.html`, `owl2-syntax.txt`):
  Section 3.6 (canonical parsing, CP 3.1 AllDecl), Table 5 (built-in declarations), Section 11.2
  (restrictions on anonymous individuals). Not translated here (another agent does that).
- For NN_INT only (completion pass): **W3C XML Schema Definition Language (XSD) 1.1 Part 2:
  Datatypes**, W3C Recommendation 5 April 2012, https://www.w3.org/TR/xmlschema11-2/ (saved:
  `$DATA/semweb-audit-scratch/full/owl-mapping-rdf/complete/xmlschema11-2.html`, text
  `xmlschema11-2.txt`): Appendix E.1 (numerals) and Sections 3.4.13-3.4.25 (integer datatypes);
  and Structural Specification Sections 4.1-4.2 (owl:real, owl:rational, floating point).
- Earlier fragment: `Owl2Verify/SemWeb/OwlRdfBased.lean`, report `audit/semweb/owl-rdf-based.md`
  (findings OWLRDF-1, OWLRDF-2). Read; not edited, not imported. Both findings are re-stated
  against this model (`owlrdf1_*`, `owlrdf2_*`).

Lean files (namespace `Owl2Verify.SemWeb.Full.OwlMappingRdf`):
`Owl2Verify/SemWeb/Full/OwlMappingRdf.lean` (imports the parts),
`.../OwlMappingRdf/Syntax.lean` (Section 1 notation, vocabulary, OWL 2 abstract syntax,
structural equivalence), `.../Forward.lean` (Section 2), `.../Reverse.lean` (Section 3),
`.../Checks.lean` (validation; sub-namespace `Checks`), and, from the completion pass,
`.../Order.lean` (Section 3 without a fixed match order) and `.../Completion.lean` (checks of
the completion pass; sub-namespace `Completion`). The old `Checks.lean` was split into
`Checks.lean`, `ChecksRT.lean` (round trips of oData ... oHeader) and `ChecksObs.lean`
(observations, OWL 1 DL, errors, includes, row counts) only so that each file compiles on the
loaded machine; every declaration keeps its name in namespace `Checks`.

## Summary

- Inventory: 292 items (counted from the table below): full 287, simplified 0, parameter 2,
  omitted 2, informative 1.
- Lean: 3,893 lines in 11 files; 97 theorems, all proved, no
  `sorry`/`axiom`/`native_decide`/`partial`/`opaque`; checks use `decide` / `decide +kernel`.
  Axioms check: `#print axioms` on 33 headline theorems (round trips, OWLRDF-1/2, Observation 1,
  the order-free soundness theorems, NORDF-17, NN_INT, list condition, Table 5, structural
  equivalence) gives only `propext`, `Classical.choice`, `Quot.sound` (or none).
- Limits, in plain words:
  1. Round trips are checked on 10 small ontologies (together they use every row of Table 1 and
     every shape of Section 2.3), not proved for all ontologies; the claims of Section 1
     (logical equivalence, OWL 1 DL models) are not modelled at all, because that needs the
     Direct Semantics.
  2. The text's "any order" reading of Section 3 is the relation `ParseRel`; the executable
     parser follows one order and is proved to be one of its outcomes, but nothing is proved
     about ALL outcomes (the enumerator that explores all orders is sound but not proved
     complete, and is only usable on very small graphs). The fuel guard of the executable phases
     is not proved sufficient.
  3. What the document borrows stays a parameter: retrieval and RDF parsing of included and
     imported documents, and the declarations of imported documents (AllDecl); IRIs are
     numbers. The default parser uses a fast list check that is stricter than the literal list
     condition on lists entered from their middle (both are available).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Notation `*:x`, `_:x`, `x`, `lt`, `xlt` | `Node`, `Node.isIRI`, `Node.isBlank`, `Node.isRes`, `RLit` | full | |
| 1 | Triples, RDF graphs (as sets) | `Triple`, `Graph`, `Graph.sameSet`, `dedup` | full | list read as set |
| 1 | IRIs abbreviated with OWL 2 prefixes | `IRI`, reserved-vocabulary constants in `Syntax`, `prefixTable`, `expandAbbreviated`, `reservedName`, `reservedFull`, `expand_examples`, `reserved_injective_and_total` (Iris) | full | IRIs are numbers in the model; each reserved IRI (rdf:, rdfs:, owl:, xsd:, the only ones the document names) has its abbreviated name, and the abbreviation expands to the full IRI by the prefix table of the Structural Specification (Table 2). User IRIs stay opaque. |
| 1 | Claim: O and O_G logically equivalent for every OWL 2 DL O | – | omitted | needs the Direct Semantics; structural round trips checked instead (see Validation); fails in structural form for OWLRDF-1 |
| 1 | Claim: OWL 1 DL graphs map to an OWL 2 DL ontology with the same models | – | omitted | needs OWL 1 semantics; Tables 5, 6, 14, 15, 18 are translated and tested |
| 2.1 | Recursive invocation: triples of a subconstruct added, its main node used in place | `TRes`, `tOPE`, `tDR`, `tCE`, `tAxBody` | full | |
| 2.1 | Each generated blank node is fresh in each rule application | counter `k`; `freshStart`; `tSeq_length` | full | fresh nodes start above all anonymous individuals |
| 2.1 | Conventions OP, OPE, DP, DPE, AP, C, CE, DT, DR, U, F, a, `*:a`, lt, as, av | `OPE`, `DataRange`, `ClassExpr`, `Individual`, `Literal`, `AnnValue`, `AnnSubject`, `Entity`, `AxiomBody`, `Axiom`, `Ontology` | full | own abstract syntax; unqualified/qualified cardinalities are separate constructors |
| 2.1 | Conditions in braces (`n ≥ 2`, `n > 2`, other than rdf:PlainLiteral) | pattern arms of `tCE`, `tAxBody`, `tLit`; `AxiomBody.arityOK` | full | |
| T1 | `SEQ` ↦ `rdf:nil` | `tSeq` | full | |
| T1 | `SEQ y1 ... yn` ↦ `_:x rdf:first T(y1) . _:x rdf:rest T(SEQ y2 ... yn)` | `tSeq` | full | |
| T1 | `Ontology( ontologyIRI [versionIRI] Import* annotation* axiom* )` | `tOntologyFrom`, `T` | full | |
| T1 | `Ontology( Import* annotation* axiom* )` (no IRI, `_:x`) | `tOntologyFrom` | full | |
| T1 | C ↦ C | `tCE` (`.cls`) | full | |
| T1 | DT ↦ DT | `tDR` (`.datatype`) | full | |
| T1 | OP ↦ OP | `tOPE` (`.op`) | full | |
| T1 | DP ↦ DP | `tCE`/`tAxBody` (`Node.iri`) | full | |
| T1 | AP ↦ AP | `tAnn`, `tAxBody` | full | |
| T1 | U ↦ U | `tAxBody` (annotation property domain/range) | full | |
| T1 | a ↦ a | `tInd` | full | anonymous `_:n` ↦ blank node n |
| T1 | `"abc@"^^rdf:PlainLiteral` ↦ `"abc"` | `tLit`, `splitLastAt` | full | `lit_plain` |
| T1 | `"abc@langTag"^^rdf:PlainLiteral` ↦ `"abc"@langTag` | `tLit` | full | split at last `@`; `lit_lang`, `lit_at` |
| T1 | lt of other datatype ↦ lt | `tLit` | full | rdf:PlainLiteral form without `@` kept as typed (outside the table) |
| T1 | `Declaration( Datatype( DT ) )` | `declTriple` | full | |
| T1 | `Declaration( Class( C ) )` | `declTriple` | full | |
| T1 | `Declaration( ObjectProperty( OP ) )` | `declTriple` | full | |
| T1 | `Declaration( DataProperty( DP ) )` | `declTriple` | full | |
| T1 | `Declaration( AnnotationProperty( AP ) )` | `declTriple` | full | |
| T1 | `Declaration( NamedIndividual( *:a ) )` | `declTriple` | full | |
| T1 | `ObjectInverseOf( OP )` | `tOPE` | full | |
| T1 | `DataIntersectionOf` | `tDR` | full | |
| T1 | `DataUnionOf` | `tDR` | full | |
| T1 | `DataComplementOf` | `tDR` | full | |
| T1 | `DataOneOf` | `tDR` | full | |
| T1 | `DatatypeRestriction( DT F1 lt1 ... Fn ltn )` | `tDR`, `tFacets` | full | |
| T1 | `ObjectIntersectionOf` | `tCE` | full | |
| T1 | `ObjectUnionOf` | `tCE` | full | |
| T1 | `ObjectComplementOf` | `tCE` | full | |
| T1 | `ObjectOneOf` | `tCE` | full | |
| T1 | `ObjectSomeValuesFrom` | `tCE`, `restr` | full | |
| T1 | `ObjectAllValuesFrom` | `tCE` | full | |
| T1 | `ObjectHasValue` | `tCE` | full | |
| T1 | `ObjectHasSelf` | `tCE`, `trueLit` | full | |
| T1 | `ObjectMinCardinality( n OPE )` | `tCE`, `nnLit` | full | |
| T1 | `ObjectMinCardinality( n OPE CE )` | `tCE` | full | |
| T1 | `ObjectMaxCardinality( n OPE )` | `tCE` | full | |
| T1 | `ObjectMaxCardinality( n OPE CE )` | `tCE` | full | |
| T1 | `ObjectExactCardinality( n OPE )` | `tCE` | full | |
| T1 | `ObjectExactCardinality( n OPE CE )` | `tCE` | full | |
| T1 | `DataSomeValuesFrom( DPE DR )` | `tCE` | full | |
| T1 | `DataSomeValuesFrom( DPE1 ... DPEn DR ), n ≥ 2` | `tCE` | full | |
| T1 | `DataAllValuesFrom( DPE DR )` | `tCE` | full | |
| T1 | `DataAllValuesFrom( DPE1 ... DPEn DR ), n ≥ 2` | `tCE` | full | |
| T1 | `DataHasValue` | `tCE` | full | |
| T1 | `DataMinCardinality( n DPE )` | `tCE` | full | |
| T1 | `DataMinCardinality( n DPE DR )` | `tCE` | full | |
| T1 | `DataMaxCardinality( n DPE )` | `tCE` | full | |
| T1 | `DataMaxCardinality( n DPE DR )` | `tCE` | full | |
| T1 | `DataExactCardinality( n DPE )` | `tCE` | full | |
| T1 | `DataExactCardinality( n DPE DR )` | `tCE` | full | |
| T1 | `SubClassOf` | `tAxBody` | full | |
| T1 | `EquivalentClasses( CE1 ... CEn )` | `tAxBody`, `chainTriples` | full | each CEi translated once (Observation 5) |
| T1 | `DisjointClasses( CE1 CE2 )` | `tAxBody` | full | |
| T1 | `DisjointClasses( CE1 ... CEn ), n > 2` | `tAxBody`, `allMembers` | full | |
| T1 | `DisjointUnion` | `tAxBody` | full | |
| T1 | `SubObjectPropertyOf( OPE1 OPE2 )` | `tAxBody`, `binOPE` | full | |
| T1 | `SubObjectPropertyOf( ObjectPropertyChain( ... ) OPE )` | `tAxBody` | full | |
| T1 | `EquivalentObjectProperties` | `tAxBody` | full | |
| T1 | `DisjointObjectProperties( OPE1 OPE2 )` | `tAxBody` | full | |
| T1 | `DisjointObjectProperties( ... ), n > 2` | `tAxBody` | full | |
| T1 | `ObjectPropertyDomain` | `tAxBody` | full | |
| T1 | `ObjectPropertyRange` | `tAxBody` | full | |
| T1 | `InverseObjectProperties` | `tAxBody` | full | |
| T1 | `FunctionalObjectProperty` | `charOPE` | full | |
| T1 | `InverseFunctionalObjectProperty` | `charOPE` | full | |
| T1 | `ReflexiveObjectProperty` | `charOPE` | full | |
| T1 | `IrreflexiveObjectProperty` | `charOPE` | full | |
| T1 | `SymmetricObjectProperty` | `charOPE` | full | |
| T1 | `AsymmetricObjectProperty` | `charOPE` | full | |
| T1 | `TransitiveObjectProperty` | `charOPE` | full | |
| T1 | `SubDataPropertyOf` | `tAxBody` | full | |
| T1 | `EquivalentDataProperties` | `tAxBody` | full | |
| T1 | `DisjointDataProperties( DPE1 DPE2 )` | `tAxBody` | full | |
| T1 | `DisjointDataProperties( ... ), n > 2` | `tAxBody` | full | |
| T1 | `DataPropertyDomain` | `tAxBody` | full | |
| T1 | `DataPropertyRange` | `tAxBody` | full | |
| T1 | `FunctionalDataProperty` | `tAxBody` | full | |
| T1 | `DatatypeDefinition` | `tAxBody` | full | |
| T1 | `HasKey( CE ( OPE* ) ( DPE* ) )` | `tAxBody` | full | |
| T1 | `SameIndividual` | `tAxBody` | full | |
| T1 | `DifferentIndividuals( a1 a2 )` | `tAxBody` | full | |
| T1 | `DifferentIndividuals( ... ), n > 2` | `tAxBody` | full | |
| T1 | `ClassAssertion` | `tAxBody` | full | |
| T1 | `ObjectPropertyAssertion( OP a1 a2 )` | `tAxBody` | full | |
| T1 | `ObjectPropertyAssertion( ObjectInverseOf( OP ) a1 a2 )` | `tAxBody` | full | |
| T1 | `NegativeObjectPropertyAssertion` | `tAxBody` | full | |
| T1 | `DataPropertyAssertion` | `tAxBody` | full | |
| T1 | `NegativeDataPropertyAssertion` | `tAxBody` | full | |
| T1 | `AnnotationAssertion` | `tAxBody` | full | |
| T1 | `SubAnnotationPropertyOf` | `tAxBody` | full | |
| T1 | `AnnotationPropertyDomain` | `tAxBody` | full | |
| T1 | `AnnotationPropertyRange` | `tAxBody` | full | |
| 2.2 | TANN row `Annotation( AP av )` | `tAnn` | full | |
| 2.2 | TANN row `Annotation( annotation1 ... annotationn AP av )` (owl:Annotation reification) | `tAnn`, `tAnns`, `reif` | full | |
| 2.2 | Example `TANN(Annotation(rdfs:label "Peter Griffin"), a:Peter)` | `Checks.ex22_plain` | full | |
| 2.2 | Example with nested `a:author` annotation | `Checks.ex22_nested` | full | |
| 2.3 | ax' = ax without axiom annotations | `Axiom` (`anns`, `body`) | full | |
| 2.3.1 | Single main triple `s p xlt` + owl:Axiom reification + TANN | `tAxiom`, `reifyMains`, `Shape.mains` | full | |
| 2.3.1 | List of axiom types with a main triple | `tAxBody` (`single`) | full | list is incomplete (Observation 4); the general rule is applied |
| 2.3.1 | Example `SubClassOf( Annotation(...) a:Child a:Person )` | `Checks.ex231_subclass` | full | |
| 2.3.1 | DisjointUnion / chain / HasKey: first triple is the main triple, side triples unchanged | `tAxBody` (`.mains [t]`) | full | |
| 2.3.1 | Example property chain `a:hasAunt` | `Checks.ex231_chain` | full | |
| 2.3.1 | Example `HasKey` `a:hasSSN` | `Checks.ex231_key` | full | |
| 2.3.2 | Equivalent* / SameIndividual: each triple reified, annotations repeated | `tAxBody` (`chainTriples`), `reifyMains` | full | |
| 2.3.2 | Example `SameIndividual( ... a:Meg a:Megan a:Megan_Griffin )` | `Checks.ex232_same` | full | |
| 2.3.3 | Blank-node axioms: annotations attached to `_:x` | `tAxiom` (`Shape.node`) | full | |
| 2.3.3 | Example `NegativeObjectPropertyAssertion` | `Checks.ex233_npa` | full | |
| 3 | Results of CP 2.2 and CP 3.3; implementations MUST give structurally equivalent results | `ParseRel`, `parseWith_sound`, `parseWith`, `structEquiv` | full | `ParseRel` = every result the text allows (any match order); the deterministic `parseWith` is proved to compute one of them (completion pass; was simplified) |
| 3 (delegated) | Structural equivalence (Structural Specification Section 3; anonymous individuals 5.6.2) | `structEquiv`, `canonOntology`, `sset` | full | atomic values by equality, unordered associations as sorted duplicate-free lists, ordered ones as lists, anonymous individuals by node ID as 5.6.2 says; `structEquiv_sets`, `structEquiv_lists_and_anon` (completion pass: re-read, was counted as an approximation) |
| 3 | RDF syntax ontology document | `IsRdfSyntaxOntologyDocument` | full | "the ontology document D is identified in this section with the corresponding RDF graph G"; retrieval and RDF parsing are `Params.retrieve` / the given graph; `examples_are_documents`, `headerless_not_document` (completion pass; was simplified) |
| 3 | Variable-size patterns: the maximal possible subset MUST be matched | `listWalk`, `parseHeader` (all imports), `pick` | full | |
| 3 | `NN_INT(n)` | `xsdNNInt`, `intValue`, `defaultNNInt`, `Params.nnInt` | full | value of a literal under the OWL 2 datatype map (row below); still replaceable through `Params.nnInt`; float/double excluded (Observation 17); whitespace not collapsed (completion pass; was parameter) |
| 3 (delegated) | Integer values of the OWL 2 datatype map: XSD 1.1 Part 2 E.1 numerals, xsd:integer and its 12 derived datatypes with their bounds, xsd:decimal, owl:rational (Structural Specification 4.1), owl:real without lexical forms | `digitsVal`, `noDecimalPtVal`, `unsignedDecimalIntVal`, `decimalIntVal`, `rationalIntVal`, `integerTypes`, `inBounds` | full | `nnint_integer_examples`, `nnint_nonNegativeInteger`, `nnint_bounds`, `nnint_decimal`, `nnint_rational_and_others`, `card_by_value` (completion pass, new row) |
| 3 | Conditions `{ }`, optional parts `[ ]` | guards in rows; `parseHeader` (versionIRI) | full | |
| 3 | List variables pairwise different nodes | `listWalk` (visited list) | full | |
| 3 | No two maximal list-pattern matches sharing a node | `listInsts`, `maximalListInsts`, `listViolation`, `matchSeqLit`; fast check `matchSeq` | full | literal transcription `matchSeqLit` (maximal = largest set of triples), chosen with `Params.literalLists`; the default parser uses `matchSeq`, which agrees on well-formed lists, shared tails, crossing lists, cycles and the worked examples, and is stricter on a list entered from its middle (`suffix_differs`, Observation 18); `shared_tail_both`, `crossing_both`, `cycle_both`, `two_first_both`, `examples_roundtrip_literal_lists` (completion pass; was simplified) |
| T3 | `SEQ` ↦ `rdf:nil` | `listWalk` | full | |
| T3 | `SEQ y` | `listWalk` | full | |
| T3 | `SEQ y1 ... yn`, n > 1 | `listWalk` | full | |
| 3.1.1 | Include rule: owl:imports of a document without header merged into G, import triple removed | `resolveIncludes`, `importPairs`, `rdfMerge` | full | `include_merged` |
| 3.1.1 | Retrieval by the augmented retrieval process and parsing into G' | `Params.retrieve` | parameter | |
| 3.1.1 | "as long as the following rule is applicable" | `resolveIncludes`, `IncStep`, `IncRun`, `IncStuck`, `ResolvesTo`, `resolveIncludes_run` (Includes) | full | The rule is the relation `IncStep` (merge, or keep when retrieval fails or G' has a header); "as long as applicable" is a run ending where no step applies (`ResolvesTo`). The executable `resolveIncludes` (fuel `Params.importsFuel`) is proved to compute such a run or to use up its fuel. The text does not say the process terminates. |
| 3.1.2 | Table 4 row 1 (IRI header, optional version IRI, imports, ontology-property condition) | `headerCandidates`, `parseHeader` | full | `header_ontology_property` |
| 3.1.2 | Table 4 row 2 (blank header) | `parseHeader` | full | `oAnon_roundtrip` |
| 3.1.2 | Exactly one pattern, exactly one way; matched triples removed; Imp(G) | `parseHeader`, `PErr.header`, `PErr.headerVersion`, `Header.imports` | full | `two_headers`, `no_header`, `two_versions` |
| T5 | Row `owl:Ontology` | `table5Rows` | full | |
| T5 | Row `owl:Class` + `rdfs:Class` | `table5Rows` | full | |
| T5 | Row `rdfs:Datatype` + `rdfs:Class` | `table5Rows` | full | |
| T5 | Row `owl:DataRange` + `rdfs:Class` | `table5Rows` | full | |
| T5 | Row `owl:Restriction` + `rdfs:Class` | `table5Rows` | full | |
| T5 | Row `owl:Restriction` + `owl:Class` | `table5Rows` | full | |
| T5 | Row `owl:ObjectProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:FunctionalProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:InverseFunctionalProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:TransitiveProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:DatatypeProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:AnnotationProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `owl:OntologyProperty` + `rdf:Property` | `table5Rows` | full | |
| T5 | Row `rdf:List` + `rdf:first` + `rdf:rest` | `table5Rows` | full | |
| T5 | Application of Table 5 | `table5Simul` (all rows on the same G, removals at once); `table5`, `table5Row` (rows in sequence, used by the parser) | full | the two agree on a graph with every row and the interacting rows (`table5_order_irrelevant_all_rows`, `table5_result`), on the OWL 1 DL graph and on a round-trip graph; a general proof of agreement is not done (review NORDF-23 gives the argument) (completion pass; was simplified) |
| T6 | Row `owl:OntologyProperty` ↦ `owl:AnnotationProperty` | `table6Once` | full | |
| T6 | Row `owl:InverseFunctionalProperty` adds `owl:ObjectProperty` | `table6Once` | full | |
| T6 | Row `owl:TransitiveProperty` adds `owl:ObjectProperty` | `table6Once` | full | `owl1_parses` |
| T6 | Row `owl:SymmetricProperty` adds `owl:ObjectProperty` | `table6Once` | full | |
| T6 | Stop when G does not change | `table6` | full | fuel (size of G)+1 |
| T7 | `*:x rdf:type` row for Class | `declOf`, `declKinds` | full | |
| T7 | `*:x rdf:type` row for Datatype | `declOf`, `declKinds` | full | |
| T7 | `*:x rdf:type` row for ObjectProperty | `declOf`, `declKinds` | full | |
| T7 | `*:x rdf:type` row for DataProperty (owl:DatatypeProperty) | `declOf`, `declKinds` | full | |
| T7 | `*:x rdf:type` row for AnnotationProperty | `declOf`, `declKinds` | full | |
| T7 | `*:x rdf:type` row for NamedIndividual | `declOf`, `declKinds` | full | |
| T7 | owl:Axiom-reified row for Class | `declOf` | full | triples not removed |
| T7 | owl:Axiom-reified row for Datatype | `declOf` | full | triples not removed |
| T7 | owl:Axiom-reified row for ObjectProperty | `declOf` | full | triples not removed |
| T7 | owl:Axiom-reified row for DataProperty (owl:DatatypeProperty) | `declOf` | full | triples not removed |
| T7 | owl:Axiom-reified row for AnnotationProperty | `declOf` | full | triples not removed |
| T7 | owl:Axiom-reified row for NamedIndividual | `declOf` | full | triples not removed |
| T8 | RIND row `_:x rdf:type owl:Axiom` | `rindOf` | full | |
| T8 | RIND row `_:x rdf:type owl:Annotation` | `rindOf` | full | |
| T8 | RIND row `_:x rdf:type owl:AllDisjointClasses` | `rindOf` | full | |
| T8 | RIND row `_:x rdf:type owl:AllDisjointProperties` | `rindOf` | full | |
| T8 | RIND row `_:x rdf:type owl:AllDifferent` | `rindOf` | full | |
| T8 | RIND row `_:x rdf:type owl:NegativePropertyAssertion` | `rindOf` | full | |
| 3.2 | AllDecl(G) from CP 3.1 (Decl(G), imported, built-in) | `runWith`, `Params.importedDecls`, `Params.builtinDecls`, `builtinDeclarations` | parameter | built-ins from Structural Specification Table 5 supplied as default |
| 3.2.1 | Functions CE, DR, OPE, DPE, AP; initially ε | `Maps`, `lk` | full | |
| 3.2.1 | At most one of OPE, DPE, AP; at most one of CE, DR | `Maps.assign`, `PErr.typing` | full | `typing_conflict` |
| 3.2.1 | No redefinition | `Maps.assign`, `PErr.redefinition` | full | re-assigning the same value allowed |
| T9 | Declaration( Class ) initialisation | `table9`, `initMaps` | full | |
| T9 | Declaration( Datatype ) initialisation | `table9`, `initMaps` | full | |
| T9 | Declaration( ObjectProperty ) initialisation | `table9`, `initMaps` | full | |
| T9 | Declaration( DataProperty ) initialisation | `table9`, `initMaps` | full | |
| T9 | Declaration( AnnotationProperty ) initialisation | `table9`, `initMaps` | full | |
| 3.2.2 | ANN(x) = ∅ initially; matched triples removed; repeat until no match | `St.ann`, `annOf`, `addAnn`, `annStep`, `loop` | full | one match at a time; fuel (size of G)+1 |
| T10 | Row 1 `x *:y xlt` (no owl:Annotation reification) | `annRow1`, `reifiers` | full | |
| T10 | Row 2 with owl:Annotation `_:w`, no other triple mentions `_:w` | `annRow2` | full | |
| 3.2.3 | Ontology annotations = ANN(header node) | `parseWith` | full | |
| 3.2.4 | Extend OPE, DR, CE; remove matched triples; repeat | `exprStep`, `exprRows`, `loop` | full | rows in table order |
| T11 | `_:x owl:inverseOf *:y` | `t11` | full | |
| T12 | DataIntersectionOf | `t12a` | full | |
| T12 | DataUnionOf | `t12b` | full | |
| T12 | DataComplementOf | `t12c` | full | |
| T12 | DataOneOf | `t12d` | full | |
| T12 | DatatypeRestriction | `t12e`, `facetOf` | full | each `_:zi` must have exactly one triple |
| T13 | ObjectIntersectionOf (n ≥ 2) | `t13a` | full | |
| T13 | ObjectUnionOf (n ≥ 2) | `t13b` | full | |
| T13 | ObjectComplementOf | `t13c` | full | |
| T13 | ObjectOneOf (`*:y1 ... *:yn`, n ≥ 1) | `t13d` | full | `oneOf_anon_not_parsed` |
| T13 | ObjectSomeValuesFrom | `t13some` | full | |
| T13 | ObjectAllValuesFrom | `t13all` | full | |
| T13 | ObjectHasValue (`*:z`) | `t13hasValue` | full | |
| T13 | ObjectHasSelf (`"true"^^xsd:boolean`) | `t13hasSelf` | full | lexical match (Observation 13) |
| T13 | ObjectMinCardinality qualified | `t13minQ` | full | |
| T13 | ObjectMaxCardinality qualified | `t13maxQ` | full | |
| T13 | ObjectExactCardinality qualified | `t13exactQ` | full | |
| T13 | ObjectMinCardinality | `t13min` | full | |
| T13 | ObjectMaxCardinality | `t13max` | full | |
| T13 | ObjectExactCardinality | `t13exact` | full | |
| T13 | DataHasValue | `t13dHasValue` | full | |
| T13 | DataSomeValuesFrom (onProperty) | `t13dSome` | full | |
| T13 | DataSomeValuesFrom (onProperties, n ≥ 1) | `t13dSomeN`, `onPropsRow` | full | |
| T13 | DataAllValuesFrom (onProperty) | `t13dAll` | full | |
| T13 | DataAllValuesFrom (onProperties, n ≥ 1) | `t13dAllN` | full | |
| T13 | DataMinCardinality qualified | `t13dMinQ` | full | |
| T13 | DataMaxCardinality qualified | `t13dMaxQ` | full | |
| T13 | DataExactCardinality qualified | `t13dExactQ` | full | |
| T13 | DataMinCardinality | `t13dMin` | full | |
| T13 | DataMaxCardinality | `t13dMax` | full | |
| T13 | DataExactCardinality | `t13dExact` | full | |
| T14 | `owl:DataRange` + `owl:oneOf` (n ≥ 1) | `t14a` | full | `owl1_parses` |
| T14 | `owl:DataRange` + `owl:oneOf ()` ↦ `DataComplementOf( rdfs:Literal )` | `t14b` | full | |
| T15 | `owl:unionOf ()` ↦ owl:Nothing | `t15a` | full | `owl1_parses` |
| T15 | `owl:unionOf (y)` ↦ CE(y) | `t15b` | full | |
| T15 | `owl:intersectionOf ()` ↦ owl:Thing | `t15c` | full | |
| T15 | `owl:intersectionOf (y)` ↦ CE(y) | `t15d` | full | |
| T15 | `owl:oneOf ()` ↦ owl:Nothing | `t15e` | full | |
| 3.2.5 | Blank-node patterns take axiom annotations from ANN(_:x) | `plainStep` (`row.main = false`), `ARow` | full | |
| 3.2.5 | Annotated axioms parsed first; then Table 16; matched triples removed | `runWith` (`annotatedStep` loop, then `plainStep` loop) | full | blank-node axioms with annotations handled in the Table 16 phase (Observation 11) |
| T16 | Declaration( Class ) row | `table16` (`declRow`) | full | |
| T16 | Declaration( Datatype ) row | `table16` (`declRow`) | full | |
| T16 | Declaration( ObjectProperty ) row | `table16` (`declRow`) | full | |
| T16 | Declaration( DataProperty (owl:DatatypeProperty) ) row | `table16` (`declRow`) | full | |
| T16 | Declaration( AnnotationProperty ) row | `table16` (`declRow`) | full | |
| T16 | Declaration( NamedIndividual ) row | `table16` (`declRow`) | full | |
| T16 | SubClassOf | `table16` | full | |
| T16 | EquivalentClasses | `table16` | full | |
| T16 | DisjointClasses (owl:disjointWith) | `table16` | full | |
| T16 | DisjointClasses (owl:AllDisjointClasses) | `table16` (`allRow`) | full | |
| T16 | DisjointUnion | `table16` (`seqAx`) | full | |
| T16 | SubObjectPropertyOf | `table16` | full | |
| T16 | SubObjectPropertyOf with chain | `table16` | full | |
| T16 | EquivalentObjectProperties | `table16` | full | |
| T16 | DisjointObjectProperties (pair) | `table16` | full | |
| T16 | DisjointObjectProperties (AllDisjointProperties) | `table16` | full | |
| T16 | ObjectPropertyDomain | `table16` | full | |
| T16 | ObjectPropertyRange | `table16` | full | |
| T16 | InverseObjectProperties | `table16` | full | |
| T16 | FunctionalObjectProperty | `table16` (`typ`) | full | |
| T16 | InverseFunctionalObjectProperty | `table16` (`typ`) | full | |
| T16 | ReflexiveObjectProperty | `table16` (`typ`) | full | |
| T16 | IrreflexiveObjectProperty | `table16` (`typ`) | full | |
| T16 | SymmetricObjectProperty | `table16` (`typ`) | full | |
| T16 | AsymmetricObjectProperty | `table16` (`typ`) | full | |
| T16 | TransitiveObjectProperty | `table16` (`typ`) | full | |
| T16 | SubDataPropertyOf | `table16` | full | |
| T16 | EquivalentDataProperties | `table16` | full | |
| T16 | DisjointDataProperties (pair) | `table16` | full | |
| T16 | DisjointDataProperties (AllDisjointProperties) | `table16` | full | |
| T16 | DataPropertyDomain | `table16` | full | |
| T16 | DataPropertyRange | `table16` | full | |
| T16 | FunctionalDataProperty | `table16` | full | |
| T16 | DatatypeDefinition | `table16` | full | |
| T16 | HasKey (partition into OPE and DPE) | `table16`, `keyPartition` | full | |
| T16 | SameIndividual | `table16` | full | |
| T16 | DifferentIndividuals (owl:differentFrom) | `table16` | full | |
| T16 | DifferentIndividuals (AllDifferent, owl:members) | `table16` | full | |
| T16 | DifferentIndividuals (AllDifferent, owl:distinctMembers) | `table16` | full | |
| T16 | ClassAssertion | `table16` | full | |
| T16 | ObjectPropertyAssertion | `opaRow` | full | |
| T16 | NegativeObjectPropertyAssertion | `table16` (`npaRow`) | full | |
| T16 | DataPropertyAssertion | `dpaRow` | full | |
| T16 | NegativeDataPropertyAssertion | `table16` (`npaRow`) | full | |
| T16 | owl:DeprecatedClass | `table16` | full | |
| T16 | owl:DeprecatedProperty | `table16` | full | |
| T16 | SubAnnotationPropertyOf | `table16` | full | |
| T16 | AnnotationPropertyDomain | `table16` | full | |
| T16 | AnnotationPropertyRange | `table16` | full | |
| T17 | Annotated axiom: main triple + owl:Axiom node + side triples | `annotatedStep` | full | "side triples" = the list triples of the Table 16 row |
| 3.2.5 | AnnotationAssertion for every x ∉ RIND and every annotation in ANN(x) | `annAssertions` | full | literal reading includes the header node (Observation 1); `skipHeaderAssertions` gives the other reading |
| T18 | `*:x owl:complementOf y` | `table18` | full | |
| T18 | `*:x owl:unionOf ()` | `table18` | full | |
| T18 | `*:x owl:unionOf (y)` | `table18` | full | `owl1_parses` |
| T18 | `*:x owl:unionOf (y1 ... yn)` | `table18` | full | |
| T18 | `*:x owl:intersectionOf ()` | `table18` | full | |
| T18 | `*:x owl:intersectionOf (y)` | `table18` | full | |
| T18 | `*:x owl:intersectionOf (y1 ... yn)` | `table18` | full | |
| T18 | `*:x owl:oneOf ()` | `table18` | full | |
| T18 | `*:x owl:oneOf (*:y1 ... *:yn)` | `table18` | full | |
| 3.2.5 | "At the end of this process, the graph G MUST be empty." | `parseWith`, `PErr.nonEmpty`, `leftover`, `ParseRel` (`s6.g = []`) | full | |
| 3.2.5 | Note before Table 18: `*:x rdf:type owl:Class` triples are already removed ("as specified in Section 3.1.2") | `runWith` (Table 16 declaration rows run before Table 18) | full | informative; the triples are in fact removed by Table 16, not in 3.1.2 (Observation 16); `owl1_parses` (completion pass, new row) |
| 3.2.x | Order of matches inside a phase | `annStepAll`, `exprAll`, `annotatedAll`, `plainAll`, `t18All`, `PhaseOut`, `ParseRel`; `loop_sound`, `parseWith_sound`; enumerator `phaseAll`, `parseAllWith`, `parseAll_sound` | full | every row returns every match; `PhaseOut` applies any of them until none is left (no fuel); the deterministic parser takes the first and is proved to be one outcome; `invprops_allows_original`, `invprops_allows_other` (completion pass; was simplified) |
| 3.2.x | Termination of the repeat-until-no-match phases | `PhaseOut`, `loop_sound`, `phaseAll_sound`, `loop`, `PErr.fuel` | full | The text says only that the matching is repeated until no further matches are possible: the relation `PhaseOut` (no fuel). The executable `loop` has a fuel guard (size of G + 1) and `loop_sound` shows that a result without the fuel error is an outcome of `PhaseOut`. |
| 4 | Change log | – | informative | informative |

## Validation

- Section 2 worked examples, triple by triple: `ex22_plain`, `ex22_nested` (2.2),
  `ex231_subclass`, `ex231_chain`, `ex231_key` (2.3.1), `ex232_same` (2.3.2), `ex233_npa`
  (2.3.3). Fresh blank nodes are the numbers T assigns; graphs compared as sets.
- The same examples parse back: `examples_roundtrip`; the three-individual SameIndividual comes
  back as its two binary parts (`ex232_same_parses_split`).
- Table 1 literal rows: `lit_plain`, `lit_lang`, `lit_typed`, `lit_at`, `lit_inverse`.
- Round trips `parse (T O)` structurally equivalent to O, covering every row of Table 1 and every
  shape of 2.3 between them: `oCE_roundtrip` (all object class expressions, including
  ObjectInverseOf), `oData_roundtrip` (all data ranges and data restrictions, DatatypeDefinition),
  `oProps_roundtrip` (all class and property axioms, property chains, HasKey with an inverse),
  `oAssert_roundtrip` (all assertions and annotation axioms, an anonymous individual),
  `oAnn_roundtrip` (annotated axioms of every shape: main triple, side triples, split, blank node,
  nested annotations, annotated declaration, the four axiom types missing from the 2.3.1 list),
  `oAnon_roundtrip` (no ontology IRI, an import), `oHeader_roundtrip` (version IRI, import),
  `invprops_inverse_first`, `owlrdf1_plain_roundtrip`.
- Every row present: `table5_rows` (14), `expr_rows` (38 = 1 + 5 + 25 + 2 + 5), `table16_rows`
  (49), `table16_blank_rows` (7), `table18_rows` (9).
- OWL 1 DL tables 5, 6, 14, 15, 18 on one hand-written graph: `owl1_parses`.
- Errors: `two_headers`, `no_header`, `two_versions`, `header_ontology_property` (Table 4),
  `typing_conflict` (3.2.1), `shared_tail_rejected` (list condition).
- Includes (3.1.1) with a retrieval parameter: `include_merged` (a header-less document is merged
  and its `owl:imports` triple removed; a document with a header stays an import).
- Earlier audit, re-stated on the full model: OWLRDF-1 `owlrdf1_leftover` (exactly the four
  owl:Axiom triples are left; parse fails), `owlrdf1_not_roundtrip`; OWLRDF-2 (one-match
  reading) `owlrdf2_leftover_four`, `owlrdf2_not_roundtrip`.
- Structural lemmas: `tSeq_length` (T(SEQ) gives 2n triples and n fresh nodes),
  `removeAll_sub`, `removeAll_gone`, `table5Row_sub`.
- Completion pass (`Completion.lean`):
  - NN_INT on the XSD 1.1 Part 2 examples ("-1, 0, 12678967543233, +100000"; "-0" for
    nonNegativeInteger), datatype bounds, decimals, owl:rational, owl:real, xsd:double, plain
    literals: `nnint_integer_examples`, `nnint_nonNegativeInteger`, `nnint_bounds`,
    `nnint_decimal`, `nnint_rational_and_others`; cardinalities written as
    `"01"^^xsd:nonNegativeInteger`, `"1"^^xsd:integer`, `"4/2"^^owl:rational` parse by value
    (`card_by_value`, inputs of the review's NORDF-24 file).
  - List condition, literal and fast check: `list_ok_both`, `list_nil_both`, `shared_tail_both`,
    `crossing_both`, `cycle_both`, `two_first_both`, `suffix_differs` (where they differ),
    `list_checks_agree_examples`, `examples_roundtrip_literal_lists` (the worked examples parse
    back with the literal condition).
  - Table 5 in sequence vs. at once: `table5_result` (expected graph from the table),
    `table5_order_irrelevant_all_rows`, `..._owl1`, `..._roundtrip`, `table5Simul_sub`.
  - Order-free semantics: `loop_sound`, `parseWith_sound`, `phaseAll_sound`, `parseAll_sound`,
    `allowsEquiv_sound`, `roundTrips_sound` and `oCE_/oData_/oProps_/oAssert_/oAnn_textAllowed`;
    NORDF-17: `invprops_allows_original`, `invprops_allows_other`, `invprops_results_differ`;
    OWLRDF-1 in every explored order: `owlrdf1_explored_orders_fail`.
  - Structural equivalence: `structEquiv_sets`, `structEquiv_lists_and_anon`.
  - RDF syntax ontology documents: `examples_are_documents`, `headerless_not_document`.
- No official test suite exists for the Mapping alone; the OWL 2 test cases were not sampled in
  the completion pass either (their RDF/XML would need an RDF parser).

## Stated claims not proved

- Section 1: "for any OWL 2 DL ontology O ... O and O_G are logically equivalent". Not modelled
  (no semantics here). Structurally, the round trip fails for OWLRDF-1 (the parse does not even
  succeed) and, under the one-match reading, for OWLRDF-2.
- Section 1: OWL 1 DL graphs map to OWL 2 DL ontologies with the same models. Not modelled.
- Section 3.1.2 (Table 6): "G is a set and thus cannot contain duplicate triples, so this last
  condition prevents infinite matches." Not proved; `table6` has fuel (size of G)+1.
- Sections 3.2.2, 3.2.4, 3.2.5: the repeat-until-no-match processes terminate. Obvious (each step
  removes a triple) but not proved; `loop` has fuel (size of G)+1 and would report `PErr.fuel`.
  The order-free relation `PhaseOut` has no fuel; that every sequence of steps is finite is not
  proved either.
- Section 3: "An OWL 2 tool MAY implement these steps in any way it chooses; however, the results
  MUST be structurally equivalent" presupposes that the result is unique; it is not in general
  (OWLRDF-2, Observation 6). Not proved either way beyond those examples. Completion pass: for
  Observation 6 it is now shown against the order-free relation `ParseRel`
  (`invprops_allows_original`, `invprops_allows_other`, `invprops_results_differ`).
- Review NORDF-23: Table 5 gives the same graph whether its rows are applied in sequence or at
  once. Checked on three graphs (`table5_order_irrelevant_*`), not proved in general.

## Observations

1. **Ontology annotations are also returned as annotation assertions** (new; possible
   specification defect, minor). 3.2.3: "ANN(x) determines the set of ontology annotations of
   O_G" for the header node x; 3.2.5: "for each blank node or IRI x such that x ∉ RIND, and for
   each annotation ... ∈ ANN(x) ..., the following annotation assertion is added to O_G:
   AnnotationAssertion( annotation1 ... annotationn AP x y )". The header node is not in RIND
   (Table 8 lists only reification/axiom node types), so read literally every ontology annotation
   is returned twice, once as an ontology annotation and once as an AnnotationAssertion on the
   ontology IRI (for an anonymous ontology: on a blank node, i.e. an anonymous individual).
   Annotations have no Direct-Semantics meaning, so the Section 1 claim survives, but the result
   is not structurally equal to O, and Section 3 requires conforming parsers to produce exactly
   this result. Choice: literal reading by default (`ontAnn_literal_adds_assertion`,
   `ontAnn_literal_not_roundtrip`, `peter_literal_not_roundtrip`); `skipHeaderAssertions = true`
   excludes the header node and then the round trip holds (`ontAnn_skip_header_roundtrip`,
   `peter_skip_header_roundtrip`). The earlier fragment module silently took the second reading
   (its `result'` filters out the header node); its report does not mention it.
   Review: confirmed (NORDF-12, CONFIRMED-NORMATIVE); no parser tested returns the extra
   assertions (OWL API 4 and 5, py-horned-owl, owlready2).
2. **The list condition, read literally, rejects every list of length ≥ 2** (new; wording).
   "it MUST NOT be possible to match the list pattern to two maximal subsets of G such that some
   list variable in the first pattern instance is matched to the same node as some (possibly
   different) variable in the second pattern instance". Every tail of a list is itself a maximal
   instance of the list pattern, and shares its cells with the whole list. Choice (`matchSeq`):
   a list is accepted when its cells after the head are the object of exactly one triple (the
   predecessor's `rdf:rest`) and a blank head is not the object of an `rdf:rest` triple; this
   rejects shared tails, crossing lists and cycles, which the text gives as the purpose.
   Review: refuted, "maximal" means maximal under inclusion and a tail's triples are a proper
   subset of the whole list's, so a tail is not a maximal instance. Completion pass: the
   literal condition is now transcribed as `matchSeqLit` (Observation 18 for what it leaves
   open); the `matchSeq` doc comment no longer claims the literal reading rejects every list.
3. **The reverse direction of the literal rows is not stated** (new; underspecified). Table 1 maps
   `"abc@langTag"^^rdf:PlainLiteral` to `"abc"@langTag`, but Section 3 copies `lt` and `xlt`
   from G without saying how an RDF plain literal becomes a structural literal. Choice
   (`rlitToLit`): the inverse of Table 1.
   Review: known (NORDF-14; OWL API issues #172, #174, #19); OWL API returns `"abc"^^xsd:string`,
   py-horned-owl `"abc"` as rdf:PlainLiteral.
4. **The 2.3.1 list of axiom types with a main triple is incomplete** (new; editorial). "This is the
   case if ax' is of type SubClassOf, ..., or AnnotationAssertion." The list omits
   SubAnnotationPropertyOf, AnnotationPropertyDomain, AnnotationPropertyRange and
   DatatypeDefinition, which also produce a single triple and appear in no list of 2.3.1-2.3.3.
   Choice: the general first sentence of 2.3.1 applies to them; they round-trip (`oAnn_roundtrip`).
   Review: confirmed, editorial (NORDF-15); tools write and read all four with reification.
5. **`T(CE2)` appears twice in the EquivalentClasses row** (new; ambiguity). "T(CE1)
   owl:equivalentClass T(CE2) . ... T(CEn-1) owl:equivalentClass T(CEn) ." If each occurrence is
   an invocation, a complex CEi (1 < i < n) is translated twice with different fresh nodes.
   Choice: one invocation per operand (same for EquivalentObjectProperties and SameIndividual).
   Either way the reverse mapping returns n-1 binary axioms (`equiv3_parses_binary`), logically
   but not structurally equal to the original.
   Review: confirmed (NORDF-16); OWL API and py-horned-owl both emit each operand once.
6. **`InverseObjectProperties( ObjectInverseOf( P ) Q )` depends on match order** (new;
   underspecified, harmless). T gives `_:b owl:inverseOf P` (subexpression) and
   `_:b owl:inverseOf Q` (main triple); both match Table 11, so OPE(_:b) is ObjectInverseOf(P) or
   ObjectInverseOf(Q) depending on which is matched first, and the remaining triple yields the
   original axiom or `InverseObjectProperties( ObjectInverseOf( Q ) P )` (equivalent). With the
   graph order used here the original comes back (`invprops_inverse_first`).
   Review: confirmed (NORDF-17); OWL API 4, OWL API 5 and py-horned-owl give three different
   results. Completion pass: under the order-free reading `ParseRel` both results are allowed
   (`invprops_allows_original`, `invprops_allows_other`) and they are not structurally equivalent
   (`invprops_results_differ`).
   Review (2nd round): already audited, XOWL-13 (NORDF-17 stays CONFIRMED-NARROW): the claim and
   the three theorems are faithful, but either result satisfies the MUST, the two are logically
   equivalent, and no conformance test observes structural form.
7. **`ObjectPropertyAssertion( ObjectInverseOf( OP ) a1 a2 )` comes back swapped**
   (known consequence of Table 1, not a defect): `opa_inverse_parses_swapped`. Section 1 claims
   only logical equivalence.
   Review: refuted, Section 1 claims only logical equivalence, which holds; the theorem states
   the structural fact only and does not call it a defect.
8. **OWLRDF-1 reproduced** (earlier audit): an annotated AnnotationAssertion leaves exactly the
   four owl:Axiom triples in G (`owlrdf1_leftover`).
9. **OWLRDF-2 reproduced** under the one-match reading (earlier audit): `owlrdf2_leftover_four`.
   The round reading is not modelled here.
10. **Typographical slips** (new; editorial): Table 14 header "then DR(_:x) is set to this object
    property expression" (it is a data range); Table 16 DatatypeDefinition "DR(*:x) ≠ ε amd DR(y)
    ≠ ε"; Table 16 DisjointUnion pattern uses `*:x` but the condition says "CE(x) ≠ ε" and the
    result `DisjointUnion( CE(*:x) ... )` where DisjointUnion takes a class. Choice: `*:x` must be
    an IRI with CE defined; its IRI is the class.
    Review: confirmed, editorial (NORDF-21); not in the errata.
11. **Annotated blank-node axioms and the "annotated first" rule** (new; underspecified, harmless).
    "All annotated axioms are parsed first" but the axioms of owl:AllDisjointClasses etc. take
    their annotations from ANN(_:x) and have no Table 17 pattern. Choice: they are parsed in the
    Table 16 phase with ANN(_:x); their triples cannot interfere with Table 17.
    Review: refuted, the sentence just before it in 3.2.5 says that these axioms take their
    annotations from ANN(_:x) and only "all other axioms" use Table 17.
12. **Table 5 and Table 17 leave application details open** (new; minor). Table 5 does not say
    whether rows are applied in sequence or all on the initial G; Table 17's "possible necessary
    side triples" is read as the RDF list of the DisjointUnion, property chain and HasKey rows.
    Review: refuted, "side triples" is defined in 2.3.1, and Table 5 gives the same G in any row
    order (each removed triple that another row needs is removed by that row too). Completion
    pass: `table5Simul` (all at once) agrees with `table5` on the checks
    (`table5_order_irrelevant_*`).
13. **ObjectHasSelf is matched by lexical form, cardinalities by value** (new; minor). Table 13
    writes `_:x owl:hasSelf "true"^^xsd:boolean` but `NN_INT(n)` "can be matched to any literal
    whose value n is a nonnegative integer". A graph with `"1"^^xsd:boolean` does not match the
    hasSelf row. Choice: literal reading (exact lexical form).
    Review: confirmed (NORDF-24); every tool tested matches by value (and even accepts plain
    strings). Completion pass: NN_INT now uses the full value mapping (`card_by_value`).
14. **Anonymous individuals in ObjectOneOf / ObjectHasValue are not parsed** (Table 13 uses `*:y`,
    `*:z`; `oneOf_anon_not_parsed`). Consistent with OWL 2 DL, whose global restrictions forbid
    anonymous individuals there (Structural Specification 11.2); not a defect.
    Review: refuted, outside OWL 2 DL, as said here.
15. **AllDecl needs the built-in declarations**: without CP 3.1's built-ins (Structural
    Specification Table 5) the reverse mapping cannot type owl:Thing, rdfs:label, xsd datatypes.
    Supplied as the default parameter `builtinDeclarations`; not a defect.
    Review: refuted, CP 3.1 of the Structural Specification supplies them, as said here.
16. **The note before Table 18 names the wrong step** (new, completion pass; editorial,
    harmless). 3.2.5: "(Note that the patterns from the table do not contain triples of the form
    *:x rdf:type owl:Class because such triples are removed while parsing the entity
    declarations, as specified in Section 3.1.2.)" But Section 3.1.2 says of Table 7: "The
    matched triples are not removed from G"; the triples are removed by the declaration rows
    of Table 16 in 3.2.5, which run before Table 18. Choice: follow Tables 7 and 16 (no
    removal in 3.1.2); the note's conclusion holds (`owl1_parses`).
    Review (2nd round): CONFIRMED-NARROW, XOWL-10 (wrong cross-reference in an informative
    note; the conclusion holds).
17. **Which literals have "a nonnegative integer" as value** (new, completion pass; minor
    ambiguity). Section 3: "The notation NN_INT(n) can be matched to any literal whose value n is
    a nonnegative integer." Values come from the OWL 2 datatype map: `"2.0"^^xsd:decimal` and
    `"4/2"^^owl:rational` have the value 2; for `"2"^^xsd:double` the Structural Specification
    4.2 says the value spaces of xsd:double and xsd:float are disjoint from owl:real ("fresh
    copies"), so its value is arguably not an integer. Choice (`xsdNNInt`): integer datatypes,
    xsd:decimal and owl:rational count, xsd:double/xsd:float do not; RDF plain literals (strings)
    do not; lexical forms are not whitespace-collapsed.
    Review (2nd round): CONFIRMED-NARROW, XOWL-11 (the ambiguity is confined to xsd:float and
    xsd:double; decimal and rational literals with an integer value match under either reading,
    as `xsdNNInt` has it).
18. **The literal list condition leaves two things open** (new, completion pass; minor). "it MUST
    NOT be possible to match the list pattern to two maximal subsets of G such that ..." does not
    say (a) whether the two maximal instances must be related to the list being matched, or
    (b) whether the instance being matched must itself be maximal. Choice (`matchSeqLit`): (a)
    yes, one of them must share a cell with the instance being matched; (b) no, only the
    "two maximal subsets" clause is applied. Consequence: a list entered from its middle
    (`x p _:c` where `_:c` is the second cell of another list) is not rejected by the literal
    condition (`suffix_differs`), only one maximal instance exists. The whole parse still
    fails, because matching either list breaks the other and its triples remain in G. The fast
    check `matchSeq` rejects that case directly.
    Review (2nd round): CONFIRMED-NARROW, XOWL-12. The reviewer's reading: a list entered from
    its middle shares a tail with the other list, which the sentence names as a target, so the
    condition misses part of its stated purpose; the outcome is fixed by "the graph G MUST be
    empty". Points (a) and (b) change no outcome.

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/owl-rdf.md`):

- Observation 2 (NORDF-13) refuted: the `matchSeq` doc comment no longer says that a literal
  reading rejects every list; the literal condition is transcribed (`matchSeqLit`).
- Observations 7, 11, 12, 14, 15 refuted: "Review: refuted" added; no theorem claims them as
  defects (`opa_inverse_parses_swapped` and `oneOf_anon_not_parsed` state structural facts and
  say they are not defects).
- Confirmed and known observations (1, 3, 4, 5, 6, 10, 13) got a one-line review note; 8 and 9
  are the earlier audit's findings.
- No Lean declaration was found wrong by the review; none was renamed or deleted.

Rows moved to full:

- Section 3, "results MUST be structurally equivalent" and 3.2.x "order of matches": every row of
  Tables 10-18 now returns every match (`annStepAll`, `exprAll`, `annotatedAll`, `plainAll`,
  `t18All`); the order-free reading is the relation `ParseRel` (new file `Order.lean`), with
  `parseWith_sound` (the deterministic parser computes one of its results), `roundTrips_sound`
  (every round trip of `Checks` is a statement about `ParseRel`), and an enumerator
  `parseAllWith` with `parseAll_sound`. The deterministic step functions keep their names and
  are now "first element of the list of all steps".
- RDF syntax ontology document: `IsRdfSyntaxOntologyDocument`.
- NN_INT(n): from parameter to full; the value mapping of the OWL 2 datatype map is transcribed
  from XSD 1.1 Part 2 (saved under `semweb-audit-scratch/full/owl-mapping-rdf/complete/`) and
  Structural Specification 4.1. `defaultNNInt` keeps its name and now uses it.
- List condition: literal transcription `matchSeqLit` (selectable by `Params.literalLists`).
- Table 5 application: `table5Simul`.
- Structural equivalence: re-read against Structural Specification Section 3 and 5.6.2
  (anonymous individuals ARE compared by node ID there); the encoding was already faithful.

Rows added: structural equivalence (delegated), integer values of the datatype map (delegated),
the note before Table 18. Observations 16-18 added.

`Checks.lean` split into three files (`Checks`, `ChecksRT`, `ChecksObs`; names and namespace
unchanged) because the whole file could not be compiled within the machine's memory limit.

Structural changes to existing declarations (names kept): `ERow` and `ARow.f` return lists;
`withList`, `seqRow`, `onPropsRow` take `Params`; `runWith` is now written with `prelude` and
`withAssertions` (same computation); `parseWith` uses `ontologyOf`.

Still simplified or omitted, and why:

- Section 1, IRIs as numbers: the string form and prefix abbreviation are notation only.
- Section 1, both claims (logical equivalence; OWL 1 DL models): need the Direct Semantics and
  OWL 1 semantics, which are other specifications.
- 3.1.1 "as long as the rule is applicable": with an arbitrary retrieval function the process
  need not terminate; bounded by `Params.importsFuel`.
- 3.2.x termination: the relation needs no fuel; the executable loops keep a fuel guard whose
  sufficiency is not proved.
- Section 4 (change log): informative.
- Parameters kept: document retrieval and RDF parsing (3.1.1), and AllDecl's imported
  declarations (CP 3.1 of the Structural Specification, which needs the whole import closure);
  the built-in declarations are supplied as the default.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-owl.md` (XOWL-10 to XOWL-13 concern this file).

Corrections: none to the Lean. The reviewer found `xsdNNInt`, `card_by_value`, `suffix_differs`
and the three `invprops_*` theorems faithful. Review lines were added to Observations 6
(XOWL-13, already audited as NORDF-17), 16 (XOWL-10), 17 (XOWL-11) and 18 (XOWL-12, with the
reviewer's point that (a) and (b) change no outcome). No observation of this file was refuted.

Reviewer claims not followed: none.

Rows moved to full: none. No Lean file was changed, so nothing was recompiled. Counts unchanged:
292 items, full 284, simplified 3, parameter 2, omitted 3. The remaining simplified and omitted
rows (IRIs written as strings, the two Section 1 claims that need the Direct Semantics and OWL 1
semantics, the import-closure fuel, the change log) are listed with their reasons in the
Completion pass section.

