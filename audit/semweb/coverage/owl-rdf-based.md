# OWL 2 Web Ontology Language: RDF-Based Semantics (Second Edition): Lean translation coverage

## Documents

- OWL 2 Web Ontology Language: RDF-Based Semantics (Second Edition), W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-rdf-based-semantics/ (whole document, Sections 1-9; change log and references skipped).
- RDF Semantics, W3C Recommendation 10 February 2004, https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
  (Sections 1.4, 1.5, 3.1, 4.1, 5.1: simple, RDF, RDFS and datatype conditions plus axiomatic triples, defined
  compactly inside the module as the RDF-Based Semantics requires).
- OWL 2 errata page (https://www.w3.org/2007/OWL/wiki/Errata): 9 entries, none about the RDF-Based Semantics.
- Earlier fragment module: Owl2Verify/SemWeb/OwlRdfBased.lean, report audit/semweb/owl-rdf-based.md (imported,
  not edited; its `rdfbased_lv_not_disjoint` is reused in `proofsketch_step1_domains_overlap`).

Lean module: `Owl2Verify.SemWeb.Full.OwlRdfBasedFull` (top file `Owl2Verify/SemWeb/Full/OwlRdfBasedFull.lean`,
parts `Vocab`, `Interp`, `Conditions`, `Axiomatic`, `Appendix`, `Validation` under
`Owl2Verify/SemWeb/Full/OwlRdfBasedFull/`).

## Summary

- 267 items: 240 full, 12 simplified, 5 parameter, 10 omitted.
- 3,105 Lean lines (7 files), 57 theorems and examples; no sorry, axioms only propext, Classical.choice, Quot.sound.
- Every row of Tables 3.1-3.4, 4.1, 5.1-5.15, 6.1-6.5 and 8.1-8.6 is a separate Lean field or list entry.
  Tables 5.2 and 5.3 are data (31 + 33 and 55 + 9 rows) read by one interpreter; the check
  `table32_covered_by_52_53` proves every IRI of Table 3.2 has exactly one row there.
- Three most important limits:
  1. The datatypes of the Structural Specification (lexical spaces, value spaces, facets) are a parameter
     (`DatatypeSpec`); only the properties used here (xsd:nonNegativeInteger = natural numbers, plain literals,
     injectivity) are assumed. Datatypes are named by IRIs but are not themselves elements of the universe
     (IS(u) = d is simplified to "names of the same datatype denote the same individual").
  2. Section 7 depends on the Direct Semantics, the reverse RDF mapping and the OWL 2 DL restrictions; these
     are parameters, so Theorem 7.1 and the Balancing Lemma are stated, not proved (only the step "lemma +
     relationship 4 imply the theorem" is proved). The proof sketch itself is not formalised.
  3. No model of the semantics is built: consistency of Sections 4-5 is not shown, and under the literal
     reading of Table 5.7 datatype restrictions with facets are in fact unsatisfiable (Observation 2). The
     n-ary owl:onProperties rows use an undefined tuple membership and are modelled with a parameter
     `tupleExt` that only has to agree with ICEXT on 1-tuples.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction (informative): overview, parts hierarchy Figure 1 | — | omitted | informative; the parts hierarchy is formalised through Tables 4.1 / 5.1 |
| 1 | RFC 2119 keywords | — | omitted | no formal content |
| 2.1 | RDF graph = set of RDF triples ("OWL 2 Full ontology") | `Graph`, `Graph.ofList` | full | sets as predicates (graphs may be infinite) |
| 2.1 | IRIs (RFC 3987) instead of URI references | `IRI`, `IRI.name` | simplified | reserved vocabularies enumerated, other IRIs are `ex n`; IRI syntax not modelled |
| 2.1 | Triple restriction of RDF Concepts 6.1 (subject IRI/blank, predicate IRI) | `Triple.isStandard`, `Graph.isStandard` | full |  |
| 2.1 | Generalized RDF triples MAY be used | `Triple` (generalized), `Term`, `Literal` | full | all positions take any term |
| 2.1 | Terminology: OWL 2 Full, OWL 2 Full ontology | `Graph` | full |  |
| 2.2 | Content of ontologies (informative) | — | omitted | informative, refers to Structural Specification |
| 3.1 | Table 3.1 Standard Prefixes (4 rows) | `Pfx`, `standardPrefixes`, `table3_prefixes_standard` | full |  |
| 3.2 | Table 3.2 OWL 2 RDF-Based Vocabulary (77 IRIs) | `OwlV`, `OwlV.all`, `table3_sizes`, `owlV_all_complete` | full |  |
| 3.2 | owl:onProperties optional ("Implementations are not required to support") | `Table56.someValuesFrom_n`, `allValuesFrom_n`, `Table84` rows | full | the rows are included unconditionally (Definition 4.2 lists them); optionality is an implementation remark |
| 3.2 | owl:DataRange deprecated; rdfs:Datatype SHOULD be used | — | omitted | usage recommendation, no formal content |
| 3.3 | Table 3.3 Datatypes (33 IRIs) | `DtName`, `DtName.all` | full |  |
| 3.3 | Datatypes are those of Structural Specification Section 4 (and rdf:XMLLiteral, RDF Semantics 3.1) | `DatatypeSpec.spec` | parameter | LS/VS/L2V/FS/F2V delegated |
| 3.4 | Table 3.4 Facets (9 IRIs) | `FacetName`, `FacetName.all` | full |  |
| 3.4 | Facets as described in Structural Specification Section 4 | `DatatypeSpec.spec_facets` | parameter | only property kept: constraining facets are Table 3.4 names |
| 4 | RDF vocabulary rdfV, RDFS vocabulary rdfsV (RDF Semantics 3.1, 4.1) | `RdfV`, `RdfsV`, `isRdfVocab`, `isRdfsVocab` | full | rdf:_n as `IRI.cmp` |
| 4.1 | Datatype components LS, VS, L2V | `Datatype` | full |  |
| 4.1 | Datatype with facets: FS(d), F2V(d) | `Datatype.FS`, `Datatype.F2V` | full |  |
| 4.1 | F2V maps (F,v) ∈ FS(d) to a subset of VS(d); L2V into VS | `Datatype.WF` | full |  |
| 4.1 | FS(d) empty if not defined | `Datatype.withoutFacets` | full |  |
| 4.1 | Datatype map: set of name-datatype pairs, no IRI twice | `DatatypeMap`, `DatatypeMap.WF` | full | partial function makes uniqueness structural |
| 4.1 | Definition 4.1 OWL 2 RDF-Based Datatype Map | `IsOwl2DatatypeMap` | full | over the parameter `DatatypeSpec.spec`; extra datatypes allowed |
| 4.1 | Note: for D exclusively of Table 3.3 datatypes, all facet values have datatypes | `Claim41_FacetValuesAvailable`, `FacetValuesCovered`, `ExclusivelyTable33` | parameter | stated claim; depends on the delegated datatypes; not proved |
| 4.2 | D-interpretation tuple (IR, IP, IEXT, IS, IL, LV) | `Interp` | simplified | IR is a type `U`; IEXT total with `IEXT_dom` (empty outside IP); data values embedded by injective `dv` |
| 4.2 | IR nonempty, contains denotations of names | `Interp.nonempty` | full |  |
| 4.2 | LV ⊆ IR contains plain literals in V | `SimpleConds.plain_LV` | full | plain literals as data values via `DatatypeSpec.plain` (parameter) |
| 4.2 | LV contains the value spaces of each datatype of D | `DConds.VS_LV` | full |  |
| 4.2 | IS(u) = d for (u,d) ∈ D | `DConds.IS_dt` | simplified | datatypes are not elements of `U`; names of D denote the same individual iff they name the same datatype |
| 4.2 | IL("s"^^u) = L2V(d)(s) if IS(u)=d, s ∈ LS(d); otherwise not in LV | `DConds.IL_known`, `DConds.IL_unknown` | full | `IL_unknown` is the Section 4.2 wording, stronger than RDF Semantics 5.1 (Observation 1) |
| 4.2 | Convention I(x) for IL/IS | `Interp.den`, `Interp.denLit` | full |  |
| 4.2 | Semantic conditions for ground graphs and blank nodes (RDF Semantics 1.4, 1.5) | `Interp.holds`, `Interp.satisfies`, `Interp.holdsG` | full | blank assignment total on identifiers |
| 4.2 | RDF interpretation conditions + RDF axiomatic triples (RDF Semantics 3.1) | `RdfConds`, `rdfAxioms`, `rdfAxiomsCmp` | simplified | rdf:XMLLiteral conditions only via the datatype map (XML canonicalisation delegated) |
| 4.2 | RDFS interpretation conditions + RDFS axiomatic triples (RDF Semantics 4.1) | `RdfsConds`, `rdfsAxioms`, `rdfsAxiomsCmp` | full | all 11 conditions; ICEXT/IC definitional |
| 4.2 | General semantic conditions for datatypes (RDF Semantics 5.1) | `DConds` | full | see IS(u)=d simplification |
| 4.2 | D-interpretation with facets (facet IRIs in V; facet values in some VS(d*)) | `FacetConds` | full | second clause constrains D only (Observation 6) |
| 4.2 | Definition 4.2 OWL 2 RDF-Based Interpretation | `IsOwl2Interp`, `DInterp` | full | vocabulary requirement `isOwl2RequiredVocab`; `tupleExt` for n-ary rows (Observation 3) |
| 4.3 | Definition 4.3 OWL 2 RDF-Based Satisfaction | `Owl2Satisfies` | full |  |
| 4.3 | Definition 4.4 OWL 2 RDF-Based Consistency | `Owl2Consistent` | simplified | universes restricted to Lean `Type` |
| 4.3 | Definition 4.5 OWL 2 RDF-Based Entailment | `Owl2Entails`, `Owl2EntailsG`, `entails_refl`, `entails_trans`, `entails_mono`, `entails_of_inconsistent` | full | collections of graphs, each graph with its own blank assignment |
| 4.4 | Table 4.1 row: individuals = {x | (x, I(rdfs:Resource)) ∈ IEXT(I(rdf:type))} | `Interp.IRpart` | full | IR/LV/IP agree with the tuple: `table41_agrees_with_tuple` |
| 4.4 | Table 4.1 row: data values = {x | (x, I(rdfs:Literal)) ∈ IEXT(I(rdf:type))} | `Interp.LVpart` | full | IR/LV/IP agree with the tuple: `table41_agrees_with_tuple` |
| 4.4 | Table 4.1 row: ontologies = {x | (x, I(owl:Ontology)) ∈ IEXT(I(rdf:type))} | `Interp.IX` | full |  |
| 4.4 | Table 4.1 row: classes = {x | (x, I(rdfs:Class)) ∈ IEXT(I(rdf:type))} | `Interp.IC` | full |  |
| 4.4 | Table 4.1 row: datatypes = {x | (x, I(rdfs:Datatype)) ∈ IEXT(I(rdf:type))} | `Interp.IDC` | full |  |
| 4.4 | Table 4.1 row: properties = {x | (x, I(rdf:Property)) ∈ IEXT(I(rdf:type))} | `Interp.IPpart` | full | IR/LV/IP agree with the tuple: `table41_agrees_with_tuple` |
| 4.4 | Table 4.1 row: data properties = {x | (x, I(owl:DatatypeProperty)) ∈ IEXT(I(rdf:type))} | `Interp.IODP` | full |  |
| 4.4 | Table 4.1 row: ontology properties = {x | (x, I(owl:OntologyProperty)) ∈ IEXT(I(rdf:type))} | `Interp.IOXP` | full |  |
| 4.4 | Table 4.1 row: annotation properties = {x | (x, I(owl:AnnotationProperty)) ∈ IEXT(I(rdf:type))} | `Interp.IOAP` | full |  |
| 4.5 | ICEXT(c) = {x | (x,c) ∈ IEXT(I(rdf:type))} | `Interp.ICEXT`, `Interp.cext` | full |  |
| 5 | Conventions: iff, conjunctive commas, unscoped variables | reading conventions in `Conditions` header | full |  |
| 5 | Set cardinality #S | `CardGe`, `CardLe`, `CardEq`, `Interp.NGe/NLe/NEq` | full | works for infinite S; n read through `natVal` |
| 5 | Sequence expressions "s sequence of a1..an ∈ S" | `Interp.IsSeq` | full | no well-formedness, as stated |
| 5 | ISEQ := ICEXT(I(rdf:List)) | `Interp.ISEQ` | full |  |
| 5 | INNI := ICEXT(I(xsd:nonNegativeInteger)) | `Interp.INNI`, `INNI_eq_nat` | full |  |
| 5 | Notes on the Form of Semantic Conditions (informative) | `someValuesFrom_restriction` | full | the worked consequence is proved |
| 5.1 | Table 5.1 row IR: S ≠ ∅ | `Table51.IR_nonempty` | full | trivially true parts kept for traceability |
| 5.1 | Table 5.1 row LV: S ⊆ IR | `Table51.LV_sub` | full | trivially true parts kept for traceability |
| 5.1 | Table 5.1 row IX: S ⊆ IR | `Table51.IX_sub` | full | trivially true parts kept for traceability |
| 5.1 | Table 5.1 row IC: S ⊆ IR; ICEXT(x) ⊆ IR | `Table51.IC_sub` | full | trivially true parts kept for traceability |
| 5.1 | Table 5.1 row IDC: S ⊆ IC; ICEXT(x) ⊆ LV | `Table51.IDC_sub` | full |  |
| 5.1 | Table 5.1 row IP: S ⊆ IR; IEXT(x) ⊆ IR × IR | `Table51.IP_sub` | full | trivially true parts kept for traceability |
| 5.1 | Table 5.1 row IODP: S ⊆ IP; IEXT(x) ⊆ IR × LV | `Table51.IODP_sub` | full |  |
| 5.1 | Table 5.1 row IOXP: S ⊆ IP; IEXT(x) ⊆ IX × IX | `Table51.IOXP_sub` | full |  |
| 5.1 | Table 5.1 row IOAP: S ⊆ IP; IEXT(x) ⊆ IR × IR | `Table51.IOAP_sub` | full | trivially true parts kept for traceability |
| 5.2 | Table 5.2 row owl:AllDifferent: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 1, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:AllDisjointClasses: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 2, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:AllDisjointProperties: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 3, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Annotation: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 4, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:AnnotationProperty: I(E) ∈ IC, ICEXT(I(E)) = IOAP | `table52` entry 5, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:AsymmetricProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 6, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Axiom: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 7, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row rdfs:Class: I(E) ∈ IC, ICEXT(I(E)) = IC | `table52` entry 8, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Class: I(E) ∈ IC, ICEXT(I(E)) = IC | `table52` entry 9, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:DataRange: I(E) ∈ IC, ICEXT(I(E)) = IDC | `table52` entry 10, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row rdfs:Datatype: I(E) ∈ IC, ICEXT(I(E)) = IDC | `table52` entry 11, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:DatatypeProperty: I(E) ∈ IC, ICEXT(I(E)) = IODP | `table52` entry 12, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:DeprecatedClass: I(E) ∈ IC, ICEXT(I(E)) ⊆ IC | `table52` entry 13, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:DeprecatedProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 14, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:FunctionalProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 15, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:InverseFunctionalProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 16, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:IrreflexiveProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 17, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row rdfs:Literal: I(E) ∈ IDC, ICEXT(I(E)) = LV | `table52` entry 18, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:NamedIndividual: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 19, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:NegativePropertyAssertion: I(E) ∈ IC, ICEXT(I(E)) ⊆ IR | `table52` entry 20, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Nothing: I(E) ∈ IC, ICEXT(I(E)) = ∅ | `table52` entry 21, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:ObjectProperty: I(E) ∈ IC, ICEXT(I(E)) = IP | `table52` entry 22, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Ontology: I(E) ∈ IC, ICEXT(I(E)) = IX | `table52` entry 23, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:OntologyProperty: I(E) ∈ IC, ICEXT(I(E)) = IOXP | `table52` entry 24, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row rdf:Property: I(E) ∈ IC, ICEXT(I(E)) = IP | `table52` entry 25, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:ReflexiveProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 26, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row rdfs:Resource: I(E) ∈ IC, ICEXT(I(E)) = IR | `table52` entry 27, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Restriction: I(E) ∈ IC, ICEXT(I(E)) ⊆ IC | `table52` entry 28, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:SymmetricProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 29, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:Thing: I(E) ∈ IC, ICEXT(I(E)) = IR | `table52` entry 30, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Table 5.2 row owl:TransitiveProperty: I(E) ∈ IC, ICEXT(I(E)) ⊆ IP | `table52` entry 31, `ClassRow.holds`, `Table52` | full |  |
| 5.2 | Datatype IRIs of Section 3.3: I(E) ∈ IDC, ICEXT(I(E)) ⊆ LV | `table52Datatypes`, `Table52` | full | 33 generated rows |
| 5.3 | Table 5.3 row owl:allValuesFrom: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IC | `table53` entry 1, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:annotatedProperty: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 2, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:annotatedSource: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 3, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:annotatedTarget: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 4, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:assertionProperty: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IP | `table53` entry 5, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:backwardCompatibleWith: I(E) ∈ IOXP, ∈ IOAP, IEXT(I(E)) ⊆ IX × IX | `table53` entry 6, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:bottomDataProperty: I(E) ∈ IODP, IEXT(I(E)) = ∅ | `table53` entry 7, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:bottomObjectProperty: I(E) ∈ IP, IEXT(I(E)) = ∅ | `table53` entry 8, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:cardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 9, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row rdfs:comment: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × LV | `table53` entry 10, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:complementOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × IC | `table53` entry 11, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:datatypeComplementOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IDC × IDC | `table53` entry 12, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:deprecated: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 13, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:differentFrom: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 14, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:disjointUnionOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × ISEQ | `table53` entry 15, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:disjointWith: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × IC | `table53` entry 16, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:distinctMembers: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:AllDifferent)) × ISEQ | `table53` entry 17, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:equivalentClass: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × IC | `table53` entry 18, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:equivalentProperty: I(E) ∈ IP, IEXT(I(E)) ⊆ IP × IP | `table53` entry 19, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:hasKey: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × ISEQ | `table53` entry 20, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:hasSelf: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IR | `table53` entry 21, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:hasValue: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IR | `table53` entry 22, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:imports: I(E) ∈ IOXP, IEXT(I(E)) ⊆ IX × IX | `table53` entry 23, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:incompatibleWith: I(E) ∈ IOXP, ∈ IOAP, IEXT(I(E)) ⊆ IX × IX | `table53` entry 24, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:intersectionOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × ISEQ | `table53` entry 25, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:inverseOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IP × IP | `table53` entry 26, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row rdfs:isDefinedBy: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 27, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row rdfs:label: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × LV | `table53` entry 28, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:maxCardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 29, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:maxQualifiedCardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 30, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:members: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × ISEQ | `table53` entry 31, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:minCardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 32, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:minQualifiedCardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 33, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:onClass: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IC | `table53` entry 34, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:onDataRange: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IDC | `table53` entry 35, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:onDatatype: I(E) ∈ IP, IEXT(I(E)) ⊆ IDC × IDC | `table53` entry 36, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:oneOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × ISEQ | `table53` entry 37, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:onProperty: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IP | `table53` entry 38, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:onProperties: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × ISEQ | `table53` entry 39, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:priorVersion: I(E) ∈ IOXP, ∈ IOAP, IEXT(I(E)) ⊆ IX × IX | `table53` entry 40, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:propertyChainAxiom: I(E) ∈ IP, IEXT(I(E)) ⊆ IP × ISEQ | `table53` entry 41, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:propertyDisjointWith: I(E) ∈ IP, IEXT(I(E)) ⊆ IP × IP | `table53` entry 42, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:qualifiedCardinality: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × INNI | `table53` entry 43, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:sameAs: I(E) ∈ IP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 44, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row rdfs:seeAlso: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 45, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:someValuesFrom: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:Restriction)) × IC | `table53` entry 46, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:sourceIndividual: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IR | `table53` entry 47, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:targetIndividual: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IR | `table53` entry 48, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:targetValue: I(E) ∈ IP, IEXT(I(E)) ⊆ ICEXT(I(owl:NegativePropertyAssertion)) × LV | `table53` entry 49, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:topDataProperty: I(E) ∈ IODP, IEXT(I(E)) = IR × LV | `table53` entry 50, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:topObjectProperty: I(E) ∈ IP, IEXT(I(E)) = IR × IR | `table53` entry 51, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:unionOf: I(E) ∈ IP, IEXT(I(E)) ⊆ IC × ISEQ | `table53` entry 52, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:versionInfo: I(E) ∈ IOAP, IEXT(I(E)) ⊆ IR × IR | `table53` entry 53, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:versionIRI: I(E) ∈ IOXP, IEXT(I(E)) ⊆ IX × IX | `table53` entry 54, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Table 5.3 row owl:withRestrictions: I(E) ∈ IP, IEXT(I(E)) ⊆ IDC × ISEQ | `table53` entry 55, `PropRow.holds`, `Table53` | full |  |
| 5.3 | Facet IRIs of Section 3.4: I(E) ∈ IODP, IEXT(I(E)) ⊆ IR × LV | `table53Facets`, `Table53` | full | 9 generated rows |
| 5.3 | Informative notes (top/bottom properties) | `top_bottom_properties` | full | proved |
| 5.4 | Table 5.4 row intersectionOf iff | `Table54.intersectionOf` | full | n = 0 gives ICEXT(z) = IR |
| 5.4 | Table 5.4 row intersectionOf of datatypes, n ≥ 1 → z ∈ IDC | `Table54.intersectionOf_dt` | full |  |
| 5.4 | Table 5.4 row unionOf iff | `Table54.unionOf` | full |  |
| 5.4 | Table 5.4 row unionOf of datatypes, n ≥ 1 → z ∈ IDC | `Table54.unionOf_dt` | full |  |
| 5.4 | Table 5.4 row complementOf iff | `Table54.complementOf` | full |  |
| 5.4 | Table 5.4 row datatypeComplementOf if-then | `Table54.datatypeComplementOf` | full |  |
| 5.5 | Table 5.5 row oneOf iff | `Table55.oneOf` | full |  |
| 5.5 | Table 5.5 row oneOf of data values, n ≥ 1 → z ∈ IDC | `Table55.oneOf_dt` | full |  |
| 5.6 | Table 5.6 row someValuesFrom | `Table56.someValuesFrom` | full |  |
| 5.6 | Table 5.6 row someValuesFrom + onProperties (n-ary) | `Table56.someValuesFrom_n` | simplified | "( y1 , … , yn ) ∈ ICEXT(c)" undefined; parameter `tupleExt` (Observation 3) |
| 5.6 | Table 5.6 row allValuesFrom | `Table56.allValuesFrom` | full |  |
| 5.6 | Table 5.6 row allValuesFrom + onProperties (n-ary) | `Table56.allValuesFrom_n` | simplified | as above |
| 5.6 | Table 5.6 row hasValue | `Table56.hasValue` | full |  |
| 5.6 | Table 5.6 row hasSelf | `Table56.hasSelf` | full |  |
| 5.6 | Table 5.6 row minCardinality | `Table56.minCardinality` | full |  |
| 5.6 | Table 5.6 row maxCardinality | `Table56.maxCardinality` | full |  |
| 5.6 | Table 5.6 row cardinality | `Table56.cardinality` | full |  |
| 5.6 | Table 5.6 row minQualifiedCardinality onClass | `Table56.minQC_class` | full |  |
| 5.6 | Table 5.6 row minQualifiedCardinality onDataRange | `Table56.minQC_data` | full |  |
| 5.6 | Table 5.6 row maxQualifiedCardinality onClass | `Table56.maxQC_class` | full |  |
| 5.6 | Table 5.6 row maxQualifiedCardinality onDataRange | `Table56.maxQC_data` | full |  |
| 5.6 | Table 5.6 row qualifiedCardinality onClass | `Table56.QC_class` | full |  |
| 5.6 | Table 5.6 row qualifiedCardinality onDataRange | `Table56.QC_data` | full |  |
| 5.7 | IFS(d) := {(I(F), v) | (F,v) ∈ FS(d)} | `IFS` | full | d an individual: datatypes of D named by u with IS(u) = d |
| 5.7 | IF2V(d)((I(F),v)) := F2V(d)((F,v)) | `IF2V` | simplified | read as a relation; ill-defined when two facet IRIs co-denote (Observation 4) |
| 5.7 | Table 5.7 row (datatype restriction) | `Table57` | full | literal reading; makes restrictions with ≥ 1 facet unsatisfiable (Observation 2, `g57_inconsistent`) |
| 5.7 | Special cases (no facets: equivalent datatype; facet outside FS: inconsistent) (informative) | `Table57` | full | consequences of the row, not separately proved |
| 5.8 | Table 5.8 row rdfs:subClassOf iff | `Table58.subClassOf` | full |  |
| 5.8 | Table 5.8 row rdfs:subPropertyOf iff | `Table58.subPropertyOf` | full |  |
| 5.8 | Table 5.8 row rdfs:domain iff | `Table58.domain` | full |  |
| 5.8 | Table 5.8 row rdfs:range iff | `Table58.range` | full |  |
| 5.8 | "the other conditions of RDF and RDFS are retained" | `DInterp.rdfsC`, `table58_strengthens_rdfs` | full |  |
| 5.9 | Table 5.9 row owl:sameAs iff | `Table59.sameAs` | full |  |
| 5.9 | Table 5.9 row owl:differentFrom iff | `Table59.differentFrom` | full |  |
| 5.9 | Table 5.9 row owl:equivalentClass iff | `Table59.equivalentClass` | full |  |
| 5.9 | Table 5.9 row owl:disjointWith iff | `Table59.disjointWith` | full |  |
| 5.9 | Table 5.9 row owl:equivalentProperty iff | `Table59.equivalentProperty` | full |  |
| 5.9 | Table 5.9 row owl:propertyDisjointWith iff | `Table59.propertyDisjointWith` | full |  |
| 5.9 | Table 5.9 row owl:disjointUnionOf iff | `Table59.disjointUnionOf` | full | pairwise by list position |
| 5.10 | Table 5.10 row AllDifferent + members, if-then | `Table510.allDifferent_members` | full |  |
| 5.10 | Table 5.10 row AllDifferent + members, if-then-exists | `Table510.allDifferent_members_ex` | full |  |
| 5.10 | Table 5.10 row AllDifferent + distinctMembers, if-then | `Table510.allDifferent_distinctMembers` | full |  |
| 5.10 | Table 5.10 row AllDifferent + distinctMembers, if-then-exists | `Table510.allDifferent_distinctMembers_ex` | full |  |
| 5.10 | Table 5.10 row AllDisjointClasses, if-then | `Table510.allDisjointClasses` | full |  |
| 5.10 | Table 5.10 row AllDisjointClasses, if-then-exists | `Table510.allDisjointClasses_ex` | full |  |
| 5.10 | Table 5.10 row AllDisjointProperties, if-then | `Table510.allDisjointProperties` | full |  |
| 5.10 | Table 5.10 row AllDisjointProperties, if-then-exists | `Table510.allDisjointProperties_ex` | full |  |
| 5.10 | "Both variants have an equivalent formal meaning" | `allDifferent_variants_equivalent` | full | proved |
| 5.11 | Table 5.11 row propertyChainAxiom iff | `Table511`, `Interp.Chain` | full | n = 0: chain is the identity (Observation 7) |
| 5.12 | Table 5.12 row inverseOf iff | `Table512` | full |  |
| 5.13 | Table 5.13 row owl:FunctionalProperty iff | `Table513.functional` | full |  |
| 5.13 | Table 5.13 row owl:InverseFunctionalProperty iff | `Table513.inverseFunctional` | full |  |
| 5.13 | Table 5.13 row owl:ReflexiveProperty iff | `Table513.reflexive` | full |  |
| 5.13 | Table 5.13 row owl:IrreflexiveProperty iff | `Table513.irreflexive` | full |  |
| 5.13 | Table 5.13 row owl:SymmetricProperty iff | `Table513.symmetric` | full |  |
| 5.13 | Table 5.13 row owl:AsymmetricProperty iff | `Table513.asymmetric` | full |  |
| 5.13 | Table 5.13 row owl:TransitiveProperty iff | `Table513.transitive` | full |  |
| 5.14 | Table 5.14 row hasKey iff | `Table514`, `All2` | full |  |
| 5.15 | Table 5.15 row sourceIndividual/assertionProperty/targetIndividual, if-then | `Table515.npa_individual` | full |  |
| 5.15 | Table 5.15 row … if-then-exists | `Table515.npa_individual_ex` | full |  |
| 5.15 | Table 5.15 row sourceIndividual/assertionProperty/targetValue, if-then | `Table515.npa_value` | full |  |
| 5.15 | Table 5.15 row … if-then-exists | `Table515.npa_value_ex` | full |  |
| 5 | All of Section 5 | `Sec5` | full |  |
| 6 | Introduction: no normative axiomatic triples (informative) | — | omitted | no formal content |
| 6.1 | Examples (1)–(5) and their restatement as conditions | `sec61Examples`, `sec61Examples_are_axioms`, `sec61_restated` | full | proved |
| 6.2 | Correspondence of Table 5.2 / 5.1 / datatype conditions to axiomatic triples | `classOf`, `SetRef.le`, `memsOf`, `derivable`, `classOf_sound`, `derivable_sound` | full | soundness proved; text says "owl:subClassOf" (Observation 5) |
| 6.3 | Correspondence of Table 5.3 / facet conditions to axiomatic triples; exceptions top properties | `derivable`, `derivable_sound` | full |  |
| 6.4 | Table 6.1 (51 triples) | `table61`, `table6_sizes`, `table6_derivable`, `table6_valid` | full | all derivable and valid |
| 6.4 | Table 6.2 (156 triples) | `table62`, `table6_sizes`, `table6_derivable`, `table6_valid` | full | one triple of Table 6.2 is not derivable (Observation 5) |
| 6.4 | Table 6.3 (66 triples) | `table63`, `table6_sizes`, `table6_derivable`, `table6_valid` | full | all derivable and valid |
| 6.4 | Table 6.4 (27 triples) | `table64`, `table6_sizes`, `table6_derivable`, `table6_valid` | full | all derivable and valid |
| 6.4 | Table 6.5 (17 triples) | `table65`, `table6_sizes`, `table6_derivable`, `table6_valid` | full | all derivable and valid |
| 7 | OWL 2 DL entailment query; OWL 2 Direct entailment | `DirectSide` | parameter | reverse mapping, DL restrictions and Direct Semantics delegated |
| 7.1 | Example graphs G1*, G2*, G1, G2 | `g71G1s`, `g71G2s`, `g71G1`, `g71G2`, `ex71_resolutions` | full |  |
| 7.1 | F(G1*), F(G2*), F(G1), F(G2) in Functional Syntax; Direct entailment between them | — | omitted | needs the Structural Specification and Direct Semantics |
| 7.1 | Reasons 1–4: G1* does not RDF-Based entail G2* | — | omitted | would need an OWL 2 RDF-Based countermodel; not proved |
| 7.1 | G1 OWL 2 RDF-Based entails G2 | `ex71_G1_entails_G2` | full | proved for every datatype map |
| 7.2 | Technical note: corresponding datatype map F(D) | `DirectDatatypeMap`, `translateDM`, `translateDM_table33` | full | ⋅FS indexed by datatype (Observation 8) |
| 7.2 | Theorem 7.1 (Correspondence Theorem) | `Theorem71` | parameter | stated claim over delegated parameters; not proved |
| 7.3 | Definition (Balanced) | `Balanced`, `HeaderCond`, `LitOcc`, `SubGraph`, `CPView` | simplified | CP outputs (entity types, encodings of constructs) are parameters |
| 7.3 | Balancing Lemma | `BalancingLemma` | simplified | stated claim; "an algorithm exists" weakened to existence of outputs; not proved |
| 7.3 | Proof of the Balancing Lemma (steps 1–11, A–D) | — | omitted | informative proof sketch over delegated CP |
| 7.3 | Proof of the theorem from the lemma (relationships 1–3) | `BalancedEntailment`, `theorem71_of_parts` | full | the composition step is proved; relationship 4 stays a stated claim |
| 7.3 | Step 1: construction of J (ΔI := IR, ΔD := LV) | `proofsketch_step1_domains_overlap` | simplified | only the domain clash is formalised (earlier audit's slip) |
| 7.3 | Step 2 example calculation | `step2_example` | full | proved |
| 7.3 | Step 3 example calculation | `ex71_G1_entails_G2` (subClassOf case) | simplified | covered inside the 7.1 proof |
| 8 | Comprehension conditions not normative; "proven to lead to formal inconsistency" | `comprehension_inconsistent`, `no_owl2_interp_with_comprehension` | full | proved (Russell argument with hasSelf on rdf:type and complementOf) |
| 8.1 | Table 8.1 sequences | `Table81` | full | n = 0 omitted (vacuous) |
| 8.2 | Table 8.2 row intersectionOf | `Table82.intersectionOf` | full |  |
| 8.2 | Table 8.2 row unionOf | `Table82.unionOf` | full |  |
| 8.2 | Table 8.2 row complementOf | `Table82.complementOf` | full |  |
| 8.2 | Table 8.2 row datatypeComplementOf | `Table82.datatypeComplementOf` | full |  |
| 8.3 | Table 8.3 oneOf | `Table83` | full |  |
| 8.4 | Table 8.4 row someValuesFrom | `Table84.someValuesFrom` | full |  |
| 8.4 | Table 8.4 row someValuesFrom_n | `Table84.someValuesFrom_n` | full |  |
| 8.4 | Table 8.4 row allValuesFrom | `Table84.allValuesFrom` | full |  |
| 8.4 | Table 8.4 row allValuesFrom_n | `Table84.allValuesFrom_n` | full |  |
| 8.4 | Table 8.4 row hasValue | `Table84.hasValue` | full |  |
| 8.4 | Table 8.4 row hasSelf | `Table84.hasSelf` | full |  |
| 8.4 | Table 8.4 row minCardinality | `Table84.minCardinality` | full |  |
| 8.4 | Table 8.4 row maxCardinality | `Table84.maxCardinality` | full |  |
| 8.4 | Table 8.4 row cardinality | `Table84.cardinality` | full |  |
| 8.4 | Table 8.4 row minQC_class | `Table84.minQC_class` | full |  |
| 8.4 | Table 8.4 row minQC_data | `Table84.minQC_data` | full |  |
| 8.4 | Table 8.4 row maxQC_class | `Table84.maxQC_class` | full |  |
| 8.4 | Table 8.4 row maxQC_data | `Table84.maxQC_data` | full |  |
| 8.4 | Table 8.4 row QC_class | `Table84.QC_class` | full |  |
| 8.4 | Table 8.4 row QC_data | `Table84.QC_data` | full |  |
| 8.5 | Table 8.5 datatype restrictions | `Table85` | full |  |
| 8.6 | Table 8.6 inverse properties | `Table86` | full |  |
| 8 | All comprehension conditions | `Comprehension` | full |  |
| 9 | Changes from OWL 1 (informative): generalized syntax, facets, comprehension, Issue 120, AllDifferent, DataRange, ontology properties, nonempty enumerations, nomenclature | — | omitted | history; the Issue 119 claim is proved under Section 8; the current conditions they describe are in Section 5 |
| 10–12 | Change log, acknowledgments, references | — | omitted | no formal content |

## Validation

- Section 7.1 worked example: the transformed graphs G1, G2 are built as triple lists; `ex71_resolutions`
  checks (by `decide`) that they arise from G1*, G2* as the four "Resolution of Reason" paragraphs say, and
  `ex71_G1_entails_G2` proves "G1 OWL 2 RDF-Based entails G2" for every datatype map (blank node _:o is mapped to
  I(ex:o1); _:x is shown a subclass using Tables 5.4, 5.8 and the owl:Class row of 5.2).
- Section 7.3 Step 2 example calculation: `step2_example`.
- Section 6: all 317 axiomatic triples of Tables 6.1-6.5 are checked (by `decide`) to be derivable from the
  correspondence rules of Sections 6.2/6.3, and `table6_valid` proves each of them (except the typo row) true in
  every OWL 2 RDF-Based interpretation. `table6_covers_types` checks which Table 5.2 classes lack a type triple
  (rdfs:Class, rdfs:Datatype, rdf:Property, rdfs:Resource: they are covered by RDFS) and that every Table 5.3
  property has one. Section 6.1 examples (1)-(5): `sec61Examples_are_axioms`, `sec61_restated`.
- Informative claims of Section 5 proved: equivalence of owl:members / owl:distinctMembers
  (`allDifferent_variants_equivalent`); top and bottom properties (`top_bottom_properties`); owl:Nothing /
  owl:Thing (`nothing_thing`); the owl:someValuesFrom consequence in the notes (`someValuesFrom_restriction`);
  INNI = natural numbers (`INNI_eq_nat`); Table 5.8 strengthens the RDFS conditions (`table58_strengthens_rdfs`).
- Table 4.1 agrees with the D-interpretation tuple for IR, LV, IP (`table41_agrees_with_tuple`).
- Entailment is reflexive, transitive, monotone and trivial from inconsistent premises (`entails_*`).
- Sections 8/9: the comprehension conditions together with Section 5 are inconsistent
  (`no_owl2_interp_with_comprehension`), using only the owl:hasSelf row of Table 8.4 and the owl:complementOf
  row of Table 8.2 (Russell's argument on rdf:type).
- Table sizes and completeness of the enumerations against the spec (77 / 33 / 9 IRIs, 31 / 55 / 51 / 156 / 66 /
  27 / 17 rows) are checked with `decide`.
- Not checked: no model of the full semantics is constructed, so the conditions might be jointly inconsistent
  in further ways not found here.

## Stated claims not proved

- Theorem 7.1 (OWL 2 Correspondence Theorem): `Theorem71`, over parameters for the Direct Semantics, the reverse
  mapping and the OWL 2 DL restrictions.
- Balancing Lemma (Section 7.3): `BalancingLemma` ("an algorithm exists" weakened to "outputs exist").
- Relationship 4 for balanced pairs (core of the Section 7.3 proof sketch): `BalancedEntailment`.
- Section 4.1 note that for a datatype map containing exactly the Table 3.3 datatypes every facet value lies in
  some value space: `Claim41_FacetValuesAvailable` (depends on the delegated datatypes).
- Section 7.1: "G1* does not OWL 2 RDF-Based entail G2*" is not formalised (would need a countermodel).
- Implicit: the semantics is consistent (some OWL 2 RDF-Based interpretation exists). Not proved, and
  contradicted for datatype restrictions under the literal reading of Table 5.7 (Observation 2).

## Observations

1. **Section 4.2, IL for unknown datatypes (possible new defect, minor).** "IL("s"^^u) = L2V(d)(s), provided
   that d is a datatype of D, IS(u) = d, and s is in the lexical space LS(d); otherwise IL("s"^^u) is not in
   LV." The RDF Semantics 2004 condition only covers u naming a datatype of D; the RDF-Based wording also puts
   literals with unknown datatype IRIs outside LV. Choice: modelled as written (`DConds.IL_unknown`).
   Consequence proved in `unknown_datatype_literal`: "ex:a rdfs:label "s"^^ex:5" forces ex:5 to denote a
   datatype of D, because rdfs:label has range LV (Table 5.3). New (not in the earlier audit).
2. **Table 5.7 makes datatype restrictions unsatisfiable (possible new spec defect).** The row reads "s
   sequence of z1 , … , zn ∈ IR , f1 , … , fn ∈ IP , ( z , d ) ∈ IEXT(I(owl:onDatatype)) , ( z , s ) ∈
   IEXT(I(owl:withRestrictions)) , ( z1 , v1 ) ∈ IEXT(f1) , … | f1 , … , fn ∈ IODP , v1 , … , vn ∈ LV ,
   ( f1 , v1 ) , … ∈ IFS(d) , …". The fk and vk are universally quantified over all of IP, so f1 may be
   owl:topObjectProperty, which relates z1 to every individual. Then every individual must be in LV and a
   constraining value of d. Proved: `t57_every_individual_is_facet_value`, `datatype_restriction_unsat`, and
   `g57_inconsistent` (the graph for "xsd:integer with xsd:minInclusive 0" is OWL 2 RDF-Based inconsistent for
   any datatype map where some data value is not a constraining value of xsd:integer). Intended reading is
   probably "for the facet triples of z1 that use facet IRIs". Choice: kept the literal reading. New.
3. **Table 5.6, n-ary owl:onProperties.** "( y1 , … , yn ) ∈ ICEXT(c)" uses tuple membership in a class
   extension that the document never defines. Choice: a parameter `tupleExt` that agrees with ICEXT on
   1-tuples. New, minor (the feature is optional).
4. **Section 5.7, IF2V.** "IF2V(d)(( I(F) , v )) := F2V(d)(( F , v ))" is not a function when two facet IRIs
   denote the same individual (nothing forbids I(xsd:minInclusive) = I(xsd:maxInclusive)). Choice: a relation
   (`IF2V`), union over all names. New, minor.
5. **Section 6 typos.** Table 6.2 contains "owl:topObjectProperty rdf:type rdf:ObjectProperty ." (rdf:ObjectProperty
   is not a vocabulary term; owl:ObjectProperty was meant): `table6_derivable` proves it is the only
   non-derivable triple of Tables 6.1-6.5. Section 6.2 says "corresponds to an RDF triple of the form "C1
   owl:subClassOf C2"" (should be rdfs:subClassOf). Choice: the typo triple is kept as `.ex 0` and excluded from
   `table6_valid`. New (editorial; Section 6 is informative).
6. **Section 4.2, D-interpretation with facets.** "a name-datatype pair ( u* , d* ) exists in D, such that v is
   in the value space VS(d*)" is a condition on D alone stated as a condition on interpretations: for a datatype
   map violating it no interpretation exists. Modelled in `FacetConds.facet_value`. New, minor.
7. **Table 5.11 with n = 0 / Table 5.9 disjointUnionOf.** An empty property chain denotes the identity
   (reflexivity); disjointness by list position forces repeated classes to be empty. Read as written. New,
   minor (not excluded by the RDF-Based Semantics, only by the OWL 2 DL syntax).
8. **Section 7.2 technical note.** "set ( F , v ) FS := F2V(d)(( F , v ))" drops the datatype index that the
   Direct Semantics' ⋅FS needs when two datatypes share a facet-value pair. Choice: indexed by u (`translateDM`).
   New, editorial.
9. **Section 7.3, Step 1.** "ΔI := IR and ΔD := LV", while the Direct Semantics requires ΔD to be disjoint from
   ΔI; LV ⊆ IR and LV is nonempty. Restated against this model in `proofsketch_step1_domains_overlap`. Already in
   the earlier audit (audit/semweb/owl-rdf-based.md, "Checked and found sound" note on Step 1).
10. **Table 4.1 redefines IR, LV, IP** as class extensions of rdfs:Resource, rdfs:Literal, rdf:Property; shown
    to agree with the tuple components (`table41_agrees_with_tuple`). No defect.
11. **Sections 8/9, comprehension inconsistency.** "have proven to lead to formal inconsistency" is confirmed
    with two rows (`no_owl2_interp_with_comprehension`). No defect; the claim is correct.
