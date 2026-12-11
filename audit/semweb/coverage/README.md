# Full Lean translations of the Semantic Web specifications

The modules under `Owl2Verify/SemWeb/Full/` translate each specification as a whole: every
normative definition, condition, rule, grammar production and algorithm as a Lean declaration
with the section number in its doc comment. This differs from the earlier `Owl2Verify/SemWeb/*.lean`
modules, which model only what each audit finding needs.

Each specification has a coverage file here. Its table has one row per normative item, with a
status:

- **full**: translated as the text states it;
- **simplified**: translated with a stated simplification;
- **parameter**: what the document delegates elsewhere (Unicode tables, regular expressions, IRI
  resolution, hash functions, floating point, another specification) is an explicit argument or
  structure field, never an axiom;
- **omitted**: not translated, with the reason.

| Specification | Module | Full | Simplified | Parameter | Omitted | Lean lines | Coverage |
|---|---|---|---|---|---|---|---|
| RDF 1.1 Concepts and Abstract Syntax | `RdfConcepts` | 44 | 4 | 5 | 11 | 3,124 | [rdf-concepts.md](rdf-concepts.md) |
| RDF 1.1 Semantics | `RdfSemanticsFull` | 146 | 14 | 8 | 4 | 6,703 | [rdf-semantics.md](rdf-semantics.md) |
| RDF 1.2 Concepts and Semantics (new parts, drafts) | `Rdf12` | 94 | 8 | 9 | 9 | 4,482 | [rdf12.md](rdf12.md) |
| N-Triples, N-Quads, Turtle, TriG | `TurtleFamily` | 64 | 1 | 1 | 3 | 4,799 | [turtle-family.md](turtle-family.md) |
| RDF Dataset Canonicalization (RDFC-1.0) | `Rdfc10` | 109 | 5 | 3 | 3 | 2,829 | [rdfc10.md](rdfc10.md) |
| Direct Mapping of Relational Data to RDF | `DirectMapping` | 81 | 13 | 2 | 1 | 2,058 | [direct-mapping.md](direct-mapping.md) |
| R2RML | `R2rml` | 113 | 2 | 15 | 3 | 3,454 | [r2rml.md](r2rml.md) |
| RDFa Core 1.1 | `Rdfa` | 128 | 10 | 4 | 12 | 5,821 | [rdfa.md](rdfa.md) |
| JSON-LD 1.1 grammar, context processing, expansion | `JsonLdExpand` | 459 | 10 | 3 | 5 | 9,217 | [jsonld-expand.md](jsonld-expand.md) |
| JSON-LD 1.1 compaction, flattening, RDF conversion | `JsonLdRdf` | 207 | 0 | 6 | 0 | 5,355 | [jsonld-rdf.md](jsonld-rdf.md) |
| OWL 2 Structural Specification | `OwlStructuralFull` | 134 | 4 | 4 | 1 | 6,559 | [owl-structural.md](owl-structural.md) |
| OWL 2 datatype maps, rdf:PlainLiteral | `OwlDatatypes` | 71 | 2 | 7 | 1 | 3,423 | [owl-datatypes.md](owl-datatypes.md) |
| OWL 2 Direct Semantics | `OwlDirectSemantics` | 122 | 3 | 5 | 2 | 2,880 | [owl-direct-semantics.md](owl-direct-semantics.md) |
| OWL 2 Mapping to RDF Graphs | `OwlMappingRdf` | 284 | 3 | 2 | 3 | 3,601 | [owl-mapping-rdf.md](owl-mapping-rdf.md) |
| OWL 2 RDF-Based Semantics | `OwlRdfBasedFull` | 259 | 8 | 5 | 11 | 3,496 | [owl-rdf-based.md](owl-rdf-based.md) |
| OWL 2 Profiles | `OwlProfilesFull` | 80 | 2 | 6 | 11 | 3,510 | [owl-profiles.md](owl-profiles.md) |
| SPARQL 1.1 Query, section 18 (algebra) | `SparqlAlgebra` | 150 | 2 | 8 | 3 | 4,081 | [sparql-algebra.md](sparql-algebra.md) |
| SPARQL 1.1 Query, sections 15-17, 19 | `SparqlExpressions` | 160 | 10 | 20 | 3 | 6,393 | [sparql-expressions.md](sparql-expressions.md) |
| SPARQL 1.1 Update | `SparqlUpdate` | 94 | 4 | 8 | 12 | 3,896 | [sparql-update.md](sparql-update.md) |
| SPARQL 1.1 Entailment Regimes | `SparqlEntailmentFull` | 117 | 12 | 14 | 8 | 5,406 | [sparql-entailment.md](sparql-entailment.md) |
| SHACL (Core and SHACL-SPARQL) | `ShaclFull` | 129 | 6 | 16 | 2 | 4,433 | [shacl.md](shacl.md) |
| ShEx 2.1 | `Shex` | 261 | 5 | 9 | 7 | 7,987 | [shex.md](shex.md) |
| RIF-BLD and RIF-Core | `RifBldCore` | 98 | 2 | 5 | 5 | 4,454 | [rif-bld-core.md](rif-bld-core.md) |
| RIF-PRD | `RifPrd` | 104 | 5 | 8 | 5 | 6,116 | [rif-prd.md](rif-prd.md) |
| RIF-FLD, RIF RDF and OWL Compatibility | `RifFldSwc` | 106 | 13 | 7 | 0 | 6,081 | [rif-fld-swc.md](rif-fld-swc.md) |
| RIF Datatypes and Built-Ins | `RifDtb` | 317 | 1 | 10 | 3 | 4,439 | [rif-dtb.md](rif-dtb.md) |
| SWRL | `Swrl` | 162 | 17 | 13 | 6 | 4,637 | [swrl.md](swrl.md) |
| SKOS Reference (with SKOS-XL) | `Skos` | 84 | 3 | 0 | 3 | 3,442 | [skos.md](skos.md) |
| PROV-DM, PROV-CONSTRAINTS, PROV-O | `Prov` | 203 | 5 | 4 | 3 | 5,773 | [prov.md](prov.md) |
| OWL-Time | `OwlTime` | 125 | 1 | 6 | 7 | 3,784 | [owl-time.md](owl-time.md) |
| SOSA/SSN | `SosaSsn` | 50 | 0 | 2 | 4 | 5,405 | [sosa-ssn.md](sosa-ssn.md) |
| ORG and DCAT 3 | `OrgDcat` | 131 | 16 | 3 | 11 | 5,067 | [org-dcat.md](org-dcat.md) |
| RDF 1.1 XML Syntax | `RdfXml` | 79 | 3 | 5 | 6 | 2,692 | [rdf-xml.md](rdf-xml.md) |
| RDF Schema 1.1 | `RdfSchema` | 84 | 7 | 2 | 11 | 2,045 | [rdf-schema.md](rdf-schema.md) |
| XML Schema 1.1 Part 2: Datatypes | `XsdDatatypes` | 78 | 7 | 7 | 9 | 4,394 | [xsd-datatypes.md](xsd-datatypes.md) |
| JSON-LD 1.1 Framing | `JsonLdFraming` | 150 | 9 | 12 | 7 | 3,052 | [jsonld-framing.md](jsonld-framing.md) |
| OWL 2 Manchester Syntax | `OwlManchester` | 67 | 5 | 6 | 3 | 4,278 | [owl-manchester.md](owl-manchester.md) |
| OWL 2 XML Serialization | `OwlXml` | 34 | 9 | 7 | 5 | 4,149 | [owl-xml.md](owl-xml.md) |
| OWL 2 Conformance | `OwlConformance` | 45 | 8 | 10 | 4 | 1,938 | [owl-conformance.md](owl-conformance.md) |
| SPARQL 1.1 Query, sections 1-14 and grammar | `SparqlQueryForms` | 83 | 11 | 8 | 5 | 6,305 | [sparql-query-forms.md](sparql-query-forms.md) |
| SPARQL 1.1 Federated Query | `SparqlFederated` | 48 | 14 | 4 | 7 | 1,716 | [sparql-federated.md](sparql-federated.md) |
| SPARQL 1.1 result formats (XML, JSON, CSV/TSV) | `SparqlResults` | 51 | 8 | 4 | 2 | 2,821 | [sparql-results.md](sparql-results.md) |
| SPARQL 1.1 Protocol and Graph Store HTTP Protocol | `SparqlProtocol` | 49 | 19 | 4 | 14 | 2,686 | [sparql-protocol.md](sparql-protocol.md) |
| SPARQL 1.1 Service Description | `SparqlServiceDescription` | 55 | 10 | 4 | 3 | 1,202 | [sparql-service-description.md](sparql-service-description.md) |
| Linked Data Platform 1.0 | `Ldp` | 87 | 27 | 7 | 18 | 4,296 | [ldp.md](ldp.md) |
| RDF Data Cube Vocabulary | `DataCube` | 60 | 12 | 3 | 9 | 2,808 | [data-cube.md](data-cube.md) |
| CSV on the Web (model, metadata, csv2rdf, csv2json) | `Csvw` | 82 | 7 | 6 | 10 | 4,753 | [csvw.md](csvw.md) |
| Web Annotation Data Model and Vocabulary | `WebAnnotation` | 91 | 15 | 4 | 9 | 3,281 | [web-annotation.md](web-annotation.md) |
| ODRL Information Model and Vocabulary 2.2 | `Odrl` | 75 | 16 | 7 | 3 | 3,792 | [odrl.md](odrl.md) |
| Verifiable Credentials Data Model 2.0 | `VerifiableCredentials` | 53 | 15 | 9 | 17 | 4,128 | [verifiable-credentials.md](verifiable-credentials.md) |
| **Total** | 50 modules | 5,957 | 393 | 327 | 304 | 213,041 | |

Of 6,981 inventoried items, 5,957 (85%) are full, 393 simplified, 327 parameters and 304 omitted;
most omitted items are informative sections. The counts are taken from the status column of
each coverage table. In December 2026 the first 32 modules had a completion pass (corrections
from the independent review applied, omitted and simplified items closed, more validation) and
18 specifications were added; before that the figures were 32 modules, 4,671 items, 3,700 full
(79%) and 97,032 lines.

## Checks

- Every file of all 50 modules was recompiled from source in dependency order, module by module,
  with no errors (the modules do not import one another).
- `lake env lean AuditAxiomsSemWebFull.lean` checks every theorem constant in every module
  namespace (23,726, including those Lean generates for definitions): none depends on an axiom
  other than `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`,
  `partial`, `opaque` or `unsafe` occurs. Many example checks use `decide +kernel`, which is
  evaluated by the kernel and adds no axiom.
- Validation is by the documents' own worked examples (and, for JSON-LD, RDFC-1.0, SPARQL and a
  few others, a hand-transcribed sample of official test cases); each coverage file lists which.
- Where an earlier audit finding exists for the area, it is re-stated against the full model
  (for example PROF-1, SHACL-1 to SHACL-4, RS-1, RS-5, SE-1, SE-2, RDFMODEL-4, VOC-1, VOC-5).

## Limits

- A translation is as faithful as its author's reading. Each module was written by one agent
  and checked by compilation, by the examples and by a coordinator spot check; no module has had
  an independent line-by-line review against the specification text.
- "Full" means the definition is transcribed, not that metatheory is proved. Stated theorems
  that are not proved (completeness, decidability, complexity, correspondence theorems,
  termination without fuel) are listed in each coverage file.
- Algorithms run on fuel; sufficiency of the fuel is argued or checked on examples, not proved.
- Parsers for concrete syntaxes now exist for the Turtle family, N-Quads, the OWL functional-style
  and Manchester syntaxes, the SPARQL grammar, ShExC and JSON text; XML and HTML are taken as
  abstract trees, and most parsers are checked on examples, not proved against their grammars.
- Official test suites were sampled by hand, not run in full.
- Each module defines its own RDF terms and OWL syntax; the modules are not yet linked to one
  another (for instance SHACL-SPARQL takes SPARQL evaluation as a parameter instead of using the
  SPARQL module).

## Observations made while translating

Each coverage file ends with an "Observations" section: places where the text is ambiguous,
contradicts itself, or cannot be transcribed as written. These were candidates only when written. All have since been audited independently, the first 524 in one round and the 513 of the December 2026 extension in a second
(review against the text, prior knowledge, tests on real implementations): see
[`../newdefects/README.md`](../newdefects/README.md), which confirms 41 as normative defects,
refutes 83 and corrects several of the ratings below. The ones the translators rated highest:

- OWL 2 RDF-Based Semantics, Table 5.7: read literally, every datatype restriction with a facet
  is unsatisfiable.
- OWL 2 Profiles: section 3.1 lists IrreflexiveObjectProperty as supported in OWL 2 QL; the QL
  grammar has no production for it.
- OWL 2 Mapping to RDF: every ontology annotation is parsed back a second time as an annotation
  assertion on the ontology.
- SPARQL 1.1 Query: `GROUP BY (expr AS ?v)` never binds `?v` in the algebra; a grouped query with
  no aggregate returns no rows; a blank node at the end of a `*` path is a constant in one step
  and a variable in the other.
- SPARQL 1.1 Update: `WITH` is said to be equivalent to `USING` but is defined differently;
  `INSERT DATA { GRAPH <g> {} }` creates `<g>` in the formal model although the prose says not.
- SPARQL 1.1 Entailment Regimes: the canonical-literal requirement cannot hold for ill-typed
  literals; two worked examples do not follow from the stated conditions.
- R2RML: with no join condition, the parent row of a referencing object map is empty under the
  literal text; `rr:defaultgraph` against `rr:defaultGraph`.
- JSON-LD 1.1 API: a term defined as a dependency loses `@protected`; RDF-to-object step 2.4
  with native types skips the language and datatype steps.
- RDFa Core 1.1: lists whose subject is the document are never emitted; `@vocab` on a bare
  element is lost.
- ShEx 2.1: reversed inequalities for length and digit facets; the validation entry point passes
  the shape map where a typing belongs.
- RIF: base terms in BLD omit lists; PRD lets a substitution bind a variable quantified inside
  the formula; the PRD claim that splitting a disjunctive rule is equivalent fails.
- RDF 1.1 Semantics: two "rdfs-valid" triples in the section 9 table are not valid; the
  Appendix D reification non-entailment claim is false.
- RDF 1.2 Semantics (draft): the Appendix B satisfiability proof uses an interpretation that
  does not satisfy graphs with triple terms (the statement itself holds).
- OWL-Time: three link-relation descriptions in section 6 omit clauses of the definitions;
  `MonthOfYear` cannot be used with other calendars as the text says.
- SOSA/SSN: SSN with the OBOE alignment is not OWL 2 DL; a property chain printed in the SSNX
  alignment is absent from the served file.
- ORG and DCAT: domains, ranges and cardinalities in the served ontology files differ from the
  documents.
