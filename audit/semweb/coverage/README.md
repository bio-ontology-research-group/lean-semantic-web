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
| RDF 1.1 Concepts and Abstract Syntax | `RdfConcepts` | 34 | 4 | 8 | 12 | 1,793 | [rdf-concepts.md](rdf-concepts.md) |
| RDF 1.1 Semantics | `RdfSemanticsFull` | 110 | 16 | 6 | 9 | 3,823 | [rdf-semantics.md](rdf-semantics.md) |
| RDF 1.2 Concepts and Semantics (new parts, drafts) | `Rdf12` | 59 | 16 | 8 | 12 | 2,432 | [rdf12.md](rdf12.md) |
| N-Triples, N-Quads, Turtle, TriG | `TurtleFamily` | 44 | 5 | 2 | 2 | 3,543 | [turtle-family.md](turtle-family.md) |
| RDF Dataset Canonicalization (RDFC-1.0) | `Rdfc10` | 92 | 6 | 3 | 4 | 1,492 | [rdfc10.md](rdfc10.md) |
| Direct Mapping of Relational Data to RDF | `DirectMapping` | 74 | 13 | 5 | 1 | 1,435 | [direct-mapping.md](direct-mapping.md) |
| R2RML | `R2rml` | 104 | 6 | 11 | 7 | 2,606 | [r2rml.md](r2rml.md) |
| RDFa Core 1.1 | `Rdfa` | 105 | 6 | 9 | 12 | 2,634 | [rdfa.md](rdfa.md) |
| JSON-LD 1.1 grammar, context processing, expansion | `JsonLdExpand` | 183 | 19 | 6 | 4 | 4,094 | [jsonld-expand.md](jsonld-expand.md) |
| JSON-LD 1.1 compaction, flattening, RDF conversion | `JsonLdRdf` | 173 | 12 | 9 | 4 | 3,295 | [jsonld-rdf.md](jsonld-rdf.md) |
| OWL 2 Structural Specification | `OwlStructuralFull` | 113 | 15 | 6 | 3 | 4,483 | [owl-structural.md](owl-structural.md) |
| OWL 2 datatype maps, rdf:PlainLiteral | `OwlDatatypes` | 50 | 13 | 5 | 1 | 2,382 | [owl-datatypes.md](owl-datatypes.md) |
| OWL 2 Direct Semantics | `OwlDirectSemantics` | 116 | 6 | 5 | 3 | 2,079 | [owl-direct-semantics.md](owl-direct-semantics.md) |
| OWL 2 Mapping to RDF Graphs | `OwlMappingRdf` | 275 | 8 | 3 | 3 | 2,696 | [owl-mapping-rdf.md](owl-mapping-rdf.md) |
| OWL 2 RDF-Based Semantics | `OwlRdfBasedFull` | 240 | 12 | 5 | 10 | 3,105 | [owl-rdf-based.md](owl-rdf-based.md) |
| OWL 2 Profiles | `OwlProfilesFull` | 74 | 4 | 6 | 9 | 2,792 | [owl-profiles.md](owl-profiles.md) |
| SPARQL 1.1 Query, section 18 (algebra) | `SparqlAlgebra` | 130 | 6 | 6 | 3 | 3,140 | [sparql-algebra.md](sparql-algebra.md) |
| SPARQL 1.1 Query, sections 15-17, 19 | `SparqlExpressions` | 145 | 13 | 19 | 8 | 4,249 | [sparql-expressions.md](sparql-expressions.md) |
| SPARQL 1.1 Update | `SparqlUpdate` | 84 | 7 | 7 | 12 | 1,790 | [sparql-update.md](sparql-update.md) |
| SPARQL 1.1 Entailment Regimes | `SparqlEntailmentFull` | 87 | 21 | 17 | 12 | 3,393 | [sparql-entailment.md](sparql-entailment.md) |
| SHACL (Core and SHACL-SPARQL) | `ShaclFull` | 120 | 7 | 18 | 5 | 3,799 | [shacl.md](shacl.md) |
| ShEx 2.1 | `Shex` | 147 | 5 | 9 | 121 | 2,681 | [shex.md](shex.md) |
| RIF-BLD and RIF-Core | `RifBldCore` | 88 | 3 | 7 | 5 | 3,399 | [rif-bld-core.md](rif-bld-core.md) |
| RIF-PRD | `RifPrd` | 86 | 13 | 8 | 7 | 4,598 | [rif-prd.md](rif-prd.md) |
| RIF-FLD, RIF RDF and OWL Compatibility | `RifFldSwc` | 81 | 17 | 7 | 5 | 3,404 | [rif-fld-swc.md](rif-fld-swc.md) |
| RIF Datatypes and Built-Ins | `RifDtb` | 256 | 47 | 20 | 3 | 3,597 | [rif-dtb.md](rif-dtb.md) |
| SWRL | `Swrl` | 98 | 39 | 39 | 7 | 2,108 | [swrl.md](swrl.md) |
| SKOS Reference (with SKOS-XL) | `Skos` | 67 | 3 | 0 | 1 | 2,686 | [skos.md](skos.md) |
| PROV-DM, PROV-CONSTRAINTS, PROV-O | `Prov` | 192 | 9 | 4 | 5 | 4,722 | [prov.md](prov.md) |
| OWL-Time | `OwlTime` | 114 | 5 | 9 | 7 | 3,017 | [owl-time.md](owl-time.md) |
| SOSA/SSN | `SosaSsn` | 37 | 7 | 2 | 8 | 3,227 | [sosa-ssn.md](sosa-ssn.md) |
| ORG and DCAT 3 | `OrgDcat` | 122 | 15 | 3 | 16 | 2,538 | [org-dcat.md](org-dcat.md) |
| **Total** | 32 modules | 3700 | 378 | 272 | 321 | 97,032 | |

Of 4,671 inventoried items, 3,700 (79%) are full, 378 simplified, 272 parameters and 321 omitted.
Of the omitted items, 108 are the ShEx compact-syntax grammar; most others are informative
sections.

## Checks

- `lake build` builds all 32 modules (475 jobs) with no errors.
- `lake env lean AuditAxiomsSemWebFull.lean` checks every theorem constant in every module
  namespace (13,101, including those Lean generates for definitions): none depends on an axiom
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
- Parsers for concrete syntaxes exist only for the Turtle family and the OWL functional-style
  syntax; SPARQL, ShExC, JSON text, XML and HTML are taken as abstract trees.
- Official test suites were sampled by hand, not run in full.
- Each module defines its own RDF terms and OWL syntax; the modules are not yet linked to one
  another (for instance SHACL-SPARQL takes SPARQL evaluation as a parameter instead of using the
  SPARQL module).

## Observations made while translating

Each coverage file ends with an "Observations" section: places where the text is ambiguous,
contradicts itself, or cannot be transcribed as written. These were candidates only when written. All 524 have since been audited independently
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
