# Audit of the wider Semantic Web specifications

This extends the OWL 2 DL audit (Section 11.2 regularity, role collapsing, calculus repairs) to
ten other areas of the Semantic Web standards. Each area was audited by one agent, then reviewed
by a second, independent agent whose task was to refute the findings; the auditor then revised
report and Lean module to the reviewer's verdicts. The per-area reports are in this directory,
the reviews in `review/`, the Lean modules in `Owl2Verify/SemWeb/`, and test inputs in
`semweb_ext/cases/`.

Status, 10 December 2026: 46 defects were claimed; 2 were refuted in review, about 25 were
narrowed, and 44 remain. All 1,344 theorems in the ten modules are kernel-checked and use only
`propext`, `Classical.choice`, `Quot.sound` (`lake env lean AuditAxiomsSemWeb.lean`).

"New" below means: not found in errata, issue trackers, mailing lists or papers by either the
auditor or the reviewer. It is not proof of novelty. No finding has been reported to a working
group, and only a few were run against implementations.

## A. Defects in normative text, confirmed in review

| ID | Specification | Defect | Prior knowledge | Lean |
|---|---|---|---|---|
| PROF-1 | OWL 2 Profiles, RL rules and Theorem PR1 | The RL grammar allows `DataMaxCardinality(0/1 dp DataRange)`; no rule mentions `owl:onDataRange`. An inconsistent RL ontology satisfying all preconditions of PR1 is not detected, so PR1 fails (completeness), and with it the Conformance statement that follows from PR1. | New | `rl_rules_miss_dataMaxQualified`, `direct_O1_inconsistent`, `repaired_rules_detect_O1` |
| PROF-2 | OWL 2 Profiles, rule `prp-key` and PR1 | The rule fires on anonymous individuals; Direct Semantics keys cover named individuals only. The rules derive an assertion the ontology does not entail, so PR1 fails (soundness). | Partly known: the working group knew in 2009 that the rule fires on blank nodes; the consequence for PR1 is not recorded | `rl_rules_key_anonymous_entails`, `direct_key_anonymous_countermodel` |
| SHACL-1 | SHACL 3.4.3, definition of recursive shapes | The definition ignores dependence through sibling shapes of `sh:qualifiedValueShapesDisjoint`. A shapes graph that is non-recursive by the definition has no consistent validation outcome, a variant has two with different `sh:conforms`. Same text in the SHACL 1.2 draft. pySHACL fails on it. | Partly known (non-locality of sibling shapes, 2017); the gap in the recursion definition is new | `liar_not_recursive`, `liar_no_reading`, `truth_two_readings`; repair `unique_reading` |
| OWLRDF-1 | OWL 2 Mapping to RDF, parsing rules | An annotated `AnnotationAssertion` cannot be parsed back from its own RDF translation: the main triple is consumed before the `owl:Axiom` node can be matched, so the graph never empties and parsing fails, under every reading. OWL API departs from the text. | New | `c1_parse_never_empties`, `c1_round_never_empties`, `c1_repaired_parses` |
| SE-2 | SPARQL 1.1 Entailment Regimes, all regimes | Nothing bounds the mapping of the query's own blank nodes, so the multiplicity of a solution is unbounded (`[] rdf:type rdf:Property` over the empty graph). | New | `RDF_multiplicity_unbounded`, `D_multiplicity_unbounded` |
| SE-3 | SPARQL 1.1 Entailment Regimes, RIF regime | No vocabulary restriction; literal variants give infinitely many answers even with no rules. The finiteness claim of Appendix C is false and contradicts Section 1.3. | Partly known (Section 1.3 concedes it) | `RIF_regime_infinite_answers` |
| OWLSTRUCT-1 | OWL 2 Structural Specification 11.1, simple roles | Only two-argument `EquivalentObjectProperties` is read. `EquivalentObjectProperties(r s t)` with `TransitiveObjectProperty(t)` leaves `r` simple, so cardinality on a transitive role passes. Holds in non-RDF syntaxes only: the RDF mapping splits the axiom, so the same ontology is OWL 2 DL in functional syntax and not after an RDF round trip. | New | `AxA_passes_literal`, `AxA_rdf_fails_literal`, `AxA_roundtrip_divergence` |
| RIF-1 | RIF Core / BLD / PRD | PRD matches constants by spelling, BLD by value: `p("01"^^xs:integer)` with `q() :- p("1"^^xs:integer)` gives different results, against Core's statement that its semantics is identical under both. | New | `Lit.core_bld_prd_disagree` |
| RS-5 | RDF 1.1 Semantics 7.2 and 9.2 | Two sentences state monotonicity in D and the RDFS/RDF entailment relation backwards; the document's own examples refute them. | Known (rdf-semantics issue 202, November 2026) | `rs5_dentails_not_simple`, `rs5_rdfs_not_rdf` |

## B. Confirmed in narrower form: ambiguities, informative text, limited effect

| ID | Specification | What remains after review | Prior knowledge |
|---|---|---|---|
| OWLRDF-2 | OWL 2 Mapping to RDF | The text does not say whether matched triples are removed per match or per round. Per match, two axioms differing only in annotations cannot be parsed back; per round they can. OWL API uses one reading for axioms and the other for ontology annotations (drops one annotation). | New |
| PROF-3 | OWL 2 EL, range/chain restriction | Read literally it follows only `SubObjectPropertyOf`; moving a range to an `EquivalentObjectProperties` twin passes, and the result is PSPACE-hard (cited, not proved in Lean). OWL API counts equivalences, so this is a question of reading. | Bypass new, hardness known |
| OWLSTRUCT-2 | OWL 2 Direct Semantics, Theorem DS1 | The theorem is false when a datatype defined in the ontology is also in the larger datatype map. Informative section; no normative text depends on it. | New |
| OWLSTRUCT-3 | OWL 2 Direct Semantics, facet function | Not indexed by datatype, so literally unsatisfiable. Notational; no entailment changes. | New |
| OWLSTRUCT-4 | OWL 2 Structural Specification, anonymous individuals | The third condition, read literally, rejects the document's own positive example. Present since 2009. | New |
| SE-1 | SPARQL Entailment Regimes, D regime | The condition table admits non-canonical literals (infinitely many answers); the surrounding prose forbids them. Table contradicts its section. | New |
| SE-4 | SPARQL 1.1 Update formal model | Two readings for blank nodes in INSERT with duplicate solutions; results equivalent but not isomorphic. | New |
| SHACL-2 | SHACL, zero-or-more path on a node absent from the data | The text gives no value nodes or defines nothing; pySHACL returns the node and reports conformance. | New |
| SHACL-3 | SHACL `sh:datatype` | "Datatypes supported by SPARQL 1.1" is undefined; two readings differ on `"2017-02-30"^^xsd:date`. | New |
| SHACL-4 | SHACL sequence paths | The path mapping has no base case. Editorial. | New |
| RIF-3 | RIF-PRD conformance | The clause is met by a consumer that never halts; the document calls the clause partial. | New |
| RIF-2 | RIF Core 6 | Safe Core rules with `numeric-add` have no PRD final state. | Known (working-group test case) |
| RS-4 | RDF 1.1 Semantics, rule GrdfD1 | Notation leaves open whether language-tagged strings are covered. Informative appendix. | New |
| RDFMODEL-1 | Direct Mapping, Appendix A | Row identity for tables without primary key: one reading collapses duplicate rows; equal rows in two tables make `table(r)` ill-defined. Informative appendix. | New |
| RDFMODEL-2 | Direct Mapping, Appendix A | Drops the literal triple of single-column foreign keys that the normative text requires. Stale since a 2011 design change. | Partly known |
| RDFMODEL-3 | Direct Mapping, property IRIs | A column named `ref-addr` gets the IRI of the reference property on `addr`. | New |
| VOC-1 | PROV-CONSTRAINTS, normal forms | Uniqueness up to isomorphism is claimed; two orders of applying inferences give non-isomorphic normal forms. Standard in chase theory. | Witness new |
| VOC-2 | PROV-O ontology file | Two properties are declared as both annotation and object property, so the file is not OWL 2 DL; six, not five, non-RL axioms. | New |
| VOC-5 | OWL-Time ontology file | Deprecated class `time:January` is unsatisfiable under XSD semantics. | New |
| SPARQLQUERY-1, -2 | SPARQL 1.1 Query | BIND inside EXISTS on an outer variable, and trailing VALUES with `SELECT (expr AS ?x)`: legality is unstated or inconsistent; if accepted, the algebra is undefined. | Partly known (issues 295, 215) |

## C. Known defects, now certified in Lean

RS-1, RS-2 (RDF 1.1 completeness theorem, fixed in RDF 1.2), RS-3 (closure step uses "occurs in E";
ter Horst's 2005 original said "S or G"; still open in RDF 1.2), SPARQLQUERY-4 (negated property
sets, fixed October 2026), SPARQLQUERY-5 to -10 (EXISTS substitution, MINUS, COUNT over no
solutions, filter simplification, two errata), RDFMODEL-5 (language-tag case, fixed in RDF 1.2),
VOC-3 (SKOS S27 and S46 are not OWL 2 DL axioms), VOC-4 (SKOS-XL file comments).

RDFMODEL-4 (RDFC-1.0 gives different canonical forms for isomorphic datasets; open issue 233 of
the canonicalization repository, confirmed by a working-group participant): the Lean module
certifies only the tie of first-degree hashes and the two labellings, not the full algorithm.

## D. Refuted in review

- SE-5 (SPARQL Update abort): the failing case is only a SHOULD.
- SPARQLQUERY-3 (BIND scope): Section 10.1 states the rule; the grammar note is merely weaker.

## E. Checked and found sound

OWL 2 dateTime order and float identity; OWL 2 Full makes no false consistency claim; RL rules
cover every other RL construct; SPARQL Join/Minus/LeftJoin identities; RDF and RDFS regime
finiteness; SHACL validation is uniquely determined once sibling shapes count as references;
RDF graph isomorphism is reflexive and transitive; SKOS examples behave as stated; PROV-O and
OWL-Time are consistent. Details and theorem names are in the per-area reports.

## F. Limits

- Reviewers saw the auditors' reports, so the review is adversarial but not blind.
- Several Lean models cover a fragment (stated in each module header). Open gaps: RDFS-consistency
  of the RS-1 and RS-3 premises, the PSPACE-hardness behind PROF-3, the full RDFC-1.0 algorithm.
- The six known SPARQL items were only spot-checked in review (two of six).
- Implementations tested: OWL API 5.1.9, HermiT, pySHACL, rdflib only.
- Not audited: JSON-LD, RDFa, R2RML beyond two sections, Turtle grammar line by line, ShEx in
  Lean, SOSA/SSN, ORG, DCAT, RDF 1.2 triple terms, the OWL 2 RDF-Based semantic condition tables.
