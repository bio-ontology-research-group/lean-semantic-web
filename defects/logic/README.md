# Audit of the wider Semantic Web specifications

This extends the OWL 2 DL audit (Section 11.2 regularity, role collapsing, calculus repairs) to
ten other areas of the Semantic Web standards. Each area was audited by one agent, then reviewed
by a second, independent agent whose task was to refute the findings; the auditor then revised
report and Lean module to the reviewer's verdicts. The per-area reports are in this directory,
the reviews in `review/`, the Lean modules in `LeanSemanticWeb/Logic/`, and test inputs in
`tests/logic/cases/`.

Status, 10 December 2026: 46 defects were claimed; 2 were refuted in review, about 25 were
narrowed, and 44 remain. All 1,739 theorems in the ten modules (defects, repairs, positive results) are kernel-checked and use only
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

## G. Lean coverage and specification repairs

Not everything is formalised. Every surviving finding has a kernel-checked witness of the defect,
except VOC-2 and VOC-4, which are facts about published files (evidence: the files and checker
output). Every finding now has a written repair (exact replacement wording) in
`repairs/<area>.md`, each with a coverage table. Summary:

| Area | Repair proved in general | Repair proved on the witness only | Main gaps left |
|---|---|---|---|
| OWL 2 Profiles | PROF-1 (two new rules for `owl:onDataRange`, proved sound), PROF-3 (range restriction through the property hierarchy; bypass excluded for every ontology) | PROF-2 (extra precondition on PR1) | completeness of the repaired rule set; the cited PSPACE bound |
| SHACL | SHACL-1 (sibling shapes count as references: every non-recursive graph has exactly one outcome), SHACL-2 (unchanged for nodes in the data) | SHACL-3, SHACL-4 | only `sh:conforms` is modelled, not result lists |
| OWL 2 Mapping to RDF | none | OWLRDF-1, OWLRDF-2 (both readings agree under the repair) | modelled fragment of Section 3 only |
| OWL 2 structural | OWLSTRUCT-1 (equivalence at any arity), -3, -4 | OWLSTRUCT-2 partly | undecidability behind OWLSTRUCT-1 is cited |
| SPARQL entailment | SE-1, SE-2 for RDF (multiplicity bounded by vocabulary size to the power of query blank nodes) | SE-2 for OWL Direct, SE-3, SE-4 | finiteness of the repaired RIF regime |
| SPARQL query | -2, -7, -8, errata-7 | -1, -4, -5, -6, -9 (the SPARQL 1.2 wording) | syntax-to-algebra translation and query legality are not modelled |
| RIF | RIF-1 (value-based matching agrees with BLD on ground rule sets), RIF-2, RIF-3 | | PRD refraction, equality, frames, built-ins |
| RDF semantics | RS-5 | RS-1 to RS-4 (added rules proved sound) | completeness of the repaired rules (open problem) |
| RDF model | RDFMODEL-1, -2 (repaired Appendix A equals Section 3 on every database) | RDFMODEL-3, -4, -5 | RDFC-1.0 is fully transcribed and the defect proved, but with a stand-in collision-free hash; no general correctness proof for the repaired algorithm |
| Vocabularies | VOC-1 (equivalence up to homomorphism), VOC-3, VOC-5 | | VOC-2, VOC-4 not formalised |

Gaps closed since the first version: RDFS-consistency of the RS-1/RS-3 premises; agreement of PRD
and BLD on terminating ground Core rule sets; the full RDFC-1.0 algorithm; the OWL Direct
witness for SE-2; well-foundedness in SHACL-1.

The repairs have not been reviewed by a second agent.

## H. In the wild

Each witness was run on released implementations, and real data and issue trackers were
searched. Details, versions, commands and outputs: `wild/<area>.md` and `tests/logic/wild/`.
Searches of GitHub were rate-limited and are samples.

### Wrong or divergent answers on real data, or with user reports

| ID | Evidence |
|---|---|
| RDFMODEL-5 language-tag case | `"a"@en` and `"a"@EN`: Jena 4.10 stores two triples, Jena 5/6, RDF4J, rdflib, Oxigraph, N3.js one; canonicalisation output also differs between libraries. User reports exist (Jena 2039, RDF4J 478). |
| VOC-5 OWL-Time | On the published file Openllet reports `time:January` unsatisfiable; HermiT, JFact, ELK, Whelk do not. |
| VOC-3 SKOS | With S27/S46 added, Openllet answers "consistent" on the document's own violating examples (it ignores transitivity), HermiT and JFact refuse, ELK ignores the axiom. Published counts of S27 clashes in real vocabularies (13 of 24) were read, not reproduced. |
| VOC-2 PROV-O | OWL API reports 9 punning violations in the official file; reasoners load it anyway. Reported by users since 2017; file unchanged. |
| SE-4 blank nodes in INSERT | Jena, RDF4J, Oxigraph, Comunica create one blank node per solution, rdflib one in total. The same ambiguity is reported for CONSTRUCT (Blazegraph differs from five others). |
| OWLRDF-2 ontology annotations | OWL API 4 and 5 and ROBOT silently drop one of two annotations; in OWL API 4 which one is random. No real ontology with the pattern found. |

### Implementations disagree, on constructed input only

| ID | Evidence |
|---|---|
| SHACL-1 | Seven engines, four witnesses: Jena and rdf-validate-shacl overflow the stack, pySHACL errors, TopBraid and pySHACL say conforms where RDF4J and Corese say violation (and the reverse on another witness); rudof rejects all four since a fix in November 2026 for the same gap. 60 real shapes with `qualifiedValueShapesDisjoint` examined: none self-dependent. |
| SHACL-3 | `"2017-02-30"^^xsd:date` fails in five engines and passes in two. |
| PROF-1, PROF-2 | The rule engines owlrl and reasonable miss the inconsistency (PROF-1) and derive the unentailed fact (PROF-2); HermiT, Konclude and KM answer correctly. No RL rule file read mentions `owl:onDataRange`. No real RL ontology with the pattern among 1,920. |
| RIF-1 | Value or spelling for `"01"^^xsd:integer` against `"1"^^xsd:integer`: Jena (default), Oxigraph, rdflib, Nemo match by value; RDF4J, owlrl and Jena's same-term graphs by spelling. No RIF-PRD engine could be run. |
| RDFMODEL-4 | All seven canonicalisation libraries give two canonical forms for isomorphic copies of the witness; 2 of 12,000 random datasets affected. |
| SPARQLQUERY-1, -2, -9 | Engines split into two or three groups on each. Comunica also gives a wrong answer on EXISTS with MINUS. |
| RS-3 | Jena (full) and RDF4J derive `rdfs:member` from `rdf:_5`; owlrl and Jena (default) do not. |
| OWLSTRUCT-4 | KM rejects the document's own example; the OWL API checker does not check the condition at all. |
| RDFMODEL-1, -3; VOC-1, VOC-4 | Reproduced on one or two tools. |

### Implementations all deviate from the text in the same sensible way

OWLRDF-1 (annotated annotation assertions: about 600,000 in GO, HP, CL and MONDO; all parsers
handle them), OWLSTRUCT-1 (all checkers treat n-ary equivalence pairwise), PROF-3 (profile
checkers count equivalences), SHACL-2 (all seven engines report conformance), SE-1 and SE-2
(finite answers everywhere, though the counts differ between systems), SPARQLQUERY-4, -5, -8.
These show how the text should be repaired; the repairs in section G follow them.

### No effect found or not tested

RS-1, RS-2, RS-4, RS-5, RDFMODEL-2, RIF-3: no effect found. SE-3, OWLSTRUCT-2, OWLSTRUCT-3,
SHACL-4: not tested. Commercial systems (GraphDB, Stardog, RDFox, Virtuoso locally) were not run.

## F. Limits

- Reviewers saw the auditors' reports, so the review is adversarial but not blind.
- Several Lean models cover a fragment (stated in each module header). Open gaps: RDFS-consistency
  of the RS-1 and RS-3 premises, the PSPACE-hardness behind PROF-3, the full RDFC-1.0 algorithm.
- The six known SPARQL items were only spot-checked in review (two of six).
- Not audited: JSON-LD, RDFa, R2RML beyond two sections, Turtle grammar line by line, ShEx in
  Lean, SOSA/SSN, ORG, DCAT, RDF 1.2 triple terms, the OWL 2 RDF-Based semantic condition tables.
