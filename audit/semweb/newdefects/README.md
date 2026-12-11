# Audit of the observations made while translating the specifications

The full Lean translations (`Owl2Verify/SemWeb/Full/`, coverage in `../coverage/`) produced 524
observations: places where a translator found the text ambiguous, contradictory, or at odds with
its own examples or ontology file. Each was then audited by an independent agent that had not
written the translation. For every observation the auditor (A) tried to refute it against the
saved specification text, the errata, the issue trackers and the successor drafts, and (B)
where a behavioural difference was conceivable, built a minimal input, ran it on real
implementations, and searched for bug reports and published data that hit the case.

Reports are in this directory, one per group. Inputs, exact commands, tool versions and raw
outputs are in `semweb_ext/newdefects/<group>/`.

## Verdicts

| Group (report) | Observations | Normative defect | Narrow | Known | In earlier audit | Refuted |
|---|---|---|---|---|---|---|
| RDF 1.1 / 1.2 Concepts and Semantics ([rdf-core](rdf-core.md)) | 39 | 1 | 10 | 4 | 11 | 13 |
| Turtle family, RDFC-1.0 ([rdf-syntax](rdf-syntax.md)) | 20 | 0 | 12 | 3 | 3 | 2 |
| Direct Mapping, R2RML ([rdb](rdb.md)) | 30 | 2 | 22 | 0 | 4 | 2 |
| RDFa Core ([rdfa](rdfa.md)) | 24 | 0 | 24 | 0 | 0 | 0 |
| JSON-LD 1.1 ([jsonld](jsonld.md)) | 42 | 10 | 19 | 10 | 0 | 3 |
| OWL 2 structure, datatypes, Direct Semantics ([owl-core](owl-core.md)) | 44 | 2 | 19 | 3 | 7 | 13 |
| OWL 2 RDF mapping, RDF-Based Semantics ([owl-rdf](owl-rdf.md)) | 26 | 3 | 9 | 2 | 3 | 9 |
| OWL 2 Profiles ([owl-profiles](owl-profiles.md)) | 17 | 1 | 9 | 0 | 4 | 3 |
| SPARQL 1.1 Query ([sparql-query](sparql-query.md)) | 50 | 3 | 10 | 18 | 11 | 8 |
| SPARQL 1.1 Update, Entailment Regimes ([sparql-update-entailment](sparql-update-entailment.md)) | 28 | 2 | 16 | 0 | 4 | 6 |
| SHACL ([shacl](shacl.md)) | 19 | 3 | 8 | 2 | 4 | 2 |
| ShEx 2.1 ([shex](shex.md)) | 29 | 5 | 18 | 3 | 0 | 3 |
| RIF dialects, SWRL ([rules](rules.md)) | 80 | 6 | 65 | 1 | 6 | 2 |
| SKOS, PROV, OWL-Time ([vocab1](vocab1.md)) | 42 | 3 | 19 | 4 | 7 | 9 |
| SOSA/SSN, ORG, DCAT ([vocab2](vocab2.md)) | 34 | 0 | 21 | 5 | 0 | 8 |
| **Total** | **524** | **41** | **281** | **55** | **64** | **83** |

"Normative defect": a defect in normative text with an observable consequence. "Narrow": real,
but in informative text, an example, an ontology file that differs from its document, or an
ambiguity with a clearly intended reading. "Known": already reported (the report gives the
erratum or issue). "Refuted": not a defect. Where a defect is both normative and already known
(for instance the OWL 2 QL irreflexivity case) it is counted once, under "normative".

ShEx 2.1 is a W3C Community Group report, SWRL a Member Submission; the others are W3C
Recommendations or, for RDF 1.2, Candidate Recommendation drafts.

## Effect on real systems

Classes used in the reports: real data or user reports show wrong or divergent answers;
implementations diverge on a constructed input; all implementations deviate from the literal
text in the same sensible way; implementations follow the literal text; no effect; not tested.

### Wrong or divergent answers with real data, real code or user reports (11)

| Id | What | Evidence |
|---|---|---|
| NVOCB-15 | ORG: the served ontology file gives `hasUnit`, `unitOf`, `hasRegisteredSite` the class FormalOrganization where the Recommendation says Organization | HermiT, JFact, Whelk, OWL-RL and the working group's own closure type a unit in the group's validation sample, and the Cabinet Office of the document's Example 1.1, as a legal entity |
| NVOCB-28 | DCAT 3: `spatialResolutionInMeters` is decimal in one section and in the file, decimal or double in another (known) | JSON-LD numbers become doubles; HermiT and Openllet report such data inconsistent, the DCAT-AP shapes report a violation; user report in the DCAT tracker |
| NVOC-34 | OWL-Time 5.7: a property chain ends in a datatype property (known, open) | OWL API reports extra profile violations, Openllet drops the literals, no reasoner derives the intended `prov:endedAtTime` |
| NVOC-37 | OWL-Time: the Gregorian namespace ends in `#` in the document and `/` in the served file | two libraries hard-code different namespaces |
| NPROF-4 | OWL 2 QL: irreflexive properties listed as supported, absent from the grammar (known since 2015, never fixed) | OWL API 3.5.7 and 4.0.2 reject as not QL what OWL API 4.5, 5.1, 5.5 and ROBOT accept; none of 46 real ontologies with irreflexive axioms changes profile because of it |
| NSQ-15 | SPARQL: unaggregated variable in a grouped query (known) | rdflib samples a value, four engines reject the query |
| NSQ-44 | SPARQL: SUBSTR with decimal arguments (known) | Jena returns a substring, RDF4J, Oxigraph, Comunica return nothing, rdflib crashes |
| NSQ-49 | SPARQL: `\u` escapes processed before parsing (known, changed in 1.2) | only rdflib follows the 1.1 text; Jena 6 follows 1.2 |
| NSHEX-12 | ShEx: the EXTRA example contradicts the definition | PyShEx 0.9.0 (current release) follows the example, the others the definition; a real Biolink dataset passed before PyShEx's unreleased fix and fails after |
| NJLD-2 | JSON-LD: a remote context earlier in an array suppresses a later `@base` (known) | one processor still ignores the `@base`; two apply `@base` from inside remote contexts |
| NJLD-26 | JSON-LD: RDF-to-object conversion with native types skips the language and datatype steps (known erratum) | one processor lost all 1,350 language tags of the published DCAT vocabulary (fixed in its next major release); another drops a datatype |

### Normative defects on which implementations disagree (constructed inputs)

- **SPARQL Update, WITH vs USING (NSUE-2).** Section 3.1.3 says they are equivalent, 4.5 defines
  WITH by wrapping in GRAPH. With `GRAPH ?g` in the WHERE clause, Jena, rdflib and Oxigraph let
  `?g` range over all named graphs; RDF4J sees none.
- **SPARQL Query, ASK with LIMIT/OFFSET (NSQ-34).** `ASK {?s ?p ?o} LIMIT 0` is false in Jena,
  rdflib and Oxigraph, true in RDF4J and Comunica.
- **SPARQL Query, `?unbound IN ()` (NSQ-38).** Error under 17.2, false under 17.4.1.9; four
  different behaviours in five engines.
- **SHACL-SPARQL messages and values (NSH-6, NSH-7).** For one SELECT constraint on a property
  shape with three value nodes, pySHACL reports 1 result, TopBraid 3, Jena 9; which message a
  result carries also differs.
- **SHACL local names (NSH-5).** No engine follows the literal rule; pySHACL stops with an error
  on `urn:lang`.
- **R2RML, all graph maps NULL (NRDB-O11).** RMLMapper puts the triple in the default graph,
  morph-kgc and Ontop drop it.
- **JSON-LD (NJLD-1, 4, 11, 15, 19, 20, 34, 39).** Eight normative gaps on which jsonld.js,
  PyLD, the Ruby gem, Titanium and the Rust crate split, including two processors that crash
  and one that emits `"@graph": [null]`. NJLD-1 concerns `@protected`: a term that is first
  reached as a dependency of another term is not protected under the literal algorithm, and
  three of six processors then let a later context redefine it. None of 29 published credential
  and security contexts is exposed in its published key order.
- **ShEx (NSHEX-4, 6, 20).** Language exclusions that never apply under the literal text (and in
  the current PyShEx release), empty repetitions of a group, and focus nodes absent from the
  graph.
- **OWL 2 Direct Semantics, anonymous individuals in queries (NOWL-39).** Konclude, Openllet and
  owlready2 disagree on the existential case.
- **OWL-Time (NVOC-27, NVOC-38).** Three units promised by the document are absent from the
  served file although published data uses them; a Hebrew-calendar month is inconsistent in
  HermiT and Openllet although the text says the class is open to other calendars.

### Normative defects that every implementation silently repairs

RDF-Based Semantics Table 5.7 (read literally, every datatype restriction with a facet is
unsatisfiable; the working group's own approved tests contradict it; NORDF-1); ontology
annotations returned twice by the reverse RDF mapping (NORDF-12); the inverse of the top
property counting as simple (NOWL-2); the rdfs-valid table for optional datatypes (NRDF-1);
`INSERT DATA { GRAPH <g> {} }` creating a graph in the formal model (NSUE-1); grouped queries
without aggregates returning no rows (NSQ-17); R2RML referencing object maps without a join
condition (NRDB-O2, one processor crashes in one variant); the reversed length and digit facets
in ShEx (NSHEX-1, NSHEX-2); the RIF `rdf:PlainLiteral` identifier (NRULE-41).

### Normative defects with no implementation to test

RIF-BLD base terms and lists (NRULE-1), RIF-PRD binding of quantified variables (NRULE-14),
RIF-FLD aggregates and remote terms (NRULE-28, NRULE-29), RIF-DTB `func:sublist` (NRULE-53),
OWL-Time link relations (NVOC-30): no runnable consumer was found.

## Corrections to the translations and to the earlier candidate list

The audit refuted 83 observations and downgraded several that the translators had rated high:

- "`"a" = "a"^^xsd:string` is an error" (SPARQL): refuted; intended in 1.1 and the same term in
  RDF 1.1.
- "the blank node at the end of a `*` path" (SPARQL): real but already reported and fixed in the
  1.2 draft.
- "R2RML blank nodes shared across tables": refuted; a test case and all processors confirm
  merging by value is intended.
- "the list rule rejects every list of length two or more" (OWL 2 Mapping to RDF): refuted.
- "the ShEx entry point makes every graph conform": narrow; a type slip no tool takes literally.
- "RIF-PRD: splitting a disjunctive rule is not equivalent": narrow; the section defines
  disjunctive rules by the split, and three rule engines fire once per true disjunct.
- "a System with an operating range is a feature of interest" (SSN): intended.
- "DCAT Example 61 violates the file's domains": wrong; the Lean transcription of the example
  attached two properties to the wrong resource. `Owl2Verify/SemWeb/Full/OrgDcat` still
  contains that transcription.
- The Direct Semantics translation's remark about the OWL API not flagging one alignment row,
  and the R2RML translation's remark about binary types, were also found wrong.

## Tool defects found on the way (not specification defects)

Listed in the reports; none was reported to its maintainers. Examples: Oxigraph 0.5.14 rejects
every ASK/CONSTRUCT/DESCRIBE with GROUP BY; owlrl fails on any string-facet restriction; Ontop
crashes on one R2RML join-less mapping and emits invalid `xsd:hexBinary`; the OWL API silently
shortens one of two lists that share a tail; rdf-canonize sorts by UTF-16 code unit (known);
PyShEx and shex-s do not check the negation requirement; HermiT follows a wrong language-range
example.

## Limits

- One auditor per group; verdicts were not reviewed a second time. The coordinator re-read the
  specification text for the strongest claim (Table 5.7) only.
- Field evidence was searched in issue trackers, errata and the web; mailing-list archives only
  in part. "Not found" is not proof of novelty.
- Commercial systems (Stardog, GraphDB, RDFox, Virtuoso, Blazegraph) were not tested; official
  test suites were consulted for individual entries, not run in full.
- Nothing was reported to any working group or maintainer.

## Second round: the extension of December 2026

The completion pass over the first 32 translations and the 18 added specifications produced 513
further observations. Thirteen independent auditors reviewed them under the same brief (review
against the text, errata, issue trackers and successor drafts; minimal inputs run on released
implementations; search for field evidence). Reports named `ext-*` cover observations added to
specifications of the first round.

| Group (report) | Observations | Normative defect | Narrow | Known | In earlier audit | Refuted |
|---|---|---|---|---|---|---|
| RDF Schema, RDF/XML, XSD datatypes ([rdf-more](rdf-more.md)) | 48 | 4 | 33 | 2 | 1 | 8 |
| JSON-LD 1.1 Framing; new expansion and RDF observations ([jsonld-framing](jsonld-framing.md)) | 39 | 9 | 18 | 9 | 0 | 3 |
| OWL 2 Manchester and XML syntaxes, Conformance ([owl-syntax](owl-syntax.md)) | 51 | 5 | 32 | 4 | 1 | 9 |
| SPARQL 1.1 grammar and query forms, Federated Query, result formats ([sparql-forms](sparql-forms.md)) | 51 | 1 | 22 | 11 | 3 | 14 |
| SPARQL 1.1 Protocol, Graph Store Protocol, Service Description ([sparql-protocol](sparql-protocol.md)) | 35 | 1 | 16 | 4 | 0 | 14 |
| LDP, Data Cube, CSV on the Web ([data-web](data-web.md)) | 58 | 5 | 40 | 4 | 0 | 9 |
| Web Annotation, ODRL, Verifiable Credentials ([annot-policy](annot-policy.md)) | 63 | 4 | 26 | 6 | 0 | 27 |
| RDF 1.1 / 1.2, Turtle family, RDFC-1.0 (new observations) ([ext-rdf](ext-rdf.md)) | 24 | 2 | 7 | 9 | 2 | 4 |
| Direct Mapping, R2RML, RDFa (new observations) ([ext-map](ext-map.md)) | 21 | 1 | 8 | 0 | 7 | 5 |
| OWL 2 (new observations) ([ext-owl](ext-owl.md)) | 17 | 0 | 11 | 0 | 3 | 3 |
| SPARQL 1.1, SHACL, ShEx (new observations) ([ext-query-shapes](ext-query-shapes.md)) | 39 | 3 | 27 | 3 | 5 | 1 |
| RIF dialects, SWRL (new observations) ([ext-rules](ext-rules.md)) | 45 | 4 | 30 | 3 | 3 | 5 |
| SKOS, PROV, OWL-Time, SOSA/SSN, ORG, DCAT (new observations) ([ext-vocab](ext-vocab.md)) | 22 | 0 | 15 | 1 | 2 | 4 |
| **Total** | **513** | **39** | **285** | **56** | **27** | **106** |

Of the 39 defects in normative text, implementations give different answers on a constructed
input for 19, all tested implementations depart from the text in the same way for 8, all follow
the literal text for 8, and 4 show wrong or divergent behaviour on published files or in user
reports: the comparison facets of the Manchester syntax (NOWLS-4), blank-node identifiers in
OWL/XML (NOWLS-27), the byte order mark in the Turtle family (XRDF-19) and `xml:base` in the RIF
schemas (XRULE-3). Across all verdicts, 16 entries of this round have such evidence.

Limits of this round: each verdict is that of one auditor; the coordinator checked the reports
for completeness and format, not each verdict. No LDP server and no RIF engine could be run.
Lean files were read, not recompiled, by the auditors. Nothing was reported to a working group
or maintainer. Where an auditor found that a translation models a reading the text excludes
(for example the RDFa `@rel` term filter, the ODRL duty example, the DCAT geometry range), the
Lean module has not yet been corrected.
