# Linked Data Platform 1.0, RDF Data Cube Vocabulary, CSV on the Web: audit of translation observations

Auditor group `data-web`, ids `NDW-1` to `NDW-58`. Date of all runs and downloads: 2026-12-11.
Coverage files (all NEW, every observation audited): `audit/semweb/coverage/ldp.md` (Observations 1 to 16),
`audit/semweb/coverage/data-cube.md` (Observations 1 to 16, plus one table row), `audit/semweb/coverage/csvw.md`
(Observations P1-P8, C1-C5, L1, M1-M7, R1, J1-J3).
Inputs, scripts and raw outputs: `semweb_ext/newdefects/data-web/` (`COMMANDS.md` lists every command; SPARQL
outputs in `out/`, CSVW outputs in `csvw/<case>/out_*.txt`).
Naming below: LDP-n, QB-n are the observation numbers in `ldp.md` and `data-cube.md`; CSVW observations keep their labels.

## Summary

58 items: 16 LDP observations, 16 Data Cube observations and one Data Cube table row, 25 CSVW observations.
No earlier audit covers these three specifications, so nothing is ALREADY AUDITED.

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 5 | 18, 27, 28, 32, 51 |
| CONFIRMED-NARROW | 40 | 3, 4, 7-15, 17, 19-24, 26, 30, 31, 34-42, 44-48, 52, 53, 55-57 |
| KNOWN | 4 | 2, 33, 49, 50 |
| ALREADY AUDITED | 0 | |
| REFUTED | 9 | 1, 5, 6, 16, 25, 29, 43, 54, 58 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 0 | |
| DIVERGENT-CONSTRUCTED | 9 | 18, 19, 21, 27, 35, 37, 45, 50, 51 |
| UNIFORM-REPAIR | 7 | 34, 36, 38, 39, 41, 49, 57 |
| FOLLOWS-TEXT | 6 | 24, 26, 28, 30, 32, 44 |
| NO-EFFECT | 1 | 2 |
| NOT-TESTED | 8 | 3, 7, 8, 9, 11, 17, 20, 47 |
| n/a (refuted, editorial, or example only) | 27 | 1, 4, 5, 6, 10, 12-16, 22, 23, 25, 29, 31, 33, 40, 42, 43, 46, 48, 52-56, 58 |

What matters most, in plain words:

1. **Data Cube IC-17 never fires on a conformant SPARQL engine (NDW-27).** The query writes `HAVING (?count != ?numMeasures)`
   where `?count` is a SELECT alias. SPARQL 1.1 §18.2.4.2 says "expressions projected by the SELECT clause are not visible to
   the HAVING clause". On a cube where a measure is missing, Jena 6.3.0 and RDF4J 5.3.2 report the violation, Oxigraph 0.5.14
   and rdflib 7.6.0 report none. Published validators copy the query verbatim (several in Python on rdflib, where the check is
   silently dead); two others (GeoKnow DataCubeValidation, a Lean port) rewrote it to `HAVING (COUNT(?obs2) != ?numMeasures)`.
2. **Data Cube IC-20/IC-21 templates reject correct cubes with two hierarchies (NDW-28), and IC-17 accepts an undeclared measure in
   place of a declared one (NDW-32).** All four engines follow the query text; the prose of the constraints says the opposite.
   "MAY apply full RDFS closure in place of" Phase 1 (NDW-18) changes the IC-3 verdict on a small cube (Jena and rdflib/owlrl).
3. **CSVW: three normative or parser-level points where the three tested converters disagree.** The default dialect description
   says `"trim": false` while the `trim` property defaults to true (NDW-50, known as w3c/csvw#867): Swirrl csv2rdf trims, rdf-tabular and
   the Python `csvw` package do not. The NCName datatype is built-in by the definition but missing from the csv2rdf/csv2json
   datatype tables (NDW-51): rdf-tabular emits `xsd:NCName`, Swirrl rejects the datatype, Python `csvw` reports invalid metadata.
   In the non-normative parsing algorithm, Swirrl follows the literal step that turns `""` into a one-character cell `"` (NDW-35),
   and rdf-tabular follows the literal header step that shifts column titles after an empty header cell, so the values of a
   file whose header starts with `,` are labelled with the wrong titles (NDW-37).

Also worth knowing: the LDP vocabulary's swapped `rdfs:comment`s of `ldp:DirectContainer` / `ldp:IndirectContainer` were reported
in October 2014 and answered as fixed, but the file served today still has them (NDW-2). The translator's claim that LDP
Examples 8 and 19 contradict each other is wrong: Example 19 is explicitly a hypothetical container (NDW-5). The LDP Indirect
Container hierarchy (NDW-1) is a deliberate Working Group choice. No LDP server could be run here (no standalone Trellis or
Fedora build, root disk full for Docker), so every LDP impact is untested.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NDW-1 | LDP 5.5.1.1, vocabulary | IndirectContainer not a subclass of DirectContainer in the vocabulary | REFUTED: WG chose a flat hierarchy; 5.5.1.1 lets clients infer only ldp:Container | public-ldp-wg 2014Feb/0120 | n/a |
| NDW-2 | LDP vocabulary | rdfs:comments of DirectContainer and IndirectContainer swapped | KNOWN: reported 2014, answered as fixed, still swapped in the live file | public-ldp-comments 2014Oct/0008, 0010 | NO-EFFECT (comments carry no semantics) |
| NDW-3 | LDP 7.2.2.4, vocabulary | owl:equivalentProperty between two owl:Individuals for PreferEmptyContainer | CONFIRMED-NARROW: vocabulary modelling slip | none found | NOT-TESTED |
| NDW-4 | LDP vocabulary | label "isMemmberOfRelation" | CONFIRMED-NARROW: typo, still in live file | none found | n/a |
| NDW-5 | LDP 5.1, 7.2.3 | Example 8 (no membership triples) vs Example 19 (with them) | REFUTED: Example 19 is "a container like the one below", and the minimal-container definition leaves the choice open | - | n/a |
| NDW-6 | LDP 5.2.3.4 | no default interaction model | REFUTED: text says "does not constrain the server's behavior in other cases" | - | n/a |
| NDW-7 | LDP 5.5.1.2 | no ICR triple, or several, in client input | CONFIRMED-NARROW: several is explicitly undefined; none is an unstated gap | none found | NOT-TESTED |
| NDW-8 | LDP 5.4.2.1 | existing membership triples after configuration change; typo "via through" | CONFIRMED-NARROW: gap plus typo | none found | NOT-TESTED |
| NDW-9 | LDP 5.2.1.4, Example 16 | POST response to an IndirectContainer advertises RDFSource, not IndirectContainer | CONFIRMED-NARROW: non-normative example contradicts a MUST | none found | NOT-TESTED |
| NDW-10 | LDP 5.1, Examples 4/6/14 | Example 14 serves nw1 as DirectContainer without POST and with different body | CONFIRMED-NARROW: inconsistent examples | none found | n/a |
| NDW-11 | LDP 5.4.3.1 | delete clause names only "object of a membership triple", misses isMemberOfRelation pattern | CONFIRMED-NARROW: wording; WG test suite applies it to both patterns | ldp-testsuite DirectContainerTest | NOT-TESTED |
| NDW-12 | LDP 4.2.4.5 | "412 (Condition Failed)" instead of "Precondition Failed" | CONFIRMED-NARROW: typo | none found | n/a |
| NDW-13 | LDP 3 | section status list says "8. Security Considerations"; it is section 9 | CONFIRMED-NARROW: editorial | none found | n/a |
| NDW-14 | LDP 2 | cross-reference "see section 5.2.1" should be 5.4.1/5.5.1 | CONFIRMED-NARROW: editorial | none found | n/a |
| NDW-15 | LDP 4.2.6, 5.2.6 | HEAD: "generally requires" vs "recommends" | CONFIRMED-NARROW: wording in notes; RFC 7231 says SHOULD | - | n/a |
| NDW-16 | LDP 4.2.1.6 | scope of constrainedBy | REFUTED: translator's modelling note, not a defect | - | n/a |
| NDW-17 | Data Cube 6.4, 10, 12.7 | qb:MeasureProperty listed as attachment level but not a subclass of qb:Attachable | CONFIRMED-NARROW: one inconsistent sentence; the Phase 2 part of the claim is refuted | none found | NOT-TESTED |
| NDW-18 | Data Cube 10.1 | "MAY apply full RDFS closure in place of" Phase 1, but RDFS gives more types and other IC verdicts | CONFIRMED-NORMATIVE: two permitted normalizations give different well-formedness | none found | DIVERGENT-CONSTRUCTED |
| NDW-19 | Data Cube 12, cube.ttl | file adds owl:disjointWith and owl:equivalentProperty; 31 of 36 comments differ | CONFIRMED-NARROW: Turtle file declared non-normative | none found | DIVERGENT-CONSTRUCTED |
| NDW-20 | Data Cube IC-0 | datatype map for unknown datatypes unspecified | CONFIRMED-NARROW: ambiguity with an intended reading | none found | NOT-TESTED |
| NDW-21 | Data Cube IC-12 | query uses `=` value equality; no-dimension DSD never has duplicates | CONFIRMED-NARROW: edge cases; engines also differ on incomparable literals | none found | DIVERGENT-CONSTRUCTED |
| NDW-22 | Data Cube Example 8 | `"30-07-2010"^^xsd:date` | CONFIRMED-NARROW: example typo | not in errata | n/a |
| NDW-23 | Data Cube Examples 11-13 | dsd-le-slice1 vs slice2; `;` before `[ ]` is not Turtle | CONFIRMED-NARROW: example errors | not in errata | n/a |
| NDW-24 | Data Cube 7.2, 12.10 | "must be dimensions", "must have at least one root" have no IC | CONFIRMED-NARROW: requirements outside the well-formedness definition | none found | FOLLOWS-TEXT |
| NDW-25 | Data Cube 11, App. C | well-formed applies to the graph as given; examples are abbreviated | REFUTED: §11 defines "well-formed abbreviated"; Appendix C claims only that | - | n/a |
| NDW-26 | Data Cube IC-4, 6.5 | qb:measureType needs its range from the vocabulary file | CONFIRMED-NARROW: unstated assumption that the vocabulary is merged | none found | FOLLOWS-TEXT |
| NDW-27 | Data Cube IC-17 | `HAVING (?count ...)` uses a SELECT alias, invisible in SPARQL 1.1 | CONFIRMED-NORMATIVE: query vacuous on a conformant engine | JENA-1327 (alias in HAVING); validators rewrote it | DIVERGENT-CONSTRUCTED |
| NDW-28 | Data Cube IC-20, IC-21 | template instance for `$p` checks every hierarchical code list | CONFIRMED-NORMATIVE: correct two-hierarchy cube rejected | none found | FOLLOWS-TEXT |
| NDW-29 | Data Cube IC-19 | vacuous without the code list in the graph | REFUTED: text requires the code list in the graph | - | n/a |
| NDW-30 | Data Cube IC-4 | prose "declared in a DSD", query checks every DimensionProperty | CONFIRMED-NARROW: query stricter than prose | none found | FOLLOWS-TEXT |
| NDW-31 | Data Cube Example 16 | geoDimension without rdfs:range | CONFIRMED-NARROW: fragment example | - | n/a |
| NDW-32 | Data Cube 6.5, IC-17 | an undeclared measure stands in for a missing declared one | CONFIRMED-NORMATIVE: query and prose of IC-17 disagree | related: Swirrl/pmd-rdf-validations#9 | FOLLOWS-TEXT |
| NDW-33 | Data Cube 11.1 (table row, IC-8) | typo of the earlier draft corrected | KNOWN: GLD ISSUE-69, fixed in the Recommendation | w3.org/2011/gld/track/issues/69 | n/a |
| NDW-34 | CSVW Model §8 (P1) | read-a-quoted-value never keeps the closing quote | CONFIRMED-NARROW: §8 is non-normative | not in errata | UNIFORM-REPAIR |
| NDW-35 | CSVW Model §8 (P2) | `""` becomes a one-character cell `"` | CONFIRMED-NARROW: §8 non-normative | not in errata; related Swirrl/csv2rdf#23 | DIVERGENT-CONSTRUCTED |
| NDW-36 | CSVW Model §8 (P3) | quoted last field raises an error | CONFIRMED-NARROW: §8 non-normative | not in errata | UNIFORM-REPAIR |
| NDW-37 | CSVW Model §8 (P4) | empty header cell makes titles drift | CONFIRMED-NARROW: §8 non-normative | none found | DIVERGENT-CONSTRUCTED |
| NDW-38 | CSVW Model §8 (P5) | row number never incremented | CONFIRMED-NARROW: slip | not in errata | UNIFORM-REPAIR |
| NDW-39 | CSVW Model §8 (P6) | "current row" undefined when header row count is 0 | CONFIRMED-NARROW: slip | not in errata | UNIFORM-REPAIR |
| NDW-40 | CSVW Model §8 (P7) | notes "false", "title" for titles; null for empty cell | CONFIRMED-NARROW: two slips; third point refuted | not in errata | n/a |
| NDW-41 | CSVW Model §4.2 (P8) | "Tables MUST have one or more rows" vs header-only files | CONFIRMED-NARROW: MUST ignored in practice | none found | UNIFORM-REPAIR |
| NDW-42 | CSVW Model §6.4 (C1) | "set the list annotation": no such annotation | CONFIRMED-NARROW: slip | not in errata | n/a |
| NDW-43 | CSVW Model §6.4.2 (C2) | number grammar: exponent or percent | REFUTED: a must-recognise list, not an exhaustive grammar | - | n/a |
| NDW-44 | CSVW Model §6.4.1 (C3) | Example 12 says empty list; the steps give [5] | CONFIRMED-NARROW: non-normative example contradicts normative steps | not in errata | FOLLOWS-TEXT |
| NDW-45 | CSVW Model §6.4.1 (C4) | Example 13 shows XSD 1.0 canonical decimals | CONFIRMED-NARROW: example; tools follow neither it nor the normative rule | not in errata | DIVERGENT-CONSTRUCTED |
| NDW-46 | CSVW Model examples (C5) | `M/D/YYYY` is not a recognised pattern | CONFIRMED-NARROW: examples (embedded-metadata illustrations) | not in errata | n/a |
| NDW-47 | CSVW Model §5.3 Example 5 (L1) | expansion of `/csvm?file={url}` shown wrongly | CONFIRMED-NARROW: example | not in errata | NOT-TESTED |
| NDW-48 | CSVW Metadata §4 (M1) | "the algorithm defined here": §4 has none | CONFIRMED-NARROW: editorial | not in errata | n/a |
| NDW-49 | CSVW Metadata §5.9 (M2) | commentPrefix default "#" vs null | KNOWN: erratum w3c/csvw#801, open | #801, #881 | UNIFORM-REPAIR |
| NDW-50 | CSVW Metadata §5.9 (M3) | default dialect says trim false; trim defaults to true | KNOWN: w3c/csvw#867, open since 2019 | #867 | DIVERGENT-CONSTRUCTED |
| NDW-51 | CSVW csv2rdf §4.3, csv2json §4.5 (M4) | NCName built-in but missing from datatype tables | CONFIRMED-NORMATIVE: two normative texts, three behaviours | none found | DIVERGENT-CONSTRUCTED |
| NDW-52 | CSVW Metadata A.1 (M5) | ": (U+0040)" | CONFIRMED-NARROW: typo | not in errata | n/a |
| NDW-53 | CSVW Metadata §6.1 (M6) | Examples 41, 44, 45, 48 are not JSON | CONFIRMED-NARROW: partly known (#855, #857 for `[...]`) | #855, #857 | n/a |
| NDW-54 | CSVW Model §6.4 / csv2rdf §4.3 (M7) | is "und" a language? | REFUTED: a reading; tools emit plain strings | - | n/a |
| NDW-55 | CSVW csv2rdf §7.2 (R1) | "exmple.org" | CONFIRMED-NARROW: typo | not in errata | n/a |
| NDW-56 | CSVW csv2json §6.3 Example 11 (J1) | "schema:offer" for "schema:offers" and "schema:url" | CONFIRMED-NARROW: example error | not in errata | n/a |
| NDW-57 | CSVW csv2json §4.5 (J2) | INF, -INF, NaN have no JSON number | CONFIRMED-NARROW: gap | none found | UNIFORM-REPAIR |
| NDW-58 | CSVW csv2json §5 (J3) | `{"@id": ...}` collapse rule shown only for one-member objects | REFUTED: a reading | - | n/a |

## Details

### NDW-1: Indirect Container in the class hierarchy
- Source observation: `ldp.md` Observation 1.
- Spec text: "5.5.1.1 Each LDP Indirect Container MUST also be a conforming LDP Direct Container as described in section 5.4 Direct, along with the following restrictions. LDP clients MAY infer the following triple: one whose subject is LDP Indirect Container, whose predicate is rdf:type, and whose object is ldp:Container" (https://www.w3.org/TR/ldp/#ldpic-are-ldpcs); vocabulary `:IndirectContainer rdfs:subClassOf :Container`.
- Review: "conforming LDP Direct Container" is about behaviour (the clauses of 5.4); the same clause restricts what clients may infer to `ldp:Container`, which is what the vocabulary says. The Working Group discussed the hierarchy and kept the three container classes flat on purpose (Arnaud Le Hors quoted by Henry Story: "Introducing any form of inheritance between these three containers seem to bring more undesirable effects than gain", https://lists.w3.org/Archives/Public/public-ldp-wg/2014Feb/0120.html). No contradiction between normative text and file. REFUTED.
- Lean: `hierarchy_indirect_differs` compares the file with the translator's own `LdpClass.parent` choice; it shows a modelling choice, not a defect in the document.
- Impact: n/a.

### NDW-2: swapped comments of DirectContainer and IndirectContainer
- Source observation: `ldp.md` Observation 2.
- Spec text: `:DirectContainer ... rdfs:comment "An LDPC that is similar to a LDP-DC but it allows an indirection ..."`; `:IndirectContainer ... rdfs:comment "An LDPC that has the flexibility of choosing what form the membership triples take."` (https://www.w3.org/ns/ldp).
- Review: confirmed in the saved file and in the file served on 2026-12-11 (`ldp/ldp-live-2026-12-11.ttl`, byte-identical after line-ending normalisation).
- Prior knowledge: James Leigh, "I believe these definitions are mixed up with each other", public-ldp-comments, 7 Oct 2014 (https://lists.w3.org/Archives/Public/public-ldp-comments/2014Oct/0008.html); Eric Prud'hommeaux replied that the files had been updated (https://lists.w3.org/Archives/Public/public-ldp-comments/2014Oct/0010.html). The 2015 file and the live file still have the swap, so the fix did not reach the published vocabulary. Not on the errata page. KNOWN, not fixed.
- Impact: NO-EFFECT: `rdfs:comment` has no formal effect; only human readers of generated documentation are misled.

### NDW-3: owl:equivalentProperty between individuals
- Source observation: `ldp.md` Observation 3.
- Spec text: `:PreferEmptyContainer a owl:Individual; ... owl:equivalentProperty :PreferMinimalContainer` (vocabulary); 7.2.2.4 "PreferMinimalContainer or the equivalent but deprecated term PreferEmptyContainer".
- Review: in OWL 2 the triple forces both IRIs to be properties as well (punning); it does not state that the two individuals are the same (`owl:sameAs` would). The vocabulary does not say what it intends; the document's normative statement (equivalent terms) is unaffected. CONFIRMED-NARROW.
- Impact: NOT-TESTED: no LDP client that reasons over the vocabulary was found; LDP servers compare the IRIs as strings.

### NDW-5: membership triples in an unhinted container representation
- Source observation: `ldp.md` Observation 5.
- Spec text: Example 19 is introduced by "If we assume a container like the one below" in the non-normative §7.2.3; definition: "Minimal-container triples ... minus its membership triples (if either are considered part of its state)".
- Review: Example 19 describes a different, hypothetical container (it also has `<a3>` and no `ldp:contains`), so it cannot contradict Example 8. The definition deliberately leaves open whether membership triples (whose subject here is the net-worth resource, not the container) are part of the container's state. The WG test suite asks for them explicitly with `Prefer: include PreferMembership` before checking them (`DirectContainerTest.testPostResourceUpdatesTriples`, https://github.com/w3c/ldp-testsuite), consistent with that reading. REFUTED.
- Impact: n/a.

### NDW-7, NDW-8: undefined cases of Indirect Container creation and configuration change
- Source observations: `ldp.md` Observations 7 and 8.
- Spec text: 5.5.1.2 "LDP does not define the behavior when more than one triple containing the predicate P is present in the client's input"; 5.4.2.1 "A LDP Direct Container's membership triples MAY also be modified via through other means."
- Review: the several-triples case is explicitly left open (not a defect); the zero-triples case is not mentioned and is a genuine small gap; the change of `ldp:hasMemberRelation` after creation is not addressed; "via through" is a typo. CONFIRMED-NARROW.
- Impact: NOT-TESTED: no LDP server with Indirect Containers could be installed (see "Not done").

### NDW-9, NDW-10: example responses that contradict clauses or other examples
- Source observations: `ldp.md` Observations 9 and 10.
- Spec text: 5.2.1.4 "MUST advertise their LDP support by exposing a HTTP Link header with a target URI matching the type of container ... in all responses to requests made to the LDPC's HTTP Request-URI"; Example 16 (response to `POST /netWorth/nw1/advisors/`): `Link: <http://www.w3.org/ns/ldp#RDFSource>; rel="type", <http://www.w3.org/ns/ldp#Resource>; rel="type"`; Example 14 (GET of `/netWorth/nw1/`): `Link: <...#DirectContainer>; rel="type"` with `Allow: GET,OPTIONS,HEAD,PUT,DELETE` while Examples 4/6 serve the same resource as an RDF Source.
- Review: both confirmed in the saved text (§5.1, non-normative examples). Example 12 (POST to a Direct Container) does advertise the container type, so Example 16 is the odd one. CONFIRMED-NARROW (examples).
- Lean: `ex16_links_differ` shows the translator's server answering with IndirectContainer, i.e. the model follows the clause; it does not prove anything about the document beyond the textual comparison.
- Impact: NDW-9 NOT-TESTED (no server); NDW-10 n/a.

### NDW-11: scope of 5.4.3.1
- Source observation: `ldp.md` Observation 11.
- Spec text: "When a LDPR identified by the object of a membership triple which was originally created by the LDP-DC is deleted, the LDPC server MUST also remove the corresponding membership triple." (https://www.w3.org/TR/ldp/#ldpdc-del-contremovesmbrtriple)
- Review: with `ldp:isMemberOfRelation` (5.4.1.4.2) the member is the subject, so the literal wording misses it. The intended reading (both patterns) is clear: the WG-approved test `testDeleteResourceUpdatesTriples` in the official test suite (https://github.com/w3c/ldp-testsuite, `DirectContainerTest.java`) checks the removal for the `isMemberOfRelation` pattern as well. CONFIRMED-NARROW.
- Impact: NOT-TESTED on servers; the test suite applies the repaired reading.

### NDW-15: HEAD wording
- Source observation: `ldp.md` Observation 15.
- Spec text: 4.2.6 "Note that certain LDP mechanisms rely on HTTP headers, and HTTP generally requires that HEAD responses include the same headers as GET responses"; 5.2.6 "HTTP recommends ...".
- Review: both sentences are notes. RFC 7231 §4.3.2: "The server SHOULD send the same header fields in response to a HEAD request as it would have sent if the request had been a GET", so "recommends" is accurate and "generally requires" is loose. The translator's predicate (equality as an obligation) is stronger than either. CONFIRMED-NARROW.

### NDW-17: attachment levels
- Source observation: `data-cube.md` Observation 1.
- Spec text: 6.4 "The classes which can be used as such attachment levels are all subclasses of qb:Attachable"; 12.7 `qb:componentAttachment` "this might be an qb:DataSet, qb:Slice or qb:Observation, or a qb:MeasureProperty"; 10 "It is also possible to attach attributes to a qb:MeasureProperty in which case the attribute is intended to apply only to that property and not to the observations in which that property occurs."
- Review: the vocabulary has `qb:DataSet`, `qb:Observation`, `qb:Slice rdfs:subClassOf qb:Attachable`, not `qb:MeasureProperty`, so 6.4 and 12.7 disagree on one class. Section 10 explains why Phase 2 has no rule for measure-property attachment, so that part of the observation is not a defect; pushing the dimension values of a slice down (third Phase 2 statement) is what a slice means (7.2) and not a defect either. CONFIRMED-NARROW for the first sentence only.
- Impact: NOT-TESTED: no IC checks the range of `qb:componentAttachment`, so no validator behaviour depends on it.

### NDW-18: Phase 1 is not interchangeable with RDFS closure
- Source observation: `data-cube.md` Observation 2.
- Spec text: "These closure operations are implied by the RDFS semantics of the Data Cube vocabulary. Data Cube processors MAY apply full RDFS closure in place of the update operation defined here." (§10.1, normative, https://www.w3.org/TR/vocab-data-cube/#normalize-algorithm)
- Review: the first sentence is true (every Phase 1 triple follows from domains, ranges and subproperties); the second makes the two interchangeable, but RDFS also uses the domains of `qb:structure`, `qb:slice` and the range of `qb:structure`, `qb:sliceStructure`, which Phase 1 does not. Since well-formedness of an abbreviated cube is defined by what normalization yields, the MAY gives two conformant results. CONFIRMED-NORMATIVE.
- Lean: `phase1_weaker_than_rdfs` (a `#guard`, not a kernel proof) shows the typing difference; it does not show an IC verdict difference. The run below does.
- Minimal input: `cube-norm/untyped_dsd.ttl` (a typed data set whose DSD is untyped and has no measure), `phase1.ru` (Phase 1 verbatim), `ic3.rq`.
- Implementations:

| Tool | Normalization | IC-3 (DSD includes measure) violated? |
|---|---|---|
| Jena 6.3.0 `update` | Phase 1 | no |
| Jena 6.3.0 `infer --rdfs=vocab-cube.ttl` | full RDFS with the vocabulary | yes |
| rdflib 7.6.0 `update` | Phase 1 | no |
| owlrl 7.6.2 RDFS_Semantics | full RDFS with the vocabulary | yes |

  Raw: `out/cube_norm_jena.txt`, `out/cube_norm_py.txt`.
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED: a processor that uses the permitted RDFS closure rejects a cube that a Phase 1 processor accepts.

### NDW-19: the vocabulary file says more than the document
- Source observation: `data-cube.md` Observation 3.
- Spec text: the document says "The vocabulary defined in this document is also available in these non-normative formats: Turtle"; the file has `qb:DimensionProperty owl:disjointWith qb:MeasureProperty` etc. and `qb:dataSet owl:equivalentProperty scovo:dataset`.
- Review: confirmed (`cube.ttl` lines 127-142, 55). The file is declared non-normative, so this is a file/document difference. CONFIRMED-NARROW.
- Minimal input: `cube-norm/dimmeasure.ttl` (a property typed both dimension and measure).
- Implementations: owlrl 7.6.2 OWL RL closure of file plus data reports "Disjoint classes ... MeasureProperty and ... DimensionProperty have a common individual" (`out/cube_disjoint_owlrl.txt`); none of the 22 IC queries mentions disjointness (checked by reading them), so an IC-based validator accepts such a property.
- Impact: DIVERGENT-CONSTRUCTED.

### NDW-20: datatype map of IC-0
- Source observation: `data-cube.md` Observation 4.
- Spec text: "The RDF graph must be consistent under RDF D-entailment [RDF-MT] using a datatype map containing all the datatypes used within the graph."
- Review: for a datatype IRI without a published definition there is nothing to put in the map; the evident intent is "all recognised datatypes used". CONFIRMED-NARROW. NOT-TESTED: IC-0 has no query, and no validator implementing it was found.

### NDW-21: IC-12 reading
- Source observation: `data-cube.md` Observation 5.
- Spec text: "No two qb:Observations in the same qb:DataSet may have the same value for all dimensions." followed by the query with `BIND( ?value1 = ?value2 AS ?equal)` and `MIN(?equal)`.
- Review: value equality (2010 = 02010 as xsd:integer) matches the prose "same value", so that point is not a defect. Comparing only dimensions both observations have matters only for cubes that already fail IC-11. A DSD without dimensions makes every pair "equal on all dimensions" yet the query finds no duplicates (no group); no IC requires a dimension. In addition, for two literals of an unknown datatype `=` is a type error; SPARQL 1.1 §18.5.1.5 orders the error first, so `MIN` is an error and no duplicate is reported. CONFIRMED-NARROW (edge cases of a normative query).
- Minimal input: `cube/ic12_*.ttl` with the verbatim query.
- Implementations:

| Case | Jena 6.3.0 | RDF4J 5.3.2 | rdflib 7.6.0 | Oxigraph 0.5.14 |
|---|---|---|---|---|
| same term (true duplicate) | true | true | true | true |
| "2010" vs "02010" xsd:integer | true | true | true | true |
| no dimension in DSD | false | false | false | false |
| equal year, codes `"A"^^ex:code` vs `"B"^^ex:code` (not duplicates) | false | **true** | **true** | false |

  Raw: `out/cube_*.txt`.
- Impact: DIVERGENT-CONSTRUCTED: with dimension values typed by a custom datatype, RDF4J and rdflib flag distinct observations as duplicates.

### NDW-24: requirements without an integrity constraint
- Source observation: `data-cube.md` Observation 8.
- Spec text: 7.2 "list the component properties (which must be dimensions)"; 12.10 `qb:hierarchyRoot`: "A hierarchy may have multiple roots but must have at least one."; 11 "A well-formed RDF Data Cube is an a RDF graph ... for which each of the integrity checks defined here passes."
- Review: both "must"s are normative; the well-formedness definition does not include them. CONFIRMED-NARROW.
- Minimal input: `cube2/ic8_slicekey_measure.ttl` (slice key listing a measure). IC-7 and IC-8 pass on all four engines (`out/cube2_*.txt`). FOLLOWS-TEXT.

### NDW-25: well-formed before or after normalization
- Source observation: `data-cube.md` Observation 9.
- Spec text: §11 defines both "well-formed RDF Data Cube" and "well-formed abbreviated RDF Data Cube"; Appendix C: "It passes all the integrity checks (when the declaration of sdmx-dimension:sex is included ...) and so is a well-formed abbreviated Data Cube."
- Review: the examples are presented as abbreviated, and Appendix C claims only the abbreviated notion. "Passes all the integrity checks" is loose (it passes them after normalization), but the conclusion drawn is correct. REFUTED.

### NDW-26: qb:measureType and IC-4
- Source observation: `data-cube.md` Observation 10.
- Review: IC-4 needs `qb:measureType rdfs:range`, which only the vocabulary file states; the document requires merging external definitions only for code lists (IC-19) and for `sdmx-dimension:sex` (Appendix C), not for the qb vocabulary. CONFIRMED-NARROW (unstated assumption).
- Minimal input: `cube2/ic4_measuretype_novocab.ttl`. All four engines report the IC-4 violation (`out/cube2_*.txt`). FOLLOWS-TEXT.

### NDW-27: IC-17 uses a SELECT alias in HAVING
- Source observation: `data-cube.md` Observation 11.
- Spec text: IC-17 "In a qb:DataSet which uses a Measure dimension then if there is a Observation for some combination of non-measure dimensions then there must be other Observations with the same non-measure dimension values for each of the declared measures." Query: `SELECT ?numMeasures (COUNT(?obs2) AS ?count) WHERE { ... } GROUP BY ?obs1 ?numMeasures HAVING (?count != ?numMeasures)` (§11.1, normative, https://www.w3.org/TR/vocab-data-cube/#ic-17). SPARQL 1.1 §18.2.4.2: "Note that, due to the logic position in which the HAVING clause is evaluated, expressions projected by the SELECT clause are not visible to the HAVING clause." (https://www.w3.org/TR/sparql11-query/#sparqlHavingClause)
- Review: under SPARQL 1.1, `?count` is unbound in HAVING, the filter is an error for every group, and the ASK is always false: IC-17 can never detect a violation. The intended query is `HAVING (COUNT(?obs2) != ?numMeasures)`. The §11.1 sentence "Implementations are free to use alternative query formulations ... to perform equivalent checks" does not save it: the formulation given is not equivalent to its own prose. CONFIRMED-NORMATIVE. Not in the Data Cube errata (one editorial erratum, three typos, https://lists.w3.org/Archives/Public/public-gld-comments/2014Feb/0004.html), not in the GLD tracker search.
- Lean: `ic17_strict_reading` (kernel) under the translator's flag `havingSeesAliases := false`; its result is confirmed by two real engines below.
- Minimal input: `cube/ic17_missing_measure.ttl` (two declared measures, one observation, measure m2 missing), `ic17_good.ttl`, `ic17_rewritten_missing.rq`, `ic17_select_missing.rq`.
- Implementations:

| Tool | verbatim IC-17, missing measure | good cube | rewritten with COUNT in HAVING |
|---|---|---|---|
| Jena 6.3.0 | true (violation) | false | true |
| RDF4J 5.3.2 | true | false | true |
| rdflib 7.6.0 | **false** (no rows) | false | true |
| Oxigraph 0.5.14 | **false** (no rows) | false | true |

  Raw: `out/cube_*.txt`.
- Field evidence: JENA-1327 "HAVING clause accepts projected expression" (2017, closed "Information Provided", https://issues.apache.org/jira/browse/JENA-1327) documents Jena's lenient behaviour. Published validators that copy the query verbatim include UKGovLD/publishing-statistical-data (`src/main/resources/integrity-17.sparql`), weso/computex, yyz1989/NoSPA-RDF-Data-Cube-Validator, phuse-org/rrdfqbcrnd (documentation copy), and Python scripts that run it with rdflib (corovcam/NDBI046 `1-Data-Cube/integrity-constraints.py` uses `rdflib.Graph.query`), where the check is therefore dead. GeoKnow/DataCubeValidation (`IC17.java`) and danbri/factoidal-core use `HAVING (COUNT(?obs2) != ?numMeasures)`. Found with GitHub code search; no bug report about the verbatim query was found.
- Impact: DIVERGENT-CONSTRUCTED: on Oxigraph, rdflib and any engine that follows SPARQL 1.1 strictly, IC-17 accepts every cube; no published cube was run.

### NDW-28: IC-20 and IC-21 templates
- Source observation: `data-cube.md` Observation 12.
- Spec text: IC-20 "If a dimension property has a qb:HierarchicalCodeList with a non-blank qb:parentChildProperty then the value of that dimension property on every qb:Observation must be reachable from a root of the hierarchy using zero or more hops along the qb:parentChildProperty links." Template: `?dim a qb:DimensionProperty ; qb:codeList ?list . ?list a qb:HierarchicalCodeList . ?obs ?dim ?v . FILTER NOT EXISTS { ?list qb:hierarchyRoot/<$p>* ?v }`, instantiated "for each binding of ?p" of `SELECT ?p WHERE { ?hierarchy a qb:HierarchicalCodeList ; qb:parentChildProperty ?p . FILTER ( isIRI(?p) ) }`.
- Review: the template does not tie `?list` to the hierarchy that produced `$p`, so each instance checks every hierarchical dimension against one property. With two hierarchies using different properties, a non-root value of one is unreachable along the other's property and the cube is rejected, although the prose is satisfied. A one-line fix (`?list qb:parentChildProperty <$p>`) restores the prose. CONFIRMED-NORMATIVE.
- Lean: `twoHierCube_ic20` and `twoHierCube_intended` express exactly this on the translator's evaluator; the engines below agree.
- Minimal input: `cube/ic20_inst.*` (instantiation query), `cube/ic20_two_hier_narrower.*`, `cube/ic20_two_hier_hasPart.*` (dimension d1 coded by a `skos:narrower` hierarchy, d2 by an `ex:hasPart` hierarchy, observation values reachable in their own hierarchies).
- Implementations: Jena 6.3.0, RDF4J 5.3.2, rdflib 7.6.0, Oxigraph 0.5.14 all return both `?p` values and `true` (violation) for both instances (`out/cube_*.txt`).
- Field evidence: the template is copied verbatim into several validators (yyz1989/NoSPA-RDF-Data-Cube-Validator, phuse-org/rrdfqbcrnd, AKSW cubeviz as a TODO); no report of the false rejection found.
- Impact: FOLLOWS-TEXT: template-based validators reject correct cubes with two differently-linked hierarchies.

### NDW-29: IC-19 without the code list
- Source observation: `data-cube.md` Observation 13.
- Spec text: "The following integrity check queries must be applied to an RDF graph which contains the definition of the code list as well as the Data Cube to be checked."
- Review: the document states the precondition the observation describes. REFUTED.

### NDW-30: IC-4 prose and query
- Source observation: `data-cube.md` Observation 14.
- Spec text: "Every dimension declared in a qb:DataStructureDefinition must have a declared rdfs:range." Query: `?dim a qb:DimensionProperty . FILTER NOT EXISTS { ?dim rdfs:range [] }`.
- Review: the query also fires for dimension properties used in no DSD (for example when a dimension vocabulary such as SDMX is merged into the graph, which Appendix C asks for). Normative prose and query differ, but only in a stricter direction. CONFIRMED-NARROW.
- Minimal input: `cube/ic4_undeclared_dim.ttl`; all four engines return true. FOLLOWS-TEXT.

### NDW-32: undeclared measure in a measure-dimension cube
- Source observation: `data-cube.md` Observation 16.
- Spec text: 6.5 "the set of allowed measures is assumed to be those measures declared within the DSD"; "within each of those sets there must be an observation giving each measure"; IC-17 prose "for each of the declared measures".
- Review: IC-15 and IC-16 only look at the observation's own `qb:measureType` and at DSD measures; IC-17 counts observations at a point, not the declared measures present. An observation for an undeclared measure `ex:m3` therefore replaces the missing declared `ex:m2`, and no IC fires. The query does not implement its own prose. CONFIRMED-NORMATIVE.
- Minimal input: `cube/ic17_undeclared_measure.ttl` (+ `ic15_`, `ic16_` on the same data).
- Implementations: IC-15, IC-16, IC-17 all false on Jena 6.3.0, RDF4J 5.3.2, rdflib 7.6.0, Oxigraph 0.5.14 (`out/cube_*.txt`); on Jena and RDF4J this is the counting gap, on rdflib and Oxigraph IC-17 is vacuous anyway (NDW-27).
- Field evidence: a related fragility of the same count on real UK statistical data: "IC-17 is sensitive to duplicate triples" (Swirrl/pmd-rdf-validations#9, 2020, open, https://github.com/Swirrl/pmd-rdf-validations/issues/9), fixed there by `COUNT(DISTINCT ...)`.
- Impact: FOLLOWS-TEXT.

### NDW-33: IC-8 typo (table row)
- Source observation: `data-cube.md` coverage table row "11.1 | IC-8 Slice keys consistent with DSD | ... the typo of the earlier draft is corrected in the text (Appendix B)".
- Review: GLD ISSUE-69 "Typo in IC-8 rule" (https://www.w3.org/2011/gld/track/issues/69, closed 2013); the Recommendation's query is correct. KNOWN, fixed. The coverage file also says the erratum's linked message could not be retrieved: it is https://lists.w3.org/Archives/Public/public-gld-comments/2014Feb/0004.html and lists three editorial typos (§2.3 missing full stop, §8.3 "reasonable me made", Appendix B "broken like"), none relevant to a formal item.

### NDW-34 to NDW-41: the CSV parsing algorithm (Model §8)
- Source observations: `csvw.md` P1 to P8.
- Spec text: Model §8 opens with "This section is non-normative." and the Note "Standardizing the parsing of CSV is outside the chartered scope of the Working Group." (https://www.w3.org/TR/tabular-data-model/#parsing). P8 is in normative §4.2: "rows — the list of rows in the table. A table MUST have one or more rows".
- Review: every slip in §8 is real when read literally: P1 (step 3.3 of "read a quoted value" returns without consuming or keeping the closing quote, so the next read starts a new quoted value and the row content is misread; the translator's mechanism differs slightly but the outcome, a wrong parse of Example 20, holds); P2 (step 3.1 of "parse a row" matches the escape sequence `""` before the opening quote, so `""` becomes `"`); P3 (step 3.3.2 "If the remaining string does not start with the delimiter, raise an error" fires at end of row); P4 (step 7.3.2 "if there is no column description object at index i ... create a new one" appends, so after an empty header cell the indices drift); P5 (row number never incremented); P6 ("the current row" undefined with header row count 0); P7 ("notes set to false", "title" for "titles"; the third point, null for empty cells, comes from cell parsing and is not a defect). Because §8 is non-normative, all are CONFIRMED-NARROW. P8: the MUST is normative and every tool accepts header-only files; CONFIRMED-NARROW (a requirement nobody applies).
- Lean: `ex_8_2_2_literal`, `empty_quoted_cell`, `quoted_last_cell_error` encode the literal readings faithfully.
- Minimal inputs: `csvw/p1/ex20.csv` (Model Example 20), `p2/emptyquoted.csv` (`a,b` / `"",x`), `p2b/triplequote.csv`, `p3/lastquoted.csv`, `p4/emptyheader.csv` (`a,,c`), `p4/pandasindex.csv` (`,a,b`), `p6/nohead.csv` with `"header": false`, `p8/norows.csv` (header only).
- Implementations (raw: `csvw/<case>/out_*.txt`):

| Case | rdf-tabular 3.3.0 | Swirrl csv2rdf 0.7.1 | csvw (Python) 4.2.0 |
|---|---|---|---|
| P1 Example 20 | parsed as intended | parsed as intended | parsed as intended |
| P2 `""` cell | empty (no triple) | **`"\""`** (one quote character) | empty |
| P2b `"""Q"", rest"` | `"Q", rest` | `"Q", rest` | `"Q", rest` |
| P3 quoted last field | no error | no error | no error |
| P4 header `a,,c`, row `1,2,3` | **a=1, c=2, _col.3=3** (titles shifted) and a schema warning | a=1, (empty name)=2, c=3 | ignores titles (_col.1.._col.3) |
| P4 header `,a,b`, row `0,x,y` | **a=0, b=x, _col.3=y** | (empty name)=0, a=x, b=y | ignores titles |
| P5 row numbers | 1, 2 | (no row numbers in minimal RDF) | 1, 2 |
| P6 header false | _col.1.._col.3, 2 rows | same | same |
| P8 header only | no output, "Input is valid" | no output | 0 rows, valid |

- Field evidence: Swirrl/csv2rdf#23 (2019, closed, https://github.com/Swirrl/csv2rdf/issues/23) "The current implement treats this as an escaped quote followed by a quote": Swirrl had implemented §8 literally; the triple-quote case was fixed (P2b above), the plain `""` case was not. No report of the rdf-tabular title shift was found (searched ruby-rdf/rdf-tabular and w3c/csvw issues).
- Impact: P1, P3, P5, P6, P8 UNIFORM-REPAIR; P2 DIVERGENT-CONSTRUCTED (Swirrl follows the literal step and produces a quote character where the CSV has an empty cell); P4 DIVERGENT-CONSTRUCTED (rdf-tabular, the editors' own implementation, labels the values of a file whose header has an empty cell with the wrong column titles; such headers are what exports with an unnamed index column look like, but no published file was run); P7 n/a.

### NDW-43: number grammar
- Source observation: `csvw.md` C2.
- Spec text: "If the groupChar is specified, but no pattern is supplied, ... implementations MUST recognise and parse numbers that consist of: ... 5. followed by an optional exponent ..., or 6. followed by an optional percent (%) or per-mille (‰) sign."
- Review: the list states what implementations must at least recognise when `groupChar` is given without a pattern; it forbids nothing, and test170 (percent only) agrees. REFUTED.

### NDW-44: Model Example 12 against the cell-parsing steps
- Source observation: `csvw.md` C3.
- Spec text: §6.4 (normative) "3. if the normalized string is an empty string, apply the remaining steps to the string given by the column default annotation. 4. if the column separator annotation is not null and the normalized string is an empty string, the cell value is an empty list."; §6.4.1 (non-normative) "with this configuration, if the string value of the cell were "" (i.e. it was an empty cell) the value of the cell would be an empty list."
- Review: with default "5", step 3 replaces the empty string before step 4 can see it, so the value is [5]. The example contradicts the normative steps. CONFIRMED-NARROW.
- Minimal input: `csvw/c3b/values.csv` + metadata of Example 12 (and `c3/` with "1 5 7.0").
- Implementations: rdf-tabular 3.3.0 `[5]` (RDF `"5"^^xsd:integer`), Swirrl csv2rdf 0.7.1 `5`, csvw (Python) 4.2.0 `[5]`. FOLLOWS-TEXT (the normative steps, not the example).

### NDW-45: canonical decimals in Model Example 13
- Source observation: `csvw.md` C4.
- Spec text: §6.4.1 (non-normative) "the resulting valueUrl would be ?values=1.0,5.0,7.0. The canonical representations of the decimal values are used within the URL."; Metadata §5.1.3 (normative) "the canonical representation of the value of the cell, based on its datatype as defined in [xmlschema11-2]".
- Review: XSD 1.1 canonical decimals of 1, 5, 7.0 are "1", "5", "7"; the example's "1.0,5.0,7.0" are XSD 1.0 forms. CONFIRMED-NARROW (example).
- Minimal input: `csvw/c4/dec.csv` + metadata of Example 13.
- Implementations: rdf-tabular 3.3.0 `dec.csv?values=1,5,7.0`; Swirrl csv2rdf 0.7.1 `?values=1,5,7.0` (resolved against the directory, a separate URL-resolution difference); csvw (Python) 4.2.0 `?values=1,5,7.0`. All three use the lexical form, matching neither the example nor the normative canonical rule.
- Impact: DIVERGENT-CONSTRUCTED (with the normative text; the tools agree with each other).

### NDW-47: Model Example 5 template
- Source observation: `csvw.md` L1.
- Review: `/csvm?file={url}` with RFC 6570 simple expansion gives `/csvm?file=http%3A%2F%2Fexample.org%2Fsouth-west%2Fdevon.csv`, not the shown `...devon.csv.json` with unencoded `:` and `/`. CONFIRMED-NARROW (example). NOT-TESTED: needs an HTTP server with `/.well-known/csvm`.

### NDW-49, NDW-50: dialect defaults
- Source observations: `csvw.md` M2 and M3.
- Spec text: Metadata §5.9 "commentPrefix ... The default is "#"" vs Model §8 "The default is null"; "trim ... The default is true." vs the default dialect description `"skipInitialSpace": false, "trim": false` (https://www.w3.org/TR/tabular-metadata/#dialect-descriptions).
- Review: both contradictions are in normative text. M2 is erratum w3c/csvw#801 (open; WG decision 2016-02-03: the metadata document should say null). M3 is w3c/csvw#867 "Is 'trim' true or false by default?" (2019, open, https://github.com/w3c/csvw/issues/867); the editor answered "The default is true" and the Swirrl developer agreed the default dialect description is wrong. KNOWN, not fixed.
- Lean: `comment_prefix_defaults`, `default_dialect_trim` state the two values faithfully.
- Minimal inputs: `csvw/m2/hash.csv` (a data row beginning with `#`), `csvw/m3/spaces.csv` (cells `  x  `, `  y  `, no metadata).
- Implementations:

| Case | rdf-tabular 3.3.0 | Swirrl csv2rdf 0.7.1 | csvw (Python) 4.2.0 |
|---|---|---|---|
| M2 `#c,d` row | data row "#c" (null prefix) | data row "#c" | data row "#c" |
| M3 `  x  ` | **"  x  "** (not trimmed) | **"x"** (trimmed) | **"  x  "** |

- Impact: M2 UNIFORM-REPAIR (all use the erratum's null); M3 DIVERGENT-CONSTRUCTED: the same CSV without metadata gives different literals, and rdf-tabular's behaviour contradicts its own author's answer in #867.

### NDW-51: NCName missing from the datatype tables
- Source observation: `csvw.md` M4.
- Spec text: Metadata §5.11.1 "The possible built-in datatypes ... are: the datatypes defined in [xmlschema11-2] as derived from and including anyAtomicType" (NCName is such a datatype, as are ID, IDREF, ENTITY); csv2rdf §4.3 "the datatype's base annotation value MUST be mapped to the RDF datatype IRI as shown below" with a table of 41 entries that has Name, NMTOKEN, language, token but no NCName (same in csv2json §4.5).
- Review: one normative text makes NCName a valid `base`, the other gives it no mapping. The diagram that the text also points to could not be read here (the SVG has no text). CONFIRMED-NORMATIVE.
- Minimal input: `csvw/m4/ncname.csv` + metadata with `"datatype": "NCName"`.
- Implementations: rdf-tabular 3.3.0 emits `"abc"^^xsd:NCName`, valid; Swirrl csv2rdf 0.7.1 warns "Expected one of float, json, ... [list without NCName]" and emits a plain string; csvw (Python) 4.2.0 reports "Invalid value for property: NCName", `csvwvalidate` FAIL.
- Impact: DIVERGENT-CONSTRUCTED: three different results for one metadata file.

### NDW-53: invalid JSON in Metadata examples
- Source observation: `csvw.md` M6.
- Review: Examples 41 and 44 (`{ "http://www.w3.org/ns/csvw", { "@language": "en" } }`), 45 (missing comma), 48 (trailing comma) confirmed. The `[...]` placeholders of Examples 41-48 are w3c/csvw#855 and #857 (open); the other syntax errors are not reported. CONFIRMED-NARROW (partly known).

### NDW-54: lang "und"
- Source observation: `csvw.md` M7.
- Review: the translator calls it a reading; Metadata §5.7 ("und matches any language") and BCP 47 make "und" an explicit "undetermined" tag. All three tools emit plain `xsd:string` literals for cells of columns with the default lang (outputs of `p1`, `m3`). REFUTED.

### NDW-56: csv2json Example 11
- Source observation: `csvw.md` J1.
- Review: Example 11 uses `"schema:offer"` for the event-to-offer link and for the ticket URL, while the metadata (Example 10) has `"propertyUrl": "schema:offers"` and `schema:url`, and csv2rdf Example 12 uses the right names. CONFIRMED-NARROW (example). Not tested (csv2json of Example 10 needs network access to the example's base).

### NDW-57: INF and NaN in JSON
- Source observation: `csvw.md` J2.
- Review: csv2json §4.5 maps double to JSON number; RFC 8259 has no INF or NaN. The document does not say what to do. CONFIRMED-NARROW.
- Minimal input: `csvw/j2/doubles.csv` with datatype double.
- Implementations: rdf-tabular 3.3.0 tabular-json `"INF"`, `"NaN"`, `"-INF"` as JSON strings and `1.5` as a number; csvw (Python) 4.2.0 the same. Swirrl has no JSON output (its RDF writes `"Infinity"^^xsd:double`, an invalid lexical form, a separate bug). UNIFORM-REPAIR.

### NDW-58: `{"@id": ...}` collapse
- Source observation: `csvw.md` J3.
- Review: the translator calls it a reading; collapsing only single-member `@id` objects is the evident meaning of csv2json §5. REFUTED.

### One-line items
- NDW-4 (`ldp.md` Observation 4): label "isMemmberOfRelation", still in the served file. CONFIRMED-NARROW, not reported.
- NDW-6 (`ldp.md` Observation 6): no default interaction model; the clause says "This specification does not constrain the server's behavior in other cases". REFUTED.
- NDW-12 (`ldp.md` Observation 12): "412 (Condition Failed)"; RFC 7232 says "Precondition Failed". CONFIRMED-NARROW, typo.
- NDW-13 (`ldp.md` Observation 13): §3 status list "8. Security Considerations: non-normative" but Security Considerations is §9 and §8 "Link Relations" has no status. CONFIRMED-NARROW.
- NDW-14 (`ldp.md` Observation 14): "(see section 5.2.1 General)" for properties defined in 5.4.1 and 5.5.1. CONFIRMED-NARROW.
- NDW-16 (`ldp.md` Observation 16): the translator's own modelling note about `constrainedBy`. REFUTED (no defect claimed).
- NDW-22 (`data-cube.md` Observation 6): Example 8 `"30-07-2010"^^xsd:date`. CONFIRMED-NARROW, example typo; not among the three errata typos.
- NDW-23 (`data-cube.md` Observation 7): Examples 11/12 use `eg:dsd-le-slice1` and `eg:dsd-le-slice2`; Examples 11 and 13 put `;` before `[ ... ]`. CONFIRMED-NARROW.
- NDW-31 (`data-cube.md` Observation 15): Example 16 `eg:geoDimension` has no range; it is a fragment. CONFIRMED-NARROW.
- NDW-42 (`csvw.md` C1): "set the list annotation on the cell to true": the model has no such annotation. CONFIRMED-NARROW.
- NDW-46 (`csvw.md` C5): `M/D/YYYY` in the embedded-metadata illustrations (Model §5.4, §8.2.3) is not a §6.4.4 pattern. CONFIRMED-NARROW.
- NDW-48 (`csvw.md` M1): Metadata §4 "MUST create annotated tables based on the algorithm defined here", but §4 defines no algorithm. CONFIRMED-NARROW, editorial.
- NDW-52 (`csvw.md` M5): "a : (U+0040)"; U+0040 is `@`. CONFIRMED-NARROW, typo, not in #838.
- NDW-55 (`csvw.md` R1): "exmple.org" in csv2rdf §7.2. CONFIRMED-NARROW, typo.

## Tools and versions

| Tool | Version | Use | Location |
|---|---|---|---|
| Apache Jena ARQ, `update`, `infer`, `sparql` | 6.3.0 (OpenJDK 21.0.11) | Data Cube ICs, Phase 1, RDFS | `$DATA/semweb-audit-scratch/sparql-query/wild/jena/apache-jena-6.3.0` (reused) |
| Eclipse RDF4J MemoryStore | 5.3.2 | Data Cube ICs | `$DATA/semweb-audit-scratch/newdefects/sparql-query/rdf4j` (reused) |
| rdflib | 7.6.0 | Data Cube ICs, Phase 1 | sparql-query and owl-rdf venvs (reused) |
| pyoxigraph | 0.5.14 | Data Cube ICs | sparql-query venv (reused) |
| owlrl | 7.6.2 | RDFS and OWL RL closure | owl-rdf venv (reused) |
| rdf-tabular (Ruby gem) | 3.3.0 with rdf 3.3.4, Ruby 3.3.8 | CSVW to RDF/JSON, validation | `$DATA/semweb-audit-scratch/newdefects/data-web/gems` |
| Swirrl csv2rdf | 0.7.1 (Linux native release) | CSVW to RDF | `.../newdefects/data-web/csv2rdf` |
| csvw (Python package) | 4.2.0 | CSVW to JSON, validation | `.../newdefects/data-web/venv` |
| W3C LDP test suite sources | master, read only | intended reading of 5.4.3.1 and Prefer usage | https://github.com/w3c/ldp-testsuite |

Runners: copies of the sparql-query group's runners in `semweb_ext/newdefects/data-web/runners/`. Every command is in `COMMANDS.md`.

## Not done

- **No LDP server was run.** Trellis publishes no standalone jar (0.19.0 needs a Quarkus build), the root disk had 2.5 GB free so no Docker image was pulled, and no other Direct/Indirect-container server was installable quickly. The LDP impacts (NDW-3, 7, 8, 9, 11) are NOT-TESTED; a later pass should run Trellis or Fedora on 127.0.0.1 with the LDP test suite and the cases of Observations 7, 8, 9, 11.
- Comunica was not run on the Data Cube queries (the installed Comunica 5 needs Node 22; Node 20.19.2 is installed).
- No published Data Cube was validated; running IC-12 (custom-datatype codes), IC-17 and IC-20 on a real multi-measure or multi-hierarchy cube (for example from the UK ONS or Eurostat linked data) would decide whether NDW-21, 27, 28 reach WRONG-OR-DIVERGENT-REAL.
- No published CSV with an empty header cell was run through rdf-tabular (NDW-37), and the CSVW test suite itself was not run on the three tools.
- NDW-20 (IC-0), NDW-17, NDW-47 and the csv2json worked example (NDW-56) were not tested.
- No Lean file was compiled; the cited theorems were read, not re-checked.
