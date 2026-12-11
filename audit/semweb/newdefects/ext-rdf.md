# RDF 1.1 Concepts, RDF 1.1 Semantics, RDF 1.2 (Concepts, Semantics, Interoperability), Turtle family, RDFC-1.0: audit of the observations added by the December 2026 extension

Report ext-rdf, ids XRDF-n. Scope: the observations added or materially rewritten between commits
`4147eed` and `ebb49b9` in `audit/semweb/coverage/{rdf-concepts,rdf-semantics,rdf12,turtle-family,rdfc10}.md`
(all five are OLD files), plus new claims added to earlier observations. Earlier reports:
`audit/semweb/newdefects/rdf-core.md` (NRDF-n) and `rdf-syntax.md` (NSYN-n); their entries are not repeated.
Inputs, scripts and raw outputs: `semweb_ext/newdefects/ext-rdf/` (commands in `COMMANDS.md`). All runs 2026-12-11.

## Summary

24 observations in scope (XRDF-1 to XRDF-24).

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 2 | XRDF-9 (RDF 1.2: 1.1 data not always valid 1.2-basic data), XRDF-19 (UTF-8 byte order mark) |
| CONFIRMED-NARROW | 7 | XRDF-2, 10, 13, 15, 18, 21, 24 |
| KNOWN | 9 | XRDF-1, 3, 11, 12, 14, 16, 17, 20, 23 |
| ALREADY AUDITED | 2 | XRDF-4, 6 |
| REFUTED | 4 | XRDF-5, 7, 8, 22 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 1 | XRDF-19 (BOM; user reports in Comunica, rdflib, N3.js) |
| DIVERGENT-CONSTRUCTED | 5 | XRDF-9, 13, 20, 21, 23 |
| UNIFORM-REPAIR | 1 | XRDF-11 (as measured in NSYN-1) |
| FOLLOWS-TEXT | 3 | XRDF-1, 14, 22 |
| NO-EFFECT | 2 | XRDF-3, 18 |
| NOT-TESTED | 7 | XRDF-2, 10, 12, 15, 16, 17, 24 |
| n/a | 5 | XRDF-4, 5, 6, 7, 8 |

Results that matter most:

1. **Byte order mark (Turtle family, XRDF-19).** None of the four 2014 documents says what to do with a UTF-8
   byte order mark, and RFC 3629, to which they delegate the encoding, lets a receiver treat it either as a
   signature (strip it) or as a character (which the grammars then reject); it asks protocols that are always
   UTF-8 to forbid the signature, which these documents do not do. The six parsers split exactly along the two
   readings: on a BOM-prefixed N-Triples file Jena 6.3.0 and 5.2.0, RDF4J Rio 5.1.4 and N3.js 2.13.12 accept,
   rdflib 7.2.1, pyoxigraph 0.5.14 and rapper 2.0.16 reject (rdflib accepts the same BOM in Turtle). Real users
   hit it (Comunica issue 778 on a published Turtle catalogue; rdflib issue 146; N3.js issue 242 / PR 258).
   The RDF 1.2 drafts of 11-26 November 2026 are still silent.
2. **RDF 1.2 Concepts 2.1 (XRDF-9).** "Data conforming to version "1.1" is valid as data with version
   "1.2-basic"" is false for an RDF 1.1 literal typed `rdf:dirLangString` (legal in 1.1, where that IRI means
   nothing; ill-formed in 1.2). RDF 1.2-aware parsers reject such 1.1 data (pyoxigraph 0.5.14, N3.js 2.13.12),
   Jena 6.3.0 warns, rdflib, RDF4J, Jena 5.2.0 and rapper accept. Narrow input, but a false normative sentence.
3. **RDFC-1.0 inputs and the URGNA2012 appendix (XRDF-20, 21).** Canonicalisers disagree on valid or borderline
   N-Quads input: rdf-canonize 5.0.0 rejects every comment (even after a statement), PyLD 3.3.0 rejects
   end-of-line comments, the other three accept; on `"\uD800"` five tools give five behaviours (two errors,
   U+FFFD, `?`, a literal backslash). The URGNA2012 graph-name bullet is read three ways (PyLD: always `_:g`;
   Ruby rdf-normalize: never `_:g`; the Lean translation: `_:g` except for the reference node), and PyLD and
   Ruby label a two-node dataset differently (informative appendix, light deployment).

Everything else is editorial, already known (often already fixed in the RDF 1.2 drafts: XRDF-1, 3, 14, 16,
17), or refuted.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| XRDF-1 | RDF 1.1 Concepts §1.4 (informative) | "these abbreviations are not valid IRIs", yet `rdf:XMLLiteral` matches the RFC 3987 grammar | KNOWN (informative) | raised in w3c/rdf-concepts PR 194 review (2025); reworded in RDF 1.2 Concepts | FOLLOWS-TEXT (RFC 3987 grammar): all 7 parser builds accept `<rdf:type>` |
| XRDF-2 | RDF 1.1 Semantics App. A (informative) | first incompleteness example is a witness only if rdfD1 mints a fresh blank node per application | CONFIRMED-NARROW | RDF 2004 rule lg allocated one blank node per literal; NRDF-10 (same root); same example in RDF 1.2 CRD | NOT-TESTED (no implementation of the Appendix A procedure) |
| XRDF-3 | RDF 1.1 Semantics App. A (informative) | "closure ... will contain all RDF(S) tautologies" false (`_:x rdf:type rdf:langString`) | KNOWN | RS-2 / w3c/rdf-semantics#44; rdfD1a added in RDF 1.2 (change log G.2) | NO-EFFECT (no reasoner derives it; Jena 6.3.0, owlrl 7.6.2) |
| XRDF-4 | RDF 1.1 Semantics App. C | lean-lemma proof gap; closed for finite graphs | ALREADY AUDITED | `audit/semweb/rdf-semantics.md` "Not covered" | n/a |
| XRDF-5 | [RDF-PLAIN-LITERAL] §3 | "arbitrary (possibly empty) string" vs XML characters; split at last `@` | REFUTED | PlainLiteral §2 defines string over XML Char; tags contain no `@` | n/a |
| XRDF-6 | RDF 1.2 Semantics §9 | rdfs-valid table lists XMLLiteral/HTML classes; omits rdf:JSON | ALREADY AUDITED | NRDF-1 | n/a |
| XRDF-7 | RDF 1.2 Semantics App. B (Obs. 2, addition) | new satisfiability model does not cover generalized graphs | REFUTED | the proof claims "every RDF graph"; the fix itself is verified in the 10 Dec 2026 CRD | n/a |
| XRDF-8 | RDF 1.2 Concepts App. B (Obs. 9, addition) | "produces a new graph which entails the original one" false for generalized graphs | REFUTED | the sentence is about "an RDF graph"; Semantics part is NRDF-20 | n/a |
| XRDF-9 | RDF 1.2 Concepts §2.1 | 1.1 data `"x"^^rdf:dirLangString` is not valid 1.2-basic data | CONFIRMED-NORMATIVE | sentence added by w3c/rdf-concepts PR 261 (Jan 2026); no issue found | DIVERGENT-CONSTRUCTED (pyoxigraph, N3.js reject; Jena 6.3.0 warns; others accept) |
| XRDF-10 | RDF 1.2 Concepts §2.1 | "same semantics under RDF 1.1 and 1.2" false for 1.1 data using `rdf:reifies` | CONFIRMED-NARROW | PR 261; no issue found | NOT-TESTED (no tested reasoner implements the 1.2 RDFS axioms) |
| XRDF-11 | N-Triples 1.1 (NT-1, addition) | literal grammar also rejects positive test `nt-syntax-subm-01` | KNOWN | erratum 24, NSYN-1 | UNIFORM-REPAIR (NSYN-1) |
| XRDF-12 | RDF 1.2 Interoperability (Note draft) §3.2-3.4 | "the same blank node" without antecedent; decoding algorithm unwritten; cycles | KNOWN | "Issue 2: Write this algorithm" in the note itself | NOT-TESTED (no implementation of basic decoding) |
| XRDF-13 | N-Triples 1.1 §6.1 (NT-2) | text/plain requires escaping all non-ASCII, but blank-node labels have no escape | CONFIRMED-NARROW | not in errata; unchanged in RDF 1.2 WD; no issue found | DIVERGENT-CONSTRUCTED (rapper escapes literals, writes `_:é` raw; Jena relabels) |
| XRDF-14 | N-Triples/N-Quads 1.1 App. B (NT-3) | registration says `\u` digits are `[0-9A-F]`, grammar allows `a-f` | KNOWN | w3c/rdf-n-triples PR 122 (merged 22 Nov 2026), fixed in RDF 1.2 WD | FOLLOWS-TEXT (grammar): all parsers accept lower case |
| XRDF-15 | N-Quads 1.1 §5.1, §3 (NQ-1) | "datatype IRI of iri" (no `iri` production); "serialized RDF graph" | CONFIRMED-NARROW (editorial) | "graph" fixed in RDF 1.2 N-Quads; "of iri" still in RDF 1.2 N-Quads and N-Triples WDs | NOT-TESTED (editorial) |
| XRDF-16 | Turtle 1.1 App. A.1 (TTL-9) | `]]>` escape printed as `\u005d\u0054\u003e` ("]T>") | KNOWN (typo) | w3c/rdf-turtle#129, fixed in RDF 1.2 WD | NOT-TESTED (typo) |
| XRDF-17 | Turtle 1.1 §5.1 vs App. B (TTL-10) | charset "required" always vs only for non-ASCII | KNOWN | w3c/rdf-turtle#146 (charset wording removed in RDF 1.2) | NOT-TESTED (HTTP level) |
| XRDF-18 | RDFC-1.0 Example 9 (Obs. 8, addition) | narration announces e0 then e2, tables show e2 then e0 | CONFIRMED-NARROW (editorial) | extends NSYN-19; still in the editor's draft of 11 Dec 2026 | NO-EFFECT |
| XRDF-19 | N-Triples, N-Quads, Turtle, TriG 1.1 (TTL-11) | a UTF-8 BOM is neither allowed nor forbidden; grammar rejects U+FEFF | CONFIRMED-NORMATIVE | not in errata, not in RDF 1.2 WDs, no W3C issue found | WRONG-OR-DIVERGENT-REAL (3 accept / 3 reject; Comunica#778, rdflib#146, N3.js#242) |
| XRDF-20 | RDFC-1.0 step 1 / N-Quads (Obs. 10) | comment/blank lines and surrogate UCHAR values in the input | KNOWN | erratum 24 (NSYN-1), NSYN-7 | DIVERGENT-CONSTRUCTED (canonicalisers: comments and `\uD800`) |
| XRDF-21 | RDFC-1.0 App. C (informative) (Obs. 11) | URGNA2012 `g` for the reference node in graph-name position | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED (PyLD vs Ruby rdf-normalize) |
| XRDF-22 | RDFC-1.0 App. A vs Canonical N-Triples (Obs. 12) | ECHAR/UCHAR rules of App. A vs "only ... U+0022, U+005C, U+000A, U+000D" | REFUTED | "updates and extends" settles precedence; w3c/rdf-canon PR 167 | FOLLOWS-TEXT (App. A): 4 implementations agree |
| XRDF-23 | Turtle/TriG 1.1 (TTL-5, addition) | W3C suites hold approved negative tests for bad escapes the text allows | KNOWN | NSYN-7; tests `turtle-syntax-bad-uri-escape-01..03`, `-bad-numeric-escape-01..10` | DIVERGENT-CONSTRUCTED (NSYN-7; and canonicalisers, XRDF-20) |
| XRDF-24 | RDFC-1.0 App. B (informative), table row "cannot be transcribed" | "some control characters were previously represented without escaping" names none | CONFIRMED-NARROW | content recoverable from w3c/rdf-canon #165, #166, PR 167 | NOT-TESTED (PyLD's URDNA2015 cannot read raw control characters) |

## Details

### XRDF-1: "these abbreviations are not valid IRIs"
- Source observation: rdf-concepts.md, Observation 12.
- Spec text: "Note however that these abbreviations are not valid IRIs, and must not be used in contexts where
  IRIs are expected." (RDF 1.1 Concepts §1.4, non-normative section, https://www.w3.org/TR/rdf11-concepts/#vocabularies)
- Review: true that `rdf:XMLLiteral` matches RFC 3987 `IRI` (scheme `rdf`, `ipath-rootless`); the note is
  informative and its intent (the string is not the namespace IRI) is clear. RDF 1.2 Concepts (CRD 16 Nov 2026)
  now says "such abbreviations are not meant to be processed directly as IRIs, and are not to be used in
  syntactic contexts where IRIs are expected". KNOWN: in the review of w3c/rdf-concepts PR 194 (merged
  17 Jul 2025) P.-A. Champin wrote "the statement is, arguably, inaccurate: `rdf:type` or `xsd:string` satisfy
  the IRI grammar", and the wording was changed for that reason.
- Lean: `abbreviations_match_IRI_grammar` (`isIri3987 "rdf:XMLLiteral" = true ∧ isIri3987 "xsd:string" = true`):
  faithful.
- Prior knowledge: https://github.com/w3c/rdf-concepts/pull/194 (review thread).
- Minimal input: `inputs/c12_prefixed_as_iri.nt` (`<http://ex.org/s> <rdf:type> <xsd:string> .`).
- Implementations (`out/nt_readers.txt`): rdflib 7.2.1, pyoxigraph 0.5.14, N3.js 2.13.12, RDF4J Rio 5.1.4,
  Jena riot 6.3.0 and 5.2.0, rapper 2.0.16: all accept and keep `<rdf:type>` as an IRI.
- Field evidence: none sought beyond the PR.
- Impact: FOLLOWS-TEXT (the grammar); the "danger" the note describes is real (nothing rejects such data), the
  sentence's claim is not.

### XRDF-2: first Appendix A incompleteness example depends on rdfD1's blank-node allocation
- Source observation: rdf-semantics.md, O16.
- Spec text: "It is not, however, complete: there are cases of S entailing E which are not detectable by this
  process. Examples include: ex:a ex:p "string"^^xsd:string . ex:b ex:q "string"^^xsd:string . [RDF entails]
  ex:a ex:p _:b . ex:b ex:q _:b . _:b rdf:type xsd:string ." (RDF 1.1 Semantics App. A, non-normative,
  https://www.w3.org/TR/rdf11-mt/#entailment-rules-informative)
- Review: checked. The procedure applies the 8.1.1 pattern rdfD1 ("xxx aaa _:nnn . _:nnn rdf:type ddd .") as
  a rule. If `_:nnn` is one node per literal, both triples share it and E maps in; if fresh per application,
  it does not. The 1.1 text never says which; the 2004 Recommendation's rule lg said "_:nnn identifies a blank
  node allocated to the literal lll by this rule", under which the example is found
  (https://www.w3.org/TR/2004/REC-rdf-mt-20040210/, §7.1). Appendix A's own later remark ("the introduced
  blank node can be used as a substitute for the literal") points to per-literal. So the example is a witness
  only under one of two readings. The incompleteness claim itself stands (the RDFS example is missed under both).
  Note: NRDF-10 says Appendix A says "allocated to the literal"; that phrase is not in the 1.1 text (saved copy
  checked), only in the 2004 text. Same example and same rdfD1 wording in the RDF 1.2 CRD of 10 Dec 2026.
  CONFIRMED-NARROW (informative).
- Lean: `legal_example1_accepted (bn : Literal → Nat)` (per-literal allocation finds it) and
  `legal_procedure_incomplete` (second example missed for every allocation): faithful to the two readings.
- Prior knowledge: no issue found (w3c/rdf-semantics searched for rdfD1 / incompleteness).
- Minimal input: none; Impact: NOT-TESTED, no implementation of the Appendix A procedure with rdfD1 as a rule.

### XRDF-3: "all RDF(S) tautologies" sentence
- Source observation: rdf-semantics.md, O17.
- Spec text: "Every RDF(S) closure, even starting with the empty graph, will contain all RDF(S) tautologies
  which can be expressed using the vocabulary of the original graph plus the RDF and RDFS vocabularies."
  (RDF 1.1 Semantics App. A, non-normative)
- Review: `_:x rdf:type rdf:langString` is RDF-valid (§8 type condition, non-empty value space) and not in the
  closure of the empty graph: correct, and the same witness as RS-2. RDF 1.2 adds rdfD1a ("for ddd in D with
  non-empty value space: _:nnn rdf:type ddd") to the closure, and its change log G.2 says "This rule should
  have been included in RDF 1.1". KNOWN through RS-2's issue; fixed in 1.2 for this witness.
- Lean: `tautologyClaim_fails` with "contain" read as "simply entails": faithful (the most favourable reading).
- Prior knowledge: https://github.com/w3c/rdf-semantics/issues/44; RDF 1.2 Semantics G.2
  (https://www.w3.org/TR/rdf12-semantics/).
- Minimal input: `inputs/o17_empty.ttl`, `inputs/o17_ask.rq`.
- Implementations (`out/o17_jena630.txt`, `out/o17_py.txt`): Jena 6.3.0 RDFS (full, default, simple), owlrl
  7.6.2 (RDFS and OWL RL, axiomatic triples on): `_:x rdf:type rdf:langString` and `xsd:string` both false.
- Impact: NO-EFFECT; no reasoner derives such tautologies, as RS-2 already found.

### XRDF-4: lean lemma proof gap — ALREADY AUDITED
- Source observation: rdf-semantics.md, O18. Listed in `audit/semweb/rdf-semantics.md` "Not covered" (same gap,
  same finite-graph argument). `lean_proper_instance_finite` proves the finite case. No further work.

### XRDF-5: rdf:PlainLiteral "arbitrary string" — REFUTED
- Source observation: rdf-semantics.md, O19.
- Spec text: "where "abc" is an arbitrary (possibly empty) string" (rdf:PlainLiteral §3,
  https://www.w3.org/TR/rdf-plain-literal/), and §2: "A character ... MUST match the Char production from XML
  ... A string is a finite sequence of zero or more characters."
- Review: §2 already restricts strings to XML characters, so "arbitrary string" means an XML-character string
  and agrees with xsd:string. The split at the last `@` is forced (a language tag contains no `@`) and the
  table shows it. Nothing to repair. The translator's choice is the text's meaning.

### XRDF-6: rdfs-valid table in RDF 1.2 — ALREADY AUDITED
- Source observation: rdf12.md, Observation 16. Same as NRDF-1 (confirmed normative, UNIFORM-REPAIR). The added
  remark that rdf:JSON is absent from the table is not a defect (no condition makes it a class). No further work.

### XRDF-7: new Appendix B model and generalized graphs (Obs. 2 addition) — REFUTED
- Source observation: rdf12.md, Observation 2 (completion-pass addition: "generalized graphs with a non-IRI
  predicate are not covered by the text").
- Spec text: "IEXT(x)= IR x IR ... This interpretation satisfies every RDF graph. QED." (RDF 1.2 Semantics
  App. B, CRD 10 Dec 2026, https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/). Verified in the saved
  copy that the fix of NRDF-16 is present.
- Review: the proof claims RDF graphs only; generalized graphs are outside what it asserts. Not a defect.

### XRDF-8: Skolemization entailment in Concepts App. B (Obs. 9 addition) — REFUTED
- Source observation: rdf12.md, Observation 9 (addition: `skolem_entails_fails_generalized` for Concepts B).
- Spec text: "systems MAY systematically replace some or all of the blank nodes in an RDF graph with IRIs ...
  This transformation produces a new graph which entails the original one" (RDF 1.2 Concepts App. B).
- Review: the sentence is about RDF graphs, where no blank node is a predicate; the counterexample needs a
  generalized graph. The Semantics side is NRDF-20 (confirmed narrow, earlier). No new defect.

### XRDF-9: 1.1 data is not always valid "1.2-basic" data
- Source observation: rdf12.md, Observation 14.
- Spec text: "Data conforming to version "1.1" is valid as data with version "1.2-basic"" (RDF 1.2 Concepts
  §2.1, normative section, CRD 16 Nov 2026, https://www.w3.org/TR/rdf12-concepts/#version-labels) and §3.4:
  "If and only if the datatype IRI is ...#langString or ...#dirLangString, there is a non-empty language tag".
- Review: in RDF 1.1 any IRI may be a datatype IRI and `rdf:dirLangString` is not defined (RDF 1.1 Concepts
  reserves no rdf-namespace IRIs), so `"x"^^rdf:dirLangString` is a well-formed 1.1 literal; in 1.2 it is not
  a well-formed literal. The claim is a precise syntactic statement and it is false for this input. The
  example is contrived, but the brief's criterion (normative claim false, observable consequence) is met;
  the consequence is observed below. The WG added the sentence in PR 261 (Jan 2026) discussing upward
  compatibility only; no issue mentions this case.
- Lean: `v11_not_v12basic` (valid as v11, not as v12basic): faithful to §2.1 and §3.4.
- Prior knowledge: https://github.com/w3c/rdf-concepts/pull/261; searched w3c/rdf-concepts for
  dirLangString/1.1/1.2-basic: nothing else.
- Minimal input: `inputs/r14_dirlang_no_tag.nt`, `inputs/r14_dirlang_no_tag.ttl`.
- Implementations (`out/nt_readers.txt`, `out/ttl_nq_readers.txt`):

  | Tool | Version | Result |
  |---|---|---|
  | pyoxigraph | 0.5.14 | error "datatype of a literal without a base direction must not be rdf:dirLangString" |
  | N3.js | 2.13.12 | error "illegal (directional) languaged-tagged string with explicit datatype" |
  | Jena riot | 6.3.0 | accepts with WARN "has datatype ...dirLangString but no language tag" |
  | Jena riot | 5.2.0 | accepts silently |
  | RDF4J Rio | 5.1.4 | accepts |
  | rdflib | 7.2.1 | accepts |
  | rapper | 2.0.16 | accepts |
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. Affects only 1.1 data that uses `rdf:dirLangString` as a plain datatype IRI;
  1.2 parsers reject it although §2.1 promises it is valid.

### XRDF-10: "same semantics" of 1.1 data
- Source observation: rdf12.md, Observation 15.
- Spec text: "Data conforming to version "1.1" has the same semantics under RDF 1.1 Semantics and under RDF 1.2
  Semantics." (RDF 1.2 Concepts §2.1)
- Review: confirmed with a sharper witness than the translator's empty graph: `ex:a rdf:reifies ex:b .` is valid
  1.1 data; under RDF 1.2 RDFS it entails `ex:b rdf:type rdfs:Proposition` (range axiom of rdf:reifies), under
  RDF 1.1 RDFS it does not. The empty-graph witness (`rdf:reifies rdf:type rdf:Property` from the RDF 1.2
  axioms) also holds. But "semantics" is not defined, a reading "same truth conditions for data that uses only
  1.1 vocabulary" is what the WG evidently meant (PR 261), and data using `rdf:reifies` in 1.1 is unlikely.
  Strictly: CONFIRMED-NARROW (wording), weaker than XRDF-9 because the claim is not precise.
- Lean: `rdf_reifies_from_empty` covers the 1.2 half only, as the coverage file says.
- Minimal input: `inputs/r15_reifies.ttl`, `inputs/r15_ask.rq`.
- Implementations (`out/r15_jena630.txt`, `out/r15_py.txt`): Jena 6.3.0 RDFS and owlrl 7.6.2 derive neither
  `ex:b rdf:type rdfs:Proposition` nor `rdf:reifies rdfs:range rdfs:Proposition`; they implement RDF 1.1 RDFS.
- Impact: NOT-TESTED (no tested reasoner implements the RDF 1.2 RDFS axioms, so the difference cannot show).

### XRDF-11: nt-syntax-subm-01 and the literal N-Triples grammar
- Source observation: turtle-family.md, NT-1 (completion-pass addition).
- Review: `nt-syntax-subm-01.nt` (approved positive test) opens with twelve consecutive comment lines; under
  `triple? (EOL triple)* EOL?` with comments as white space these give adjacent EOLs, so the literal grammar
  rejects it. True; an extra witness for erratum 24. KNOWN; impact as measured in NSYN-1 (UNIFORM-REPAIR).

### XRDF-12: RDF 1.2 Interoperability basic decoding
- Source observation: rdf12.md, Observation 17.
- Spec text: "where b is the same blank node" (§3.2) vs "where b is a blank node" (§3.3); "Issue 2 / Write this
  algorithm" (§3.4.3) (Group Note Draft 23 Jul 2026, https://www.w3.org/TR/rdf12-interop/; live copy checked
  11 Dec 2026, same).
- Review: the non-normative draft itself flags the decoding algorithm as unwritten; the cycle case and the
  dangling "the same" follow from that. KNOWN (self-declared). No issue in w3c/rdf-interop on cycles.
- Impact: NOT-TESTED (no implementation of basic decoding found among the tools).

### XRDF-13: text/plain N-Triples and non-ASCII blank-node labels
- Source observation: turtle-family.md, NT-2.
- Spec text: "N-Triples may also be provided as text/plain. When used in this way N-Triples MUST use the escaped
  form of any character outside US-ASCII." (N-Triples 1.1 §6.1; same sentence in the RDF 1.2 WD of
  22 Nov 2026, which adds "the document is not an N-Triples document"). BLANK_NODE_LABEL admits PN_CHARS_BASE
  and has no UCHAR.
- Review: correct; a writer can comply only by relabelling blank nodes, which keeps the graph. The requirement
  concerns a secondary media type and is satisfiable for every graph, so CONFIRMED-NARROW. The clash came in
  with RDF 1.1 (2004 N-Triples had ASCII-only labels).
- Lean: `text_plain_blank_label_impossible` (escaping `_:é ...` leaves the language): faithful for a fixed
  document.
- Minimal input: `inputs/nt2_nonascii_bnode.nt`.
- Implementations (`out/nt_readers.txt`): rapper 2.0.16 writes literals ASCII-escaped (`"\u00E9\u00E9"` for
  XRDF-14's input) but writes the label raw: `_:é <http://ex.org/p> "x" .` (non-ASCII output). Jena 6.3.0/5.2.0
  relabel to ASCII. N3.js and pyoxigraph read it. Side finding: rdflib 7.2.1 ("Invalid line") and RDF4J Rio
  5.1.4 ("Expected a letter or number or underscore, found: é") reject this valid N-Triples 1.1 line.
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED (writers differ in whether output is ASCII-only).

### XRDF-14: hex digits in the N-Triples/N-Quads registrations
- Source observation: turtle-family.md, NT-3. KNOWN: w3c/rdf-n-triples PR 122 "Match the N-Triples media
  registration escape summary to the grammar" (merged 22 Nov 2026,
  https://github.com/w3c/rdf-n-triples/pull/122); the RDF 1.2 WDs now say `[0-9A-Fa-f]`.
- Implementations (`inputs/nt3_lower_hex.nt`, `out/nt_readers.txt`): all seven parser builds accept `\u00e9`.
  FOLLOWS-TEXT (grammar).

### XRDF-15: N-Quads "datatype IRI of iri", "serialized RDF graph"
- Source observation: turtle-family.md, NQ-1. Confirmed in the saved text (§5.1, §3). The RDF 1.2 N-Quads WD
  (20 Nov 2026) says "serialized RDF dataset" but still "a datatype IRI of iri", with no `iri` production (its
  grammar uses IRIREF); RDF 1.2 N-Triples has the same "of iri". CONFIRMED-NARROW (editorial); NOT-TESTED.

### XRDF-16: Turtle `]]>` escape — KNOWN (typo)
- Source observation: turtle-family.md, TTL-9. Saved and live 1.1 text print `\u005d\u0054\u003e`; reported in
  https://github.com/w3c/rdf-turtle/issues/129, fixed (`\u005D\u005D\u003E`) in the RDF 1.2 Turtle WD.

### XRDF-17: Turtle charset rules
- Source observation: turtle-family.md, TTL-10.
- Review: the two sentences do disagree for ASCII content without a charset parameter. KNOWN in effect:
  https://github.com/w3c/rdf-turtle/issues/146 (closed 22 May 2026) asked to drop the charset parameter; the
  RDF 1.2 Turtle WD (11 Nov 2026) no longer mentions charset. Lean `charset_rules_differ` faithful.
  NOT-TESTED (HTTP header handling, not parser behaviour).

### XRDF-18: RDFC-1.0 Example 9 narration swap
- Source observation: rdfc10.md, Observation 8 (completion-pass addition).
- Review: confirmed in the saved Recommendation text: the first call is announced "for ... blank node e0" but
  Tables 21-24 show e3 related and "Result for e2" with issuer {e2: b0, e3: b1}; the second is announced for e2
  and captioned "Result for e0". Also present in the editor's draft fetched 11 Dec 2026
  (https://w3c.github.io/rdf-canon/spec/). Editorial, extends NSYN-19. NO-EFFECT (implementations do not read
  examples; NSYN-19 found all canonicalisers correct).

### XRDF-19: UTF-8 byte order mark
- Source observation: turtle-family.md, TTL-11.
- Spec text: "The content encoding of Turtle content is always UTF-8" (Turtle 1.1 §5.1; analogous sentences in
  N-Triples §6, N-Quads §3.1, TriG §3.1, https://www.w3.org/TR/turtle/); the grammars have no production for
  U+FEFF. RFC 3629 §6: "U+FEFF in the first position of a stream MAY be interpreted as a zero-width
  non-breaking space, and is not always a signature" and "A protocol SHOULD forbid use of U+FEFF as a signature
  for those textual protocol elements that the protocol mandates to be always UTF-8".
- Review: tried to refute: one could say the grammar settles it (U+FEFF is not white space, so reject). But the
  documents delegate decoding to RFC 3629, which leaves it to the protocol whether an initial U+FEFF is a
  signature (stripped before the grammar applies) or a character, and asks protocols like this one to forbid
  the signature, which none of the four documents does. A parser that strips the signature during UTF-8
  decoding and one that passes it to the grammar both follow the text, and they accept/reject the same bytes.
  None of the four documents, their errata, nor the RDF 1.2 WDs (Turtle 11 Nov, N-Triples 22 Nov, N-Quads
  20 Nov, TriG 26 Nov 2026) mention a BOM; the W3C test suites contain no file with a BOM (checked). Verdict
  CONFIRMED-NORMATIVE (two conformant readings, different results, real data affected). The weaker reading of
  this (an omission with a grammar-decided answer) is possible; the user reports below are why I did not take it.
- Lean: `bom_not_whitespace` (the BOM-prefixed byte string fails, the same without BOM parses): faithful to the
  "character" reading.
- Prior knowledge: errata page https://www.w3.org/2001/sw/wiki/RDF1.1_Errata (saved copy, no BOM entry);
  GitHub search of w3c/rdf-turtle, rdf-n-triples, rdf-tests for BOM / byte order mark: nothing relevant.
- Minimal input: `inputs/ttl11_bom.nt`, `inputs/ttl11_bom.ttl`, `inputs/ttl11_bom.nq`.
- Implementations (`out/nt_readers.txt`, `out/ttl_nq_readers.txt`):

  | Tool | Version | N-Triples | Turtle | N-Quads |
  |---|---|---|---|---|
  | Jena riot | 6.3.0, 5.2.0 | accept | accept | accept |
  | RDF4J Rio | 5.1.4 | accept | accept | not run |
  | N3.js | 2.13.12 | accept | accept | accept |
  | rdflib | 7.2.1 | reject ("Invalid line") | accept | reject |
  | pyoxigraph | 0.5.14 | reject | reject | reject |
  | rapper | 2.0.16 | reject | reject | reject |
- Field evidence: Comunica issue 778, a published Turtle catalogue (a `catalog.ttl` served over HTTP)
  failing with `Unexpected "" on line 1` (https://github.com/comunica/comunica/issues/778); this led to N3.js
  issue 242 and PR 258 "Lexer should ignore byte order mark" (merged 22 Jul 2021,
  https://github.com/rdfjs/N3.js/pull/258); rdflib issue 146 "Turtle Files with a UTF-8 BOM fail to parse"
  (2011, https://github.com/RDFLib/rdflib/issues/146), fixed for Turtle, while its N-Triples/N-Quads parsers
  still reject (this run).
- Impact: WRONG-OR-DIVERGENT-REAL. Anyone exchanging RDF files saved by Windows tools; the same file loads in
  Jena/RDF4J/N3.js and fails in rdflib (N-Triples), Oxigraph and Raptor.

### XRDF-20: RDFC-1.0 step 1, N-Quads line structure and surrogate escapes
- Source observation: rdfc10.md, Observation 10.
- Review: both halves are the Turtle-family gaps already known (erratum 24, NSYN-1; NSYN-7); the observation
  says so. KNOWN. New here is the effect on canonicalisers, where it changes signed output.
- Minimal inputs: `inputs/c10_comment_lines.nq`, `c10_comment_between.nq`, `c10_eol_comment.nq`,
  `c10_blank_line.nq`, `c10_lone_surrogate.nq`.
- Implementations (`out/canon/c10_*`):

  | Tool | Version | comment line between quads | comment after a quad | blank line | `"\uD800"` |
  |---|---|---|---|---|---|
  | pyoxigraph | 0.5.14 | ok | ok | ok | error |
  | Ruby rdf-normalize | 0.7.0 | ok | ok | ok | error |
  | Titanium RDFC | 4.1.1 | ok | ok | ok | writes `"?"` |
  | rdf-canonize | 5.0.0 | error | error | ok | writes U+FFFD raw |
  | PyLD (URDNA2015) | 3.3.0 | ok | error | ok | writes `"\\uD800"` (backslash kept) |
  A comment after a statement is valid under every reading of the 1.1 grammar, so the rdf-canonize and PyLD
  errors there are implementation bugs, not readings.
- Impact: DIVERGENT-CONSTRUCTED. Anyone canonicalising (e.g. for Verifiable Credentials) N-Quads that carry
  comments or lone-surrogate escapes gets an error or a different canonical text depending on the library.

### XRDF-21: URGNA2012 graph-name bullet and the reference node
- Source observation: rdfc10.md, Observation 11.
- Spec text: "In 4.6 Hash First Degree Quads, if any blank node was used in the graph name position in the quad,
  then the value was serialized using the special blank node identifier, g, instead of z." (RDFC-1.0 App. C,
  non-normative, https://www.w3.org/TR/rdf-canon/#urgna2012), and in the same appendix: "Since URGNA2012 only
  canonicalized graphs, not datasets, there was no use of the graph name position."
- Review: "any blank node ... instead of z" admits "every graph-name blank node becomes g" and "only those that
  would have been z". The appendix also contradicts itself (graph-name handling for an algorithm said to
  canonicalize only graphs). Informative, light deployment. CONFIRMED-NARROW.
- Lean: `urgna_first_degree_graph` fixes the "keep a" reading; faithful as one choice.
- Minimal input: `inputs/c11_urgna_graphname.nq` (`<s> <p> <o> _:x .` and `_:y <p> "v18" .`; literal chosen so
  that the hash order flips between readings; SHA-1 values in the output file).
- Implementations (`out/c11_urgna.txt`):

  | Tool | Version | Reading | Label of `_:x` |
  |---|---|---|---|
  | PyLD URGNA2012 | 3.3.0 | every graph-name blank node is `_:g` (code: `if key == 'name': '_:g'`) | `_:c14n1` |
  | Ruby rdf-normalize `:urgna2012` | 0.7.0 | no `g` at all (`_:a`/`_:z` as in RDFC-1.0) | `_:c14n0` |
  | Lean translation | — | `g` except the reference node | `_:c14n0` (hand-computed) |
- Field evidence: none found (rdf-canon issues on URGNA2012 are renames and typos).
- Impact: DIVERGENT-CONSTRUCTED. Only legacy URGNA2012 users with blank graph names.

### XRDF-22: Appendix A against Canonical N-Triples — REFUTED
- Source observation: rdfc10.md, Observation 12.
- Review: Appendix A says it "updates and extends" Canonical N-Triples; a later rule that updates an earlier one
  takes precedence, and the observation itself calls it "not a contradiction". The ECHAR/UCHAR rules were made
  deliberately (w3c/rdf-canon PR 167, fixing #165 and #166, https://github.com/w3c/rdf-canon/pull/167).
- Minimal input: `inputs/c12_control_raw.nq` (raw BS, HT, FF, U+0001, U+007F, U+001F).
- Implementations (`out/canon/c12_control_raw.*`): pyoxigraph 0.5.14, rdf-canonize 5.0.0, Ruby rdf-normalize
  0.7.0, Titanium 4.1.1 all write `\b \t \f \u0001 \u007F \u001F` (Appendix A). PyLD 3.3.0 refuses the input.
- Impact: FOLLOWS-TEXT (Appendix A).

### XRDF-23: W3C tests for escapes the 1.1 text allows
- Source observation: turtle-family.md, TTL-5 (completion-pass addition).
- Review: confirmed in the downloaded suite (rdf-tests, fetched 11 Dec 2026): `turtle-syntax-bad-uri-escape-01..03`
  (`\u0020`, `\u003C`, `\u003E` in an IRI) and `turtle-syntax-bad-numeric-escape-01..10` (`\ud800` and others)
  are `rdft:TestTurtleNegativeSyntax`, `rdft:approval rdft:Approved`; the 1.1 grammar admits those strings, so
  the suite decides what the text leaves open. KNOWN through NSYN-7 (which measured surrogate divergence among
  parsers); XRDF-20 adds the canonicaliser divergence. DIVERGENT-CONSTRUCTED.

### XRDF-24: Appendix B's unnamed "control characters"
- Source observation: rdfc10.md, coverage table row "App. B ... the text does not say which characters, so the
  older form cannot be transcribed".
- Spec text: "The minor change is in the canonical n-quads form where some control characters were previously
  represented without escaping." (RDFC-1.0 App. B, non-normative; same in the editor's draft of 11 Dec 2026.)
- Review: true that no character is named; the content is recoverable from the WG record (PR 167: characters
  outside the 2015 escape set, `\b \f` and other C0 controls, were emitted raw before). Informative
  compatibility note. CONFIRMED-NARROW.
- Implementations: PyLD 3.3.0 URDNA2015 rejects raw control characters ("Could not convert input to RDF
  dataset") and does not decode `\b`, `\f`, `\uXXXX` escapes in N-Quads input (`out/canon/c12_control_chars.pyld-urdna2015`
  keeps them as backslash sequences, a PyLD parser bug), so the old form could not be observed. NOT-TESTED.

## Tools and versions

| Tool | Version | Used for |
|---|---|---|
| Apache Jena riot | 6.3.0, 5.2.0 | XRDF-1, 10, 14, 15, 20 |
| Apache Jena RDFS reasoner | 6.3.0 | XRDF-3, 11 |
| Eclipse RDF4J Rio | 5.1.4 | XRDF-1, 10, 14, 15, 20 |
| rdflib | 7.2.1 (parsers); 7.6.0 + owlrl 7.6.2 (reasoning) | XRDF-1, 3, 10, 11, 14, 15, 20 |
| pyoxigraph | 0.5.14 | parsers, RDFC-1.0 |
| N3.js | 2.13.12 | parsers |
| Raptor rapper | 2.0.16 | parsers, writer (XRDF-13) |
| rdf-canonize | 5.0.0 | XRDF-20, 23 |
| PyLD | 3.3.0 (URDNA2015, URGNA2012) | XRDF-20, 22, 23, 25 |
| Ruby rdf-normalize | 0.7.0 (rdf 3.3.4) | XRDF-20, 22, 23 |
| Titanium RDFC | 4.1.1 (+ n-quads 2.2.0) | XRDF-20, 23 |
| OpenJDK | 21.0.11 | |
| gh CLI | read-only API calls on public issues and PRs | prior knowledge |

All tools were reused from `$DATA/semweb-audit-scratch/rdf-model/wild` and `.../rdf-semantics/wild`; nothing was
installed. Fetched W3C pages (RDF 1.2 syntax WDs, RDFC editor's draft, RDF 2004 Semantics, rdf:PlainLiteral) are
under `$DATA/semweb-audit-scratch/newdefects/ext-rdf/dl/`, not in the repository.

## Not done

- XRDF-10, XRDF-12: no reasoner implementing the RDF 1.2 RDFS axioms, and no implementation of RDF 1.2 basic
  decoding, was available; a later pass could test Jena's or Oxigraph's RDF 1.2 work when they add these.
- XRDF-19: TriG was not run separately (the Turtle results stand in); RDF4J was not run on N-Quads (the driver
  has no N-Quads mode). Comunica was not run (its parser is N3.js).
- XRDF-21: rdf-canonize 5.0.0 no longer ships URGNA2012; older jsonld.js / rdf-canonize 1.x (the original
  implementation) was not installed.
- XRDF-24: the URDNA2015 output form for raw control characters was not observed (PyLD refuses the input).
- No Lean file was compiled; theorem statements were read in the source only.
