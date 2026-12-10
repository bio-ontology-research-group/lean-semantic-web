# OwlRdfBased: specification audit

## Documents audited

- OWL 2 Web Ontology Language Mapping to RDF Graphs (Second Edition), W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-mapping-to-rdf/ . Read in full: Section 1, Section 2 (Tables 1-2, 2.3.1-2.3.3),
  Section 3 (Tables 3-18, the order of the phases, the final emptiness requirement).
- OWL 2 Web Ontology Language RDF-Based Semantics (Second Edition), W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-rdf-based-semantics/ . Read: Sections 4.1-4.3, 5.1 (parts of the universe),
  7.2 (Correspondence Theorem), 7.3 (proof sketch, Balancing Lemma, Step 1), 8 introduction (comprehension
  conditions), 9 (changes from OWL 1, issues 119/120).
- For cross-checks only: OWL 2 Structural Specification (Sections 3, 3.6, 9) and OWL 2 Direct
  Semantics Section 2.2, latest TR versions.
- Errata: https://www.w3.org/2007/OWL/wiki/Errata (moved to https://www.w3.org/2007/OWL/errata, last edited
  5 August 2014; 9 entries, none concerns the Mapping or the RDF-Based Semantics).
- Searched: public-owl-comments and public-owl-dev archives (web search), OWL WG issue tracker pages surfaced by
  search (ISSUE-81, ISSUE-119, ISSUE-120), OWL API issues (web search).
- Saved copies: `/mnt/data2/leechuck/semweb-audit-scratch/owl-rdf-based/src/`.

## Findings

Repairs and Lean coverage: `audit/semweb/repairs/owl-rdf-based.md`.

### OWLRDF-1: an annotated AnnotationAssertion cannot be parsed back from its own RDF translation

- Kind: 3 false claim (also 4: OWL API deviates from the text and does the sensible thing).
- Normative status: all quoted Mapping text (Sections 1, 2.3.1, 3.2.2, 3.2.5) and Structural Specification 3.6 is normative.
- Review: CONFIRMED, quotes verbatim; no Table 16 row or ordering text rescues it, and it fails under both the one-match and the round reading.
- Spec text:
  - Mapping, Section 2.3.1: "If the row of Table 1 corresponding to the type of ax' contains a single main triple
    s p xlt ., then the axiom ax is translated into the following triples: s p xlt . _:x rdf:type owl:Axiom . ...
    This is the case if ax' is of type SubClassOf, ... Declaration, DifferentIndividuals with two individuals, or
    AnnotationAssertion."
  - Mapping, Section 3.2.2, Table 10 row 1: "x *:y xlt . { AP(*:y) ≠ ε and there is no blank node _:w such that G
    contains the following triples: _:w rdf:type owl:Annotation . _:w owl:annotatedSource x . _:w
    owl:annotatedProperty *:y . _:w owl:annotatedTarget xlt . }" ... "Each time one of these triple patterns is
    matched, the matched triples are removed from G."
  - Mapping, Section 3.2.5, Table 17: "{ s *:p xlt . is the main triple of an axiom according to Table 16 and G
    contains possible necessary side triples for the axiom }" (Table 16 has no row for annotation assertions).
  - Mapping, Section 3.2.5: "At the end of this process, the graph G MUST be empty."
  - Mapping, Section 1: "for any OWL 2 DL ontology O, let G = T(O) be the RDF graph obtained by transforming O as
    specified in Section 2, and let O[G] be the OWL 2 DL ontology obtained by applying the reverse transformation
    from Section 3 to G; then, O and O[G] are logically equivalent".
  - Structural Specification, Section 3.6: "All steps of this process MUST be successfully completed."
- Defect: the forward mapping reifies an annotated annotation assertion with an `owl:Axiom` node, but the reverse
  mapping expects annotation-assertion annotations to come through an `owl:Annotation` node. Table 10 row 1 is
  blocked only by an `owl:Annotation` node, so in the annotation phase it consumes the main triple `:A :p "a"` as a
  plain annotation. The `owl:Axiom` node can then never be consumed: Table 17 needs the main triple (gone) and,
  in any case, Table 16 has no pattern whose main triple is an annotation assertion. G never becomes empty, the
  canonical parsing process fails, O[T(O)] does not exist, and the logical-equivalence claim of Section 1 is
  false for this O. This holds for every order of rule application, and also when matches are applied in rounds
  (see OWLRDF-2). If one ignored "MUST be empty", the result would be `AnnotationAssertion(:p :A "a")` without its
  annotation: logically equivalent to O1 but not structurally equal, so the Section 1 claim fails only through the
  emptiness requirement.
- Witness: O1 = `Declaration(AnnotationProperty(:p)) Declaration(AnnotationProperty(:q)) Declaration(Class(:A))
  AnnotationAssertion(Annotation(:q "1") :p :A "a")`. T(O1) = `semweb_ext/cases/owl-rdf-based/c1-annotated-annotation-assertion.ttl`.
  The left-over triples are the four `owl:Axiom` reification triples of `_:x`.
- Lean (`Owl2Verify/SemWeb/OwlRdfBased.lean`):
  - `c1_forward`: the fragment's forward mapping T gives exactly that graph.
  - `c1_parse_never_empties`: every state reachable by any order of the reverse-mapping rules has non-empty G.
  - `c1_axiom_node_stuck`: the triple `_:x rdf:type owl:Axiom` is in G in every reachable state.
  - `c1_round_never_empties`: the same under the round reading (all matches of a phase applied together).
  - `c1_repaired_parses`: with the repair below, every rule order ends with empty G and returns exactly O1.
  - `c4_parse_never_empties`: combined witness (two annotated annotation assertions sharing one main triple).
  - Repair theorems (both readings): `repair_c1_one`, `repair_c1_round`, `repair_c4_one`, `repair_c4_round`,
    `repair_c1plain_one`, `repair_c1plain_round` (see the repairs file).
  - `c1plain_spec_parses`: the same ontology without the axiom annotation round-trips under the literal rules
    (so the failure is due to the annotation case, not to the model).
- Repair: block Table 10 row 1 also when an `owl:Axiom` node reifies the triple, and add a row that turns main
  triple plus `owl:Axiom` reification (with AP(*:y) ≠ ε) into `AnnotationAssertion( ANN(_:x) *:y x xlt )`
  (alternatively: give Table 16 an annotation-assertion row and stop Table 10 from consuming reified triples).
- Modelling gaps: fragment only (declarations of classes and annotation properties, SubClassOf / ClassAssertion
  with named classes, annotation assertions, ontology annotations); annotations nested at most two levels;
  IRIs, blank nodes and literals are numbers (literal datatypes ignored); typing from declarations is taken from
  the initial graph (Tables 7/9); Tables 5, 6, 8 beyond RIND, 11-15, 18 and imports are not modelled because the
  witnesses contain none of their patterns. Every applicable rule instance is a successor (the spec fixes no
  order inside a phase); the phase order (Table 10 to exhaustion, then Table 17, then Table 16) is as in the text.
  The claim over all orders is proved by exhaustive exploration of the finite state space plus a proved closure
  lemma (`reach_subset`, `closedB_sound`).
- Prior knowledge: NOT FOUND. Not on the OWL errata page; not found in public-owl-comments / public-owl-dev
  searches (the 2008 Booth/Horrocks thread is about reification hiding the base triple, a different matter;
  the referee also checked public-owl-wg 2008Jun threads 0090/0099, about annotated vs. unannotated copies of
  one axiom, a different issue) nor in OWL API issue searches. Caveat: the OWL 2 test repository was not
  inspected, so an approved test case covering this was not ruled out. Related symptom: the Structural Specification's own informative example
  (Section 9) translates an annotated SubClassOf with `_:x rdf:type owl:Annotation`, while the Mapping uses `owl:Axiom`,
  which shows the two reification vocabularies were easy to mix up.
- Confidence: high. The three quoted rules leave no room; the only doubt is whether readers take "MUST be empty"
  as an error on T(O1) (it is, by Section 3.6).
- Practical impact: any tool that implements Section 3 literally rejects ontologies with annotated annotation
  assertions (common: provenance on labels and definitions in OBO ontologies). OWL API 5.1.9 does not follow the
  text and parses O1 correctly (`owlapi-5.1.9-output.txt`), i.e. practice silently repairs the spec.

### OWLRDF-2: Section 3 does not fix whether matched triples are removed per match or per round; for a triple reified twice the two readings give a parse error vs. an exact round trip

- Kind: 2 underspecified (with 4: OWL API follows different readings for axioms and for ontology annotations).
- Normative status: all quoted text is normative (Mapping Sections 2.1, 3.2.2, 3.2.5; Structural Specification
  Sections 3 and 9).
- Review: CONFIRMED-NARROWER, the failure follows only from the one-match-at-a-time reading; the round reading of
  "matched in G ... repeated" parses both witnesses. Reclassified from kind 3 to kind 2 and reworded as below.
- Spec text:
  - Mapping, Section 2.1: "each generated blank node ... is fresh in each application of a mapping rule"; Table 2
    (TANN) and Section 2.3.1 output the main triple `s p xlt .` plus a fresh `_:x` per annotated axiom/annotation.
  - Structural Specification, Section 3: "Because the association between an ontology and its axioms is a set, an
    ontology cannot contain two axioms that are structurally equivalent"; Section 9: "axioms will not be
    structurally equivalent if their axiom annotations are not structurally equivalent."
  - Mapping, Section 3.2.2: "the triple patterns from Table 10 are matched in G and, for each matched pattern,
    ANN(x) is extended ... Each time one of these triple patterns is matched, the matched triples are removed from
    G. This process is repeated until no further matches are possible."
  - Mapping, Section 3.2.5: "All annotated axioms are parsed first." / "In either case, each time a triple pattern
    is matched, the matched triples are removed from G." / "At the end of this process, the graph G MUST be empty."
- Defect (referee's corrected claim): Section 3 does not say whether matched triples are removed after each
  single match or after each round of matches. Two axioms (or two ontology annotations) that differ only in their
  annotations translate to one shared main triple with two reification nodes. Under the one-match-at-a-time
  reading, the first reification consumed also deletes the shared main triple, the other reification is stranded,
  G never empties and the canonical parse fails (which one is kept in the stranded state depends on the order).
  Under the round reading, both reifications are matched against the same G in one round and the graph
  round-trips exactly. OWL API follows the first reading for ontology annotations and the second for axioms.
- Witness:
  - O2 = `SubClassOf(Annotation(:q "1") :A :B)`, `SubClassOf(Annotation(:q "2") :A :B)` + declarations
    (`c2-two-reifications-same-triple.ttl`).
  - O3 = `Ontology(:o Annotation(Annotation(:q "1") :p "v") Annotation(Annotation(:q "2") :p "v"))` + declarations
    (`c3-two-annotated-ontology-annotations.ttl`).
- Lean:
  - `c2_forward`, `c3_forward`: T gives exactly those graphs.
  - One-match reading: `c2_parse_never_empties`, `c3_parse_never_empties` (G non-empty in every reachable state);
    `c2_nonconfluent`, `c3_nonconfluent` (two orders strand different reifications; intermediate states only).
  - Round reading (`roundSucc`: all instances of the current phase matched against the same G, actions of all
    performed, union removed): `c2_round_parses`, `c3_round_parses` (every reachable terminal state returns
    exactly O2 resp. O3).
  - Divergence: `c2_readings_diverge`, `c3_readings_diverge` (one-match never empties G; rounds reach a terminal
    state whose result is the original ontology).
  - `c2_repaired_parses`, `c3_repaired_parses`: a one-match repair (remove the main triple only with its last
    remaining reification) parses back exactly on every order.
  - `c2single_spec_parses`, `c3single_spec_parses`: with one reification only, the one-match rules round-trip.
  - Repair theorems (both readings agree): `repair_c2_one`, `repair_c2_round`, `repair_c3_one`, `repair_c3_round`,
    `repair_readings_agree`, `repair_c2single_*`, `repair_c3single_*`, general lemma `repair_cleanup_exact`.
    Note: the repair's removal rule changed in the repair round (main triple removed once no reification is
    left, after each match or round); `c*_repaired_parses` now refer to that rule.
- Modelling gaps: as for OWLRDF-1; the round mode is built from the one-match successors (same guards evaluated
  on the round's starting G), which is one natural formalisation of "rounds", not the only one.
- Prior knowledge: NOT FOUND (same searches as OWLRDF-1; the 2008 WG threads cover only one plain plus one
  annotated copy of an axiom). OWL 2 test repository not inspected.
- Confidence: high that the readings diverge on these inputs; the text gives no sentence choosing a reading.
- Practical impact: moderate; arises when the same axiom is asserted with different annotation sets (e.g. merged
  ontologies with per-source provenance) or the same ontology annotation carries different provenance. OWL API
  5.1.9 parses O2 correctly but silently drops `Annotation(:q "2")` on O3 (`owlapi-5.1.9-output.txt`).

## Checked and found sound

- Nested annotation parsing for a single reification (Table 10 row 2 with the "no other triple contains _:w"
  guard forces inner annotations first and terminates): `c3single_spec_parses`; single annotated SubClassOf via
  Table 17: `c2single_spec_parses`; unannotated fragment: `c1plain_spec_parses`.
- Termination of triple consumption: every rule removes at least one triple and nothing adds triples, so the
  reverse mapping terminates (in Lean the explored state spaces are finite and closed: `c*_closed`).
- A blank node typed both `owl:Class` and `owl:Restriction` is handled: Table 5 removes the `owl:Class` triple
  before expression parsing, so no ambiguity. Shared or crossing lists are rejected by the list-pattern rule in
  Section 3 ("it MUST NOT be possible to match the list pattern to two maximal subsets of G ..."), and T never
  shares lists. `owl:AllDisjointClasses` vs. `owl:disjointWith` patterns are disjoint (blank node + list vs. one
  triple). Object/data/annotation-property readings of a pattern are mutually exclusive because of the
  "at most one of OPE(x), DPE(x), AP(x)" invariant (Section 3.2.1).
- Comprehension conditions / consistency of OWL 2 Full: the spec does not claim more than it should. Section 8
  (informative) states the comprehension conditions "have proven to lead to formal inconsistency" and keeps them
  out of the normative semantics; Section 9 records the OWL 1 Full inconsistency (Issue 120) and its repair and
  Issue 119 (self restriction / Russell class). No consistency claim to refute.
- Correspondence Theorem (Section 7.2, informative; the referee agreed to keep the slip out of the findings): its direction (Direct entailment implies RDF-Based
  entailment after balancing) is stated with an existential over balanced substitutes, so the RDF-Based
  semantics' extra strength (e.g. `owl:Thing` contains all data values) does not contradict it. One slip in the
  informative proof sketch: Step 1 sets "Δ[I] := IR and Δ[D] := LV" while Section 5.1 requires "LV ⊆ IR" and the
  Direct Semantics requires "Δ[D] is a nonempty set disjoint with Δ[I]", so J is not a Direct interpretation
  (`rdfbased_lv_not_disjoint`). Taking Δ[D] as a disjoint copy of LV repairs the sketch; the theorem is not
  affected. Recorded here, not as a finding, because the text is informative and the repair is routine.

## Candidates rejected

- Section 1 round-trip claim violated by `SubClassOf(:A :B)` + `SubClassOf(Annotation(...) :A :B)` (the unannotated
  copy is absorbed): only logical equivalence is claimed, which holds.
- Non-determinism among Table 16 rows on the same triple (e.g. `x rdf:type owl:Class` as declaration vs.
  ClassAssertion): needs CE(owl:Class) ≠ ε, i.e. a declaration of reserved vocabulary, which is not OWL 2 DL.
- Table 10 row 1 eating DatatypeRestriction facet triples: needs a facet IRI declared as annotation property
  (reserved vocabulary), not OWL 2 DL.
- Structural Specification Section 9 example using `owl:Annotation` for an axiom annotation: informative
  example, editorial (noted under OWLRDF-1 as context).
- Correspondence Theorem failing because Direct models separate objects and data: Direct semantics has fewer
  models in that respect, which only makes RDF-Based entailment stronger, not weaker.

## Not covered

- Line-by-line consistency check of all semantic-condition tables in RDF-Based Semantics Section 5 (5.2-5.15)
  with each other and with D-entailment; the axiomatic triples (Section 6) were not checked.
- A search for a concrete balanced pair (G1, G2) refuting Theorem 7.1 beyond the proof-sketch slip; the proof
  sketch's Step 2/3 case analysis was read only up to Step 1.
- Reverse-mapping Tables 11-15, 18 and imports (Section 3.1.1) are not in the Lean fragment.
- Successor drafts: none exist for OWL 2.
