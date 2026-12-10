# Review: owl-rdf-based

Referee scratch: `/mnt/data2/leechuck/semweb-audit-scratch/owl-rdf-based/review/` (fresh copy of the TR,
byte-identical to the auditor's copy; current WG wiki page `Mapping_to_RDF_Graphs`, same text for
Sections 3.2.2 and 3.2.5).

## OWLRDF-1: an annotated AnnotationAssertion cannot be parsed back from its own RDF translation  -> CONFIRMED

- Quote check: all quotes verbatim. Section 2.3.1 lists "... DifferentIndividuals with two individuals, or
  AnnotationAssertion" among the axioms translated with `_:x rdf:type owl:Axiom`. Table 10 row 1 is blocked
  only by an `owl:Annotation` node. Table 17 condition "is the main triple of an axiom according to Table 16".
  "At the end of this process, the graph G MUST be empty." (end of 3.2.5). Section 1 round-trip sentence
  and Structural Spec 3.6 "All steps of this process MUST be successfully completed." All in normative
  sections (only Section 4, the change log, is marked informative).
- Closing text searched for: (i) any row in Table 16 for an annotation assertion `x *:y xlt {AP(*:y) ≠ ε}`:
  none; Table 16's only annotation-property rows are SubAnnotationPropertyOf, AnnotationPropertyDomain,
  AnnotationPropertyRange and the two owl:deprecated rows. (ii) Any text letting Table 17 run before 3.2.2:
  none; the order is explicit ("The annotations in G are parsed next" in 3.2.2, then "Next, O[G] is
  populated with axioms" in 3.2.5). The ordering is the spec's, not the auditor's invention. (iii) The only
  reverse route to an annotated annotation assertion is Table 10 row 2 (owl:Annotation node) plus the closing
  paragraph of 3.2.5 ("AnnotationAssertion( annotation[1] ... annotation[n] AP x y )" from ANN(x)), i.e. the
  reverse mapping expects `owl:Annotation`, the forward mapping emits `owl:Axiom`. (iv) Errata page: nothing.
  Not found.
- Witness rebuilt by hand: T(O1) = header, three declarations, `:A :p "a"`, `_:x` typed owl:Axiom with
  source/property/target, `_:x :q "1"`. 3.2.2: row 1 matches `:A :p "a"` (AP(:p) defined; no owl:Annotation
  node exists) and `_:x :q "1"`; both removed. 3.2.5: Table 17 needs the main triple (gone) and, even if it
  were present, Table 16 gives no axiom for it. Table 16 consumes the declarations. Left: the four
  reification triples of `_:x`. This holds under every reading I could construct (one match at a time,
  or all matches per round), because the failure comes from Table 10 row 1 and the missing Table 16 row,
  not from removal order. Note: if a reader ignores "MUST be empty", the result is AnnotationAssertion(:p :A "a")
  without its annotation: logically equivalent to O1 (annotations carry no semantics) but not
  structurally equal. So the Section 1 claim fails only through the emptiness requirement; the report says so.
- Lean vs claim: `tAx`/`fwd` transcribe 2.3.1 and Table 2 for the fragment; `annSuccs` row 1/row 2 transcribe
  Table 10 including the "no other triple contains _:w" guard; `succs` puts Table 10 to exhaustion, then
  Table 17, then Table 16, as in the text; `result'` is defined only for empty G. `c1_parse_never_empties`
  quantifies over all reachable states (closure lemma sound). Statement matches the claim. Gaps (minor):
  AP/CE taken from the initial graph; declarations not removed in 3.1.2 (correct per Table 7 text);
  the model is single-match, but the c1 conclusion does not depend on that.
- Prior knowledge: not found by me either (errata page; public-owl-wg 2008Jun threads 0090/0099 on
  annotated vs unannotated copies of one axiom, a different issue; OWL API issue search; OWL 2 test
  repository not reachable via search, so whether an approved test covers this was NOT checked). OWL API
  writes `owl:Axiom` (agrees with 2.3.1) and reads it back with the annotation (deviates from 3.2.2).
  NOT FOUND IN PRIOR WORK stands, with the caveat that the test repository was not inspected.
- Importance: real for any literal implementation of Section 3; annotated labels/definitions are common in
  OBO ontologies. Main implementation (OWL API) silently repairs it.
- Corrected claim: none needed.

## OWLRDF-2: one main triple reified twice  -> CONFIRMED-NARROWER (reading-dependent; Lean covers one reading)

- Quote check: verbatim (Section 2.1 "fresh in each application of a mapping rule"; Structural Spec
  Section 3 "cannot contain two axioms that are structurally equivalent"; Section 9 "axioms will not be
  structurally equivalent if their axiom annotations ..."; 3.2.5 "each time a triple pattern is matched,
  the matched triples are removed from G"). Forward side is correct: T(O) is a set, so the two axioms share
  one main triple and get two fresh owl:Axiom nodes.
- Closing text searched for: no sentence about several reifications of one triple anywhere in the Mapping,
  the Structural Spec, or errata. But the removal semantics is not fixed. 3.2.2 says "the triple patterns
  from Table 10 are matched in G and, for each matched pattern, ANN(x) is extended ... Each time one of
  these triple patterns is matched, the matched triples are removed from G. This process is repeated until
  no further matches are possible." 3.2.5 says "All annotated axioms are parsed first. Only when no pattern
  for annotated axioms can be matched in G, then ...". Both sentences read naturally as rounds: match all
  instances against the current G, act on each, remove the union, repeat. Nothing says one match at a time.
- Witness rebuilt: under one-match-at-a-time (the auditor's model), O2 and O3 fail exactly as claimed: the
  first reification consumed takes the shared main triple, the other reification's four triples are stranded.
  Under the round reading: O2: round of Table 10 removes `_:0 :q "1"`, `_:1 :q "2"`; Table 17 matches both
  `_:0` and `_:1` against the same G, adds both annotated SubClassOf axioms, removes the union; Table 16
  takes the declarations; G empty; O[G] = O2. O3: round 1 removes the two `:q` triples (row 1; row 2 blocked
  by its guard), round 2 row 2 matches `_:0` and `_:1` both, both nested annotations reach ANN(:o); G empty;
  O[G] = O3. So the failure is not forced by the text; it is forced by one of two readings. The two readings
  give different observable results (parse error vs exact round trip): a kind-2 underspecification, not a
  kind-3 false claim. The "non-confluence" is of failed intermediate states only, as the report admits.
- Lean vs claim: `succs` makes every single rule instance a successor; this hardwires the one-at-a-time
  reading. `c2/c3_parse_never_empties` and `c2/c3_nonconfluent` are correct for that model but say nothing
  about the round reading, which the report does not mention. The report's "This holds for every order"
  phrasing is right only within the chosen reading. Repair theorems are fine.
- Prior knowledge: not found (same searches). The 2008 WG threads only cover one plain plus one annotated
  copy. OWL API: parses O2 correctly (consistent with the round reading or a deliberate fix), drops
  `Annotation(:q "2")` on O3: evidence that the text is read differently even inside one implementation.
- Importance: moderate; merged ontologies with per-source provenance on the same axiom do occur. OWL API data
  loss on O3 is the concrete harm.
- Corrected claim: "Section 3 does not say whether matched triples are removed after each single match or
  after each round of matches; under the one-match-at-a-time reading the RDF translation of two axioms (or
  two ontology annotations) that differ only in annotations cannot be parsed back, under the round reading
  it round-trips, and OWL API follows the first reading for ontology annotations and the second for axioms."
  Lean should add a round-based mode showing O2/O3 parse, so that the theorem expresses divergence rather
  than failure.

## Positive results spot-checked

- `c1plain_spec_parses`, `c2single_spec_parses`: statements match the claim (single reification round-trips).
- Termination: every rule removes at least one triple, none adds: correct.
- Informative Step 1 slip in RDF-Based Semantics 7.3 (Δ[D] := LV not disjoint from Δ[I]): correctly kept out of
  the findings.

## Overall

OWLRDF-1 survives: forward 2.3.1 emits owl:Axiom for annotated annotation assertions and nothing in Section 3
can consume it, regardless of removal order. OWLRDF-2 is real only under the one-match-at-a-time reading;
the round-based reading of "matched in G ... repeated" parses both witnesses. Reclassify as kind 2, reword,
and add the second reading to the Lean model. OWL 2 test repository not inspected.
