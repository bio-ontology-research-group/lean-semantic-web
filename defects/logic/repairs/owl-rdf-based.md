# OwlRdfBased: specification repairs

Findings: `defects/logic/owl-rdf-based.md`. Lean: `LeanSemanticWeb/Logic/OwlRdfBased.lean`. Spec: OWL 2 Mapping to
RDF Graphs (Second Edition), https://www.w3.org/TR/owl2-mapping-to-rdf/ . No successor draft and no open
repair exist (OWL 2 has no maintained successor; the errata page lists nothing for this document).

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| OWLRDF-1 (annotated annotation assertion) | yes, for the fragment, on the witness, both readings | on witnesses only (5 ontologies, both readings) | No general theorem over all ontologies. The fragment has no complex expressions, Tables 5/6/11-15/18 or imports, and annotations nest at most two levels. |
| OWLRDF-2 (one triple reified twice; removal per match vs. per round) | yes, for the fragment, on witnesses: both readings modelled, divergence proved | on witnesses (both readings agree), plus one general lemma about the new removal rule | Only one formalisation of "rounds". The claim that both readings agree under the repair is proved on witnesses, not in general. |
| (note, not a finding) proof-sketch slip, RDF-Based Semantics 7.3 | yes (`rdfbased_lv_not_disjoint`, general) | partly (`repair_proofsketch_disjoint`) | The rest of the proof sketch (Steps 2-3) with the repaired J is not formalised. |

Gaps closed in this round:
- The repair now covers both readings. A cleanup rule runs after each match and after each round (`cleanup`).
- The repair is proved under both readings, and positive examples are re-checked under it.
- A combined witness O4 shows both defects at once.
- A general lemma states what the new removal rule does on any graph (`repair_cleanup_exact`).

Gaps left: everything in the "Not formalised" column. The repairs are also checked only on the modelled
fragment of Section 3.

## OWLRDF-1: an annotated AnnotationAssertion cannot be parsed back

**Amended text.** Mapping, Section 3.2.2, Table 10.

Row 1, old condition (verbatim):

> { AP(*:y) ≠ ε and there is no blank node _:w such that G contains the following triples: _:w rdf:type
> owl:Annotation . _:w owl:annotatedSource x . _:w owl:annotatedProperty *:y . _:w owl:annotatedTarget xlt . }

New condition:

> { AP(*:y) ≠ ε and there is no blank node _:w such that G contains the following triples: _:w rdf:type
> owl:Annotation . _:w owl:annotatedSource x . _:w owl:annotatedProperty *:y . _:w owl:annotatedTarget xlt .
> and there is no blank node _:w such that G contains the following triples: _:w rdf:type owl:Axiom . _:w
> owl:annotatedSource x . _:w owl:annotatedProperty *:y . _:w owl:annotatedTarget xlt . }

New third row of Table 10. The right-hand column is new: instead of extending ANN(x), it adds an axiom to O[G].
To make that possible, add the sentence given below.

> If G contains this pattern: x *:y xlt . _:w rdf:type owl:Axiom . _:w owl:annotatedSource x . _:w
> owl:annotatedProperty *:y . _:w owl:annotatedTarget xlt . { AP(*:y) ≠ ε and no other triple in G contains _:w in
> subject or object position } ...then the axiom AnnotationAssertion( ANN(_:w) *:y x xlt ) is added to O[G].

Add after the sentence "This process is repeated until no further matches are possible.":

> For the third pattern of Table 10, the axiom from the right column is added to O[G] instead of an annotation
> being added to ANN(x).

**Why this repair.** Section 2.3.1 is right to treat an annotated annotation assertion like any other axiom
(`owl:Axiom` node), and OWL API writes it that way. So the reverse mapping must accept that form. I rejected
"translate annotated annotation assertions with `owl:Annotation` in 2.3.1": it would change the RDF that deployed
writers already produce. Adding the row to Table 16/17 instead also works, but only if Table 10 row 1 is blocked
as above, because 3.2.2 runs first. OWL API 5.1.9 already reads the `owl:Axiom` form back with its annotation
(`tests/logic/cases/owl-rdf-based/owlapi-5.1.9-output.txt`), so the repair matches deployed behaviour.

**Compatibility.** Graphs that the current text rejects (non-empty G) now parse. A graph is affected only if it
has an `owl:Axiom` node reifying a triple whose predicate is an annotation property. No graph that parses today
changes its result: the new guard only blocks row 1 when such an `owl:Axiom` node is present, and today such a
node always leaves G non-empty.

**Lean.**
- Defect: `c1_parse_never_empties`, `c1_axiom_node_stuck`, `c1_round_never_empties`, and `c4_parse_never_empties`
  for the combined witness.
- Repair on the witnesses, under both readings (`ParsesExactly`: every reachable terminal state returns exactly
  the original ontology, and one is reachable):
  - `repair_c1_one`, `repair_c1_round`
  - `repair_c4_one`, `repair_c4_round`
  - `c1_repaired_parses` (older form)
- Repair keeps the positive examples: `repair_c1plain_one`, `repair_c1plain_round`.

## OWLRDF-2: one main triple reified twice; per-match vs. per-round removal

**Amended text.** Mapping, Section 3.2.2.

Old (verbatim):

> Each time one of these triple patterns is matched, the matched triples are removed from G. This process is
> repeated until no further matches are possible.

New:

> Each time one of these triple patterns is matched, the matched triples are removed from G, with the following
> exception: if a triple x *:y xlt . is matched together with a blank node _:w as in the second or third pattern,
> then only the triples containing _:w are removed, and the triple x *:y xlt . is removed as soon as G contains no
> other blank node _:v with _:v rdf:type owl:Annotation or _:v rdf:type owl:Axiom, _:v owl:annotatedSource x, _:v
> owl:annotatedProperty *:y and _:v owl:annotatedTarget xlt. This process is repeated until no further matches are
> possible; the result does not depend on the order in which matches are processed.

Section 3.2.5, old (verbatim):

> In either case, each time a triple pattern is matched, the matched triples are removed from G.

New:

> In either case, each time a triple pattern is matched, the matched triples are removed from G, except that the
> main triple s *:p xlt . of a pattern from Table 17 is removed only when G contains no other blank node _:v with
> _:v rdf:type owl:Axiom, _:v owl:annotatedSource s, _:v owl:annotatedProperty *:p and _:v owl:annotatedTarget xlt.

**Why this repair.** Section 2 legitimately produces one main triple with several reification nodes, because
two axioms that differ only in annotations are distinct (Structural Specification Section 3). Each reification must
therefore be matchable on its own, which a one-match parser can only do if the shared main triple survives until
its last reification is consumed. Rejected alternative: declare the round reading normative. It also parses the
witnesses (`c2_round_parses`), but it leaves "rounds" to be defined and does not fix one-match implementations
such as OWL API. OWL API already behaves like the repair for axioms (it parses O2 exactly) but not for ontology
annotations (it drops one on O3). The repair aligns both cases with what it does for axioms. The sentence "the
result does not depend on the order" is backed by the Lean checks on the witnesses only.

**Compatibility.** Graphs where one triple carries several reification nodes now parse in every reading instead
of failing. Graphs with at most one reification per triple are unaffected: there the new rule removes the main
triple together with its only reification, exactly as before (`repair_c2single_*`, `repair_c3single_*`). The
earlier rejected candidate (an unannotated copy plus an annotated copy of one axiom gives only the annotated axiom)
behaves as before; only logical equivalence is claimed there.

**Lean.**
- Defect and divergence:
  - one-match reading: `c2_parse_never_empties`, `c3_parse_never_empties`, `c2_nonconfluent`, `c3_nonconfluent`
  - round reading: `c2_round_parses`, `c3_round_parses`
  - combined: `c2_readings_diverge`, `c3_readings_diverge`
- Repair, both readings: `repair_c2_one`, `repair_c2_round`, `repair_c3_one`, `repair_c3_round`. With O4 these
  are summarised in `repair_readings_agree`: under the repaired text the one-match and round readings both return
  exactly O2, O3 and O4.
- Positive examples under the repair: `repair_c2single_one`, `repair_c2single_round`, `repair_c3single_one`,
  `repair_c3single_round`.
- General: `repair_cleanup_exact` (any graph, any state). After the new removal step, a reified main triple is
  still in G exactly when a reification of it is still in G. So the stranding behind OWLRDF-2 cannot happen, and
  a main triple is never dropped while a reification of it is left.
- The removal is modelled as a `cleanup` after each match (one-match reading) or after each round (round
  reading).

## Note (not a finding): RDF-Based Semantics 7.3 proof sketch, Step 1

**Amended text.** Old (verbatim): "The object and data domains of J are identified with the universe IR and the
set of data values LV of I, respectively, i.e., Δ[I] := IR and Δ[D] := LV."

New: "The object domain of J is identified with the universe IR of I, i.e., Δ[I] := IR, and the data domain of J
is a copy of the set of data values LV of I that is disjoint with IR, i.e., Δ[D] := { (v, d) | v ∈ LV } for some
fixed d with (v, d) ∉ IR for all v; all data values in the definitions below are taken through this copy."

**Why / compatibility.** Informative text only; the theorem statement is unchanged.

**Lean.** `rdfbased_lv_not_disjoint` (the defect) and `repair_proofsketch_disjoint` (the copied domains are
disjoint). Steps 2-3 with the copied domain are not formalised.
