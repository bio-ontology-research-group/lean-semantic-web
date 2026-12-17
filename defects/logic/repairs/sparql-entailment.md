# SparqlEntailment: spec repairs

Findings: `defects/logic/sparql-entailment.md`. Lean: `LeanSemanticWeb/Logic/SparqlEntailment.lean`
(compiles with zero errors; every theorem below uses only `propext`, `Classical.choice` and `Quot.sound`).
Successor drafts checked (SPARQL 1.2 Entailment WD and editor's draft https://w3c.github.io/sparql-entailment/spec/,
SPARQL 1.2 Update editor's draft): none of the four defects is repaired there; the sentences are unchanged.

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| SE-1 D (C2) | yes (table condition alone) | yes (witness and general finiteness of bindings) | full D-interpretation semantics (weak value semantics used, sound direction only); the 5.1 prose sentence is not a Lean object |
| SE-2 multiplicity | yes for RDF and D witnesses; partly for OWL Direct (legality and (C3) reduced to a premise) | yes in general for RDF (bound on counted σ); witness only for OWL Direct | RDFS / inconsistent-graph variants; OWL Direct legality of P(BGP) and (C3) modelled only as "no property axioms added"; multiplicity is not a Lean function (we bound the size of any duplicate-free list of counted σ) |
| SE-3 RIF | yes (empty rule set) | witness only | general finiteness under the repair would need strong safety and the RIF semantics with built-ins; not formalised |
| SE-4 Update blank nodes | partly (two hand-written readings shown to differ; the text is not shown to admit them) | yes on the witness, plus general length (one triple per solution) | the formal-model text itself; RDF-equivalence of the two results; distinctness of fresh nodes in general (only on witness) |

Gaps closed in this round: OWL Direct witness for SE-2 (`OWLDirect_multiplicity_unbounded`, using the
OWL 2 Direct Semantics core of `LeanSemanticWeb.Certify`); general finiteness of the repaired multiplicity
(`repair_multiplicity_bounded`).

## SE-1: D-entailment (C2)

- Amended text (D regime table, Query Answers). Old: "(C2) For each variable x in V(BGP), if μ(x) is a literal with "lc"^^dc the canonical literal for μ(x), then "lc"^^dc is in Lit(SG) and μ(x) occurs in SG or in dV-Minus otherwise."
  New: "(C2) For each variable x in V(BGP), if μ(x) is a literal, then μ(x) is in Lit(SG); otherwise μ(x) occurs in SG or in dV-Minus."
- Why: this is the wording of the OWL 2 RDF-Based (6) and Direct (7.2) tables, and it states the 5.1 prose requirement ("all literals in solutions must be the canonical representation") inside the formal condition, since Lit(SG) contains canonical literals only. Rejected alternative: adding a separate "(C2') μ(x) is canonical" clause (longer, same effect). Implementations already canonicalise on load (Section 5.2), so this matches deployed behaviour.
- Compatibility: the only change is removing non-canonical literal bindings, which the 5.1 prose and 5.2 worked example already exclude; the 5.2 example still gets its two answers.
- Lean: `repair_D_witness` (under the repaired condition μ_0 = "100"^^xsd:decimal is still a solution, every lexical variant μ_n, n ≥ 1, is not); `repair_D_general` (for any graph and BGP, every variable binding of a repaired solution lies in the finite list Lit(SG) ++ terms(SG) ++ dV-Minus); `C2_fixed_rejects_variants`, `C2_fixed_finite` (helpers).

## SE-2: unbounded multiplicity (all regimes)

- Amended text (RDF, RDFS, D, OWL 2 RDF-Based, OWL 2 Direct, RIF tables). Old: "The multiplicity of μ in the multiset of solutions is the maximal number of distinct RDF instance mappings σ that yield a pattern instance mapping P = (μ, σ) for which μ is a solution."
  New: "The multiplicity of μ in the multiset of solutions is the number of distinct RDF instance mappings σ such that the pattern instance mapping P = (μ, σ) satisfies (C1) and, for each blank node b in B(BGP), σ(b) satisfies the condition that (C2) imposes on μ(x) for a variable x; if there is no such σ, the multiplicity of μ is 1."
  (For the OWL 2 Direct table read "anonymous individual b in AI(BGP)". For the RIF table, which has no (C2), read "σ(b) occurs in SG or in the referenced RIF document, or is a canonical literal".)
  Appendix C, point 4: add after "require that bindings are only taken from a vocabulary defined for the regime": "and count the multiplicity of a solution only over RDF instance mappings whose values are taken from the same vocabulary".
- Why: the set of solutions μ stays exactly as before (only their counts change), so Boolean queries and DISTINCT results are unaffected; the count then ranges over a finite set, the same vocabulary that bounds variables. Under simple entailment σ already ranges over SG terms, so the repair agrees with SPARQL Query 18.3. Rejected alternative: adding the vocabulary condition on σ to "possible solution", which would also remove some solutions (e.g. RDFS `ASK { _:b a rdfs:ContainerMembershipProperty }` over a graph with no rdf:_n would turn false). Implementations that materialise or rewrite queries count only matches against graph terms and the vocabulary, which is what the repair says.
- Compatibility: multiplicities (COUNT, SUM, duplicates) change only where the current text gives no number (infinitely many σ) or counts σ that map BGP blank nodes to terms outside SG and the regime vocabulary (e.g. rdf:_n not in SG). Solution sets unchanged.
- Lean: `repair_multiplicity_bounded` (general, RDF regime: for any graph, BGP and finite vocabulary V, a duplicate-free list of counted σ, compared on B(BGP), is no longer than the explicit list of assignments `allAssign |B(BGP)| V`, i.e. at most |V|^|B(BGP)|); `repair_multiplicity_witness` (over the empty graph no σ_n(_:b) = rdf:_(n+1) is counted any more); `repair_multiplicity_keeps_graph_terms` (positive example: σ mapping _:b to a graph term is still counted); `repair_OWLDirect_witness` (OWL Direct: σ_n counts iff n is an individual of O(SG); for O(SG) = {ClassAssertion(ex:C ex:a)} only ex:a counts). Defect side: `RDF_multiplicity_unbounded`, `RDF_multiplicity_no_maximum`, `D_multiplicity_unbounded`, `OWLDirect_multiplicity_unbounded` (for every ontology, every σ_n(_:b) = fresh individual satisfies (C1), and the instantiated BGP adds no property axiom).
- Note: the "multiplicity is 1 if there is no such σ" clause is not formalised.

## SE-3: RIF Core regime finiteness

- Amended text.
  (a) Appendix C, point 4. Old: "For the RIF entailment regime finiteness and uniqueness follows from the safety conditions." New: "For the RIF entailment regime, condition (C2) restricts literal bindings to canonical literals; finiteness of the answers is not guaranteed in general (see Section 8.3), but holds when the referenced RIF document is strongly safe."
  (b) RIF table, Query Answers, append before the multiplicity sentence: "(C2) For each variable x in V(BGP), if μ(x) is a literal, then μ(x) is a canonical literal. Systems MUST provide a means to determine which datatype map and canonical literals they assume."
- Why: (a) removes the contradiction with Section 1.3 ("with the exception of RIF, where finiteness is not always guaranteed"); (b) removes the source of infinity that is independent of the rules (lexical variants), reusing the canonical-literal device of Section 5.1. A vocabulary restriction to SG terms as in the other regimes was rejected: RIF built-in functions can compute new values that are legitimate answers. Whether strong safety plus (b) gives finiteness in general is a claim we have not proved; wording (a) states it only for strongly safe documents, in line with Section 8.3.
- Compatibility: non-canonical literal bindings disappear from RIF-regime answers; answers that were canonical are unchanged.
- Lean: `repair_RIF_witness` (with the repair no lexical variant "0…01"^^xsd:integer is an answer, while the canonical literal "1"^^xsd:decimal, same value, is). Witness only.

## SE-4: Update, fresh blank nodes for duplicate solutions

- Amended text (Update 4.2.3, sentence after the case list). Old: "Here, skμ(TriplesTemplate) stands for replacing any blank nodes occurring in the TriplesTemplate with a new, unique blank node (unique to the current update request and to each μ and different from any blank nodes used in DS or in GS)."
  New: "Here, skμ(TriplesTemplate) stands for replacing any blank nodes occurring in the TriplesTemplate with a new, unique blank node (unique to the current update request and to each application of Dataset(QuadPattern, μ, DS, GS), and different from any blank nodes used in DS or in GS)."
  Update 4.2.4. Old: "Dataset(QuadPattern, P, DS, GS ) = Dataset-UNION( { Dataset(QuadPattern, μ, DS, GS) | μ in eval'(DS(DG),P) } )". New: "Dataset(QuadPattern, P, DS, GS ) = Dataset-UNION( { Dataset(QuadPattern, μi, DS, GS) | μi is the i-th solution of the solution sequence eval'(DS(DG),P) } ), where Dataset is applied once for each i, so that duplicate solutions yield distinct fresh blank nodes."
- Why: aligns the formal model with the prose of 3.1.3 ("operate similarly to blank nodes in the template of a CONSTRUCT query") and with SPARQL Query 16.2/16.2.1, which instantiates the template once per element of the solution sequence. Rejected alternative: the set reading (one blank node per distinct μ), which would need a change to the prose and would make INSERT differ from CONSTRUCT.
- Compatibility: only INSERT templates with blank nodes over WHERE clauses that produce duplicate solutions; the resulting stores are RDF-equivalent to those of the set reading but contain more blank nodes.
- Lean: `repair_insert_witness` (on the witness the repaired insertion gives two distinct triples `_:n1000 ex:q 1`, `_:n1001 ex:q 1`); `repair_insert_length` (in general, one instantiated triple per solution of the sequence). Defect side: `update_insert_two_readings_differ`.
