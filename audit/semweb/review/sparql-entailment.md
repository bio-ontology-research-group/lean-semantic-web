# Review: sparql-entailment

Referee copies fetched 10 Dec 2026 under `/mnt/data2/leechuck/semweb-audit-scratch/sparql-entailment/review/`:
the Entailment Regimes REC (ent.html), the SPARQL 1.2 Entailment WD (ent12.html), the current editor's
draft (ent-ed.html, https://w3c.github.io/sparql-entailment/spec/), Update REC (upd.html), Query REC
(query.html), errata (errata.html). All headline theorems check with only standard axioms
(`propext`, plus `Classical.choice`/`Quot.sound` for SE-5); no sorry.

Document conventions relevant to all findings: the Entailment Regimes document marks informative
sections with "(Informative)" in the heading (3, 4.1, 6.1, 6.3, 6.4.5, 7.3, 7.4, 8.2, 8.3, 8.4.2, 9, 10,
11). Sections 1.3, 5, 5.1, 5.2, Appendix C are not so marked. The document has no RFC 2119 declaration,
so lowercase "must" in normative prose is not obviously weaker than the regime tables.

## SE-1: D-entailment (C2) admits non-canonical literals  -> CONFIRMED-NARROWER
- Quote check: all quotes verbatim. (C2) is in the D regime table (5.1, normative); "Furthermore, all
  literals in solutions must be the canonical representation of the corresponding data value." is in
  5.1 prose (not marked informative); the 5.2 sentence and Appendix C sentence verbatim. The OWL
  RDF-Based (6) and Direct (7.2) tables do say "if μ(x) is a literal, then μ(x) is in Lit(SG)".
- Closing text searched for: (a) (C1) only requires sk(P(BGP)) ground and D-entailed by sk(SG);
  "0100"^^xsd:decimal is D-entailed (same value), so (C1) does not exclude it. Skolemisation touches
  only blank nodes. No other vocabulary condition on literals. (b) FOUND, partially closing: 5.1
  normative-section prose "all literals in solutions must be the canonical representation of the
  corresponding data value". Read together with (C2), solutions are canonical and in Lit(SG), hence
  finite. So the regime read as a whole is finite; only the table's formal (C2) is wrong. (c) Errata:
  nothing. SPARQL 1.2 WD and current editor's draft keep the identical (C2) wording.
- Witness rebuilt: SG `ex:s ex:p "100"^^xsd:decimal`, BGP `ex:s ex:p ?x`. Literal branch of (C2):
  canonical literal of "0…0100"^^xsd:decimal is "100"^^xsd:decimal ∈ Lit(SG); the "occurs in SG" clause
  attaches to "otherwise" (non-literals). The alternative parse (literal must also occur in SG) is
  refuted by the 5.2 example, whose expected answers "100.5"^^xsd:decimal and "100"^^xsd:decimal do
  not occur in SG. Also "100"^^xsd:integer etc. pass. So the table condition alone gives infinitely many
  answers, and contradicts the 5.2 worked example ("yields two answers").
- Lean vs claim: `C2_D` is a faithful transcription; weak D semantics is a sound under-approximation
  (every D-interpretation induces a weak one, so weak entailment implies D-entailment). The theorem is
  about the table condition only; it does not (and cannot) show that the regime read with the 5.1
  sentence is infinite. `D_regime_solutions_not_canonical` correctly certifies the prose/table clash.
- Prior knowledge: not found in errata, w3c/sparql-entailment issues (#37, #46 rewrite the boxes but
  keep this C2), or Glimm & Krötzsch 2010. NOT FOUND IN PRIOR WORK stands.
- Importance: a drafting slip with a clear intended reading (OWL wording); matters for anyone
  formalising or test-generating from the table; no implementation affected.
- Corrected claim: The D regime's formal condition (C2) does not restrict literal bindings to canonical
  literals and so, taken alone, admits infinitely many lexical variants, contradicting the 5.1 prose
  requirement, the 5.2 worked example and the finiteness claims; the intended wording is the one used in
  Sections 6 and 7.2.

## SE-2: multiplicity via unrestricted σ is unbounded  -> CONFIRMED
- Quote check: verbatim in all six regime tables (normative); Section 1.3 and RDFS table quotes
  verbatim.
- Closing text searched for: does any vocabulary restriction apply to σ? No: (C2) says "For each
  variable x in V(BGP)", and Section 3.4 (informative) states explicitly "Since (C2) only operates on
  the variables in the query, only (C1) is relevant in this case." (C1) forbids σ to blank nodes only
  (groundness). Query 18.3 counts σ with P(BGP) ⊆ G (finite); 18.7 only says regimes "should provide
  conditions to prevent trivial infinite solution multisets". Entailment doc claims finiteness (1.3,
  RDFS/D/OWL tables, App. C). No erratum; editor's draft and issue #46 retain the multiplicity
  sentence unchanged; issue #37 (pfps, infinite RDFS consequences such as `x rdf:type rdfs:Resource`)
  was closed as "adequately addressed", which holds for variables only.
- Witness rebuilt: empty graph, RDF regime, `{ _:b rdf:type rdf:Property }`. μ = ∅ is a possible
  solution; for σn(_:b)=rdf:_n, sk(P(BGP)) is ground and RDF-entailed by the empty graph (axiomatic);
  (C2) vacuous. Infinitely many σ, so "the maximal number of distinct σ" does not exist. Same under
  RDFS with `[] rdf:type rdfs:Resource` and any IRI. No sensible reading restricts σ.
- Lean vs claim: `qualifiesRDF` omits (C2), legitimately (BGP2 has no variables, proved). Weak RDF
  semantics sound (axiomatic triples hold in every RDF interpretation). Theorem shows unboundedly many
  qualifying σ, which is exactly the claim; multiplicity itself is not defined as a Lean function,
  acceptable. OWL Direct / inconsistent-graph variants are argued only, as the report says.
- Prior knowledge: NOT FOUND (errata, GitHub issues #37/#46, WG threads cited). Agree.
- Importance: COUNT/duplicates under entailment with BGP blank nodes are undefined by the text;
  implementations silently bound σ. Still present in the SPARQL 1.2 drafts, so worth reporting there.
- Corrected claim: none.

## SE-3: RIF regime has no vocabulary condition; App. C finiteness claim false  -> CONFIRMED
- Quote check: verbatim (8.1 table, App. C, Section 1.3; RIF-RDF 3.2.1.3 condition 6 verbatim in the
  saved rif-rdf copy). 8.3, which discusses safety, is informative.
- Closing text searched for: no (C2) in the RIF table; App. C itself says "All entailment regimes, but
  the RIF entailment regime, require that bindings are only taken from a vocabulary". Section 1.3
  already concedes RIF finiteness "is not always guaranteed" (so the non-finiteness is partly
  acknowledged); App. C's sentence contradicts it. Editor's draft unchanged.
- Witness rebuilt: `ex:s ex:p "1"^^xsd:integer`, empty safe document; condition 6 maps "01"^^xsd:integer
  and "1"^^xsd:integer to the same IC value, so every leading-zero variant is RIF-Simple entailed;
  infinite answers independent of rules/safety.
- Lean vs claim: `solRIF` transcribes the table (ground, well-formed, entailed); weak value semantics is
  a sound restriction of common RIF-RDF interpretations. Matches the claim.
- Prior knowledge: PARTLY KNOWN (Section 1.3's own caveat); the rule-independent literal witness and the
  App. C contradiction not found elsewhere. Agree.
- Importance: low; few RIF-regime implementations.
- Corrected claim: none (keep the PARTLY KNOWN label prominent).

## SE-4: INSERT blank nodes with duplicate solutions  -> CONFIRMED-NARROWER
- Quote check: 4.2.3, 4.2.4, 3.1.3 and Query 16.2/16.2.1 verbatim. 4.2.3 adds: "The function skμ
  guarantees that "fresh" blank nodes in the QuadPattern are re-instantiated "per solution" μ
  (analogous to the treatment of blank nodes in CONSTRUCT templates ...)".
- Closing text searched for: the Query spec uses `{ f(μ) | μ in Ω }` as a multiset comprehension
  (e.g. Extend in 18.5), so "μ in eval'(...)" can iterate with multiplicity, and skμ yields "a new,
  unique blank node" per application. Under that reading the formal model agrees with CONSTRUCT
  ("one blank node created for each query solution"). The auditor's reading (sk a function of μ, set
  collapses) is also available, since the 4.2.1 note calls the argument of Dataset-UNION "a set of
  datasets". So the ambiguity is inside the formal model, not a clear formal-vs-prose contradiction.
- Witness rebuilt: correct; the two readings give `{_:n ex:q 1}` vs `{_:n1 ex:q 1. _:n2 ex:q 1}`. These
  stores are not isomorphic but are RDF-equivalent (each simple-entails the other); the difference is
  observable by COUNT or later blank-node-matching updates.
- Lean vs claim: `insertFormal` hard-codes the collapsing reading (sk = bnode(1000+μ)); the theorem only
  computes two hand-chosen functions and does not show that the text forces collapse. Adequate for
  "two readings differ", not for "the formal model collapses".
- Prior knowledge: not found (errata, sparql-update issues). NOT FOUND stands.
- Importance: minor (equivalent graphs, different triple counts).
- Corrected claim: Update 4.2.3-4.2.4 do not say whether duplicate WHERE solutions get separate fresh
  blank nodes; one reading of the set-builder and of "unique ... to each μ" gives one blank node, the
  CONSTRUCT-aligned reading gives one per duplicate, yielding equivalent but non-isomorphic stores.

## SE-5: request sequencing never aborts in the formal model  -> REFUTED
- Quote check: quotes verbatim but mislocated: the "MUST abort the sequence of operations" sentence is
  in the Section 3 introduction, not Section 2 (only "Each request SHOULD be treated atomically" is in
  2.2); the CREATE sentence is in 3.2.1, not 3.2.3 (3.2.3 is COPY).
- Closing text searched for: 4.1.2 defines every operation as atomic, "the result is either GS' or GS
  (in case of error)": the formal model describes effects and leaves when errors occur to the prose.
  Failure of CREATE on an existing graph is only SHOULD; an implementation that does not fail conforms
  to both prose and formal model, and the formal Tr result equals its behaviour.
- Witness rebuilt: the two outcomes correspond to two conformant choices permitted by a SHOULD, i.e.
  a behaviour the spec explicitly leaves open; no MUST-level failure case was shown where the formal
  model contradicts the prose (MUST failures such as "graph may not be created" concern store
  capabilities the formal model does not represent at all).
- Lean vs claim: `proseCreateThenInsert` makes CREATE failure mandatory, which overstates the SHOULD;
  the theorem shows only that two different functions differ.
- Prior knowledge: n/a.
- Importance: none beyond "the formal model does not model failure propagation", a missing feature.
- Corrected claim (if kept at all, as a note): Table 1's Tr(Tr(GS,R1),R2) does not express the
  prose's failure-abort rule; the formal model is an effect semantics for successful requests.

## Positive results spot-checked
- RDF/RDFS (C2) bounds variable bindings to terms(SG) ∪ rdf(s)V-Minus, including inconsistent graphs:
  agreed (the only infinity is through σ, SE-2).
- OWL RDF-Based/Direct (C2) wording forces Lit(SG): agreed (quoted above).
- Rejected candidates (Dataset-UNION Gj typo = errata-update-2; informative "four solution triples")
  correctly rejected.

## Overall
SE-1, SE-2, SE-3 survive; SE-1 must be narrowed because the normative 5.1 prose states the canonical
requirement the table omits. SE-2 is the strongest finding (all regimes, still in SPARQL 1.2 drafts,
explicitly confirmed by Section 3.4's remark that (C2) only constrains variables). SE-4 is an ambiguity
within the formal model, not a formal-vs-prose contradiction. SE-5 should be dropped or demoted to a
note: the divergence is licensed by a SHOULD. Fix section numbers in SE-5's quotes.
