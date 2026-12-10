# SparqlEntailment: specification audit

## Documents audited

- SPARQL 1.1 Entailment Regimes, W3C Recommendation 21 March 2013,
  https://www.w3.org/TR/sparql11-entailment/ . Read in full: Sections 1.3, 2 (RDF), 3 (informative notes),
  4 (RDFS), 5 (D), 6 (OWL 2 RDF-Based), 7 (OWL 2 Direct incl. 7.1.3 variable typing, 7.2 table),
  8 (RIF Core), 9-11, Appendix B (BGP-to-OWL parsing), Appendix C (proofs).
- SPARQL 1.1 Update, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-update/ .
  Read: Sections 2, 3 (prose for INSERT DATA, DELETE DATA, DELETE/INSERT, LOAD, CLEAR, CREATE, DROP),
  4 (formal model) in full.
- Supporting: SPARQL 1.1 Query Section 16.2 (CONSTRUCT), https://www.w3.org/TR/sparql11-query/ ;
  RIF RDF and OWL Compatibility (Second Edition), Section 3.2, https://www.w3.org/TR/rif-rdf-owl/ ;
  SPARQL 1.2 Update editor's draft, https://w3c.github.io/sparql-update/spec/ (formal model unchanged
  on the points below).
- Errata: https://www.w3.org/2013/sparql-errata (errata-update-1..3, errata-entailment-1; none touches
  the findings below). Mailing lists: public-rdf-dawg-comments 2011Jul/0001 (Zimmermann review of the
  entailment draft and WG reply), public-rdf-dawg 2010JanMar/0342-0349 and 2011OctDec/0033 (WG discussion
  of C2 and canonical literals). Literature: Glimm & Krötzsch, "SPARQL beyond subgraph matching", ISWC 2010.
- Saved copies: `/mnt/data2/leechuck/semweb-audit-scratch/sparql-entailment/src/`.

Status note: Appendix C ("Proofs") is not marked informative; Sections 3, 4.1, 6.1, 6.3, 7.3, 8.2, 8.3,
9, 10, 11 are informative. The regime tables (Sections 2, 4, 5.1, 6, 7.2, 8.1) are normative.

Repairs for every finding, with Lean theorems `repair_*` and a Lean coverage table: `audit/semweb/repairs/sparql-entailment.md`.

## Findings

### SE-1: The D-entailment table condition (C2) does not require canonical literals; taken alone it admits infinitely many answers
- Kind: 3 false claim, narrowed: the formal table condition contradicts the 5.1 prose, the 5.2 worked example and the finiteness claims; the regime read together with the 5.1 prose is finite
- Normative status: (C2) is in the D regime table (normative); Sections 5, 5.1, 5.2 and Appendix C are not marked informative.
- Review: CONFIRMED-NARROWER, the 5.1 prose sentence "all literals in solutions must be the canonical representation" closes the gap if read as part of the definition; only the table's (C2) is wrong.
- Corrected claim: The D regime's formal condition (C2) does not restrict literal bindings to canonical literals and so, taken alone, admits infinitely many lexical variants, contradicting the 5.1 prose requirement, the 5.2 worked example ("yields two answers") and the finiteness claims; the intended wording is the one used in Sections 6 and 7.2.
- Spec text: D-entailment regime table, Query Answers: "(C2) For each variable x in V(BGP), if μ(x) is a literal with "lc"^^dc the canonical literal for μ(x), then "lc"^^dc is in Lit(SG) and μ(x) occurs in SG or in dV-Minus otherwise." Claimed effect, Section 5.1: "Furthermore, all literals in solutions must be the canonical representation of the corresponding data value." and table: "In the presence of an inconsistency the conditions on solutions still guarantee that answers are finite." Section 5.2: "Condition (C2) uses the set Lit(SG) to make sure that only the canonical literals can occur in solutions, which guarantees finiteness of the answers." Appendix C: "Since the defined vocabularies are finite, it is immediate that any BGP over any AG results in finite answers." (https://www.w3.org/TR/sparql11-entailment/, Sections 5.1, 5.2, Appendix C)
- Defect: (C2) as written constrains only the canonical form of a literal binding, not the binding. Every lexical variant of a value whose canonical literal is in Lit(SG) passes (C2), and is D-entailed. Section 5.2 itself lists exactly these bindings ("0100"^^xsd:decimal, "00100"^^xsd:decimal, "100"^^xsd:integer, "00100"^^xsd:short) as what the restriction is meant to exclude, yet the normative condition admits them. The OWL 2 RDF-Based (Section 6) and Direct (Section 7.2) regimes write the condition correctly ("μ(x) is in Lit(SG)"); the D regime does not. The 5.1 prose sentence states the intended requirement, so the defect is a drafting slip in the formal condition, not an infinite regime when all normative text is read together. The parse in which a literal must also occur in SG is ruled out by the 5.2 example, whose expected answers do not occur in SG. The SPARQL 1.2 Entailment draft and editor's draft keep the identical (C2) wording.
- Witness: SG = `ex:s ex:p "100"^^xsd:decimal .`, BGP `ex:s ex:p ?x`. For every n, μn(?x) = n zeros followed by "100", typed xsd:decimal, is a solution: well-formed, ground, D-entailed (same value), and its canonical literal "100"^^xsd:decimal is in Lit(SG). Infinitely many distinct solutions.
- Lean: `D_regime_infinite_answers` (an injective ℕ-indexed family of solutions under the transcribed table condition (C2) alone, for any finite vocabulary dV-Minus; it does not and cannot show the regime read with the 5.1 sentence is infinite); `D_regime_solutions_not_canonical` (each μn, n ≥ 1, is not canonical, contradicting the prose); `C2_fixed_finite` (with the repair "μ(x) ∈ Lit(SG)" every binding lies in the finite list Lit(SG) ++ terms(SG) ++ dV-Minus); `C2_fixed_rejects_variants` (the repair rejects all μn, n ≥ 1).
- Modelling gaps: entailment is a weak semantics keeping only IL(lit) = value and IRI/triple interpretation; every D-interpretation restricts to it, so the entailments used are genuine D-entailments. Only integer-valued numeric literals with leading-zero variants are modelled; canonical datatype taken as the primitive type xsd:decimal, as Section 5.1 suggests. SG is ground, so the Skolemization is the identity.
- Prior knowledge: NOT FOUND (also checked by the referee: w3c/sparql-entailment GitHub issues #37, #46 rewrite the boxes but keep this C2). The WG discussed the need for canonical forms (public-rdf-dawg 2011OctDec/0033) and Zimmermann's review (public-rdf-dawg-comments 2011Jul/0001) flagged a swapped dt/pdt in Lit(SG) and C2 inconsistency between sections, but not this gap; no erratum.
- Confidence: high that the table condition is wrong; the practical effect is limited because the 5.1 prose gives the intended reading.
- Practical impact: low for implementations, which canonicalise on load (as Section 5.2 recommends); the defect is in the normative definition a test-suite or proof would rely on.

### SE-2: Multiplicity counts blank-node mappings σ that no condition bounds; multiplicities can be infinite
- Kind: 1 purpose-not-achieved (finiteness of the answer multiset)
- Normative status: the multiplicity sentence and (C1)/(C2) are in all six regime tables (normative); Section 1.3 and Appendix C are not marked informative. Section 3.4 (informative) confirms the reading: "Since (C2) only operates on the variables in the query, only (C1) is relevant in this case."
- Review: CONFIRMED, no condition restricts σ; the multiplicity sentence is unchanged in the SPARQL 1.2 drafts.
- Spec text: RDF regime table (identical wording in RDFS, D, OWL RDF-Based, OWL Direct, RIF): "there is an RDF instance mapping σ from B(BGP) to RDF-T such that dom(σ)=B(BGP) ..."; "(C2) For each variable x in V(BGP), μ(x) occurs in SG or in rdfV-Minus."; "The multiplicity of μ in the multiset of solutions is the maximal number of distinct RDF instance mappings σ that yield a pattern instance mapping P = (μ, σ) for which μ is a solution." Section 1.3: "the entailment regimes will define a (finite) vocabulary from which bindings can be taken." RDFS table: "In the presence of an inconsistency the conditions on solutions still guarantee that answers are finite." (Sections 2, 4, 5.1, 6, 7.2, 8.1, Appendix C)
- Defect: (C1) requires only that sk(P(BGP)) be ground and entailed; (C2) restricts only μ on V(BGP). The images of the BGP's own blank nodes under σ are unrestricted, yet each distinct σ adds one copy of μ. When infinitely many ground instances of a blank node are entailed (axiomatic triples, literal lexical variants, owl:Thing membership, any inconsistent graph), "the maximal number of distinct σ" does not exist and the solution multiset is infinite. For simple entailment (subgraph matching) σ ranges over the finite graph, which is why the issue does not arise in SPARQL Query.
- Witness: RDF regime, empty graph, `SELECT * WHERE { [] rdf:type rdf:Property }`. The empty μ is a solution; σn(_:b) = rdf:_n qualifies for every n ≥ 1 (axiomatic triple). COUNT(*) has no value. D variant without axiomatic triples: SG = `ex:s ex:p "100"^^xsd:decimal`, BGP `ex:s ex:p []`, σn = lexical variants. OWL Direct variant (not certified): BGP `_:b rdf:type owl:Thing`, σ(_:b) = any IRI. RDFS-inconsistent graph: σ(_:b) arbitrary.
- Lean: `OWLDirect_multiplicity_unbounded` (OWL Direct variant: for every ontology, every σn(_:b) = fresh individual makes ClassAssertion(owl:Thing σn) entailed, adding no property axiom; legality and (C3) only through that premise); `RDF_multiplicity_unbounded` (injective family σn, each passing well-formedness, RDF entailment and (C1), over the empty graph); `RDF_multiplicity_no_maximum` (for every m, m+1 distinct qualifying σ); `D_multiplicity_unbounded` (the D variant).
- Modelling gaps: weak RDF semantics keeps only the axiomatic triples rdf:_n rdf:type rdf:Property (true in every RDF interpretation); the OWL Direct variant is formalised with the Direct Semantics core of `Owl2Verify.Certify`, with legality of P(BGP) and (C3) reduced to "no property axioms added"; the inconsistent-graph variant is argued, not formalised.
- Prior knowledge: NOT FOUND. GitHub issue w3c/sparql-entailment #37 (infinite RDFS consequences such as `x rdf:type rdfs:Resource`) was closed as adequately addressed, which holds for variables only; issue #46 keeps the multiplicity sentence. Glimm & Krötzsch (ISWC 2010) and the WG threads discuss finiteness of bindings for variables, not multiplicity via BGP blank nodes. No erratum.
- Confidence: high for the RDF and D witnesses (both readings of "for which μ is a solution" give infinitely many σ); medium for the OWL Direct variant (depends on legality of an undeclared IRI as individual under C3, which OWL 2 DL permits).
- Practical impact: COUNT, SUM and duplicate-sensitive results over BGPs with blank nodes are undefined by the text; implementations restrict σ to graph terms (as for variables), a behaviour the spec does not state.

### SE-3: RIF Core regime has no vocabulary condition; answers are infinite even with an empty safe rule set
- Kind: 3 false claim (Appendix C) / internal contradiction with Section 1.3
- Normative status: RIF regime table (normative), Appendix C and Section 1.3 (not marked informative); Section 8.3 on safety is informative.
- Review: CONFIRMED, literal-by-value semantics makes answers infinite regardless of rules; PARTLY KNOWN via Section 1.3's own caveat.
- Spec text: RIF regime table: "A solution mapping μ is a solution for BGP from G under RIF-Simple entailment if dom(μ) = V(BGP) and there is an RDF instance mapping σ ... such that sk(P(BGP)) are ground, well-formed RDF triples that are RIF-Simple entailed by the RIF-RDF combination ..." Appendix C: "For the RIF entailment regime finiteness and uniqueness follows from the safety conditions." Contrast Section 1.3: "... finite for most entailment regimes herein (with the exception of RIF, where finiteness is not always guaranteed, see details below in Section 8.3)". RIF RDF and OWL Compatibility, 3.2.1.3, condition 6: "IL((s, d)) = IC("s"^^d) for every well-typed literal (s, d) in VTL".
- Defect: There is no (C2) in the RIF regime. Because common RIF-RDF interpretations map well-typed literals to their values, every lexical variant of a literal in the data is RIF-Simple entailed; safety of the rule set does not help, since the infinity comes from literal values, not rules. Appendix C's claim is false, and it contradicts Section 1.3.
- Witness: graph `ex:s ex:p "1"^^xsd:integer .` plus `<r> rif:usedWithProfile <http://www.w3.org/ns/entailment/Simple>` with r an empty `Document(Group())`; BGP `ex:s ex:p ?x`; solutions "1", "01", "001", ... ^^xsd:integer.
- Lean: `RIF_regime_infinite_answers` (injective family of solutions; entailment modelled by literal-by-value interpretation).
- Modelling gaps: RIF-Simple entailment modelled by the weak value semantics (condition 6 plus IRI interpretation); a model of the combination with an empty rule set restricts to such an interpretation, so the entailment is genuine.
- Prior knowledge: PARTLY KNOWN. Section 1.3 itself admits RIF finiteness "is not always guaranteed"; the contradiction with Appendix C and the literal-variant witness (independent of rules) were not found in errata or the comment archive.
- Confidence: high.
- Practical impact: low; few RIF-regime implementations exist.

### SE-4: INSERT with blank nodes: the formal model does not say whether duplicate WHERE solutions get separate fresh blank nodes
- Kind: 2 underspecified (ambiguity within the formal model; two readings, different stores)
- Normative status: Update Section 4 (formal model) and 3.1.3 are normative.
- Review: CONFIRMED-NARROWER, the ambiguity is inside the formal model (a multiset reading of "μ in eval'(...)" agrees with CONSTRUCT), not a clear formal-vs-prose contradiction.
- Corrected claim: Update 4.2.3-4.2.4 do not say whether duplicate WHERE solutions get separate fresh blank nodes; one reading of the set-builder and of "unique ... to each μ" gives one blank node, the CONSTRUCT-aligned reading gives one per duplicate, yielding RDF-equivalent but non-isomorphic stores.
- Spec text: Update 4.2.4: "Dataset(QuadPattern, P, DS, GS ) = Dataset-UNION( { Dataset(QuadPattern, μ, DS, GS) | μ in eval'(DS(DG),P) } )"; 4.2.3: "skμ(TriplesTemplate) stands for replacing any blank nodes occurring in the TriplesTemplate with a new, unique blank node (unique to the current update request and to each μ ...)". Prose 3.1.3: "Blank nodes that appear in an INSERT clause operate similarly to blank nodes in the template of a CONSTRUCT query, i.e., they are re-instantiated for any solution of the WHERE clause". Query 16.2: "The result is an RDF graph formed by taking each query solution in the solution sequence ..."; 16.2.1: "there will be different blank nodes for triples generated by different query solutions."
- Defect: Read as a set comprehension with skμ a function of μ (the 4.2.1 note calls the argument of Dataset-UNION "a set of datasets"), duplicate solutions collapse to one blank node. Read as a multiset comprehension, as the Query spec uses `{ f(μ) | μ in Ω }`, with skμ giving "a new, unique blank node" per application, the model agrees with CONSTRUCT (one blank node per element of the solution sequence). The text does not decide between them.
- Witness: data `ex:a ex:p 1 . ex:b ex:p 1 .`; `INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }`. Set reading: one triple `_:n ex:q 1`. Multiset/CONSTRUCT reading: two triples with distinct blank nodes. The two stores are RDF-equivalent (each simple-entails the other) but differ under COUNT and later blank-node-matching updates.
- Lean: `update_insert_two_readings_differ` (reading A, `insertSetReading`, yields only the triple templ(1001,1); reading B, `insertMultisetReading`, yields two distinct triples). It shows the readings diverge, not that the text forces either.
- Modelling gaps: solutions reduced to one variable value; fresh blank node choice modelled as bnode(1000+μ) (formal) and bnode(1000+position) (prose); any injective choice gives the same counts.
- Prior knowledge: NOT FOUND (errata, comments archive, SPARQL 1.2 Update draft, which keeps the same text).
- Confidence: medium that the text admits both readings.
- Practical impact: minor (equivalent graphs, different triple counts); affects INSERT ... WHERE with projecting subqueries.

## Checked and found sound

- RDF and RDFS regimes: for variables, (C2) does bound bindings to terms(SG) ∪ rdf(s)V-Minus, a finite set, also for inconsistent graphs; the failure of finiteness is only through σ (SE-2). The (C1) Skolemisation does prevent co-reference across solutions (condition 3 of SPARQL Query 18.7) for consistent graphs: bindings to blank nodes must be blank nodes of SG.
- OWL 2 RDF-Based and Direct regimes: their (C2) wording "μ(x) is in Lit(SG)" does force canonical literals; with the repaired D wording, finiteness of variable bindings holds (`C2_fixed_finite`).
- Inconsistency handling: RDF/RIF ("no inconsistency handling required"), RDFS/D/RDF-Based ("MAY raise ... SHOULD ... if it determines"), Direct ("MUST raise an error") differ by design; Section 1.3 says each regime defines its own handling, so this is not a contradiction.
- Update: DELETE templates, DELETE DATA and DELETE WHERE with blank nodes are excluded by the grammar (Note 9), consistent with the formal skμ (fresh nodes would delete nothing, as the prose says). INSERT DATA blank nodes: formal skμ with μ = {} gives fresh nodes disjoint from GS, as the prose says. Unbound variables / illegal triples dropped in both prose and formal model. OpDeleteInsert evaluates the WHERE clause once on the pre-state and deletes before inserting, as the prose says.

## Candidates rejected

- (former SE-5, REFUTED on review) "Formal request sequencing Tr(Tr(GS,R1),R2) never aborts, while the prose says failure MUST abort the request": CREATE of an existing graph only SHOULD fail (Update 3.2.1: "If the graph already exists, then a failure SHOULD be returned"), and 4.1.2 says each operation's "result is either GS' or GS (in case of error)", so an implementation that does not fail conforms to both; the formal model is an effect semantics for successful requests and does not model failure propagation (the "MUST abort" sentence is in the Section 3 introduction). Lean model removed.

- Dataset-UNION typo `Gj`/`irij` for `G'j`/`iri'j`: known erratum errata-update-2.
- "Answers with literals in subject position": excluded by well-formedness, as stated.
- Section 3.4 claims the empty graph gives "four solution triples from rdfV-Minus" for `?x rdf:type rdf:Property`: depends on the RDF 2004 vocabulary count; informative, not pursued.
- Plain and language-tagged literals under the RDF-Based / Direct regimes: Lit(SG) is defined only over `"l"^^dt` literals, so a strict reading would never return `"abc"` or `"abc"@en`; the OWL 2 structural reading (plain literals as xsd:string / rdf:PlainLiteral) avoids this. Too reading-dependent to report.
- Property paths and aggregates under entailment: explicitly left unspecified (informative Section 10, 3.5); not a defect.
- Update: Clear/Create on missing/existing graph return GS in the formal model, consistent with "GS (in case of error)" for a single operation.

## Not covered

- Detailed check of Appendix B parsing (CP 1-4) against the OWL 2 RDF mapping, e.g. whether every legal BGP has a unique parse; and the interaction of (C3) with OWL 2 DL global restrictions on the queried ontology.
- OWL 2 Direct regime for anonymous individuals in the BGP (σ over AI(BGP)) beyond the owl:Thing multiplicity witness.
- LOAD semantics (blank-node standardisation) and USING/USING NAMED dataset construction (explicitly implementation-dependent).
- No implementation tests were run.
