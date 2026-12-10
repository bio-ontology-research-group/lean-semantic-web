# RdfSemantics: specification audit

## Documents audited

- RDF 1.1 Semantics, W3C Recommendation 25 February 2014, https://www.w3.org/TR/rdf11-semantics/
  (all sections read: 3-9 normative, 5.3, 6, 7.2.1, 8.1.1, 9.2.1 and Appendices A-D informative).
- RDF 1.2 Semantics, W3C Candidate Recommendation Draft 24 September 2026,
  https://www.w3.org/TR/rdf12-semantics/ (Sections 7-9, Appendix A "Entailment rules", Appendix B proofs).
- RDF 1.1 Concepts (https://www.w3.org/TR/rdf11-concepts/) and RDF 1.2 Concepts, for literal and
  language-tag value spaces.
- RDF 1.1 errata page, https://www.w3.org/2001/sw/wiki/RDF1.1_Errata (only editorial items for Semantics).
- GitHub tracker w3c/rdf-semantics: issues #44, #45, #46, #76, #102, #139, #185, #190, #202, #204
  (and PR #204 diff), searched for "complete", "closure", "container membership", "rdf:_1",
  "GrdfD1", "E-entails", "monotonic".

Saved copies: `/mnt/data2/leechuck/semweb-audit-scratch/rdf-semantics/src/`.

Repairs and Lean coverage table: `audit/semweb/repairs/rdf-semantics.md`.

Lean module: `Owl2Verify/SemWeb/RdfSemantics.lean` (compiles with zero errors and zero warnings;
all headline theorems depend only on `propext`, `Classical.choice`, `Quot.sound`).

## Findings

Note on normativity: the completeness theorem of Appendix A (RS-1 to RS-4) is in an informative
appendix ("This section is non-normative."), stated as a flat theorem and attributed to ter Horst; no
normative section repeats it. In the RDF 1.2 CRD it is only a conjecture: "these rules are postulated
to be complete ... If these rules are complete, they would give rise to the following completeness
result". Statements below about RDF 1.2 therefore refute the CRD's conjecture, not a claim. RS-5 is in
normative Sections 7.2 and 9.2 (plain paragraphs, no conformance requirement).

### RS-1: Appendix A completeness theorem fails for RDFS on IRIs that occur only in E
- Kind: 3 false claim
- Spec text: "If S is RDF (RDFS) consistent, then S RDF entails (RDFS entails) E just when the
  generalized RDF (RDFS) closure of S towards E simply entails E." (RDF 1.1 Semantics, Appendix A),
  together with Section 9.2: "Even the empty graph has a large number of RDFS entailments which are not
  RDF entailments, for example all triples of the form aaa rdf:type rdfs:Resource . where aaa is an
  IRI, are true in all RDFS interpretations."
- Defect: since RDF 1.1 made interpretations total on all IRIs, every IRI denotes a resource. The
  closure only contains terms of S, of the axioms and of literal values; an IRI occurring only in E is
  never in it. So the document's own Section 9.2 example contradicts its Appendix A theorem.
- Witness: S = empty graph, E = `ex:zzz rdf:type rdfs:Resource .`
- Lean: `rs1_completeness_fails_full r` additionally proves RDFS-consistency of the premise and
  entailment over full RDFS interpretations (`RdfsInterpS`, model `rdfsModel`). `rs1_completeness_fails r` proves `RdfsEntailsW [] E1 ∧ ¬ ClEntails (RdfsCl r [] E1) E1`
  (the entailment holds in every RDFS interpretation; no instance of E1 is in the RDF 1.1 RDFS closure,
  for either reading `r` of GrdfD1).
- Modelling gaps: datatypes are abstract elements. RDFS-consistency of the empty graph is now proved
  (`rs1_premise_rdfs_consistent`).
- Prior knowledge: KNOWN. w3c/rdf-semantics#46 (A. Zimmermann, Oct 2023); repaired in RDF 1.2 by applying
  rdfs4 to E ("Apply the rule GrdfD1 (and rdfs1 and rdfs4) but using E instead of S").
- Confidence: high.
- Normative/informative: theorem informative (Appendix A); the Section 9.2 sentence is normative.
- Practical impact: low; affects anyone using the RDF 1.1 appendix as a decision procedure.
- Review: CONFIRMED, witness rebuilt; theorem informative and already fixed in 1.2.

### RS-2: Appendix A completeness theorem fails for RDF on the value-space condition
- Kind: 3 false claim
- Spec text: Section 8: "For every IRI aaa in D, < x, I(aaa) > is in IEXT(I(rdf:type)) if and only if x
  is in the value space of I(aaa)"; Appendix A completeness statement as in RS-1.
- Defect: every RDF interpretation contains all strings and types them xsd:string, so the empty graph
  RDF-entails `_:x rdf:type xsd:string`. The RDF 1.1 rules only type literals that appear in S, so the
  closure of the empty graph has no triple with object xsd:string.
- Witness: S = empty graph, E = `_:x rdf:type xsd:string .` (likewise rdf:langString, and for RDFS
  `_:x rdf:type rdfs:Literal`).
- Lean: `rs2_completeness_fails r` proves `RdfConsistent [] ∧ RdfEntails [] E2 ∧
  ¬ ClEntails (RdfCl false r [] E2) E2`; consistency is proved by an explicit RDF interpretation
  (`rdfModel`).
- Modelling gaps: datatypes are abstract domain elements ("I(aaa) is the datatype identified by aaa"
  is not modelled); otherwise all RDF conditions for D = {rdf:langString, xsd:string} are transcribed.
- Prior knowledge: KNOWN. w3c/rdf-semantics#44 (P. Patel-Schneider, Sep 2023); rule rdfD1a added in RDF 1.2.
- Confidence: high.
- Normative/informative: value-space condition normative (Section 8); theorem informative.
- Practical impact: low.
- Review: CONFIRMED, witness rebuilt.

### RS-3: Appendix A adds container-membership axioms only for rdf:_n occurring in E, not in S
- Kind: 3 false claim (RDF 1.1 informative theorem); in RDF 1.2 it refutes the CRD's conjecture
- Corrected claim (referee): RDF 1.1's informative completeness theorem is false because step 2 adds
  CMP axioms only for rdf:_n in E, deviating from ter Horst's "S or G"; the 1.2 CRD's conjectured
  completeness inherits the error, which open PR #204 silently corrects.
- Spec text: "For each container membership property IRI which occurs in E, add the RDF (and RDFS)
  axiomatic triples which contain that IRI." (RDF 1.1 Appendix A, closure step 2; unchanged in the RDF 1.2
  CRD of 24 September 2026), with the completeness statement quoted in RS-1.
- Defect: axioms about an rdf:_n that occurs only in S (such as `rdf:_5 rdf:type rdf:Property` or
  `rdf:_5 rdf:type rdfs:ContainerMembershipProperty`) are never added, and no rule derives them. This
  holds even for plain RDF entailment, and it survives the RDF 1.2 additions (rdfD1a, GrdfD1 on E).
- Witness (RDF): S = `ex:a ex:p rdf:_5 .`, E = `ex:a ex:p _:x . _:x rdf:type rdf:Property .`
  Witness (RDFS): S = `ex:a rdf:_5 ex:b .`, E = `ex:a rdfs:member ex:b .`
- Lean: `rs3_rdf_completeness_fails v12 r` proves `RdfConsistent S3 ∧ RdfEntails S3 E3 ∧
  ¬ ClEntails (RdfCl v12 r S3 E3) E3` for both the RDF 1.1 closure (`v12 = false`) and the RDF 1.2 CRD
  closure (`v12 = true`). `rs3_rdfs_completeness_fails r` proves `RdfsEntailsW S3' E3' ∧
  ¬ ClEntails (RdfsCl r S3' E3') E3'` for the RDF 1.1 RDFS closure, through an invariant that rules out
  any triple with predicate rdfs:member.
- Modelling gaps: RDFS-consistency of S3' is now proved (`rs3_premise_rdfs_consistent`,
  full form `rs3_rdfs_completeness_fails_full`). The RDFS case is certified for the RDF 1.1 closure only; the RDF 1.2 RDFS additions
  (rdfs1 and rdfs4 on E, Grdfs14 for triple terms) leave the invariant intact by inspection but are
  not in Lean. The RDF 1.2 rule rdfD1a's fresh blank node is over-approximated by any blank node.
- Prior knowledge: PARTLY KNOWN. ter Horst's own procedure sent to the RDF WG in 2005 already reads
  "for each container membership property rdf:_i that appears in either S or G, add the four (RDF,
  RDFS) axiomatic triples"
  (https://lists.w3.org/Archives/Public/www-rdf-comments/2005OctDec/0003.html, found by the referee),
  so RDF 1.1 mis-transcribes its cited source. Open PR #204 (D. Arndt, 2 December 2026) restores
  "occurs in S or E" without naming the defect. Not in the errata or any issue.
- Confidence: high.
- Normative/informative: informative (Appendix A).
- Practical impact: low to moderate; a reasoner that follows the appendix literally misses
  `rdfs:member` and `rdf:Property` conclusions for container membership properties in the data.
- Review: CONFIRMED, novelty corrected to "transcription error from ter Horst 2005, being fixed by PR #204".

### RS-4: GrdfD1 and language-tagged strings: two readings, one of them incomplete
- Kind: 2 underspecified (editorial ambiguity in an informative appendix)
- Corrected claim (referee): the notation `"sss"^^ddd` in GrdfD1 leaves open whether language-tagged
  strings are matched; under the Turtle reading the closure is incomplete (witness E4), under the
  reading implied by listing rdf:langString in D it is not. An editorial ambiguity in an informative
  appendix, not a false theorem under the intended reading (the inclusive reading is probably the
  intended one: under the literal reading listing rdf:langString in D would be idle).
- Spec text: GrdfD1: "xxx aaa "sss"^^ddd . for ddd in D" ⇒ ""sss"^^ddd rdf:type ddd ." (RDF 1.1
  Appendix A; in RDF 1.2: "Any triple ttt such that "sss"^^ddd appears in ttt"), with step 4 "with
  D={rdf:langString, xsd:string)". Section 7.1 uses the same notation to exclude language-tagged
  strings: "For every other IRI aaa in D, I(aaa) is the datatype identified by aaa, and for every
  literal "sss"^^aaa, IL("sss"^^aaa) = L2V(I(aaa))(sss)".
- Defect: a language-tagged string is not written "sss"^^ddd, and Section 7.1 treats it separately. Read
  literally, no rule types `"chat"@fr` as rdf:langString, although rdf:langString is in D and the
  value-space condition entails the typing. Under the other reading ("any literal whose datatype IRI is
  ddd") the closure is complete for this witness. RDF 1.1 removed the RDF 1.0 rules for plain literals
  and added nothing in their place.
- Witness: S = `ex:a ex:p "chat"@fr .`, E = `ex:a ex:p _:x . _:x rdf:type rdf:langString .`
- Lean: `rs4_readings_diverge v12` proves `RdfConsistent S4 ∧ RdfEntails S4 E4 ∧
  ¬ ClEntails (RdfCl v12 false S4 E4) E4 ∧ ClEntails (RdfCl false true S4 E4) E4`. Under the literal
  reading the RDF 1.1 and RDF 1.2 CRD closures both miss E4; under the other reading the RDF 1.1 closure
  derives it.
- Modelling gaps: language tags are not checked against BCP 47; rdf:dirLangString literals are not in
  the term model.
- Prior knowledge: NOT FOUND (errata; tracker searches for "GrdfD1", "langString literal",
  "language-tagged"; PR #204 does not touch it).
- Confidence: medium. The defect is real only under the literal reading of the notation, and many
  readers will take the second reading.
- Normative/informative: informative (Appendix A).
- Practical impact: low; affects implementations of the appendix (e.g. rule engines matching on
  `^^`-typed literals only).
- Review: CONFIRMED-NARROWER, notational ambiguity; intended reading probably complete.

### RS-5: The monotonicity statements in Sections 7.2 and 9.2 are reversed
- Kind: 3 false claim (normative sections)
- Spec text: Section 7.2: "The more datatypes are recognized, the stronger is the entailment, so that if
  D ⊂ E and S E-entails G then S must D-entail G. Simple entailment is { }-entailment, i.e.
  D-entailment when D is the empty set, so if S D-entails G then S simply entails G." Section 9.2:
  "Since every RDFS interpretation is an RDF interpretation, if S RDFS entails E then S also RDF entails
  E; but RDFS entailment is stronger than RDF entailment." (Identical text in the RDF 1.2 CRD.)
- Defect: fewer interpretations means more entailments, so each implication goes the other way. The
  document's own example in 7.2.1 ("25.0" vs "25" as xsd:decimal) refutes the 7.2 sentences, and the 9.2
  example (`aaa rdf:type rdfs:Resource`) refutes the 9.2 sentence.
- Witness: with D = {xsd:decimal}, S = `ex:a ex:p "25.0"^^xsd:decimal .` D-entails
  G = `ex:a ex:p "25"^^xsd:decimal .` but does not simply entail it. The empty graph RDFS-entails but
  does not RDF-entail `ex:a rdf:type rdfs:Resource .`
- Lean: `rs5_dentails_not_simple` proves `DecEntails S5 G5 ∧ ¬ SimpleEntails S5 G5` (with a Herbrand
  countermodel). `rs5_rdfs_not_rdf` proves `RdfsEntailsW [] E5 ∧ ¬ RdfEntails [] E5`, where the RDF
  countermodel is a genuine RDF interpretation (`rdfModel []`).
- Modelling gaps: the xsd:decimal lexical-to-value map is implemented only for unsigned "d+" and
  "d+.d+" forms and leaves other strings unconstrained, which is sound for the entailment direction.
- Prior knowledge: KNOWN since 20 November 2026: w3c/rdf-semantics#202 (A. Zimmermann), open PR #203.
  Present since RDF 1.1 (2014) and not in the errata.
- Confidence: high (the claim is false). It reads like a slip in direction rather than a design issue.
- Normative/informative: normative sections (plain paragraphs), no conformance requirement attached.
- Practical impact: none on implementations; it misleads readers about the D-parameter.
- Review: CONFIRMED, the 9.2 sentence even contradicts its own premise.

## Checked and found sound

- Section 7.2 in the corrected direction: every E-interpretation is a D-interpretation when D ⊂ E
  (checked by hand; immediate from the definitions).
- Examples in 8.1.1 and 9.2.1: the boolean entailment, the boolean/integer RDF-unsatisfiability and the
  domain-based RDFS-unsatisfiability are correct (by hand).
- Appendix A, first and second worked examples: the conclusions are entailed and derivable as stated,
  apart from the `ex:e`/`ex:c` typo already fixed in RDF 1.2 (#139).
- Appendix C, skolemization property 3 ("if sk(G) simply entails H then there is H' ..."): the claim
  holds with H' = ks(H), assuming the blank nodes of H are disjoint from those of G. The written proof
  step "ks(A(H))=A(ks(H)) since the domains of A and ks are disjoint" is not literally valid when A maps
  into skolem IRIs, but the conclusion survives (by hand; informative).
- Interpolation lemma for finite graphs (by hand, following the Herbrand proof; the RDF 1.2 WG is
  re-proving it in #102). The written proof needs a separate case for the empty G, whose Herbrand
  universe is empty.

## Candidates rejected

- Contradiction between "ICEXT(I(rdf:langString)) is the set {I(E) : E a language-tagged string}"
  (lower-cased tags) and the value space "all pairs of a string with a language tag": RDF Concepts
  says "The value space of language tags is always in lower case", so the two agree.
- "The closures are finite" with infinite S: the appendix tacitly assumes finite graphs. Editorial.
- RDFS inconsistency and completeness: the theorem is explicitly conditioned on consistency, so this is
  not a defect. Detecting inconsistency is not claimed (see #46 discussion).
- D-entailment rules complete for arbitrary D: not claimed ("it is not possible to give a single
  syntactic criterion to detect all D-entailments").
- rdf:XMLLiteral / rdf:HTML: "MAY fail to recognize", no claim to check.
- Ill-typed rdf:langString literals ("￿"@en): already discussed in #41 (spec says none exist; consistent with Concepts).

## Not covered

- The lemma "if E is lean and E' is a proper instance of E, then E does not simply entail E'": it
  holds for finite graphs (an endomorphism onto a finite graph is a permutation), but the written proof
  skips the case where the subgraph is E itself, and infinite graphs were not checked.
- RDF 1.2 triple terms, Grdfs14, rdfs:Proposition (open issues #185, #190, #204). Not modelled.
- Appendix B finite-interpretation bounds (stated "without proof"). Not checked.
- No implementation test cases were written.
