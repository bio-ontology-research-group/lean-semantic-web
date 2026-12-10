# Review: rdf-semantics

Referee re-fetched https://www.w3.org/TR/rdf11-semantics/ (byte-identical to the auditor's copy) and
https://www.w3.org/TR/rdf12-semantics/ (CRD 24 September 2026), plus issues #76, #109, #190, #194,
#196, #199, #202, #70 and PRs #203, #204 of w3c/rdf-semantics (saved under
`/mnt/data2/leechuck/semweb-audit-scratch/rdf-semantics/review/`). `#print axioms` on all seven
headline theorems: only `propext`, `Classical.choice`, `Quot.sound`.

## Status of the Appendix A completeness theorem (applies to RS-1 to RS-4)

- RDF 1.1: heading "A. Entailment rules (Informative)This section is non-normative." Conformance
  (Section 2): "As well as sections marked as non-normative, ... Everything else in this
  specification is normative." So the theorem ("With the generalized syntax, these rules are
  complete for both RDF and RDFS entailment. Stated exactly: ...") is informative. It is stated as
  a flat theorem, attributed to ter Horst ("who also proved completeness and complexity results
  for the rule sets", Acknowledgements).
- No normative section repeats it. The only normative pointer to algorithms is Section 5: "RDF can
  be interpreted using finite structures, supporting decidable algorithms. Details are given in
  Appendix B." (Appendix B, also informative, not Appendix A.) Section 5.3 (informative) points to
  Appendix C for proofs of simple entailment only.
- RDF 1.2 CRD: the appendix is non-normative and the claim is now hedged: "these rules are
  postulated to be complete ... If these rules are complete, they would give rise to the following
  completeness result". In 1.2 it is a conjecture under open discussion (#190, PR #204), not a
  claim. The report does not mention this hedge; RS-3/RS-4 statements about "the RDF 1.2 CRD" must
  say "refutes the CRD's conjecture", not "false claim".
- The informative appendix also says (RDF 1.1) "Every RDF(S) closure ... will contain all RDF(S)
  tautologies which can be expressed using the vocabulary of the original graph", which shows the
  authors reasoned about S's vocabulary only; it does not rescue the theorem.

## RS-1: completeness fails for RDFS on IRIs only in E  -> CONFIRMED
- Quote check: both quotes verbatim (Appendix A; Section 9.2 normative). Theorem informative.
- Closing text searched for: a restriction of the theorem to E's vocabulary within S; not found.
- Witness rebuilt: S = {}, E = `ex:zzz rdf:type rdfs:Resource`. RDF 1.1 interpretations are total
  on IRIs, ICEXT(rdfs:Resource) = IR, so entailed. Closure steps 1-4 only introduce terms of S,
  of the axioms and of literals; `ex:zzz` never appears. Holds.
- Lean vs claim: `RdfsEntailsW` quantifies over a superset of RDFS interpretations (fields
  `res_all`, `axRdfsCmp`, `cmp_sub`, `sub_prop` are all genuine RDFS conditions), so the
  entailment conjunct implies genuine RDFS entailment. `RdfsCl` transcribes steps 1-4 faithfully.
  Gap: RDFS-consistency of {} is not in the theorem (trivially true; paper argument suffices).
- Prior knowledge: KNOWN, #46 (Zimmermann, Oct 2023), repaired in 1.2 ("using E instead of S").
- Importance: low; informative appendix, already fixed.

## RS-2: completeness fails for RDF on the value-space condition  -> CONFIRMED
- Quote check: verbatim (Section 8 normative; Appendix A informative).
- Witness rebuilt: every RDF interpretation has all XML-valid strings in ICEXT(xsd:string), so
  {} entails `_:x rdf:type xsd:string`; with S = {} no literal is present, GrdfD1 never fires,
  no axiom has object xsd:string. Holds.
- Lean vs claim: consistency proved by `rdfModel`; the model does not make I(xsd:string) "the
  datatype identified by" it (stated gap), which makes `RdfConsistent` slightly weaker than real
  consistency, harmless for {}.
- Prior knowledge: KNOWN, #44 (Patel-Schneider, Sep 2023), rule rdfD1a in 1.2.
- Importance: low.

## RS-3: container-membership axioms only for rdf:_n in E  -> CONFIRMED (novelty to correct)
- Quote check: RDF 1.1 step 2 "For each container membership property IRI which occurs in E, add
  the RDF (and RDFS) axiomatic triples which contain that IRI." Verbatim; identical in the 1.2 CRD.
  Step 3 adds rdf:_1 axioms only if step 2 added nothing. Word by word, axioms for an rdf:_n that
  occurs only in S are never added.
- Closing text searched for: any rule deriving `rdf:_n rdf:type rdf:Property` or
  `... rdfs:ContainerMembershipProperty` from occurrence in object/subject position; none (rdfD2
  only fires on predicates; nothing yields the CMP typing).
- Witness rebuilt (RDF): S = `ex:a ex:p rdf:_5`. Entailed: RDF axiom `rdf:_5 rdf:type
  rdf:Property` holds in every RDF interpretation, map `_:x` to rdf:_5. Closure: E has no CMP IRI,
  so step 3 adds rdf:_1 axioms only; rdfD2 gives `ex:p rdf:type rdf:Property`; the only instance
  of `ex:a ex:p _:x` forces `_:x = rdf:_5`, and `rdf:_5 rdf:type rdf:Property` is never derived.
  RDFS witness (`ex:a rdf:_5 ex:b` / `ex:a rdfs:member ex:b`) also holds: rdfs12 needs the
  missing CMP typing. Both survive the 1.2 additions (rdfD1a gives only blank-node typings).
- Lean vs claim: RDF case fully certified incl. consistency, for both 1.1 and 1.2 closures and both
  GrdfD1 readings. RDFS case: `RdfsEntailsW` weakening is in the sound direction (see RS-1), so
  the theorem does mean "entailed, not derived"; missing only the RDFS-consistency premise of a
  one-triple, literal-free graph (true: in RDF 1.1 only literals/datatype clashes make graphs
  RDFS-inconsistent). The over-approximation of rdfD1a strengthens the negative result. Fine.
- Prior knowledge: PARTLY KNOWN, and the report understates it. ter Horst's own procedure, sent to
  the WG in 2005, reads "for each container membership property rdf:_i that appears in either S or
  G, add the four (RDF, RDFS) axiomatic triples"
  (https://lists.w3.org/Archives/Public/www-rdf-comments/2005OctDec/0003.html). So RDF 1.1 is a
  transcription error from its cited source, and PR #204 (open, 2 Dec 2026) restores "occurs in S
  or E" (verified in the diff) without naming the defect. Not in errata or any issue.
- Importance: low to moderate for literal implementations of the appendix; for 1.2 it is already
  being fixed.
- Corrected claim: "RDF 1.1's informative completeness theorem is false because step 2 adds CMP
  axioms only for rdf:_n in E, deviating from ter Horst's 'S or G'; the 1.2 CRD's conjectured
  completeness inherits the error, which open PR #204 silently corrects."

## RS-4: GrdfD1 and language-tagged strings  -> CONFIRMED-NARROWER
- Quote check: GrdfD1, step 4 and Section 7.1 quotes verbatim.
- Closing text searched for: a statement fixing what `"sss"^^ddd` ranges over. Evidence both ways:
  - literal reading: Section 4 says graphs are written "using the notational conventions of the
    Turtle syntax", and Section 7: "with one exception, RDF literals combine a string and an IRI
    identifying a datatype. The exception is language-tagged strings, which have two syntactic
    components".
  - inclusive reading: Section 7: "Literals with rdf:langString as their datatype are an
    exceptional case"; step 4 lists rdf:langString in D, and under the literal reading GrdfD1 with
    ddd = rdf:langString could never fire (no legal literal "sss"^^rdf:langString exists), so the
    listing would be idle. Section 7.1's "For every other IRI aaa in D" also suggests the notation
    would otherwise cover rdf:langString.
  Neither reading is forced; the authors most likely intended the inclusive one.
- Witness rebuilt: under the literal reading, no rule types `"chat"@fr`, and the instance of E4
  needs exactly that triple; incompleteness follows. Under the inclusive reading GrdfD1 derives
  it. Holds; 1.2's rdfD1a only types fresh blank nodes, so the 1.2 CRD misses it too.
- Lean vs claim: `litDT` encodes the two readings exactly; theorem states consistency, entailment,
  non-derivation (literal reading, 1.1 and 1.2) and derivation (inclusive reading, 1.1). Matches.
- Prior knowledge: NOT FOUND confirmed (no issue on GrdfD1 and language-tagged strings; #109 is
  about triple terms; PR #204 does not touch it).
- Importance: low; editorial clarification of informative text.
- Corrected claim: "The notation `"sss"^^ddd` in GrdfD1 leaves open whether language-tagged
  strings are matched; under the Turtle reading the closure is incomplete (witness E4), under the
  reading implied by listing rdf:langString in D it is not. An editorial ambiguity in an
  informative appendix, not a false theorem under the intended reading."

## RS-5: reversed monotonicity statements  -> CONFIRMED
- Quote check: both sentences verbatim; each is a plain `<p>` in Sections 7.2 and 9.2, not marked
  as a note or example, hence normative by Section 2. They carry no conformance requirement.
- Closing text searched for: an erratum or a definition of "stronger" that inverts the meaning;
  none. The sentences contradict themselves: "every RDFS interpretation is an RDF interpretation"
  implies RDF-entails ⇒ RDFS-entails, the opposite of the conclusion drawn.
- Witness rebuilt: D-interpretations for larger D are a subclass, so entailment grows with D. 7.2.1
  example ("25.0"/"25" decimals) and 9.2's own `aaa rdf:type rdfs:Resource` refute the sentences.
- Lean vs claim: `DecInterp` is a superset of {xsd:decimal}-interpretations (sound direction);
  `herb5` is a genuine simple interpretation; `rdfModel []` an RDF interpretation up to the
  datatype-identity gap. Matches.
- Prior knowledge: KNOWN, #202 (Zimmermann, 20 Nov 2026), PR #203 open; Arndt notes the text
  "stem[s] directly from RDF 1.1". Not in RDF 1.1 errata.
- Importance: none for implementations; misleading prose.

## Positive results spot-checked
- Corrected direction of 7.2 (E ⊇ D gives fewer interpretations): immediate, agreed.
- Interpolation-lemma-based criterion for `ClEntails` (instance subset of closure) is the
  appendix's own criterion; acceptable for generalized graphs since the appendix says the
  semantics "applies to the generalization without change".
- Not re-checked: Appendix C skolemization and lean-graph remarks.

## Overall
All five findings survive. RS-1, RS-2, RS-5 are known and correctly labelled. RS-3 is real but
partly known in a stronger sense than reported (ter Horst's 2005 procedure already said "S or G";
PR #204 fixes it). RS-4 is a notational ambiguity whose intended reading is probably the complete
one. RS-1 to RS-4 concern an informative appendix; no normative statement repeats the completeness
claim, and in RDF 1.2 it is only "postulated".
