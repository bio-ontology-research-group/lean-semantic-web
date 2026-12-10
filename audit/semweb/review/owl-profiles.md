# Review: owl-profiles

Reviewer sources: the auditor's saved copies under
`/mnt/data2/leechuck/semweb-audit-scratch/owl-profiles/src/` (Profiles, Direct Semantics, Syntax,
Mapping, Conformance, errata), plus files fetched for this review under
`/mnt/data2/leechuck/semweb-audit-scratch/owl-profiles/review/dl/` (two public-owl-wg mails of
April 2009, OWL API `ProfileVisitorBase.java` and `OWLObjectPropertyManager.java`, branch version5).
Lean statements and `#print axioms` checked with
`/mnt/data2/leechuck/semweb-audit-scratch/owl-profiles/review/check.lean` (compiles; headline
theorems use at most propext, Classical.choice, Quot.sound).

## PROF-1: no RL/RDF rule for `owl:onDataRange`, so Theorem PR1 fails for qualified data max-cardinality  -> CONFIRMED

- Quote check: all quotes verbatim. Profiles 4.2.3 and Appendix 6.3: `superDataMaxCardinality :=
  'DataMaxCardinality' '(' zeroOrOne DataPropertyExpression [ DataRange ] ')'`; Table 2 lists
  "at-most 0/1 cardinality restriction to a data range (DataMaxCardinality 0/1)" as superclass
  expression. Mapping Table 1 row `DataMaxCardinality( n DPE DR )` gives
  `owl:maxQualifiedCardinality` + `owl:onDataRange T(DR)`. Theorem PR1 (Section 4.3) is normative
  (the document marks only Section 7 and 9.2 as informative). xsd:integer is an RL datatype.
- Closing text searched for: (a) any rule mentioning `owl:onDataRange` in Tables 3-9: none
  (`grep` finds the token only in the Mapping document); cls-maxqc1-4 all need `owl:onClass`;
  cls-maxc1/2 need `owl:maxCardinality`; dt-* rules only type/compare literals. (b) The sentence
  after Table 9 lets implementations add RDF(S) axiomatic triples and rules, not this rule.
  (c) Errata page (2001/sw/wiki/OWL_Errata): 9 entries, none on Profiles. (d) Motik, public-owl-wg
  2009Apr/0366: "The rule set contains exactly those rules that correspond to the grammar of OWL 2
  RL" - this states the design intent and so supports that the missing rule is an omission. Not found.
- Witness rebuilt: PR1 preconditions checked one by one. No IRI used for two entity types; O1 has
  no annotation-property axioms; O2 = {ClassAssertion(:B :a)} is of the allowed form with :a named.
  PR1 states entailment only, but inconsistency is covered because an inconsistent O1 entails every
  O2 under the Direct Semantics, and Section 4.3 defines `false` as a propositional symbol, so
  FO(RDF(O1)) ∪ R entails everything iff `false` is derivable. Under the Direct Semantics O1 is
  inconsistent (5 ≠ 6, both in xsd:integer). On the rule side no rule body can match the
  restriction's triples except cax-sco (giving `:a rdf:type _:x`), so no sameAs between the two
  literals, no dt-diff clash, no `false`, and no `:a rdf:type :B`. The countermodel is correct. No
  sensible reading avoids it: the grammar admits the construct, the mapping fixes the vocabulary.
- Lean vs claim: `RLModel` transcribes all 78 rules of Tables 4-9 (counted: 9+20+19+5+5+20);
  spot-checked eq-*, prp-key, cls-maxqc*, dt-*, scm-* against the text: faithful. Literals are
  identified with values (harmless, as stated). `rl_rules_miss_dataMaxQualified` gives a model of R
  containing RDF(O1) and not T(:a, rdf:type, :B), for every datatype map: this is exactly non-entailment
  of FO(RDF(O2)). The Direct side (`direct_O1_inconsistent`) is a hand transcription of the one
  condition used, not the full semantics; adequate. Gap: none material.
- Prior knowledge: NOT FOUND confirmed (errata; searches for onDataRange/maxQualifiedCardinality
  with RL rules; the 2009 WG thread on missing cardinality rules discusses only exact cardinalities).
  The Krötzsch ISWC 2012 paper on OWL RL incompleteness (class subsumption) could not be downloaded
  (tu-dresden.de unreachable); it concerns a different task, but should be checked before publication.
- Importance: real. Beyond PR1, OWL 2 Conformance Section 2.2.1 says it "follows from Theorem PR1"
  that an RL checker using the RDF-Based Semantics may "always safely" return False when the rules
  derive nothing; O1 is also inconsistent under the RDF-Based Semantics, so that normative-looking
  safety claim is wrong too. The auditor should add this consequence.
- Corrected claim: none needed (optionally add the Conformance 2.2.1 consequence).

## PROF-2: `prp-key` fires on anonymous individuals, so Theorem PR1 is unsound for the Direct Semantics  -> CONFIRMED (novelty must be downgraded to PARTLY KNOWN with an older source)

- Quote check: Direct Semantics 2.3.5 key condition verbatim (Table "Satisfaction of Keys", with
  x, y, z_i ∈ NAMED). NAMED (Section 2.2): "a subset of ΔI such that (a)I ∈ NAMED for each named
  individual a" - note it is only required to contain the named individuals, which the countermodel
  respects (NAMED = {a, c}). Appendix 6.3 `Individual := NamedIndividual | AnonymousIndividual`,
  4.2.5 "OWL 2 RL restricts class expressions in keys to subClassExpression", and prp-key verbatim.
- Closing text searched for: PR1's preconditions restrict IRIs, annotation axioms and O2 only; no
  clause excludes anonymous individuals in O1 or keys. The RL grammar admits anonymous individuals
  in ClassAssertion/ObjectPropertyAssertion. Structural Spec 11.2 restrictions on anonymous
  individuals (not in SameIndividual etc., forest condition, at most one assertion to a named
  individual per tree): the witness's single `_:b` with one assertion `p(_:b, :c)` satisfies all
  of them. Conformance doc: no clause restricting PR1 either. Errata: nothing. Not found.
- Witness rebuilt: rule side: prp-key gives T(_:b, sameAs, :a), eq-rep-s gives T(:a, rdf:type, :D);
  this holds whether blank nodes are read as constants or existentials. Direct side: Section 2.4's
  model definition lets anonymous individuals be interpreted freely; interpret _:b as a third
  element outside NAMED; the key condition is then vacuous for the pair (a, b); a ∉ D. So O1 does
  not entail O2 while the rules do: PR1's "only if" (soundness) direction fails. PR1 explicitly
  says "under the OWL 2 Direct Semantics" on the left and plain FO on the right, so the RDF-Based
  key semantics (no NAMED) cannot be invoked to rescue it.
- Lean vs claim: `rl_rules_key_anonymous_entails` quantifies over all models of R and all
  interpretations of the two blank nodes: correct FO entailment. `direct_key_anonymous_countermodel`
  is a decided 3-element Boolean model checking exactly the axioms of O1 under the NAMED key
  condition; small but faithful. `rdfbased_key_forces_equality` is illustrative only. Gap: the
  Direct side is not a general transcription (no datatype map, no full satisfaction relation);
  acceptable for a countermodel.
- Prior knowledge: PARTLY KNOWN, and earlier than the report says. Michael Schneider,
  public-owl-wg, 6 April 2009 (https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0096.html),
  answering Patel-Schneider's request to align RDF-Based keys with the Direct Semantics, declined
  and noted that otherwise "The OWL 2 RL rule for "owl:hasKey" would need to be changed as well, by
  requiring that "?x" and "?y" ... be of type owl:NamedIndividual ... because they would fire
  "without restriction" (even on bNodes, for example)." Patel-Schneider replied "This is fine by me"
  (2009Apr/0099). So the WG knowingly kept prp-key firing on blank nodes; no source found that
  draws the consequence for PR1. The report cites only the 2011 Motik/Horrocks thread.
- Importance: moderate; RL rule engines and Direct-Semantics RL reasoners give different answers on
  RL ontologies with blank-node individuals and keys, against PR1's promise. The repair the report
  proposes (exclude anonymous individuals from PR1) is the simplest; the NamedIndividual guard is
  weaker than it looks because Schneider notes named individuals need not be declared.
- Corrected claim: same claim; novelty: "PARTLY KNOWN: the WG knew in April 2009 that prp-key fires
  on blank nodes (Schneider 2009Apr/0096); its consequence for Theorem PR1 is not recorded."

## PROF-3: EL range/chain restriction bypassed via EquivalentObjectProperties; literal OWL 2 EL subsumption PSPACE-hard  -> CONFIRMED-NARROWER

- Quote check: Profiles 2.2.6 quoted verbatim ("imposes a range restriction ... if Ax contains the
  following axioms ... SubObjectPropertyOf( OP1 OP2) ... ObjectPropertyRange( OPk CE )"; "then Ax
  MUST impose a range restriction to CE on OPn"). Syntax 9.2.2: "The axiom
  EquivalentObjectProperties( OPE1 OPE2 ) is equivalent to the following two axioms" verbatim;
  11.1 lists EquivalentObjectProperties separately for → verbatim. Section 2 and Table 10 PTIME
  claims present. BBL 2008 Section 3 definition and Section 2 "role equivalences r ≡ s can be
  expressed as r ⊑ s, s ⊑ r" verbatim in the saved paper.
- Closing text searched for: no general "n-ary/equivalence axioms are shorthand" convention in the
  Syntax or Profiles documents; 9.2.2 says "is equivalent to" (semantic equivalence, same wording as
  for EquivalentClasses), not "is an abbreviation of". "Ax" is the axiom closure (imports), not a
  deductive closure. The fact that 11.1 names EquivalentObjectProperties explicitly when it wants it
  counted supports the literal reading. So the literal gap is real. However: (a) the restriction
  cites [EL++ Update] = BBL 2008, whose definition counts equivalences, so intent is clear; (b) the
  most widely used profile checker, OWL API (`ProfileVisitorBase.chainRange` uses
  `OWLObjectPropertyManager.isSubPropertyOf`, whose hierarchy is built from SUB_OBJECT_PROPERTY and
  EQUIVALENT_OBJECT_PROPERTIES axioms), already reads it with equivalences and would reject τ(O_bad).
  The report's impact sentence "EL profile checkers that follow the text accept such ontologies" is
  therefore at best untested and false for OWL API.
- Witness rebuilt: O_bad violates 2.2.6; τ(O_bad) has no SubObjectPropertyOf path from :s to a
  range-bearing property, so nothing is imposed on the chain head and the restriction holds
  vacuously; models transfer both ways. Hardness: BBL Theorem 2 is "Subsumption in EL extended with
  range restrictions and acyclic right identities is PSpace-hard" - a lower bound (best known upper
  bound EXPTIME), so "PSPACE-hard" is stated correctly, not "PSPACE-complete". Their reduction uses
  EL GCIs (conjunction on the left allowed in OWL EL), right identities r_i∘r_j ⊑ r_i (j > i), and
  ranges ran(r_i) = T_i; these violate 2.2.6 and τ moves them to fresh equivalent properties. The
  right identities are regular under 11.2 with the order "higher index ≺ lower index"; the fresh
  properties occur in no chain, so 11.2 is unaffected in either reading. So under the literal reading,
  the literal OWL 2 EL language contains a PSPACE-hard subsumption family and Table 10's PTIME
  rows fail unless P = PSPACE. Calling the table "false" is fair only relative to that reading.
- Lean vs claim: `Imposes` transcribes the literal SubObjectPropertyOf path (k ≥ 1) faithfully;
  `tau_passes_literal` (all O) and `tau_subsumption_iff` (subsumptions over O's renamed vocabulary
  preserved both ways) are correct and match the claim. Gaps: (1) the PSPACE-hardness and the
  11.2-compliance of the BBL construction are cited/argued, not proved; (2) the model omits
  nominals, data, keys, reflexivity (irrelevant to the bypass). The Lean certifies the bypass, not
  the complexity claim; the report says so.
- Prior knowledge: NOT FOUND for the bypass (errata, web, the 2008 profile drafts use the same
  wording). Hardness itself KNOWN (BBL 2008).
- Importance: low to moderate. It is a drafting gap whose intended reading is clear from the cited
  source and is what OWL API implements; it matters only to a checker that implements the sentence
  literally, and to the formal claim that the language as written is in PTIME.
- Corrected claim: "Read literally (only SubObjectPropertyOf axioms count as path steps), the
  Section 2.2.6 restriction can be bypassed with EquivalentObjectProperties, so the literally defined
  OWL 2 EL contains ontologies with PSPACE-hard subsumption (Baader-Brandt-Lutz 2008, Thm 2) and its
  PTIME claims fail unless P = PSPACE; under the reading that counts Section 9.2.2's equivalence (the
  cited source's definition, and OWL API's implementation) the restriction works." Kind 2
  (underspecification) with a kind-1 consequence under one reading, not plain kind 1. Drop or
  correct the "profile checkers accept" impact sentence.

## Positive results spot-checked
- Rule count and transcription of `RLModel` (78 rules) checked against Tables 4-9: faithful,
  including list rules and dt-* rules.
- `repaired_rules_detect_O1`: statement correct (adding the proposed rule yields `false`).
- "RL cls-maxqc with owl:Thing" and "prp-key with lexical variants" rejections: agree.
- The datatype convexity check (not in Lean) was not re-verified.

## Overall
Two strong findings against Theorem PR1 (PROF-1 new, PROF-2 a known design decision whose effect on
PR1 was not drawn), both with faithful Lean. PROF-3 is a real literal-text gap but is a reading
question; it must be presented as such, and the implementation claim corrected (OWL API counts
equivalences).
