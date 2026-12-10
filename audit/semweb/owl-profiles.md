# OwlProfiles: specification audit

## Documents audited

- OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-profiles/ . Read in full: Sections 1-5 (EL, QL, RL grammars and global
  restrictions, Section 4.3 rules Tables 3-9, Theorem PR1 and its proof sketch, Table 10), Appendix 6.3.
- Supporting normative documents (only the parts the profiles rely on): OWL 2 Direct Semantics
  (Sections 2.2, 2.3.5 keys, 4), OWL 2 Mapping to RDF Graphs (Table 1, cardinality and key rows),
  OWL 2 Structural Specification (Sections 9.2.2, 11.1, 11.2), OWL 2 RDF-Based Semantics
  (Table 5.14 keys, Section 7 introduction). All second edition, 11 Dec 2012, saved under
  `/mnt/data2/leechuck/semweb-audit-scratch/owl-profiles/src/`.
- Errata: https://www.w3.org/2001/sw/wiki/OWL_Errata (the old wiki URL
  https://www.w3.org/2007/OWL/wiki/Errata only says "Page Moved"). Nine entries, none on Profiles.
- Literature: Baader, Brandt, Lutz, "Pushing the EL Envelope Further", OWLED 2008 DC
  (http://webont.org/owled/2008dc/papers/owled2008dc_paper_3.pdf, read Sections 2, 3, 5);
  public-owl-comments thread on keys and blank nodes (Sept 2011,
  https://lists.w3.org/Archives/Public/public-owl-comments/2011Sep/0001.html).

Lean: `Owl2Verify/SemWeb/OwlProfiles.lean` (859 lines, self-contained, compiles with zero errors;
all headline theorems use at most `propext`, `Classical.choice`, `Quot.sound`).
Test cases: `semweb_ext/cases/owl-profiles/` (functional-syntax files, not run on reasoners).
Repairs and Lean coverage table: `audit/semweb/repairs/owl-profiles.md`. Repair theorems: `repair_maxdqc1_sound`, `repair_maxdqc2_sound`, `repaired_rules_detect_O1`, `repair_maxdqc1_detects`, `repair_keeps_consistent_variant`, `repair_prpkey_sound_if_named`, `repair_key_witness_named`, `repair_tau_reflects`, `repair_readings_coincide_without_equiv`, `repair_accepts_O_good`.

## Findings

### PROF-1: The OWL 2 RL/RDF rules have no rule for `owl:onDataRange`, so Theorem PR1 fails for qualified data max-cardinality
- Kind: 3 false claim (Theorem PR1, "if" direction of completeness; also the consistency claim)
- Normative status: normative (Theorem PR1 is in Section 4.3; only Sections 7 and 9.2 of Profiles are marked informative). The Conformance note below is in the normative Section 2.2.1.
- Review: CONFIRMED, all quotes verbatim and the countermodel checked; the referee asked to add the Conformance 2.2.1 consequence (done).
- Spec text:
  - RL grammar, Section 4.2.3: "superDataMaxCardinality := 'DataMaxCardinality' '(' zeroOrOne DataPropertyExpression [ DataRange ] ')'" and Table 2 lists "at-most 0/1 cardinality restriction to a data range (DataMaxCardinality 0/1)" as a superclass expression.
  - RDF Mapping, Table 1: "DataMaxCardinality( n DPE DR ) | _:x rdf:type owl:Restriction . _:x owl:onProperty T(DPE) . _:x owl:maxQualifiedCardinality "n"^^xsd:nonNegativeInteger . _:x owl:onDataRange T(DR) ." (https://www.w3.org/TR/owl2-mapping-to-rdf/)
  - Profiles, Section 4.3, Theorem PR1: "Then, O1 entails O2 under the OWL 2 Direct Semantics [OWL 2 Direct Semantics] if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)) under the standard first-order semantics." (https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules)
- Defect: The qualified max-cardinality rules cls-maxqc1-4 all require `owl:onClass`; no rule in Tables 4-9 mentions `owl:onDataRange`. A qualified data max-cardinality restriction, which the RL grammar admits, therefore has no effect on the rules. The proof sketch's step "replacing each rule from DLP(O1) with a corresponding rule from Tables 3–8" has no rule to use here.
- Witness: O1 = { SubClassOf(:A DataMaxCardinality(1 :dp xsd:integer)), ClassAssertion(:A :a), DataPropertyAssertion(:dp :a "5"^^xsd:integer), DataPropertyAssertion(:dp :a "6"^^xsd:integer) } plus declarations; O2 = { ClassAssertion(:B :a) }. O1 is inconsistent, so it entails O2. Both satisfy PR1's preconditions (no punning, no annotation axioms, O2 a class assertion on a named individual). The rules derive neither `false` nor `T(:a, rdf:type, :B)`.
- Lean:
  - `SDMC_model`: a concrete interpretation of the triple predicate satisfies all 78 rules of Tables 4-9 (every rule, including the list-based ones).
  - `rl_rules_miss_dataMaxQualified`: that interpretation contains RDF(O1) and not `T(:a rdf:type :B)`, for every datatype map. So FO(RDF(O1)) ∪ R does not entail FO(RDF(O2)).
  - `direct_O1_inconsistent`: O1 has no Direct-Semantics model.
  - `repaired_rules_detect_O1`: adding one rule `cls-maxdqc2` (cls-maxqc3 with `owl:onDataRange ?d` and `T(?yi, rdf:type, ?d)`) derives `false` from RDF(O1). A `cls-maxdqc1` analogue (value 0, head `false`) is needed as well.
- Modelling gaps: literals are identified with their data values (the quotient that dt-eq plus eq-rep-* computes anyway); value spaces and datatype membership are arbitrary parameters. The ontology header triple of RDF(O1) is included; blank nodes are interpreted as themselves, which suffices for a countermodel. The Direct Semantics side transcribes only the four conditions O1 uses, with "#{…} ≤ 1" written as "any two are equal".
- Prior knowledge: NOT FOUND. The errata page has no Profiles entries; web searches for the RL rules combined with `onDataRange`/`maxQualifiedCardinality`/`cls-maxqc` found nothing; the change log in Section 7 does not mention it. The referee notes that Motik (public-owl-wg, 2009Apr/0366) said "The rule set contains exactly those rules that correspond to the grammar of OWL 2 RL", which marks the missing rule as an omission. The 2009 working-group thread on missing cardinality rules concerns exact cardinalities only. Not checked: Krötzsch, ISWC 2012, on OWL RL incompleteness (different task; download failed).
- Confidence: high. The rule tables were read line by line from the saved Recommendation, and the countermodel checks every rule.
- Consequence for OWL 2 Conformance, Section 2.2.1 (https://www.w3.org/TR/owl2-conformance/): "Note that it follows from Theorem PR1 of Profiles [OWL 2 Profiles] that it is always safe for an OWL 2 RL entailment checker using the RDF-Based Semantics to return False if: d1 and d2 are OWL 2 RL ontology documents; Ont(d1) and Ont(d2) satisfy the constraints described in Theorem PR1; and it is not possible to derive True using the OWL 2 RL/RDF rules". O1 is also inconsistent under the RDF-Based Semantics, so a checker that follows this note returns False for (O1, O2). That violates the normative requirement in the same section that an RL entailment checker "MUST return False only when Ont(d1) does not entail Ont(d2)". The same holds for the Section 2.2.2 completeness SHOULD for RL query answering tools.
- Practical impact: rule engines that implement exactly Tables 4-9 (for example the many "OWL 2 RL" rule sets in triple stores) miss these inconsistencies, and the matching DataMaxCardinality(0 …) restrictions. Implementations were not tested.

### PROF-2: `prp-key` fires on anonymous individuals, so Theorem PR1 is unsound for the Direct Semantics
- Kind: 3 false claim (Theorem PR1, "only if" direction: rules derive a non-entailed assertion)
- Normative status: normative (Theorem PR1, rule prp-key, Direct Semantics 2.3.5).
- Review: CONFIRMED, but novelty downgraded: the working group knew in April 2009 that prp-key fires on blank nodes.
- Spec text:
  - Direct Semantics, Section 2.3.5: "HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) ) | ∀ x , y , z1 , ... , zm , w1 , ... , wn : if x ∈ (CE)C and x ∈ NAMED and y ∈ (CE)C and y ∈ NAMED and ( x , zi ) ∈ (OPEi)OP and ( y , zi ) ∈ (OPEi)OP and zi ∈ NAMED for each 1 ≤ i ≤ m and ( x , wj ) ∈ (DPEj)DP and ( y , wj ) ∈ (DPEj)DP for each 1 ≤ j ≤ n then x = y" (https://www.w3.org/TR/owl2-direct-semantics/)
  - Profiles, Appendix 6.3 (RL grammar): "Individual := NamedIndividual | AnonymousIndividual"; Section 4.2.5: "OWL 2 RL restricts class expressions in keys to subClassExpression."
  - Profiles, Table 5, rule prp-key: "T(?c, owl:hasKey, ?u) LIST[?u, ?p1, ..., ?pn] T(?x, rdf:type, ?c) T(?x, ?p1, ?z1) ... T(?y, rdf:type, ?c) T(?y, ?p1, ?z1) ... | T(?x, owl:sameAs, ?y)"
  - Theorem PR1 (quoted under PROF-1). Its preconditions restrict O2 to named individuals, but they say nothing about anonymous individuals in O1.
- Defect: Under the Direct Semantics, keys apply only to elements of NAMED. prp-key follows the RDF-Based Semantics (Table 5.14, no NAMED condition) and identifies an anonymous individual with a named one. Through eq-rep-s, that identification produces ground assertions about named individuals that O1 does not entail.
- Witness: O1 = { HasKey(:C (:p) ()), ClassAssertion(:C :a), ObjectPropertyAssertion(:p :a :c), ClassAssertion(:C _:b), ObjectPropertyAssertion(:p _:b :c), ClassAssertion(:D _:b) }; O2 = { ClassAssertion(:D :a) }. The rules derive `T(_:b, owl:sameAs, :a)` and then `T(:a, rdf:type, :D)`. Under the Direct Semantics, O1 does not entail O2.
- Lean:
  - `rl_rules_key_anonymous_entails`: in every model of R, for every choice of the blank nodes satisfying RDF(O1), `T(:a rdf:type :D)` holds. That is entailment in first-order logic.
  - `direct_key_anonymous_countermodel`: a 3-element interpretation with NAMED = {a, c} satisfies the HasKey condition and all of O1's assertions, and has a ∉ D.
  - `rdfbased_key_forces_equality`: without the NAMED conditions the same interpretation violates the key, which shows the divergence comes exactly from NAMED.
- Modelling gaps: only the axiom types in the witness are transcribed on the Direct-Semantics side. The anonymous individual is fixed to one element; the Direct Semantics lets it be chosen freely, and one witness suffices.
- Prior knowledge: PARTLY KNOWN. The working group knew in April 2009 that prp-key fires on blank nodes. Michael Schneider (public-owl-wg, 6 April 2009, https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0096.html) declined to align RDF-Based keys with the Direct Semantics. He noted that otherwise "The OWL 2 RL rule for "owl:hasKey" would need to be changed as well, by requiring that "?x" and "?y" (and potentially the other variables, either) be of type owl:NamedIndividual. Otherwise, the OWL 2 RL rules would become unsound w.r.t. OWL 2 Full, because they would fire "without restriction" (even on bNodes, for example)." Patel-Schneider replied "This is fine by me" (2009Apr/0099). See also Motik, public-owl-comments 2011Sep/0001: "keys don't take into account blank nodes". No source found that draws the consequence for Theorem PR1. The errata are silent.
- Confidence: high.
- Practical impact: RL rule engines over ontologies with blank-node individuals and keys return answers that Direct-Semantics reasoners do not, although PR1 promises they agree. Simplest repair: restrict PR1 to O1 without anonymous individuals. A `owl:NamedIndividual` guard on prp-key is weaker than it looks, because named individuals need not be declared (Schneider 2009).

### PROF-3: Read literally, the OWL 2 EL range/chain restriction can be bypassed with EquivalentObjectProperties
- Corrected claim (referee's wording): "Read literally (only SubObjectPropertyOf axioms count as path steps), the Section 2.2.6 restriction can be bypassed with EquivalentObjectProperties, so the literally defined OWL 2 EL contains ontologies with PSPACE-hard subsumption (Baader-Brandt-Lutz 2008, Thm 2) and its PTIME claims fail unless P = PSPACE; under the reading that counts Section 9.2.2's equivalence (the cited source's definition, and OWL API's implementation) the restriction works."
- Kind: 2 underspecified (two readings of "Ax contains SubObjectPropertyOf…"), with a kind-1 consequence under the literal reading.
- Normative status: normative (Profiles Section 2.2.6 uses MUST; Table 10 is in the normative Section 5).
- Review: CONFIRMED-NARROWER. This is a reading question, the intended reading is clear from the cited source, and OWL API already counts equivalences.
- Spec text:
  - Profiles, Section 2.2.6: "The set of axioms Ax imposes a range restriction to a class expression CE on an object property OP1 if Ax contains the following axioms, where k ≥ 1 is an integer and OPi are object properties: SubObjectPropertyOf( OP1 OP2) ... SubObjectPropertyOf( OPk-1 OPk ) ObjectPropertyRange( OPk CE )" and "if Ax contains SubObjectPropertyOf( ObjectPropertyChain( OP1 ... OPn ) OP ) and Ax imposes a range restriction to some class expression CE on OP then Ax MUST impose a range restriction to CE on OPn." (https://www.w3.org/TR/owl2-profiles/#Global_Restrictions)
  - Profiles, Section 2: "for which ontology consistency, class expression subsumption, and instance checking can be decided in polynomial time"; Table 10, OWL 2 EL: "PTIME-complete".
  - Structural Specification, Section 9.2.2: "The axiom EquivalentObjectProperties( OPE1 OPE2 ) is equivalent to the following two axioms: SubObjectPropertyOf( OPE1 OPE2 ) …". Section 11.1 lists EquivalentObjectProperties separately when it builds the relation →.
  - Baader, Brandt and Lutz 2008 (the cited [EL++ Update]), Section 3: "We write T |= ran(r) ⊑ C if there is a role name s with T |= r ⊑ s and ran(s) ⊑ C ∈ T." Their Section 2 says "role equivalences r ≡ s can be expressed as r ⊑ s, s ⊑ r".
- Defect: The literal text counts only SubObjectPropertyOf steps. Moving every range onto a fresh EquivalentObjectProperties twin gives an ontology with the same models that passes the restriction vacuously. Under that reading, Baader, Brandt and Lutz's PSPACE-hard family (EL, ranges, acyclic right identities; a lower bound, not a completeness result) becomes literal OWL 2 EL, and it also passes Section 11.2 in either reading (argued, not proved). Under the reading that counts equivalences, which is the cited source's definition, the restriction works and τ(O_bad) is rejected.
- Witness: O_bad = { SubObjectPropertyOf(ObjectPropertyChain(:r :t) :s), ObjectPropertyRange(:s :A) }. τ(O_bad) = { SubObjectPropertyOf(ObjectPropertyChain(:r :t) :s), EquivalentObjectProperties(:s :s2), ObjectPropertyRange(:s2 :A) } passes the literal reading, fails the equivalence-counting reading, and entails ∃r.∃t.⊤ ⊑ ∃r.∃t.A.
- Lean (the bypass under the literal reading, and the divergence of the two readings; not the complexity claim):
  - `tau_passes_literal`: every rewritten ontology passes the literal reading.
  - `tau_subsumption_iff`: the rewriting preserves all subsumptions.
  - `O_bad_violates_literal`.
  - `tau_O_bad_violates_BBL`: the equivalence-counting reading rejects τ(O_bad).
  - `tau_O_bad_entails`.
- Modelling gaps: properties are named; nominals, data, keys and reflexivity are omitted (irrelevant to the bypass). The PSPACE-hardness and the 11.2 compliance of the Baader-Brandt-Lutz construction are cited and argued, not formalised.
- Prior knowledge: NOT FOUND for the bypass (errata, web, the 2008 drafts use the same wording). The hardness is KNOWN (Baader, Brandt and Lutz 2008).
- Confidence: high that the literal reading admits the bypass; low that it reflects the intent.
- Practical impact: low to moderate. It matters only to a checker that implements the sentence literally, and to the formal claim that the language as written is in PTIME. The referee checked OWL API (`ProfileVisitorBase.chainRange` via `OWLObjectPropertyManager`, whose hierarchy includes EQUIVALENT_OBJECT_PROPERTIES): it already counts equivalences and would reject τ(O_bad). No checker that accepts τ(O_bad) is known.

## Checked and found sound

- All 78 OWL 2 RL/RDF rules (Tables 4-9) are transcribed in Lean as the `RLModel` structure; this transcription is reusable. Every RL construct was checked against its RDF mapping for a rule using its vocabulary: unions/intersections/oneOf (cls-*), hasValue, someValuesFrom (including data ranges via dt-type2), allValuesFrom (including data ranges), unqualified max 0/1 (object and data, cls-maxc*), qualified object max 0/1 (cls-maxqc1-4, including owl:Thing), keys, negative assertions (including equal-valued literals via dt-eq and eq-rep-o), disjoint data properties with different lexical forms, DatatypeDefinition through owl:equivalentClass plus cls-int2 plus dt-not-type. The only uncovered vocabulary is `owl:onDataRange` (PROF-1).
- With the added rule, the PROF-1 inconsistency is detected (`repaired_rules_detect_O1`).
- The EL/QL datatype condition "intersection … either empty or infinite": checked by hand for the listed datatypes (numeric chain owl:real ⊇ … ⊇ xsd:nonNegativeInteger, string chain, dateTime ⊇ dateTimeStamp, binary types). No QL/EL datatype is covered by a union of others that excludes it, so no non-convexity arises from the datatypes alone. Not in Lean.

## Candidates rejected

- EL "Baader, Brandt and Lutz restriction too weak as written for SubObjectPropertyOf paths": it matches their definition exactly; only equivalences are missing (PROF-3).
- EL polynomial subsumption under non-regular (literal 11.2) chains: Baader, Brandt and Lutz (2005) is polynomial for arbitrary role inclusions, so non-regularity alone does not break the PTIME rows (only together with ranges, PROF-3).
- QL and RL with literal 11.2: QL has no chains. RL's rule closure is finite and polynomial however irregular the chains are, so its rows are unaffected.
- RL cls-maxqc with `owl:onClass owl:Thing`: covered by cls-maxqc2/4, since no rule types individuals as owl:Thing.
- PR1 and the ontology header triple: if O2 has an ontology IRI different from O1's, RDF(O2) contains `<o2> rdf:type owl:Ontology`, which the rules cannot derive. Editorial, not recorded.
- prp-key and literals with different lexical forms: handled by dt-eq plus eq-rep-o.

## Not covered

- OWL 2 EL conjunctive query answering under literal Section 11.2 (Table 10 "in EXPTIME"). Non-regular role inclusions make conjunctive queries over EL++ undecidable (Krötzsch, Rudolph and Hitzler 2007; Stefanoni, Motik, Krötzsch and Rudolph, JAIR 2014). The earlier audit's R_gap uses only named properties and chains, so it is EL-expressible. A parity-split encoding that makes every context-free role grammar pass literal 11.2 was sketched but not formalised, so this row is not certified as false.
- QL first-order rewritability with reflexive, irreflexive or asymmetric properties and disjoint properties, and AC0 data complexity: not analysed in depth.
- EL keys and nominals versus PTIME: not analysed.
- No reasoner or OWL API profile checker was run on the test cases.
