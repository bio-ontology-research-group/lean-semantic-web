# OwlProfiles: repairs

Findings: `defects/logic/owl-profiles.md`. Lean: `LeanSemanticWeb/Logic/OwlProfiles.lean` (compiles,
zero errors; all theorems below use at most `propext`, `Classical.choice`, `Quot.sound`).

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| PROF-1 (no rule for `owl:onDataRange`) | yes: all 78 rules transcribed; a countermodel shows the rules miss the witness for every datatype map | yes: both new rules proved sound for every RDF-Based interpretation; they catch both witnesses and keep a consistent variant consistent | Completeness of the repaired rule set (PR1 in general). The Direct-Semantics side covers only the four conditions the witness uses. Soundness is proved against the RDF-Based Semantics (what the rules axiomatise), not separately against the Direct Semantics |
| PROF-2 (`prp-key` on anonymous individuals) | yes: rule-side entailment in every first-order model; Direct-Semantics countermodel for the witness (small hand transcription) | partly: prp-key proved sound under the Direct Semantics when all individuals are named (object-property keys); witness shown fixed | PR1 under the repaired precondition is not proved; data-property keys are not in the soundness lemma |
| PROF-3 (EL range restriction bypassed via equivalences) | partly: the bypass and its preservation of meaning are proved for every ontology; the complexity consequence is cited | yes: the repaired restriction rejects the rewriting of every violating ontology; the two readings coincide without equivalences; a positive example still passes | The PSPACE lower bound (Baader, Brandt and Lutz 2008, Thm 2) and the Section 11.2 compliance of that construction. EquivalentObjectProperties is modelled as binary only |

Gaps closed in this round:
- general soundness of the PROF-1 repair rules (`repair_maxdqc1_sound`, `repair_maxdqc2_sound`);
- a theorem that the PROF-3 repair excludes the whole class of rewriting witnesses (`repair_tau_reflects`);
- a theorem that the two PROF-3 readings agree on ontologies without equivalences (`repair_readings_coincide_without_equiv`).

## PROF-1: add rules for qualified data max-cardinality

**Amended text.** In Profiles Section 4.3, Table 6 ("The Semantics of Classes"), insert two rows directly
after the existing row

> cls-maxqc4 | T(?x, owl:maxQualifiedCardinality, "1"^^xsd:nonNegativeInteger) T(?x, owl:onProperty, ?p) T(?x, owl:onClass, owl:Thing) T(?u, rdf:type, ?x) T(?u, ?p, ?y1) T(?u, ?p, ?y2) | T(?y1, owl:sameAs, ?y2)

The new rows:

| | If | then |
|---|---|---|
| cls-maxdqc1 | T(?x, owl:maxQualifiedCardinality, "0"^^xsd:nonNegativeInteger) T(?x, owl:onProperty, ?p) T(?x, owl:onDataRange, ?d) T(?u, rdf:type, ?x) T(?u, ?p, ?y) T(?y, rdf:type, ?d) | false |
| cls-maxdqc2 | T(?x, owl:maxQualifiedCardinality, "1"^^xsd:nonNegativeInteger) T(?x, owl:onProperty, ?p) T(?x, owl:onDataRange, ?d) T(?u, rdf:type, ?x) T(?u, ?p, ?y1) T(?y1, rdf:type, ?d) T(?u, ?p, ?y2) T(?y2, rdf:type, ?d) | T(?y1, owl:sameAs, ?y2) |

No `owl:Thing`-style variant is needed: `?y rdf:type ?d` is derived for every literal and every RL
datatype by dt-type2, and for data-range intersections by cls-int1. A max-cardinality restriction on
`rdfs:Literal` is covered by dt-type2, since rdfs:Literal is an RL datatype.

**Why this repair.**
- These are cls-maxqc1 and cls-maxqc3 with `owl:onClass ?c` replaced by `owl:onDataRange ?d`. That mirrors the RDF Mapping (Table 1, `DataMaxCardinality( n DPE DR )`) and the RDF-Based Semantics condition in Table 5.6, which has a separate `owl:onDataRange` row.
- With cls-maxdqc2, two different values produce an `owl:sameAs` between literals; dt-diff and eq-diff1 then derive `false`.
- Rejected alternative: drop `[ DataRange ]` from `superDataMaxCardinality` in the RL grammar. That would shrink the language, against Table 2, which lists the construct explicitly.
- Implementation evidence is being collected separately (`defects/logic/wild/owl-profiles.md`); not tested here.

**Compatibility.** Rule engines that adopt the rows report inconsistency on RL graphs with too many distinct values for a qualified data restriction, which they previously missed. Both rules are sound for the RDF-Based Semantics, so no correct entailment is lost and no wrong one is added. Ontologies that use no `owl:onDataRange` are unaffected.

**Lean.**
- `repair_maxdqc2_sound` and `repair_maxdqc1_sound` (general): the rules hold in every interpretation that satisfies the RDF-Based Semantics conditions they depend on. The structure `RDFBasedFrag` transcribes Table 5.6, row "( z , n ) ∈ IEXT(I(owl:maxQualifiedCardinality)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) , ( z , d ) ∈ IEXT(I(owl:onDataRange)) | p ∈ IODP , ICEXT(z) = { x | #{ y ∈ LV | ( x , y ) ∈ IEXT(p) and y ∈ ICEXT(d) } ≤ n }", together with owl:sameAs as equality and IEXT(p) ⊆ IR × LV for p ∈ IODP. Cardinality is "every duplicate-free list has length ≤ n".
- `repaired_rules_detect_O1`: the rules plus cls-maxdqc2 derive `false` on the PROF-1 witness.
- `repair_maxdqc1_detects`: the rules plus cls-maxdqc1 derive `false` on the "0" variant.
- `repair_keeps_consistent_variant`: the positive example. When both asserted values are equal (a consistent ontology), the PROF-1 countermodel still satisfies all 78 rules and both new rules, so the repair introduces no false inconsistency there.
- Not proved: that R plus the two rules satisfies PR1 in general.

## PROF-2: exclude anonymous individuals from Theorem PR1 when keys are present

**Amended text.** In Theorem PR1, the bullet list currently reads:

> O1 does not contain SubAnnotationPropertyOf, AnnotationPropertyDomain, and AnnotationPropertyRange axioms; and

Replace it with:

> O1 does not contain SubAnnotationPropertyOf, AnnotationPropertyDomain, and AnnotationPropertyRange axioms;
>
> if O1 contains a HasKey axiom, then O1 does not contain anonymous individuals; and

**Why this repair.**
- prp-key is sound for the RDF-Based Semantics, which has no NAMED restriction (RDF-Based Semantics Table 5.14). The working group deliberately kept it that way (Schneider, public-owl-wg 2009Apr/0096, accepted in 2009Apr/0099). So the fix belongs in the theorem's preconditions, not in the rule.
- Rejected alternative 1: guard prp-key with `T(?x, rdf:type, owl:NamedIndividual)` and the same for ?y. Named individuals need not be declared (Schneider), so the guard would make the rules incomplete for PR1 and would change their RDF-Based behaviour.
- Rejected alternative 2: the broader precondition "O1 contains no anonymous individuals". It is simpler but excludes more than needed. No other divergence caused by anonymous individuals was found.

**Compatibility.** No rule changes, so no implementation changes behaviour. PR1 and the Conformance 2.2.1 notes that cite it no longer cover RL ontologies that combine keys with anonymous individuals.

**Lean.**
- `repair_prpkey_sound_if_named` (general, object-property keys): under the Direct-Semantics HasKey condition, if every individual denotes a NAMED element, every instance of prp-key's conclusion holds.
- `repair_key_witness_named` (witness): if `_:b` is replaced by a named individual, every model satisfies `:D(:a)`, so the rules' answer becomes correct. The original witness is excluded by the new precondition.
- `direct_key_anonymous_countermodel`: shows why the precondition is needed.
- Not proved: PR1 itself under the repaired preconditions.

## PROF-3: define "imposes a range restriction" through the property hierarchy →*

**Amended text.** Profiles Section 2.2.6 currently reads:

> The set of axioms Ax imposes a range restriction to a class expression CE on an object property OP1 if Ax contains the following axioms, where k ≥ 1 is an integer and OPi are object properties:
> SubObjectPropertyOf( OP1 OP2) ... SubObjectPropertyOf( OPk-1 OPk ) ObjectPropertyRange( OPk CE )

Replace it with:

> The set of axioms Ax imposes a range restriction to a class expression CE on an object property OP1 if Ax contains an axiom ObjectPropertyRange( OP2 CE ) such that OP1 →* OP2 holds, where →* is the property hierarchy relation defined in Section 11.1 of the structural specification [OWL 2 Specification] w.r.t. Ax.

In OWL 2 EL (no inverse properties, no symmetry), OP1 →* OP2 holds exactly when OP1 and OP2 are connected by a path of SubObjectPropertyOf and EquivalentObjectProperties axioms.

**Why this repair.**
- It reuses an existing normative definition instead of a new list.
- It matches the cited source, Baader, Brandt and Lutz 2008, where a role equivalence is two role inclusions.
- It matches OWL API's EL profile checker, which builds the hierarchy from SubObjectPropertyOf and EquivalentObjectProperties axioms (per the review).
- Rejected alternative: add "or EquivalentObjectProperties( OPi OPi+1 )" to each line of the list. It would be wordier and would still miss n-ary equivalences written in other ways.

**Compatibility.** Ontologies that combine chains, equivalent properties and ranges and that passed only under the literal reading now fail the EL check. OWL API already rejects them. Ontologies without EquivalentObjectProperties are unaffected.

**Lean.** The repaired definition is `ImposesBBL` with restriction `BBLRange`.
- `repair_tau_reflects` (general): τ(O) passes the repaired restriction only if O does. So the bypass no longer smuggles any violating ontology into the profile.
- `tau_O_bad_violates_BBL` (witness): the repaired restriction rejects the witness.
- `repair_readings_coincide_without_equiv`: without equivalence axioms the literal and repaired readings agree.
- `repair_accepts_O_good` (positive example): {r∘t ⊑ s, range(s, A), range(t, A)} is still accepted.
- Not formalised: that the repaired profile is in PTIME (this is Baader, Brandt and Lutz's upper bound, cited).
