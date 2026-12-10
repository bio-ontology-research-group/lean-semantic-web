# OWL 2 Web Ontology Language Profiles (Second Edition): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| OWL 2 Web Ontology Language Profiles (Second Edition) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-profiles/ | `$DATA/semweb-audit-scratch/full/owl-profiles/src/owl2-profiles.html` (text: `owl2-profiles.txt`) |
| OWL Errata (W3C wiki; the old URL redirects here) | fetched 10 Dec 2026 | https://www.w3.org/2007/OWL/errata | `$DATA/semweb-audit-scratch/full/owl-profiles/src/owl2-errata.html` (no entry on Profiles) |

Lean module: `Owl2Verify/SemWeb/Full/OwlProfilesFull.lean`, which imports the parts
`Owl2Verify/SemWeb/Full/OwlProfilesFull/{Syntax,Profiles,ELGlobal,Rules,Engine,PR1,Validation}.lean`
(namespace `Owl2Verify.SemWeb.Full.OwlProfilesFull`).

## Summary

- Inventory: 93 normative items (table rows; the 78 rules of Tables 4-9 are grouped into one row
  per table, and each rule is its own entry of `rlRules`). Full: 73; simplified: 5;
  parameter: 6; omitted: 9.
- Lean: 2,792 lines in 8 files; 77 theorems and examples (all proved, no
  `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`).
- Most important limits, in plain words:
  1. Theorem PR1 is stated but not proved: the Direct Semantics, the mapping to RDF graphs and the
     datatype map it relies on belong to other documents and enter as parameters (and the
     earlier audit shows the theorem is false as written).
  2. The global restrictions of Section 11 of the Structural Specification, required by every
     profile, are a parameter; so is the expansion of imports into the "axiom closure".
  3. The rule interpreter is proved sound but not complete: lists are walked to a bounded depth,
     the fact rules for literals are instantiated only for literals in the graph, and the check
     of the EL range/chain restriction is proved exact only for paths of at most |E| steps (that
     |E| steps suffice is stated, not proved).

## Coverage table

Status: full = transcribed as stated; simplified = transcribed with a stated simplification;
parameter = delegated to another specification and taken as an argument; omitted = not
formalised (reason given).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Profiles defined by restricting the functional-style grammar | `inEL`, `inQL`, `inRL` | full | Bool-valued, hence decidable |
| 1 | "none of the profiles is a subset of another" | `Validation.profiles_not_nested` | full | proved by four witnesses |
| 1 | RFC 2119 keywords | (none) | omitted | no formal content |
| (Struct. Spec. 5-10) | Full OWL 2 abstract syntax the profiles restrict | `Literal`, `Individual`, `ObjectPropertyExpression`, `DataRange`, `ClassExpression`, `Entity`, `Axiom`, `Ontology` | simplified | all constructors; axiom and ontology annotations not represented (no profile restricts them); IRIs as strings |
| (Struct. Spec. 4) | OWL 2 datatype map (34 datatypes) | `owl2DatatypeMap` | full | |
| (Struct. Spec. 11) | Global restrictions (simple properties, regularity, anonymous individuals) | parameter `S11` of `inEL`/`inQL`/`inRL` | parameter | another specification |
| 2 | EL: consistency, subsumption, instance checking in polynomial time | `table10` | omitted | stated claim, see below |
| 2.1 | Supported class restrictions (5 bullets) | `Validation.el_supported_class_expressions` | full | one instance each |
| 2.1 | Supported axioms (13 bullets) | `elAxiom` | full | |
| 2.1 | Unsupported constructs (11 bullets) | `Validation.el_unsupported_class_expressions`, `Validation.el_unsupported_axioms` | full | proved for all arguments |
| 2.2.1 | Entities as in the structural specification; all predefined classes and properties | `elCE` (`.class _`), `elOPE` | full | |
| 2.2.1 | Supported datatypes (19) | `elDatatypes` | full | |
| 2.2.1 | Datatypes that MUST NOT be used (15) | `elForbiddenDatatypes`, `elDatatype`, `elLiteral`, `elEntity` | full | enforced in data ranges, literals of axioms and declarations (Observation O3); partition of the datatype map proved: `el_datatype_partition` |
| 2.2.1 | "intersection of the value spaces of any set of these datatypes is either empty or infinite" | (none) | omitted | needs value spaces (datatype map) in full; stated claim |
| 2.2.1 | No anonymous individuals: `Individual := NamedIndividual` | `isNamed` used in `elCE`, `elAxiom` | full | annotation subjects/values keep `AnonymousIndividual` (Observation O15) |
| 2.2.2 | `ObjectPropertyExpression := ObjectProperty` | `elOPE` | full | |
| 2.2.2 | Data property expressions unchanged | `elCE`, `elAxiom` | full | |
| 2.2.3 | `ClassExpression := Class \| ObjectIntersectionOf \| ObjectOneOf \| ObjectSomeValuesFrom \| ObjectHasValue \| ObjectHasSelf \| DataSomeValuesFrom \| DataHasValue` | `elCE`, `elCEs` | full | |
| 2.2.3 | `ObjectOneOf := 'ObjectOneOf' '(' Individual ')'` | `elCE` arm `objectOneOf` | full | |
| 2.2.4 | `DataRange := Datatype \| DataIntersectionOf \| DataOneOf` | `elDataRange`, `elDataRanges` | full | |
| 2.2.4 | `DataOneOf := 'DataOneOf' '(' Literal ')'` | `elDataRange` arm `dataOneOf` | full | |
| 2.2.5 | `ClassAxiom := SubClassOf \| EquivalentClasses \| DisjointClasses` (no DisjointUnion) | `elAxiom` | full | |
| 2.2.5 | `ObjectPropertyAxiom := EquivalentObjectProperties \| SubObjectPropertyOf \| ObjectPropertyDomain \| ObjectPropertyRange \| ReflexiveObjectProperty \| TransitiveObjectProperty` | `elAxiom` | full | chains allowed |
| 2.2.5 | `DataPropertyAxiom := SubDataPropertyOf \| EquivalentDataProperties \| DataPropertyDomain \| DataPropertyRange \| FunctionalDataProperty` | `elAxiom` | full | |
| 2.2.5 | Assertions, DatatypeDefinition, HasKey, annotation axioms as in the structural specification with the EL expressions | `elAxiom` | full | |
| 2.2.6 | "imposes a range restriction to CE on OP1" | `ImposesRange` (Prop), `imposesRangeB`, `ImposesRangeWithin` | full | literal reading (only SubObjectPropertyOf steps; Observation O8); `imposesRange_iff_within`, `imposesRangeB_iff` |
| 2.2.6 | Axiom closure MUST obey Section 11 | parameter `S11` | parameter | |
| 2.2.6 | Chain/range restriction (MUST impose a range restriction to CE on OPn) | `ELRangeRestriction` (Prop), `elRangeRestrictionB`, `ELRangeRestrictionWithin` | simplified | Bool check proved exact for paths of at most |E| steps (`elRangeRestrictionB_iff`); that |E| suffices is not proved |
| 2.2.6 | "vacuously true ... without a property chain"; no extra restriction on reflexive/transitive roles | `elRangeRestrictionB` (only chain axioms are inspected) | full | |
| 3 | QL query answering in AC0 / LOGSPACE; DL-Lite_R basis; SameIndividual remark | `table10` | omitted | stated claims and informal remarks |
| 3.1 | Table 1, subclass and superclass columns | `qlSub`, `qlSuper`; `Validation.ql_table1` | full | |
| 3.1 | Supported axioms (13 bullets) | `qlAxiom` | full | IrreflexiveObjectProperty: Observation O4 |
| 3.1 | Unsupported constructs (11 bullets) | `Validation.ql_unsupported_axioms`, `qlSub`/`qlSuper` | full | |
| 3.2 | Section 11 global restrictions | parameter `S11` of `inQL` | parameter | |
| 3.2.1 | Datatypes (19) and forbidden datatypes (15); no anonymous individuals | `qlDatatypes`, `qlForbiddenDatatypes`, `qlDatatype`, `qlLiteral`, `isNamed` | full | |
| 3.2.2 | Property expressions unchanged | `qlAxiomG` (no check on OPE) | full | |
| 3.2.3 | `subClassExpression := Class \| subObjectSomeValuesFrom \| DataSomeValuesFrom` | `qlSub` | full | |
| 3.2.3 | `subObjectSomeValuesFrom := 'ObjectSomeValuesFrom' '(' ObjectPropertyExpression owl:Thing ')'` | `qlSub` | full | |
| 3.2.3 | `superClassExpression := Class \| superObjectIntersectionOf \| superObjectComplementOf \| superObjectSomeValuesFrom \| DataSomeValuesFrom` | `qlSuper`, `qlSupers` | full | |
| 3.2.3 | `superObjectIntersectionOf`, `superObjectComplementOf := ... subClassExpression`, `superObjectSomeValuesFrom := ... Class` | `qlSuper` | full | |
| 3.2.4 | `DataRange := Datatype \| DataIntersectionOf` | `qlDataRange` | full | |
| 3.2.5 | `SubClassOf`, `EquivalentClasses`, `DisjointClasses` with sub/super expressions | `qlAxiomG` | full | |
| 3.2.5 | `ObjectPropertyDomain`/`ObjectPropertyRange` with superClassExpression; `SubObjectPropertyOf` without chains | `qlAxiomG` | full | |
| 3.2.5 | `ObjectPropertyAxiom` (9 alternatives) | `qlAxiomG` | full | |
| 3.2.5 | `DataPropertyDomain` with superClassExpression; `DataPropertyAxiom` (5 alternatives) | `qlAxiomG` | full | |
| 3.2.5 | `ClassAssertion := ... Class Individual`; `Assertion := DifferentIndividuals \| ClassAssertion \| ObjectPropertyAssertion \| DataPropertyAssertion` | `qlAxiomG` | full | |
| 3.2.5 | `Axiom := ...` without HasKey | `qlAxiomG` | full | |
| 4 | RL: polynomial reasoning; partial axiomatization of the RDF-Based Semantics; "will still produce only correct entailments" for arbitrary graphs | `table10`; `closure_sound` | omitted | soundness w.r.t. the RDF-Based Semantics needs that specification; `closure_sound` is soundness w.r.t. the rules' own FO semantics only |
| 4.1 | Table 2, subclass and superclass columns | `rlSub`, `rlSuper`; `Validation.rl_table2_sub`, `Validation.rl_table2_super` | full | |
| 4.1 | "supports all axioms of OWL 2 apart from DisjointUnion and ReflexiveObjectProperty" | `Validation.rl_axiom_coverage` | full | |
| 4.2 | Section 11 global restrictions | parameter `S11` of `inRL` | parameter | |
| 4.2.1 | owl:Thing restricted by the grammar | `rlSub`, `rlSuper`, `rlEquiv` (`c != "owl:Thing"`) | full | |
| 4.2.1 | owl:topObjectProperty, owl:bottomObjectProperty, owl:topDataProperty, owl:bottomDataProperty not supported | `rlForbiddenProperties`, `rlOPE`, `rlDPE` | full | prose only, enforced in every property position (Observation O16) |
| 4.2.1 | Supported datatypes (32); owl:real, owl:rational MUST NOT be used | `rlDatatypes`, `rlForbiddenDatatypes`, `rlDatatype`, `rlLiteral`, `rlEntity` | full | `rl_datatype_partition` |
| 4.2.2 | Property expressions unchanged | `rlOPE` | full | |
| 4.2.3 | `zeroOrOne := '0' \| '1'` | `rlSuper` (`n ≤ 1`) | full | |
| 4.2.3 | `subClassExpression` (8 alternatives), `subObjectIntersectionOf`, `subObjectUnionOf`, `subObjectSomeValuesFrom` (2 alternatives) | `rlSub`, `rlSubs` | full | |
| 4.2.3 | `superClassExpression` (9 alternatives), `superObjectIntersectionOf`, `superObjectComplementOf`, `superObjectAllValuesFrom`, `superObjectMaxCardinality` (2 alternatives), `superDataMaxCardinality` | `rlSuper`, `rlSupers`, `rlMaxFiller`, `rlDataRangeO` | full | Observations O1, O2 |
| 4.2.3 | `equivClassExpression`, `equivObjectIntersectionOf` | `rlEquiv`, `rlEquivs` | full | |
| 4.2.4 | `DataRange := Datatype \| DataIntersectionOf` | `rlDataRange` | full | |
| 4.2.5 | `ClassAxiom`, `SubClassOf`, `EquivalentClasses`, `DisjointClasses` | `rlAxiom` | full | |
| 4.2.5 | `ObjectPropertyDomain`, `ObjectPropertyRange`, `DataPropertyDomain` with superClassExpression; no ReflexiveObjectProperty | `rlAxiom` | full | |
| 4.2.5 | `ObjectPropertyAxiom` (12 alternatives) | `rlAxiom` | full | Observation O2 (missing `|`) |
| 4.2.5 | `ClassAssertion := ... superClassExpression Individual` | `rlAxiom` | full | |
| 4.2.5 | `HasKey := ... subClassExpression ...` | `rlAxiom` | full | |
| 4.2.5 | "All other axioms ... as in the structural specification" | `rlAxiom` | full | |
| 4.3 | Rules over a ternary predicate T on generalized triples | `Term`, `Triple`, `Rule.holds` | full | |
| 4.3 | Variables, empty "if" parts always applicable, propositional `false` | `PT`, `Head.falsum`, `Rule.holds` | full | |
| 4.3 | Table 3, expansion of LIST[h, e1, ..., en] with fresh z2..zn | `IsList` | full | n ≥ 1 (Observation O7) |
| 4.3 | Rows "instantiated for each combination of indices" | `Item.member`, `Item.pair`, `Item.all`, `Item.chain`, `Item.holds` | full | existential/universal reading, see `Rules.lean` header |
| 4.3 | Table 4 (eq-ref, eq-sym, eq-trans, eq-rep-s, eq-rep-p, eq-rep-o, eq-diff1, eq-diff2, eq-diff3) | `table4` | full | 9 rules |
| 4.3 | Table 5 (prp-ap, prp-dom, prp-rng, prp-fp, prp-ifp, prp-irp, prp-symp, prp-asyp, prp-trp, prp-spo1, prp-spo2, prp-eqp1, prp-eqp2, prp-pdw, prp-adp, prp-inv1, prp-inv2, prp-key, prp-npa1, prp-npa2) | `table5` | full | 20 rules; prp-ap: Observation O9 |
| 4.3 | Table 6 (cls-thing, cls-nothing1, cls-nothing2, cls-int1, cls-int2, cls-uni, cls-com, cls-svf1, cls-svf2, cls-avf, cls-hv1, cls-hv2, cls-maxc1, cls-maxc2, cls-maxqc1..4, cls-oo) | `table6` | full | 19 rules |
| 4.3 | Table 7 (cax-sco, cax-eqc1, cax-eqc2, cax-dw, cax-adc) | `table7` | full | 5 rules |
| 4.3 | Table 8 (dt-type1, dt-type2, dt-eq, dt-diff, dt-not-type) | `table8`, `Guard`, `Guard.check` | parameter | value spaces and data values come from the `DatatypeMap` parameter; ill-typed literals: Observation O10 |
| 4.3 | Table 9 (scm-cls, scm-sco, scm-eqc1, scm-eqc2, scm-op, scm-dp, scm-spo, scm-eqp1, scm-eqp2, scm-dom1, scm-dom2, scm-rng1, scm-rng2, scm-hv, scm-svf1, scm-svf2, scm-avf1, scm-avf2, scm-int, scm-uni) | `table9` | full | 20 rules |
| 4.3 | R = all rules; 78 rules with unique names | `rlRules`, `rlRules_counts`, `rlRules_names_unique` | full | |
| 4.3 | Forward-chaining use of the rules (executable interpreter) | `checkItem`, `enumBody`, `fire`, `step`, `closure`, `runRL` | simplified | fuel: list depth |G|+1, literal facts only for literals in the graph, round bound (Observation O11) |
| 4.3 | Axiomatic triples of RDF/RDFS/OWL not included; implementations MAY add them | (none) | omitted | permission only, no formal content |
| 4.3 | "The set of rules ... is not minimal" | `Validation.rules_not_minimal_example` | simplified | one instance (cax-eqc1 vs scm-eqc1 + cax-sco), not the general implication |
| 4.3 | Theorem PR1, condition 1 (no IRI used for more than one type of entity) | `EntityKind`, `sigCE`, `sigAxiom`, `signature`, `noPunning` | full | |
| 4.3 | Theorem PR1, condition 2 (no SubAnnotationPropertyOf, AnnotationPropertyDomain, AnnotationPropertyRange in O1) | `noAnnotationPropertyAxioms` | full | |
| 4.3 | Theorem PR1, condition 3 (O2 consists of the four assertion forms on named individuals) | `pr1Assertion`, `pr1Assertions` | full | |
| 4.3 | RDF(O), FO(·), Direct Semantics entailment | `PR1Params.RDF`, `FOEntails`, `PR1Params.DirectEntails` | parameter | FO entailment over Herbrand interpretations of T, blank nodes as constants (exact for Horn rules with ground goals) |
| 4.3 | Theorem PR1 statement | `TheoremPR1` | full | stated as a Prop, not proved (false as written: PROF-1, PROF-2) |
| 4.3 | Proof sketch (normalisation, DLP derivation trees) | (none) | omitted | informal argument; Observation O12 |
| 5 | Four complexity measures | `complexityMeasures` | simplified | definitions recorded as text |
| 5 | Meaning of table entries and complexity classes | (none) | omitted | textbook definitions, no formal content specific to the document |
| 5 | Table 10, 12 rows | `table10`, `table10_rows` | full | recorded verbatim as stated claims, none proved |
| 6.1 | Complete EL grammar (all productions) | `elCE`, `elDataRange`, `elAxiom`, `elOPE`, `isNamed` | full | as 2.2; Declaration, Entity, annotation productions missing from the appendix (Observation O15) |
| 6.2 | Complete QL grammar | `qlSub`, `qlSuper`, `qlDataRange`, `qlAxiomG` | full | `DataSomeValuesFrom` with one property (Observation O5) |
| 6.3 | Complete RL grammar | `rlSub`, `rlSuper`, `rlEquiv`, `rlDataRange`, `rlAxiom` | full | Observations O1, O2 |
| 7-9 | Change log, acknowledgements, references | (none) | omitted | informative |

Validation and proof declarations not listed above: `el_datatype_partition`,
`rl_datatype_partition`, `profile_datatypes_in_map` (Syntax); `ClassExpression.beq_sound`,
`ClassExpression.beq_refl`, `DataRange.beq_sound`, `DataRange.beq_refl`, `mem_subPropEdges`,
`mem_rangeAxioms`, `mem_chainAxioms`, `namedProps_eq` (ELGlobal); `IsList.mono`, `Path.mono`,
`Item.holds_mono` (Rules); `lists_sound`, `pathEnds_sound`, `pairsLt_sound`, `checkItem_sound`,
`fire_sound`, `step_sound`, `closure_sound`, `runRL_sound` (Engine).

## Validation

- Profile grammars: `profiles_not_nested` (Section 1), `el_supported_class_expressions`,
  `el_unsupported_class_expressions`, `el_unsupported_axioms`, `el_no_anonymous_no_inverse`
  (2.1, 2.2.1, 2.2.2), `ql_table1`, `ql_unsupported_axioms`, `ql_irreflexive_divergence` (3.1),
  `rl_table2_sub`, `rl_table2_super`, `rl_axiom_coverage`, `rl_entities` (4.1, 4.2.1).
- EL global restriction: `el_range_restriction_ok` (accepted when the range is also on the last
  chain element), `prof3_literal_bypass`; the check is proved equivalent to the bounded
  restriction (`elRangeRestrictionB_iff`).
- Rules and interpreter: soundness of the interpreter against the FO semantics of the rules
  (`closure_sound`, `runRL_sound`); one kernel-checked run per kind of rule item:
  `engine_cax_sco` (plain atoms), `engine_cls_int` (`all`, `member`), `engine_prp_spo2`
  (`chain`), `engine_eq_diff2` (`pair`, `false`), `engine_datatypes` (guards: dt-type2, dt-eq,
  dt-diff, dt-not-type with a toy datatype map), `rules_not_minimal_example`.
- The document has no worked examples and no official test suite of its own (the OWL 2 test
  cases are attached to Conformance); none were run.
- Reproduction of the earlier audit (`audit/semweb/owl-profiles.md`):
  - PROF-1: `no_rule_for_onDataRange` (no rule of the full set of 78 mentions owl:onDataRange; the
    4 rules mentioning owl:maxQualifiedCardinality all need owl:onClass),
    `prof1_meets_PR1_conditions` (O1, O2 are RL and meet all PR1 hypotheses),
    `prof1_PR1_would_require`, `prof1_repaired_rules_inconsistent` (with the earlier audit's
    added rule the inconsistency is derived). The semantic countermodel for the unrepaired rules
    stays in the earlier module (`rl_rules_miss_dataMaxQualified`). An `#eval` run of the full
    interpreter on RDF(O1) (`$DATA/semweb-audit-scratch/full/owl-profiles/test/prof1_eval.lean`,
    not part of the module, so not a proof) reaches a fixpoint of 161 triples (one more round
    adds nothing) with no `false` and without T(:a, rdf:type, :B); a kernel-checked version of
    that run exhausted memory and was dropped. Since the interpreter is only proved sound, this
    run is evidence, not a proof, of non-entailment.
  - PROF-2: `prof2_O1_in_RL`, `prof2_rules_entail` (FO(RDF(O1)) ∪ R entails T(:a rdf:type :D)
    through prp-key on the blank node).
  - PROF-3: `prof3_literal_bypass` (O_bad rejected; τ(O_bad) with EquivalentObjectProperties
    accepted; the same with two SubObjectPropertyOf axioms rejected).

## Stated claims not proved

- Section 1/2/3/4 introductions: polynomial-time reasoning for EL, LOGSPACE/AC0 query answering
  for QL, polynomial reasoning for RL; QL "contains the intersection of RDFS and OWL 2 DL".
- 2.2.1 and 3.2.1: the intersection of the value spaces of any set of the EL/QL datatypes is
  empty or infinite.
- 4: an implementation of the rules on arbitrary RDF graphs "will still produce only correct
  entailments" (soundness w.r.t. the RDF-Based Semantics).
- 4.3: the general claim that some rules are implied by others (one instance checked).
- 4.3: Theorem PR1 (stated as `TheoremPR1`; false as written per the earlier audit).
- 5: every cell of Table 10.
- Modelling claim of this translation: |E| SubObjectPropertyOf steps suffice for 2.2.6 (so that
  `elRangeRestrictionB` decides the unbounded restriction); completeness of the interpreter.

## Observations

- O1 (new). Appendix 6.3: "superClassExpression := Class other than owl:Thing |
  superObjectIntersectionOf | superComplementOf | ..." while the production is named
  "superObjectComplementOf := 'ObjectComplementOf' '(' subClassExpression ')'". The nonterminal
  superComplementOf is undefined. Choice: read as superObjectComplementOf (as in 4.2.3).
- O2 (new, editorial). 6.3: "superDataMaxCardinality := 'DataMaxCardinality' '(' zeroOrOne
  DataPropertyExpression [ DataRange ] ')' |" ends with a dangling "|"; 4.2.5 and 6.3:
  "SymmetricObjectProperty | AsymmetricObjectProperty TransitiveObjectProperty" lacks a "|".
  Choice: drop the empty alternative; read TransitiveObjectProperty as an alternative (as the
  4.1 statement "supports all axioms of OWL 2 apart from ..." requires).
- O3 (new, minor). In all three appendix grammars `Datatype := IRI` and `typedLiteral :=
  lexicalForm '^^' Datatype`, so the datatype lists of 2.2.1, 3.2.1 and 4.2.1 ("MUST NOT be used")
  are not part of the grammar. Choice: enforce them on data ranges, datatype definitions and
  declarations, and on literals inside logical axioms; literals inside annotations are not
  checked.
- O4 (possible new defect). Section 3.1 lists "irreflexive properties
  (IrreflexiveObjectProperty)" among the axioms OWL 2 QL supports, but the ObjectPropertyAxiom
  production of 3.2.5 and of 6.2 ("SubObjectPropertyOf | EquivalentObjectProperties |
  DisjointObjectProperties | InverseObjectProperties | ObjectPropertyDomain | ObjectPropertyRange
  | ReflexiveObjectProperty | SymmetricObjectProperty | AsymmetricObjectProperty") has no
  IrreflexiveObjectProperty, and Section 3.1's list of unsupported constructs does not exclude
  it. The two normative parts disagree on whether QL contains IrreflexiveObjectProperty. Choice:
  the grammar (`qlAxiom`), with the other reading available as `qlAxiomG true`
  (`ql_irreflexive_divergence`). Not in the earlier audit; errata silent; implementations not
  checked.
- O5 (new, harmless). 3.2.3 keeps DataSomeValuesFrom "the same as in the structural
  specification" (n data properties), but 6.2 has "DataSomeValuesFrom := 'DataSomeValuesFrom'
  '(' DataPropertyExpression DataRange ')'" (one). Since all QL data ranges have arity 1, the
  structural arity condition makes the readings coincide. Choice: 6.2. The EL and RL appendices
  keep the n-ary form; their data ranges are also unary, so n = 1 there too in effect.
- O6 (editorial). 2.2.5: "with the difference that class object property expressions are
  restricted" (garbled phrase). No effect on the translation.
- O7 (note). Table 3 defines LIST only for n ≥ 1; rules never match the empty list rdf:nil
  (e.g. HasKey with no properties, whose list is rdf:nil, never fires prp-key). The RL grammar
  forbids empty intersections/unions, so only keys without properties are affected, where the
  rule correctly has nothing to do.
- O8 (earlier audit PROF-3, reproduced). 2.2.6 counts only "SubObjectPropertyOf( OP1 OP2) ...
  SubObjectPropertyOf( OPk-1 OPk )" steps; EquivalentObjectProperties bypasses the restriction.
  Choice: literal reading (`prof3_literal_bypass`).
- O9 (new, minor). prp-ap: "for each built-in annotation property of OWL 2 RL"; the RL sections
  never define which annotation properties are built in. Choice: the nine of Structural
  Specification 5.5 (`builtinAnnotationProperties`).
- O10 (new, minor). dt-not-type: "such that the data value of lt is not contained in the value
  space of dt"; an ill-typed literal has no data value. Choice: the rule fires for ill-typed
  literals (they denote no value of any datatype), and dt-eq/dt-diff do not apply to them.
  Table 8's fact rules also have one instance per literal, infinitely many; the semantics keeps
  them all, the interpreter instantiates them for literals of the graph.
- O11 (new, note). With generalized triples a list may be cyclic (T(h, rdf:rest, h) and
  T(h, rdf:rest, rdf:nil)); then LIST[h, p, p, ..., p] matches for every n and prp-spo2 makes the
  chain of every length a subproperty. The rules are still well defined, but a forward-chaining
  implementation that walks lists once will not find these instances (the interpreter here
  walks to depth |G|+1). Not relevant for RDF(O) of an ontology.
- O12 (new, editorial). PR1's proof sketch: "replacing each rule from DLP(O1) with a
  corresponding rule from Tables 3–8"; the rules are in Tables 4–9 (Table 3 is the LIST
  expansion, Table 9 the schema rules).
- O13 (earlier audit, rejected candidate there). RDF(O2) contains the ontology header triple
  `<o2> rdf:type owl:Ontology` (or a blank-node header), which the rules cannot derive; PR1
  must be read with header triples removed. The `PR1Params.RDF` parameter leaves this open.
- O14 (earlier audit PROF-1, reproduced). No rule for owl:onDataRange
  (`no_rule_for_onDataRange`); PR1's hypotheses hold for the witness
  (`prof1_meets_PR1_conditions`).
- O15 (new, editorial). Appendix 6 claims to give "the full grammar for each of the profiles",
  consisting of Section 13.1's general definitions "as well as the following productions", but
  6.1-6.3 use Declaration, Entity, AnnotationAxiom, axiomAnnotations and Ontology without
  defining them (Section 13.1 of the Structural Specification only has the lexical
  definitions). Choice: take them from the structural specification unchanged. Consequence:
  AnonymousIndividual remains allowed in annotation subjects and values in EL and QL, although
  2.2.1 and 3.2.1 say the profiles "do not support anonymous individuals".
- O16 (note). 4.2.1 excludes owl:topObjectProperty etc. only in prose; `ObjectPropertyExpression
  := ObjectProperty | InverseObjectProperty` in 6.3 does not. Choice: enforce in every property
  position.
- O17 (earlier audit PROF-2, reproduced). prp-key identifies a blank-node individual with a named
  one (`prof2_rules_entail`), which the Direct Semantics does not.
