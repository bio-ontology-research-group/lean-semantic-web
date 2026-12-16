# OWL 2 Web Ontology Language: Direct Semantics (Second Edition): Lean translation coverage

## Documents

- OWL 2 Web Ontology Language: Direct Semantics (Second Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-direct-semantics/ (dated version http://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/). Saved as `$DATA/semweb-audit-scratch/full/owl-direct-semantics/src/ds.html` (text extract `ds.txt`).
- OWL errata page, https://www.w3.org/2007/OWL/errata (redirects to the OWL Errata wiki page, last edited 5 August 2014). Saved as `src/errata.html` (text extract `errata.txt`). It has no entry for the Direct Semantics. Entry 6 ("Error/infelicity in syntactic constructs taking a set of arguments", Structural Specification) bears on Tables 5, 6, 7 and 10 (see Observations).

Lean module: `Owl2Verify/SemWeb/Full/OwlDirectSemantics.lean`, importing
`OwlDirectSemantics/Syntax.lean` (abstract syntax, imports and axiom closure),
`OwlDirectSemantics/Semantics.lean` (Sections 2.1 to 2.5),
`OwlDirectSemantics/Basic.lean` (structural facts, worked checks),
`OwlDirectSemantics/Findings.lean` (SROIQ agreement with `Owl2Verify.Certify`, Theorem DS1 and the first step of its proof, the facet function),
`OwlDirectSemantics/WellFormed.lean` (grammar argument counts and data-range arities of the Structural Specification) and
`OwlDirectSemantics/Checks.lean` (Section 2.4 remark, annotations, anonymous individuals in queries, OWL 2 test-suite cases).
Namespace `Owl2Verify.SemWeb.Full.OwlDirectSemantics`.

## Summary

- 132 items in the inventory: 122 full, 3 simplified, 5 parameter, 2 omitted.
- 2,880 lines of Lean in seven files; 85 theorems and 21 examples; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`.
- The three most important limits:
  1. Data values come from one type `Val` fixed by the datatype map, and the data domain is a subset of `Val` plus an arbitrary extra type. All set-theoretic inclusions of the text become inclusions up to this embedding, and two datatype maps can only be compared (Theorem DS1) if they share `Val`.
  2. Three things the document takes from the Structural Specification are parameters, not definitions: resolving import IRIs to ontologies, the OWL 2 datatype map, and "simple" object property expressions (and OWL 2 DL membership in Theorem DS1). The axiom closure counts an ontology twice if it is reached through two different import IRIs.
  3. The decidability claims of Section 2.5 and the equivalence with the OWL 1 semantics (Section 1) are not proved. Theorem DS1 is false as stated (shown in Lean), so it is refuted, not proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Semantics defined on the constructs of the structural specification | `ClassExpression`, `DataRange`, `ObjectPropertyExpression`, `Axiom`, `Ontology` | full | Own abstract syntax, one constructor per table row; argument sequences are lists, and the grammar's minimum argument counts and arity conditions are the separate checks of the next row. |
| 1 (Syntax 7-9) | Well-formedness of the constructs: grammar minimum argument counts, data-range arities ("whose arity MUST be n", "unary data range"), "m or n (or both) MUST be larger than zero" for keys | `DataRange.wf`, `ClassExpression.wf`, `Axiom.wf`, `Ontology.wf` (`WellFormed.lean`) | full | Transcribed from the Structural Specification's productions and prose; executable, checked on its Section 7-9 examples. The OWL 2 DL global restrictions (Syntax 11) are not part of this and stay a parameter (row 2.5). Added in the completion pass. |
| 1 | Annotations "have no semantic meaning ... and are ignored" | `Annotation`, `AnnotationValue`, `AnnotationAxiomContent`, `AnnotatedAxiom`, `AnnotatedOntology`, `AnnotatedOntology.strip`, `Interpretation.SatAnnotatedOntology`, `Axiom.AnnotationAxiom` | full | Ontology, axiom and nested annotations and the four annotation axioms are transcribed from Syntax 3.5 and 10; satisfaction strips them (`satAnnotatedOntology_annotations`, `AnnotatedOntology.strip_annotations`). |
| 1 | Declarations "are not mentioned explicitly" | `Axiom.Declaration`, `Interpretation.Sat` | full | Always satisfied. |
| 1 | "For the constructs available in SROIQ, the semantics of SROIQ trivially corresponds" | `trC_agrees`, `trA_agrees`, `certify_models_agree` | full | Proved for the repository's SROIQ core (`Owl2Verify.Certify`). |
| 2.1 | Datatype map is a 6-tuple | `DatatypeMap` | full | |
| 2.1 | N_DT, "does not contain the datatype rdfs:Literal" | `DatatypeMap.NDT`, `NDT_noLiteral` | full | |
| 2.1 | N_LS(DT), lexical space | `DatatypeMap.NLS` | full | |
| 2.1 | N_FS(DT), facet space of pairs ( F , v ) | `DatatypeMap.NFS` | full | |
| 2.1 | ⋅DT on N_DT, value space | `DatatypeMap.DT` | full | |
| 2.1 | ⋅LS, ( LV , DT )^LS ∈ (DT)^DT | `DatatypeMap.LS`, `LS_mem` | full | The partial function is represented by a total extension; only its values on N_LS(DT) are constrained (`LS_mem`), and only those are used for syntax that refers to the vocabulary (Section 2.5). |
| 2.1 | ⋅FS, ( F , v )^FS ⊆ (DT)^DT | `DatatypeMap.FS`, `FS_sub` | full | Not indexed by the datatype, as written (see Observations). |
| 2.1 | Datatypes of the OWL 2 datatype map must coincide with it | `OWL2DatatypeMapRef`, `DatatypeMap.CoincidesWith` | parameter | The OWL 2 datatype map is defined in the Structural Specification. |
| 2.1 | Vocabulary is a 7-tuple over D | `Vocabulary`, `Vocabulary.IsOver` | full | V_LT and V_FA are determined by D, so they are functions of D. |
| 2.1 | V_C contains owl:Thing and owl:Nothing | `IsOver.thing`, `IsOver.nothing` | full | |
| 2.1 | V_OP contains top and bottom object property | `IsOver.topOP`, `IsOver.bottomOP` | full | |
| 2.1 | V_DP contains top and bottom data property | `IsOver.topDP`, `IsOver.bottomDP` | full | |
| 2.1 | V_I, named and anonymous individuals | `Vocabulary.VI`, `Individual` | full | |
| 2.1 | N_DT ∪ { rdfs:Literal } ⊆ V_DT | `IsOver.NDT_sub`, `IsOver.literal` | full | |
| 2.1 | V_LT | `VLT` | full | Read as exactly these literals (see Observations). |
| 2.1 | V_FA | `VFA` | full | Literal transcription; DT and DT1 are not linked (see Observations). |
| 2.1 | Notation conventions (OP, OPE, DP, DPE, C, CE, DT, DR, a, lt, F) | the syntax types | full | |
| 2.2 | Interpretation is a 10-tuple | `Interpretation` | full | ⋅LT and ⋅FA are defined, not chosen, so they are functions, not fields. |
| 2.2 | Δ_I nonempty object domain | `Interpretation.ΔI_nonempty` (Δ_I is the type `Δ`) | full | |
| 2.2 | Δ_D nonempty, disjoint with Δ_I | `Interpretation.ΔD`, `ΔD_nonempty` | simplified | Δ_D is a subset of `Val ⊕ X`; disjointness holds by typing. Stays simplified: Lean types are disjoint by construction and there is no common universe of sets, so Δ_D is general only up to a renaming of its elements (data values of the map are embedded by `Sum.inl`). |
| 2.2 | (DT)^DT ⊆ Δ_D for each DT ∈ V_DT | `Interpretation.DT_sub` | full | |
| 2.2 | ⋅C, subsets of Δ_I | `Interpretation.C` | full | Total on IRIs; only vocabulary values matter. |
| 2.2 | (owl:Thing)^C = Δ_I | `Interpretation.C_thing` | full | |
| 2.2 | (owl:Nothing)^C = ∅ | `Interpretation.C_nothing` | full | |
| 2.2 | ⋅OP, subsets of Δ_I × Δ_I | `Interpretation.OP` | full | |
| 2.2 | (owl:topObjectProperty)^OP = Δ_I × Δ_I | `Interpretation.OP_top` | full | |
| 2.2 | (owl:bottomObjectProperty)^OP = ∅ | `Interpretation.OP_bottom` | full | |
| 2.2 | ⋅DP, subsets of Δ_I × Δ_D | `Interpretation.DP`, `DP_sub` | full | |
| 2.2 | (owl:topDataProperty)^DP = Δ_I × Δ_D | `Interpretation.DP_top` | full | |
| 2.2 | (owl:bottomDataProperty)^DP = ∅ | `Interpretation.DP_bottom` | full | |
| 2.2 | ⋅I, individuals to Δ_I | `Interpretation.ind` | full | |
| 2.2 | ⋅DT on V_DT, same as D on N_DT | `Interpretation.DT`, `DT_map` | full | Up to the embedding `Sum.inl`. |
| 2.2 | (rdfs:Literal)^DT = Δ_D | `Interpretation.DT_literal` | full | |
| 2.2 | ⋅LT, (lt)^LT = ( LV , DT )^LS | `Interpretation.LT` | full | Total; meaningful on V_LT. |
| 2.2 | ⋅FA, ( F , lt )^FA = ( F , (lt)^LT )^FS | `Interpretation.FA` | full | Total; meaningful on V_FA. |
| 2.2 | NAMED ⊆ Δ_I containing all named individuals | `Interpretation.NAMED`, `NAMED_mem` | full | |
| 2.2.1 | Table 1, ObjectInverseOf( OP ) | `Interpretation.OPE` | full | `OPE_inverse` |
| 2.2.2 | Datatypes are unary; n-ary data ranges as n-ary relations | `Interpretation.DR` on lists | full | |
| 2.2.2 | Arity of a data range | `DataRange.arity`, `DataRange.arity_pos`, `DataRange.wf` | full | Defined in the Structural Specification, Section 7 (review NOWL-33); transcribed: datatypes, DataOneOf and restrictions arity one, complement keeps arity, intersection and union arguments of one common arity (checked by `wf`). |
| 2.2.2 | Data range DT (datatype as data range) | `Interpretation.DR` `.Datatype` | full | |
| 2.2.2 | Table 3, DataIntersectionOf | `Interpretation.DR`, `DRAll` | full | |
| 2.2.2 | Table 3, DataUnionOf | `Interpretation.DR`, `DRAny` | full | |
| 2.2.2 | Table 3, DataComplementOf, (Δ_D)^n \ (DR)^DT | `Interpretation.DR` | full | `dataComplement_sub` |
| 2.2.2 | Table 3, DataOneOf | `Interpretation.DR` | full | |
| 2.2.2 | Table 3, DatatypeRestriction | `Interpretation.DR` | full | |
| 2.2.3 | #S, number of elements | `CardGe`, `CardLe`, `CardEq` | full | Duplicate-free lists; an infinite set satisfies every ≥ n and no ≤ n. |
| 2.2.3 | Table 4, class C | `Interpretation.CE` `.Class` | full | |
| 2.2.3 | Table 4, ObjectIntersectionOf | `Interpretation.CE`, `CEAll` | full | |
| 2.2.3 | Table 4, ObjectUnionOf | `Interpretation.CE`, `CEAny` | full | |
| 2.2.3 | Table 4, ObjectComplementOf | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectOneOf | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectSomeValuesFrom | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectAllValuesFrom | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectHasValue | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectHasSelf | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectMinCardinality( n OPE ) | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectMaxCardinality( n OPE ) | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, ObjectExactCardinality( n OPE ) | `Interpretation.CE` | full | `exact_iff_min_max` |
| 2.2.3 | Table 4, ObjectMinCardinality( n OPE CE ) | `Interpretation.CE` `.ObjectMinCardinalityQ` | full | `minCard1_iff_some` |
| 2.2.3 | Table 4, ObjectMaxCardinality( n OPE CE ) | `Interpretation.CE` `.ObjectMaxCardinalityQ` | full | |
| 2.2.3 | Table 4, ObjectExactCardinality( n OPE CE ) | `Interpretation.CE` `.ObjectExactCardinalityQ` | full | |
| 2.2.3 | Table 4, DataSomeValuesFrom( DPE1 ... DPEn DR ) | `Interpretation.CE`, `Forall2` | full | `dataSome_unary` |
| 2.2.3 | Table 4, DataAllValuesFrom( DPE1 ... DPEn DR ) | `Interpretation.CE`, `Forall2` | full | |
| 2.2.3 | Table 4, DataHasValue | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, DataMinCardinality( n DPE ) | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, DataMaxCardinality( n DPE ) | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, DataExactCardinality( n DPE ) | `Interpretation.CE` | full | |
| 2.2.3 | Table 4, DataMinCardinality( n DPE DR ) | `Interpretation.CE` `.DataMinCardinalityQ` | full | |
| 2.2.3 | Table 4, DataMaxCardinality( n DPE DR ) | `Interpretation.CE` `.DataMaxCardinalityQ` | full | |
| 2.2.3 | Table 4, DataExactCardinality( n DPE DR ) | `Interpretation.CE` `.DataExactCardinalityQ` | full | |
| 2.3 | "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n (such that j ≠ k)" | `AllIdx`, `AllIdxNe` | full | Index reading over argument lists (see Observations). |
| 2.3.1 | Table 5, SubClassOf | `Interpretation.Sat` | full | |
| 2.3.1 | Table 5, EquivalentClasses | `Interpretation.Sat` | full | |
| 2.3.1 | Table 5, DisjointClasses | `Interpretation.Sat` | full | `disjointClasses_repeated` |
| 2.3.1 | Table 5, DisjointUnion | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, SubObjectPropertyOf | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, SubObjectPropertyOf( ObjectPropertyChain( ... ) OPE ) | `Interpretation.Sat`, `Interpretation.Chain` | full | `emptyChain_iff_reflexive`, `singleChain_iff_sub` |
| 2.3.2 | Table 6, EquivalentObjectProperties | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, DisjointObjectProperties | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, ObjectPropertyDomain | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, ObjectPropertyRange | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, InverseObjectProperties | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, FunctionalObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, InverseFunctionalObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, ReflexiveObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, IrreflexiveObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, SymmetricObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, AsymmetricObjectProperty | `Interpretation.Sat` | full | |
| 2.3.2 | Table 6, TransitiveObjectProperty | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, SubDataPropertyOf | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, EquivalentDataProperties | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, DisjointDataProperties | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, DataPropertyDomain | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, DataPropertyRange | `Interpretation.Sat` | full | |
| 2.3.3 | Table 7, FunctionalDataProperty | `Interpretation.Sat` | full | |
| 2.3.4 | Table 8, DatatypeDefinition | `Interpretation.Sat` | full | |
| 2.3.5 | Table 9, HasKey | `Interpretation.Sat` | full | `I3_sat_Okey`, `key_anonymous_not_entailed` |
| 2.3.6 | Table 10, SameIndividual | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, DifferentIndividuals | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, ClassAssertion | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, ObjectPropertyAssertion | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, NegativeObjectPropertyAssertion | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, DataPropertyAssertion | `Interpretation.Sat` | full | |
| 2.3.6 | Table 10, NegativeDataPropertyAssertion | `Interpretation.Sat` | full | |
| 2.3.7 | Ontology satisfied iff all axioms of the axiom closure are | `Interpretation.SatOntology` | full | |
| 2.3.7 | Axiom closure (imports closure) | `Reach`, `InAxiomClosure`, `Resolver`; executable `axiomClosureFuel` | parameter | Import resolution is a parameter; the executable version uses depth fuel and is proved sound (`axiomClosureFuel_sound`). |
| 2.3.7 | Anonymous individuals standardised apart (Structural Specification 5.6.2) | `standardizeInd`, `Axiom.standardizeApart`, `standardizeInd_apart` | simplified | Each imported ontology's anonymous individuals move into a scope named by its import IRI, which meets 5.6.2 ("one of these individuals MUST be replaced ... with a fresh anonymous individual"; `standardizeInd_apart`). Stays simplified: the closure is keyed by import IRI, so an ontology reached through two different import IRIs (or a cyclic import of the root) appears twice with its anonymous individuals kept apart, where the Structural Specification's import closure is a set and has it once. This changes direct satisfaction (2.3.7) of such ontologies; that it leaves models and the inference problems unchanged is argued, not proved. Ontology identity is the Structural Specification's and import resolution is a parameter, so the duplicates cannot be detected here. |
| 2.4 | Model: some J agreeing on named individuals satisfies O | `Interpretation.withInd`, `Interpretation.IsModel` | full | `I2_model`, `I2_not_sat` |
| 2.4 | "an interpretation I satisfying O is also a model of O" | `isModel_of_satOntology` | full | Proved. |
| 2.4 | "by modifying the interpretation of anonymous individuals, I can always be coerced into an interpretation J that satisfies O" | `model_coerced` | full | Proved: J differs from I only in ⋅I on anonymous individuals. Added in the completion pass. |
| 2.5 | O, O1, CE refer only to the vocabulary V | `Sig`, `Axiom.sig`, `Sig.InVocabulary`, `Ontology.InVocabulary` | full | Used as a hypothesis, not built into the problem definitions. |
| 2.5 | Variables are not in V | `ITerm.var`, `DTerm.var` | full | Variables are indices. |
| 2.5 | Boolean conjunctive query and its atoms | `BCQ`, `Atom`, `ITerm`, `DTerm`, `BCQ.Closed` | full | |
| 2.5 | Ontology Consistency | `Consistent` | full | `Oanon_consistent`, `thing_sub_nothing_inconsistent` |
| 2.5 | Ontology Entailment | `Entails` | full | `entails_classAssertion` |
| 2.5 | Ontology Equivalence | `Equivalent` | full | |
| 2.5 | Ontology Equisatisfiability | `Equisatisfiable` | full | `equisatisfiable_of_equivalent` |
| 2.5 | Class Expression Satisfiability | `CESatisfiable` | full | `not_satisfiable_iff_subsumed_nothing` |
| 2.5 | Class Expression Subsumption | `Subsumed` | full | |
| 2.5 | Instance Checking | `InstanceOf` | full | `instance_of_classAssertion` |
| 2.5 | Boolean Conjunctive Query Answering | `Interpretation.QueryTrue`, `BCQAnswer` | full | Two-sorted reading (see Observations). `bcq_anonymous` |
| 2.5 | Decidability restriction (cardinality, HasSelf on simple properties) | `ClassExpression.restrictedOPEs`, `DecidabilityRestriction`, `SimplePredicate` | parameter | "Simple" is a parameter (Structural Specification, Section 11). |
| 2.5 | Restriction for ontology equivalence, both ways | `EquivalenceDecidabilityRestriction` | parameter | Same parameter. |
| 3 | Theorem DS1 (informative) | `ExtendsMap`, `datatypesMentioned`, `datatypesDefined`, `TheoremDS1` | parameter | OWL 2 DL membership is a parameter `isDL`. The statement is refuted: `TheoremDS1_false`. |
| 3 | Proof of DS1 | `Interpretation.ofExtension`, `ofExtension_LT`, `ofExtension_FA` | simplified | The first step of the (⇐) direction ("each interpretation I w.r.t. D' and V is also an interpretation w.r.t. D and V") is formalised, with ⋅LT and ⋅FA agreeing on V_LT and V_FA. The other steps (negation normal form, unfolding datatype definitions, the construction of I' for (⇒)) are not: the theorem they prove is false as stated, and each step is a metatheorem over all of Table 4. |
| 3 | Bullet-list consequences of DS1 (informative prose) | none | informative | Informative prose; no formal content beyond DS1. |
| 4-6 | Change log, acknowledgements, references | none | informative | No formal content (the 4.1 entry on keys describes the NAMED set, which is the row of 2.2). |

## Validation

The document has no worked examples and there is no test suite specific to the Direct Semantics (the OWL 2 test cases are entailment test documents in RDF; none were imported). The checks are small cases chosen per definition:

- Datatype maps, V_LT, V_FA (2.1): the toy map `D0` (one numeric datatype with xsd:minInclusive) is a valid `DatatypeMap`; `nni5_VLT`, `minIncl5_VFA`, `abc_not_VLT`; `V0_over_D0`.
- Interpretations (2.2): `mk0` builds full interpretations meeting every condition of the 10-tuple; used for `I1`, `I2`, `I3`, and `Ids` (for DS1) is built by hand. This shows the structure is inhabited for nontrivial data.
- Table 3: examples on `DatatypeRestriction( xsd:nonNegativeInteger xsd:minInclusive "5" )` (contains 7, not 3), `DataOneOf`, empty `DataComplementOf` when Δ_D is the value space, arity propagation; `dataComplement_sub`.
- Table 4: `exact_iff_min_max`, `minCard1_iff_some`, `dataSome_unary`, and the 10 class-expression rows of the SROIQ core via `trC_agrees`.
- Tables 5, 6, 10: `trA_agrees` for 11 axiom kinds against `Owl2Verify.Certify`; `disjointClasses_repeated`; `emptyChain_iff_reflexive`; `singleChain_iff_sub`.
- Table 9 and NAMED: `I3_sat_Okey`, `key_anonymous_not_entailed` (reproduces the earlier audit's PROF-2 countermodel `direct_key_anonymous_countermodel` against the full model).
- 2.3.7 axiom closure: the import example (`Oroot`, `Oimp`) shows two `_:x` from different ontologies kept apart (by `decide`); `axiomClosureFuel_sound`; `inAxiomClosure_noImports`.
- 2.4 models: `I2_not_sat` and `I2_model` show a model that does not satisfy the ontology, as the text says may happen; `isModel_of_satOntology`.
- 2.5: `entails_classAssertion`, `instance_of_classAssertion`, `thing_sub_nothing_inconsistent`, `Oanon_consistent`, `entails_of_inconsistent`, `entails_refl`, `entails_trans`, `equisatisfiable_of_equivalent`, `not_satisfiable_iff_subsumed_nothing`, `bcq_anonymous`; `restrictedOPEs` example by `decide`; a closed query example.
- Earlier audit findings restated against the full model: OWLSTRUCT-2 (`TheoremDS1_false`, from `DS1_not_entails_D` and `DS1_entails_D'`), OWLSTRUCT-3 (`no_map_coincides` in general, `owl2_like_map_unsatisfiable` on owl:real and xsd:integer), PROF-2 (`key_anonymous_not_entailed`).
- Completion pass (December 2026):
  - OWL 2 test suite (approved cases with Direct Semantics, transcribed by hand from the test-suite export `all.rdf` saved under `$DATA/semweb-audit-scratch/full/owl-conformance/src/`; never executed): `test_bnode2somevaluesfrom` (positive entailment; premise given in RDF/XML, read as `ObjectPropertyAssertion( :p :a _:x )`), `test_DisjointClasses_002`, `test_AsymmetricProperty_001`, `test_IrreflexiveProperty_001`, `test_NegativeObjectPropertyAssertion_001`, `test_BottomObjectProperty_001`, `test_TopObjectProperty_001`, `test_Keys_002` (inconsistency tests, all for every datatype map and vocabulary; Keys-002 needs the two individuals in V_I), `test_DisjointObjectProperties_001`, `test_ObjectPropertyChain_001`, `test_SelfRestriction_001` (positive entailment tests), `test_Keys_004` (consistency and negative entailment, countermodel `IK4`). 12 cases; expected results are the test types (positive / negative entailment, consistency, inconsistency) of the suite.
  - Well-formedness (Structural Specification 7-9): the examples `DataIntersectionOf( xsd:nonNegativeInteger xsd:nonPositiveInteger )`, `DataUnionOf( xsd:string xsd:integer )`, `DataOneOf( "Peter" "1"^^xsd:integer )`, `DatatypeRestriction( xsd:integer xsd:minInclusive "5"^^xsd:integer xsd:maxExclusive "10"^^xsd:integer )`, `HasKey( owl:Thing () ( a:hasSSN ) )` are well formed; one-operand intersections, empty enumerations, facet-free restrictions, `HasKey( CE () () )`, a two-property `DataSomeValuesFrom` over a unary range, one-operand `EquivalentClasses`, one-element chains and one-individual `SameIndividual` are not (by `rfl`); `DataRange.arity_pos`.
  - Annotations: `satAnnotatedOntology_annotations`, `AnnotatedOntology.strip_annotations`, `AnnotatedAxiom.strip_axiomAnnotations`, and an annotated ontology example.
  - Standardising apart: `standardizeInd_apart`.
  - Section 2.4: `model_coerced`.
  - Section 2.5, review item NOWL-39: `bcq_anonymous_literal_not_answer`, `bcq_variable_answer`, `Oanon_entails_anon`.
  - Section 3 proof: `ofExtension_LT`, `ofExtension_FA`.
- Axioms check (`#print axioms`, scratch file outside the repository): all listed theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (several on fewer, `inAxiomClosure_noImports` on none). Re-run in the completion pass (`$DATA/semweb-audit-scratch/full/owl-direct-semantics/complete/axioms.lean`, 37 theorems including all new ones): same result; `AnnotatedOntology.strip_annotations` depends on no axioms.

## Stated claims not proved

- Section 1: the semantics "is equivalent to the direct model-theoretic semantics of OWL 1 Lite and OWL 1 DL". Not proved.
- Section 1: the semantics of SROIQ "trivially corresponds". Proved only for the SROIQ core of `Owl2Verify.Certify` (no datatypes, binary chains, binary class axioms), by `trC_agrees` and `trA_agrees`.
- Section 2.5: the restriction ensures decidability of ontology entailment, class expression satisfiability, subsumption, instance checking, and (both ways) ontology equivalence. Not proved.
- Section 3, Theorem DS1: false as stated (`TheoremDS1_false`). The repaired version (no datatype defined in O1 or O2 lies in N_DT') is not proved.
- Section 2.4: "I can always be coerced into an interpretation J that satisfies O". Proved (`model_coerced`) in the completion pass.
- Section 3, proof of DS1, (⇐) direction: "each interpretation I w.r.t. D' and V is also an interpretation w.r.t. D and V". The interpretation part is proved (`Interpretation.ofExtension`, `ofExtension_LT`, `ofExtension_FA`); the conclusion that satisfaction of O1 and O2 carries over is not.
- Section 3, proof of DS1: "one can assume O1 and O2 to be in negation-normal form", "datatype definitions ... are acyclic", "DataComplementOf( DR )^DT ⊆ DataComplementOf( DR )^DT'", "The owl:topDataProperty property can occur in O1 and O2 only in tautologies". Not formalised.
- Section 3 consequences: reasoners "can provide datatypes not explicitly mentioned ... without fear that this will change the meaning". Not formalised.

## Observations

1. Table numbering: Section 2.2.1 has "Table 1. Interpreting Object Property Expressions" and Section 2.2.2 has "Table 3. Interpreting Data Ranges"; there is no Table 2 (presumably a table for data property expressions, which are just data properties). Choice: data property expressions are data properties. Editorial; not in the earlier audit (new, editorial).
2. Section 2.2.2: "An n-ary data range DR is interpreted as an n-ary relation (DR)^DT over Δ_D — that is, as a set (DT)^DT ⊆ (Δ_D)^n". The last formula should read (DR)^DT. Choice: (DR)^DT. Editorial; new.
3. Section 2.2.2, Table 3: "(Δ_D)^n \ (DR)^DT where n is the arity of DR". The document never defines the arity of a data range. Choice: `DataRange.arity` (datatypes, enumerations, restrictions unary; complement keeps arity; intersection and union take the first argument's arity, with agreement left to well-formedness). New, minor. Review: refuted, the Structural Specification (Section 7) defines arity; `DataRange.arity` now transcribes it and `DataRange.wf` checks the agreement.
4. Section 2.1: "For each datatype DT ∈ N_DT and each pair ( F , v ) ∈ N_FS(DT), the interpretation function ⋅FS assigns to ( F , v ) the set ( F , v )^FS ⊆ (DT)^DT." ⋅FS is not indexed by DT. Transcribed literally; `FS_in_all_value_spaces` and `owl2_like_map_unsatisfiable` show that no datatype map with owl:real and xsd:integer can coincide with the OWL 2 datatype map. Already in the earlier audit (OWLSTRUCT-3); reproduced.
5. Section 2.1: "V_FA is the set of pairs ( F , lt ) for each constraining facet F, datatype DT ∈ N_DT, and literal lt ∈ V_LT such that ( F , ( LV , DT1 )^LS ) ∈ N_FS(DT)". DT is existentially chosen and need not be the datatype being restricted, so a pair is in V_FA if it is in the facet space of any datatype of the map; combined with the single ⋅FS the restricted set is then taken from another datatype and intersected with (DT)^DT. Choice: literal (`VFA`). Same root as observation 4 (notational); not separately in the earlier audit. Review (NOWL-35): already audited (OWLSTRUCT-3); Syntax 7.5 requires each facet pair of an OWL 2 DL restriction to be in the facet space of the restricted datatype, so the loose V_FA has no effect inside OWL 2 DL.
6. Section 2.1: "V_LT is a set of literals LV^^DT for each datatype DT ∈ N_DT and each lexical form LV ∈ N_LS(DT)." It can be read as "exactly these" or "containing these". Under either reading ⋅LT is defined only on V_LT, so a literal whose datatype is in V_DT but not in N_DT (for example a datatype defined by DatatypeDefinition) has no value. Choice: exactly these; ⋅LT is total with arbitrary values elsewhere, and the inference problems' "refer only to the vocabulary" hypothesis (`Ontology.InVocabulary`) excludes such literals. New, low. Review: refuted, Syntax 9.4 forbids literals of defined datatypes and 2.5 requires the vocabulary, so such a literal never needs a value. No Lean theorem claims a defect here.
7. Tables 5, 6, 7, 10: conditions are stated over indices ("for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k"), while the Structural Specification gives some constructs set arguments. With a list reading, `DisjointClasses( C C )` forces C to be empty (`disjointClasses_repeated`); with a set reading it is trivial. Choice: argument lists, index reading. Known: OWL errata no. 6 (Patel-Schneider, Structural Specification), also listed in the earlier audit as known. Review (NOWL-37): known, OWL erratum 6, unfixed; tools split between the set reading (OWL API) and the list reading (Konclude, owlrl).
8. Section 2.5: "Each class expression of type MinObjectCardinality, MaxObjectCardinality, ExactObjectCardinality, and ObjectHasSelf". No constructs of these names exist; the Structural Specification names are ObjectMinCardinality, ObjectMaxCardinality, ObjectExactCardinality. Choice: those three, qualified and unqualified, plus ObjectHasSelf. New, editorial.
9. Section 2.5: "s and t individuals or some variable xj". This admits anonymous individuals in a query, but in a model I (Section 2.4) only ⋅J on anonymous individuals is constrained, and the query is evaluated "in each model", that is with ⋅I, whose values on anonymous individuals are arbitrary. A query mentioning an anonymous individual is then an answer only if it holds whatever that individual denotes. Choice: literal (⋅I). The same applies to anonymous individuals in CE, CE1, CE2 of the class-expression problems (OWL 2 DL bans them in ObjectOneOf and ObjectHasValue, per the earlier audit's note on erratum 25). New, low; a possible defect in the definition of conjunctive query answering. Review (NOWL-39): confirmed, normative; no query engine follows the literal reading. Now stated in Lean (completion pass): for O_anon = { ClassAssertion( :A _:b ) }, the query A(_:b) is not an answer (`bcq_anonymous_literal_not_answer`), the query ∃ x : A(x) is (`bcq_variable_answer`), and O_anon entails { ClassAssertion( :A _:y ) } for any node ID y, including b (`Oanon_entails_anon`). Review (2nd round): already audited, XOWL-9 (NOWL-39); the three theorems state the counterexample faithfully.
10. Section 2.5: "according to the standard definitions of first-order logic" does not say what the variables y1, ..., ym range over. Choice: two-sorted; the x-variables range over Δ_I and the y-variables over Δ_D (`QueryTrue`). New, low. Review: refuted, x-variables occur only in individual positions and y-variables only in data positions, so a one-sorted reading gives the same answers.
11. Section 2.2.3: "#S denotes the number of elements in S" does not cover infinite S. Choice: an infinite set satisfies every "≥ n" and no "≤ n" or "= n" (`CardGe`, `CardLe`). New, minor; the intended reading is clear. Review: refuted, the cardinality of an infinite set is standard mathematics; no other reading is reasonable.
12. Section 2.5, decidability restriction: "that occurs in O1, CE, CE1, and CE2". Whether class expressions in ontologies imported by O1 count is not said. Choice: the axiom closure of O1. New, minor. Review: refuted, the semantics of an ontology is that of its axiom closure throughout (2.3.7), so reading "occurs in O1" over O1's closure is the only reading that fits; it is the reading taken.
13. Section 3, Theorem DS1: false when a datatype defined in O1 or O2 also belongs to N_DT' \ N_DT. Already in the earlier audit (OWLSTRUCT-2); reproduced against the full model by `TheoremDS1_false`. Review (NOWL-43): already audited.
14. Section 2.3.5, Table 9: keys quantify only over NAMED x, y and object values zi; anonymous individuals are not affected. Not a defect of this document; the earlier audit's PROF-2 (OWL 2 RL rule prp-key fires on anonymous individuals) is reproduced by `key_anonymous_not_entailed`. Review (NOWL-44): already audited.

## Completion pass (December 2026)

Corrections from the review report (`audit/semweb/newdefects/owl-core.md`, NOWL-31 to NOWL-44):

- NOWL-33 (observation 3, refuted): the arity of a data range is defined in the Structural Specification, Section 7. `DataRange.arity` is unchanged in value but its doc comment now cites and transcribes Section 7; the agreement of intersection and union arguments is the new check `DataRange.wf`; `DataRange.arity_pos` proves "positive arity". The row moved from simplified to full.
- NOWL-36, NOWL-40, NOWL-41, NOWL-42 (observations 6, 10, 11, 12, refuted): "Review: refuted" added. No Lean theorem claimed any of them as a defect; the doc comment of `Interpretation.QueryTrue` now says that the one-sorted reading gives the same answers.
- NOWL-39 (observation 9, confirmed): the review noted that no theorem stated the counterexample. Added `bcq_anonymous_literal_not_answer`, `bcq_variable_answer`, `Oanon_entails_anon`.
- NOWL-35, NOWL-37, NOWL-43, NOWL-44: review remarks added to observations 5, 7, 13, 14. NOWL-31, NOWL-32, NOWL-34, NOWL-38 (editorial or already audited) needed no change.

Rows moved to full:

- Section 1, abstract syntax: grammar minimum argument counts and arity conditions are now checked (`WellFormed.lean`).
- Section 1, annotations: annotation syntax transcribed from Syntax 3.5 and 10 and stripped for satisfaction.
- Section 2.1, ⋅LS: reclassified; the total function is a representation of the partial function, constrained exactly on its domain (no code change).
- Section 2.2.2, arity: see NOWL-33 above.

Rows moved from omitted to simplified: Section 3, proof of DS1 (first step of the (⇐) direction formalised: `Interpretation.ofExtension`, `ofExtension_LT`, `ofExtension_FA`).

Rows added (2): Structural Specification 7-9 well-formedness (`DataRange.wf`, `ClassExpression.wf`, `Axiom.wf`, `Ontology.wf`); Section 2.4 "I can always be coerced into an interpretation J that satisfies O" (`model_coerced`). The re-inventory of the saved text found no other normative item without a row.

Validation added: 12 OWL 2 test-suite cases (8 inconsistency, 3 positive entailment, 1 consistency plus negative entailment), 9 well-formedness examples of the Structural Specification, `standardizeInd_apart`, the annotation and Section 2.4 checks.

New files: `OwlDirectSemantics/WellFormed.lean`, `OwlDirectSemantics/Checks.lean`. No declaration was renamed or deleted.

Still simplified or omitted, with the reason:

- 2.2, Δ_D (simplified): Lean types are disjoint by construction and there is no common universe of sets; Δ_D is a subset of `Val ⊕ X`, general up to renaming.
- 2.3.7, standardising apart (simplified): the closure is keyed by import IRI, so an ontology reached through two import IRIs appears twice; ontology identity and import resolution belong to the Structural Specification and are parameters here.
- 3, proof of DS1 (simplified): only the first step; the theorem is false as stated and the remaining steps are metatheorems over all of Table 4.
- 3, bullet-list consequences (omitted): informative prose with no formal content beyond DS1.
- 4-6, change log, acknowledgements, references (omitted): no formal content.
- Parameters unchanged: import resolution, the OWL 2 datatype map, "simple" object property expressions, OWL 2 DL membership. Each is a large part of the Structural Specification (Sections 3.2, 4, 11), not a small delegated item.

No new observations: nothing met in this pass was ambiguous or contradictory in the Direct Semantics text.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-owl.md`. Only XOWL-9 concerns this file: the reviewer read `bcq_anonymous_literal_not_answer`, `bcq_variable_answer` and `Oanon_entails_anon` and found them faithful (ALREADY AUDITED as NOWL-39). A review line was added to Observation 9.

Corrections: none needed. Reviewer claims not followed: none. Rows moved to full: none (the remaining simplified and omitted rows are listed with their reasons in the Completion pass section; each needs the Structural Specification's import and datatype machinery or is metatheory over all of Table 4). No Lean file was changed, so nothing was recompiled. Counts unchanged: 132 items, 122 full, 3 simplified, 5 parameter, 2 omitted.

