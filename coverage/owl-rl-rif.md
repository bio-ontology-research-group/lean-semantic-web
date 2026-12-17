# OWL 2 RL in RIF (Second Edition) and Dublin Core to PROV Mapping: Lean translation coverage

## Documents

- OWL 2 RL in RIF (Second Edition), W3C Working Group Note 5 February 2013 (NOTE-rif-owl-rl-20130205), https://www.w3.org/TR/rif-owl-rl/ (saved as rif-owl-rl.html / rif-owl-rl.txt). Main document; read completely.
- OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-profiles/ (owl2-profiles.html / .txt): Section 4.3, Tables 3-9 transcribed as data, Theorem PR1.
- Dublin Core to PROV Mapping (PROV-DC), W3C Working Group Note 30 April 2013 (NOTE-prov-dc-20130430), https://www.w3.org/TR/prov-dc/ (prov-dc.html / .txt). Secondary document.
- Read for background, not translated: RIF RDF and OWL Compatibility (rif-rdf-owl.txt, Section 3.2.1.2 lists); RIF Datatypes and Built-Ins (func:index-of, negative guards) and RIF Core / BLD (safeness, well-formedness) from the saved copies of the rif-dtb and rif-bld-core audits; PROV-O (prov-o.ttl, prov:inverse annotations, generatedAtTime) from the prov audit; OWL 2 Structural Specification (built-in annotation properties).
- Errata: the RIF errata page (saved copy in the rif-bld-core audit) has one entry for this Note (Proposed Erratum 1, the unquantified ?next of _checkChain; see Observation 4). The PROV errata page says "None reported" for PROV-DC.
- Both documents are Working Group Notes (not Recommendations); the RIF Note's Section 8 carries an Editor's note asking for mechanical verification.
- Saved under <scratch>/full/owl-rl-rif/src/.
- Earlier fragment modules (LeanSemanticWeb/Logic/Rif.lean, OwlProfiles.lean) and the Full modules OwlProfilesFull* and RifBldCore* were not imported, and no definition was copied from them: every definition here is a fresh transcription.

## Summary

- Lean files: LeanSemanticWeb/Specs/OwlRlRif.lean and 10 parts under LeanSemanticWeb/Specs/OwlRlRif/ (Basic, Profiles, Rif, Prefixes, RuleSet, Templates, Compare, Evaluate, Evaluate2, ProvDc), 3768 lines in all; the largest part has 755 lines.
- Coverage rows: 140: full 123, simplified 10, parameter 2, omitted 0, informative 5.
- 70 theorems and 18 examples; all evaluation checks by `decide +kernel`.
- Comparison result: of the 78 OWL 2 RL/RDF rows, 60 are triple-pattern rules; for these the Appendix 7 clauses are exactly (up to renaming of variables) the Section 4.1/4.2 translation, which is proved correct. Of the other 18, 9 agree on every test graph, and 9 differ (prp-ap, eq-diff2, eq-diff3, prp-adp, cax-adc, dt-type2 on subject-only literals, dt-eq, dt-diff, dt-not-type on ill-typed literals). The template algorithm of Appendix 8 differs further on eq-diff3, prp-adp, cax-adc and prp-key.
- Three most important limits: (1) Theorem 1 and the Section 8 "same entailments" claim are not proved; agreement for list and datatype rows is checked on small graphs only; (2) value spaces of the 32 datatypes are a parameter, with a small concrete instance (integer family, strings); (3) the template rows for triple-pattern rules are checked for well-formedness and safety on one ontology and for behaviour on five rows, not proved equal to Appendix 7 in general; the full Appendix 7 rule set could not be run as a whole (kernel evaluation too slow), so comparisons are row by row.
- No sorry, axiom, native_decide, unsafe, partial, opaque, implemented_by or extern.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Two approaches: fixed rule set (Appendix 7) and ontology-specific translation (Appendix 8) | RuleSet.appendix7, Templates.translate | full |  |
| 2 | Four (non-disjoint) categories: triple pattern, list, inconsistency, datatype rules | Compare.PRule.isSimple, Compare.nonSimpleRows | full | 60 simple rows, 18 others (lists, guards) |
| 2 | Inconsistency rules derive a predicate in the RIF namespace (rif:error) | Rif.PName.error, Rif.RModel (¬ P error []) | full |  |
| 3 | Theorem 1 (O1 entails O2 iff RIF-RDF combination of R(O1) and RDF(O1) entails RDF(O2)) | Rif.REntails, Profiles.PEntails | simplified | entailment notions defined; theorem not proved (see Stated claims); the edge cases of Observations 7, 11, 16, 17 lie outside or inside its hypotheses as noted |
| 4 | Prefix definitions rdf, rdfs, owl, xsd, rif, func, pred, dc | `prefixDefs`, `expandCurie`, `V.iri`, `Dt.iri`, `BPred.iri`, `BFun.iri`, `vocab_iris_nodup`, `dt_iris_nodup`, `expand_examples` | full | The eight prefix definitions of the document, with the full IRI of every vocabulary constant, datatype and built-in used (`dc` is declared but no constant uses it). |
| 4.1 | Triple pattern rules translated with Frame formulae | Compare.tr41, Pat.toAtom | full |  |
| 4.1 | Correctness of the translation (implicit claim: 'trivial') | Compare.tr41_correct | full | proved for every range-restricted triple-pattern rule |
| 4.2 | Inconsistency rules translated with rif:error() | Compare.tr41_correct_false | full |  |
| 4.2 | Example rule (prp-pdw) | RuleSet.sec42_example, Evaluate2.sec42_example_is_translation | full |  |
| 4.3 | List rules: recursive rules or templates | RuleSet.listRules, Templates.templateTable | full |  |
| 4.3.1 | eq-diff2 (list-contains, index-of, numeric-not-equal) | RuleSet.r_eq_diff2, Evaluate.cmp_eq_diff2 | full | Observation 7 |
| 4.3.1 | eq-diff3 | RuleSet.r_eq_diff3, Evaluate.cmp_eq_diff3 | full | Observation 7 |
| 4.3.1 | prp-adp | RuleSet.r_prp_adp, Evaluate.cmp_prp_adp | full | Observation 7 |
| 4.3.1 | cax-adc | RuleSet.r_cax_adc, Evaluate.cmp_cax_adc | full | Observation 7 |
| 4.3.1 | Note: a _pairFromList predicate would be unsafe | — | informative | Note that says such a predicate would be unsafe; no definition or requirement. |
| 4.3.2 | prp-spo2 with _checkChain (recursive and base clauses) | RuleSet.r_prp_spo2, r_checkChain_rec, r_checkChain_base, Evaluate.cmp_prp_spo2 | full | Observation 4 |
| 4.3.2 | A terminating fact _checkChain(?last rdf:nil ?last) would be unsafe | RuleSet.sec432_terminatingFact, terminatingFact_unsafe | full |  |
| 4.3.2 | _needCheckChain variant (safe) | RuleSet.sec432_needCheckChain | full | safeness checked |
| 4.3.3 | prp-key with _sameKey | RuleSet.r_prp_key, r_sameKey_rec, r_sameKey_base, Evaluate.cmp_prp_key | full | Observations 4, 5 |
| 4.3.4 | cls-int1 with _allTypes | RuleSet.r_cls_int1, r_allTypes_rec, r_allTypes_base, Evaluate.cmp_cls_int1 | full |  |
| 4.3.5 | cls-uni | RuleSet.r_cls_uni, Evaluate.cmp_cls_uni_scm_uni | full |  |
| 4.3.5 | cls-oo | RuleSet.r_cls_oo, Evaluate.cmp_cls_oo | full |  |
| 4.3.5 | cls-int2 | RuleSet.r_cls_int2, Evaluate.cmp_cls_int2 | full |  |
| 4.3.5 | scm-int | RuleSet.r_scm_int, Evaluate.cmp_scm_int | full |  |
| 4.3.5 | scm-uni | RuleSet.r_scm_uni, Evaluate.cmp_cls_uni_scm_uni | full |  |
| 4.3.5 | 'where the _member predicate was defined earlier' | — | simplified | no such predicate is defined; pred:list-contains is used (Observation 3) |
| 4.4 | Five groups of datatype rules (table quoted from Profiles) | Profiles.dt_type1 … dt_not_type | full |  |
| 4.4.1 | RIF and OWL 2 RL datatypes aligned | Basic.owl2rlDatatypes, RuleSet (dt groups miss only rdfs:Literal) | full | rdfs:Literal handled by an extra slot in dt-type2 |
| 4.4.2 | Naive dt-eq translation is unsafe | RuleSet.sec442_naiveDtEq, naiveDtEq_unsafe | full | `l2` read as ?l2 (Observation 10) |
| 4.4.2 | Grounded rendering of dt-eq is safe | RuleSet.sec442_groundedDtEq, naiveDtEq_unsafe | full |  |
| 4.4.2 | Claim: folding dt-eq/dt-diff into rules with owl:sameAs premises suffices for Theorem 1 | Evaluate.cmp_dt_eq_diff | simplified | checked on examples only (see Stated claims) |
| 4.4.3 | Type membership group (labelled dt-type2) | RuleSet.dtType2Group443, sec443_typeMembership_is_errors | full | is a copy of the error rules (Observation 2) |
| 4.4.3 | Type checking (dt-not-type) group | RuleSet.dtNotTypeGroup443 | full |  |
| 4.4.3 | eq-diff1-literal1, eq-diff1-literal2 | RuleSet.r_eq_diff1_literal1, r_eq_diff1_literal2 | full |  |
| 7 | Document wrapper, prefixes, Group structure | RuleSet.appendix7 | simplified | flattened into one list; prefixes as vocabulary |
| 7 | Simple triple rules (78 clauses, incl. 8 prp-ap facts and cax-dw twice) | RuleSet.simpleTripleRules, Compare.simpleRows_in_appendix7, cax_dw_twice | full | Observation 9 |
| 7 | List rules (21 clauses) | RuleSet.listRules, appendix7_illFormed, appendix7_safe | full | Observations 4, 5 |
| 7 | Datatype rules: dt-type1 (32 facts) | RuleSet.dtType1Order, dtType1_matches_profiles | full |  |
| 7 | Datatype rules: dt-type2 group (guards plus rdfs:Literal) | RuleSet.dtType2Group, Evaluate.cmp_dt_type2 | full |  |
| 7 | Datatype rules: dt-not-type group (negative guards) | RuleSet.dtNotTypeGroup, Evaluate.cmp_dt_not_type | full |  |
| 7 | Datatype rules: eq-diff1-literal1/2 | RuleSet.r_eq_diff1_literal1/2, Evaluate.cmp_dt_eq_diff | full |  |
| 8 | Input/output specification and claim 'has the same entailments as the combination R and RDF(O)' | Templates.translate; Evaluate.cmp_prp_key, cmp_eq_diff3, cmp_prp_adp | simplified | claim refuted by evaluation (Stated claims; Observations 12, 16, 17) |
| 8 | Algorithm R(RDF(O)) = FixedRules ∪ templateRules(RDF(O)) | Templates.translate | full |  |
| 8 | Editor's note: mechanical verification required | — | full | this translation (Observation 21) |
| 8.1 | FixedRules (46 triple, 31 dt-type2, 31 dt-not-type, 2 eq-diff1-literal, 32 dt-type1) | Templates.fixedRules | full |  |
| 8.2 | Notation {$ rule text $} | Templates.Tmpl.clause, VPiece, BPiece | full |  |
| 8.2 | for(?elt in ?list) { template } | Templates.Tmpl.forIn (other = none) | full |  |
| 8.2 | for(?elt in ?list, != ?other) skipping elements identical to ?other | Templates.Tmpl.forIn (other = some) | full | identity = same RDF term |
| 8.2 | $length(?list)$ | Templates.IxE | full |  |
| 8.2 | $i$ (index of current element) | Templates.IxE.val, parameter ib | parameter | base not stated; 0 and 1 both run (Observation 13) |
| 8.2 | $i+1$ | Templates.IxE | full |  |
| 8.2 | templateRule algorithm: match each pattern against RDF(O), emit instantiated template | Templates.templateRules, matchPatterns | full |  |
| 8.2 | Pattern/template: prp-fp | Templates.t_prp_fp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-ifp | Templates.t_prp_ifp | full | well-formed and safe output: Evaluate2.template_output_ok; stray ']' in pattern (Observation 6) |
| 8.2 | Pattern/template: prp-irp | Templates.t_prp_irp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-symp | Templates.t_prp_symp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-asyp | Templates.t_prp_asyp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-trp | Templates.t_prp_trp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-spo1 | Templates.t_prp_spo1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-eqp1/2 | Templates.t_prp_eqp | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-pdw | Templates.t_prp_pdw | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: prp-inv1/2 | Templates.t_prp_inv | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-svf1 | Templates.t_cls_svf1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-svf2 | Templates.t_cls_svf2 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-avf | Templates.t_cls_avf | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-hv1/2 | Templates.t_cls_hv | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxc1 | Templates.t_cls_maxc1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxc2 | Templates.t_cls_maxc2 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxqc1 | Templates.t_cls_maxqc1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxqc2 | Templates.t_cls_maxqc2 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxqc3 | Templates.t_cls_maxqc3 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: cls-maxqc4 | Templates.t_cls_maxqc4 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: scm-hv | Templates.t_scm_hv | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: scm-svf1 | Templates.t_scm_svf1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: scm-svf2 | Templates.t_scm_svf2 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: scm-avf1 | Templates.t_scm_avf1 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: scm-avf2 | Templates.t_scm_avf2 | full | well-formed and safe output: Evaluate2.template_output_ok |
| 8.2 | Pattern/template: eq-diff2 (!= x) | Templates.t_eq_diff2, Evaluate.cmp_eq_diff2 | full | `x` read as ?x (Observation 12) |
| 8.2 | Pattern/template: eq-diff3 (!= ?X) | Templates.t_eq_diff3, Evaluate.cmp_eq_diff3 | full | ?X unbound, skips nothing (Observation 12) |
| 8.2 | Pattern/template: prp-adp | Templates.t_prp_adp, Evaluate.cmp_prp_adp | full | Observation 17 |
| 8.2 | Pattern/template: cax-adc | Templates.t_cax_adc, Evaluate.cmp_cax_adc | full | Observation 17 |
| 8.2 | Pattern/template: prp-spo2 | Templates.t_prp_spo2, Evaluate.prp_spo2_template_output | full | Observation 13 |
| 8.2 | Pattern/template: prp-key | Templates.t_prp_key, Evaluate.cmp_prp_key, cmp_prp_key_nil | full | Observations 15, 16 |
| 8.2 | Pattern/template labelled cls-int2 (forward rule) | Templates.t_cls_int2, Evaluate.cmp_cls_int1 | full | Observation 14 |
| 8.2 | Pattern/template: cls-uni | Templates.t_cls_uni, Evaluate.cmp_cls_uni_scm_uni | full |  |
| 8.2 | Pattern/template: cls-oo | Templates.t_cls_oo, Evaluate.cmp_cls_oo | full |  |
| 8.2 | Pattern/template: scm-int (with cls-int2 clause) | Templates.t_scm_int, Evaluate.cmp_scm_int, cmp_cls_int2 | full | Observation 14 |
| 8.2 | Pattern/template: scm-uni | Templates.t_scm_uni | full |  |
| 8.2 | Pattern/template: prp-npa1 | Templates.t_prp_npa1 | full |  |
| 8.2 | Pattern/template: prp-npa2 | Templates.t_prp_npa2 | full |  |
| 8.2 | Pattern/template: cax-dw | Templates.t_cax_dw | full |  |
| 8.2 | Pattern/template: cls-com | Templates.t_cls_com | full |  |
| 8.2 | Worked example (eg:p symmetric, eg:q ...) and its output | Templates.symExample_output | full |  |
| 9 | Appendix: rule set in RIF XML syntax | — | informative | The same rule set as Appendix 7 in another syntax (XML serialisation); no further requirement. |
| 10 | Change log | — | informative | informative |
| Profiles 4.3 | Table 3 LIST[...] expansion with fresh variables | Profiles.listExpansion | full |  |
| Profiles 4.3 | Instantiation 'for each 1 ≤ i ≤ n', 'for each 1 ≤ i < j ≤ n' | Profiles.Inst, PRule.inst, PRule.instances | full |  |
| Profiles 4.3 | Table 4 (9 rows: equality) | Profiles.table4 | full |  |
| Profiles 4.3 | Table 5 (20 rows: properties) | Profiles.table5 | full |  |
| Profiles 4.3 | Table 6 (19 rows: classes) | Profiles.table6 | full |  |
| Profiles 4.3 | Table 7 (5 rows: class axioms) | Profiles.table7 | full |  |
| Profiles 4.3 | Table 8 (5 rows: datatypes) | Profiles.table8 | full | value spaces via the datatype map parameter |
| Profiles 4.3 | Table 9 (20 rows: schema vocabulary) | Profiles.table9 | full |  |
| Profiles 4.3 | Built-in annotation properties (9) for prp-ap | Profiles.builtinAPs | full |  |
| Profiles 4.3 | Datatypes supported in OWL 2 RL (value spaces, equality of data values) | Basic.DtMap, toyDt | parameter | value spaces are a parameter; toyDt covers the integer family and strings |
| Profiles 4.3 | Semantics: rules as first-order implications, false, entailment | Profiles.FRule.Sat, PModel, PEntails, PInconsistent | full |  |
| RIF-RDF 3.2.1.2 | RDF lists correspond to RIF lists | Basic.listsOf, Rif.RefersTo | simplified | well-formed lists only; fuel-bounded traversal |
| RIF-DTB | pred:list-contains, func:index-of, pred:numeric-not-equal, guards, negative guards, literal-not-identical | Rif.BPred, BFun, BPred.holds | simplified | only the built-ins the Note uses; two readings of index-of |
| RIF Core 6.1 | Safeness | Rif.Rule.safe, boundVars | simplified | for the conjunctive bodies used here |
| PROV-DC 1.1 | Table 1 namespaces | ProvDc.table1, NS | full |  |
| PROV-DC 2.1 | Table 2 categorisation of DC properties (What/Who/When/How) and dct:provenance | ProvDc.table2, specialTerm, table2_counts | full | '25 out of 55' vs 29 listed (Observation 26) |
| PROV-DC 2.1 | Table 3 categorisation of DC classes | ProvDc.table3Descriptive, table3Who | full |  |
| PROV-DC 2.2 | Example 1 (metadata record) | ProvDc.example1 | full | dates as plain literals, as printed |
| PROV-DC 3.1 | Table 4 direct mappings (15 properties) | ProvDc.table4 | full |  |
| PROV-DC 3.1 | Table 5 direct mappings (11 classes) | ProvDc.table5 | full |  |
| PROV-DC 3.1 | Table 6 (PROV properties generalised by DC) | ProvDc.table6 | full |  |
| PROV-DC 3.1 | Table 7 (PROV classes generalised by DC) | ProvDc.table7 | full |  |
| PROV-DC 3.1 | Table 8 (mappings to non-core PROV terms) | ProvDc.table8, provInverses | full | inverse names are PROV-O annotations; read as inverse properties (parameter data) |
| PROV-DC 3.1 | Applying direct mappings 'by applying OWL 2 RL reasoning'; Example 1 gets two generatedAtTime values | ProvDc.rlClosure, example1_direct | full | rules prp-spo1, cax-sco, cax-eqc1/2, scm-spo, scm-sco, prp-inv1/2 only |
| PROV-DC 3.2 | PROV refinements (13 lines, 15 subclass triples) | ProvDc.refinements | full |  |
| PROV-DC 3.3 | SPARQL CONSTRUCT semantics (one template instance per solution, fresh blank nodes) | ProvDc.bgp, Construct.run | simplified | basic graph patterns only; no SPARQL parser |
| PROV-DC 3.3.1.1 | dct:creator | ProvDc.q_creator, example1_creator | full |  |
| PROV-DC 3.3.1.2 | dct:contributor | ProvDc.q_contributor | full |  |
| PROV-DC 3.3.1.3 | dct:publisher (Figure 1) | ProvDc.q_publisher, example1_publisher | full | missing ';' (Observation 22) |
| PROV-DC 3.3.1.4 | dct:rightsHolder | ProvDc.q_rightsHolder | full | missing ';' (Observation 22) |
| PROV-DC 3.3.2 | Validity condition: only literals with datatype xsd:dateTime | ProvDc.Construct.dateOk, example1_created_dateCondition | full | optional filter (Observation 25) |
| PROV-DC 3.3.2.1 | dct:date | ProvDc.q_date | full |  |
| PROV-DC 3.3.2.2 | dct:created | ProvDc.q_created | full | Observations 23, 24 |
| PROV-DC 3.3.2.3 | dct:issued | ProvDc.q_issued | full | Observations 23, 24 |
| PROV-DC 3.3.2.4 | dct:modified | ProvDc.q_modified | full | Observations 23, 24 |
| PROV-DC 3.3.2.5 | dct:dateAccepted | ProvDc.q_dateAccepted | full | Observations 23, 24 |
| PROV-DC 3.3.2.6 | dct:dateCopyrighted | ProvDc.q_dateCopyrighted | full | Observation 24 |
| PROV-DC 3.3.2.7 | dct:dateSubmitted | ProvDc.q_dateSubmitted | full | Observations 23, 24 |
| PROV-DC 3.3.3.1 | dct:replaces | ProvDc.q_replaces, example1_replaces | full | Observation 23 |
| PROV-DC 3.3.3.1 | dct:isReplacedBy 'would produce a similar mapping' | ProvDc.q_isReplacedBy | simplified | derived from the sentence (Observation 27) |
| PROV-DC 3.4 | Clean-up query (creator and created in one activity) | ProvDc.q_cleanupCreatorCreated, cleanup_example | full | Observation 23 |
| PROV-DC 3.4 | Other clean-up suggestions (prose) | — | informative | prose recommendations without queries |
| PROV-DC 3.5 | Table 9 excluded properties (34) | ProvDc.table9, table9_categories_agree, mapped_excluded_disjoint | full |  |
| PROV-DC 3.5 | Table 10 excluded classes (10) | ProvDc.table10, table3_accounted | full |  |
| PROV-DC 3.6 | Mapping from PROV to DC (prose) | — | informative | The text says the mapping from PROV to DC is not part of the note. |

## Validation

- Every part compiles on its own, in the order Basic, Profiles, Rif, RuleSet, Templates, Compare, Evaluate, Evaluate2, ProvDc, then OwlRlRif.lean.
- `#print axioms` (scratch file outside the repository) for 27 main theorems (tr41_correct, tr41_correct_false, PEntails/REntails monotonicity, appendix7_illFormed, appendix7_safe, naiveDtEq_unsafe, simpleRows_in_appendix7, appendix7_simple_from_rows, prp_ap_missing_versionInfo, symExample_output, the eq-diff2/eq-diff3/prp-key/prp-adp/prp-spo2/dt-not-type comparisons, template_output_ok, cmp_fixed_vs_template_small and four PROV-DC theorems): each depends on at most propext, Classical.choice and Quot.sound (several on none).
- Expected values in the comparison checks are what the OWL 2 Profiles row states for the test graph, or what the PROV-DC text states (two generatedAtTime values for Example 1; attribution of creators and publisher; the dateTime condition), not what the code returns.
- Section 4.1/4.2: `tr41_correct` proves that a range-restricted triple-pattern rule holds in a RIF-RDF model exactly when its Frame translation holds, and `tr41_correct_false` the same for rules concluding false.
- Appendix 7 syntax: `appendix7_illFormed` lists the 6 clauses that are not well-formed RIF (free or repeated quantified variables); `appendix7_safe` shows that every clause is safe.
- Template algorithm: the worked example of Section 8.2 reproduces its printed output (`symExample_output`).

### Rule-by-rule comparison (OWL 2 Profiles Tables 4-9 against Appendix 7)

| Table, rule | Appendix 7 form | How compared | Result |
|---|---|---|---|
| 4 eq-ref | same, split into eq-ref, eq-ref1, eq-ref2 | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-sym | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-trans | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-rep-s | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-rep-p | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-rep-o | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-diff1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 4 eq-diff2 | list-contains + index-of + numeric-not-equal | evaluation (Evaluate) | differ: never fires as RIF-DTB defines index-of (Obs. 7); duplicate members not detected (Obs. 11); template agrees |
| 4 eq-diff3 | as eq-diff2 | evaluation (Evaluate) | differ: as eq-diff2; template as printed makes every distinctMembers axiom inconsistent (Obs. 12) |
| 5 prp-ap | 8 facts | evaluation (Evaluate) | differ: owl:versionInfo not typed (Obs. 8) |
| 5 prp-dom | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-rng | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-fp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-ifp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-irp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-symp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-asyp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-trp | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-spo1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-spo2 | _checkChain recursion | evaluation (Evaluate) | agree (Appendix 7; template with $i$ from 0); template with $i$ from 1 derives nothing (Obs. 13) |
| 5 prp-eqp1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-eqp2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-pdw | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-adp | as eq-diff2 | evaluation (Evaluate) | differ: as eq-diff2; template emits nothing (Obs. 17) |
| 5 prp-inv1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-inv2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-key | _sameKey recursion | evaluation (Evaluate) | agree (Appendix 7); template requires all key values equal (Obs. 16) and with an empty key list identifies all instances (Obs. 15) |
| 5 prp-npa1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 5 prp-npa2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-thing | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-nothing1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-nothing2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-int1 | _allTypes recursion | evaluation (Evaluate) | agree (Appendix 7 and template) |
| 6 cls-int2 | list-contains | evaluation (Evaluate) | agree |
| 6 cls-uni | list-contains | evaluation (Evaluate) | agree |
| 6 cls-com | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-svf1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-svf2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-avf | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-hv1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-hv2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxc1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxc2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxqc1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxqc2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxqc3 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-maxqc4 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 6 cls-oo | list-contains | evaluation (Evaluate) | agree |
| 7 cax-sco | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 7 cax-eqc1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 7 cax-eqc2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 7 cax-dw | same, printed twice | proof (tr41_correct, simpleRows_in_appendix7) | agree (Obs. 9) |
| 7 cax-adc | as eq-diff2 | evaluation (Evaluate) | differ: as eq-diff2; template emits nothing (Obs. 17) |
| 8 dt-type1 | 32 facts | evaluation (Evaluate) | agree |
| 8 dt-type2 | guards, grounded on object positions | evaluation (Evaluate) | agree for literals in object position; not for literals only in subject position (Obs. 18) |
| 8 dt-eq | folded into eq-diff1-literal2 | evaluation (Evaluate) | differ: no owl:sameAs between literals derived; inconsistency detected in the example (Obs. 20) |
| 8 dt-diff | folded into eq-diff1-literal1 | evaluation (Evaluate) | differ: no owl:differentFrom between literals derived; inconsistency detected in the example (Obs. 20) |
| 8 dt-not-type | negative guards | evaluation (Evaluate) | agree for well-typed literals; ill-typed literals not detected (Obs. 19) |
| 9 scm-cls | same, split into four clauses | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-sco | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-eqc1 | same, split into two clauses | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-eqc2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-op | same, split into two clauses | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-dp | same, split into two clauses | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-spo | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-eqp1 | same, split into two clauses | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-eqp2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-dom1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-dom2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-rng1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-rng2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-hv | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-svf1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-svf2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-avf1 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-avf2 | same, triple-pattern translation | proof (tr41_correct, simpleRows_in_appendix7) | agree |
| 9 scm-int | list-contains | evaluation (Evaluate) | agree |
| 9 scm-uni | list-contains | evaluation (Evaluate) | agree |

## Stated claims not proved

- Theorem 1 (Section 3): not proved. The entailment notions on both sides are defined (`PEntails`, `REntails`). The differences above fall partly inside its hypotheses (Observations 7 and 8: under the RIF-DTB reading of func:index-of, AllDifferent/AllDisjoint axioms are never violated; owl:versionInfo is not typed, which matters only for queries outside the O2 shape) and partly outside them (Observations 18, 19: generalised triples and ill-typed literals).
- Section 4.4.2: folding dt-eq and dt-diff into the rules with owl:sameAs premises is sufficient for Theorem 1. Checked on two examples only.
- Section 8: "the RIF-RDF combination of R(RDF(O)) and RDF(O) has the same entailments as the combination R and RDF(O)". Refuted for the templates as printed: `cmp_eq_diff3` (spurious inconsistency), `cmp_prp_key` (missed owl:sameAs), `cmp_prp_adp`, `cmp_cax_adc` (missed inconsistency). It holds on the tested graphs for the corrected table `templateTableFixed`; not proved in general.
- Profiles Theorem PR1 is not proved here (it belongs to the owl-profiles audit).

## Observations

1. "Then, O[1] entails O[2] under the OWL 2 RDF-Based semantics [OWL2-RDF-Semantics] if and only if the RIF-RDF combination of R(O[1]) and RDF(O[1]) entails ..." (Section 3, Theorem 1). Profiles Theorem PR1, from which it is taken, says "under the OWL 2 Direct Semantics". Choice: both entailment notions are defined only on the rule side; the theorem is not proved. Rating: narrow (ambiguity).
2. Section 4.4.3, "Type membership (* <#dt-type2> *) Group ( Forall ?lt ( rif:error() :- And ( ?lt[rdf:type->rdf:PlainLiteral] External(pred:is-literal-not-PlainLiteral( ?lt )) )) ..." : the group headed dt-type2 contains the rif:error() rules of dt-not-type, not type-membership rules (`sec443_typeMembership_is_errors`). Appendix 7 has the correct group. Choice: Appendix 7 used. Rating: narrow (section 4 is explanatory).
3. "where the _member predicate was defined earlier" (Section 4.3.5): no _member predicate is defined; the rules use pred:list-contains. Choice: read as pred:list-contains. Rating: narrow.
4. "Forall ?start ?pc ?last ?p ?tl ( _checkChain(?start ?pc ?last) :- And ( ?pc[rdf:first->?p rdf:rest->?tl] ?start[?p->?next] ..." (Sections 4.3.2 and 7): ?next is not quantified. This one is already Proposed Erratum 1 on the RIF errata page. The same defect, not in the errata, affects the _sameKey clauses: "Forall ?u ?x ?y ( _sameKey(?u ?x ?y) :- And ( ?u[rdf:first->?key rdf:rest->?tl] ?x[?key->?v] ?y[?key->?v] ..." leaves ?key, ?v and ?tl free (Sections 4.3.3 and 7, both printings). Choice: the evaluator treats free variables as quantified; `appendix7_illFormed` records the defect. Rating: possible defect in normative text (?next known; ?key/?v/?tl new).
5. "Forall ?x ?y ?c ?u ?c (" (Appendix 7, first printing of prp-key): ?c is quantified twice, which RIF-BLD forbids. Choice: kept as printed; flagged ill-formed. Rating: narrow (the second printing is correct).
6. "(?p rdf:type owl:InverseFunctionalProperty])" (Section 8.2, pattern of prp-ifp): stray "]". Choice: ignored. Rating: narrow.
7. "?iz1 = External(func:index-of(?y ?z1)) ... External( pred:numeric-not-equal ( ?iz1 ?iz2 ) )" (Sections 4.3.1 and 7, eq-diff2, eq-diff3, prp-adp, cax-adc). RIF-DTB defines func:index-of to return "the ascending list of all integers, i>=0, such that ..." (a list, e.g. List(2)), and pred:numeric-not-equal holds only for numbers, so under RIF-DTB as written the four rules never fire (`numericNotEqual_idx_literal`, `cmp_eq_diff2`). Choice: two readings modelled; the intended one (index-of returns a number) agrees with the Profiles rows on lists without duplicates. Rating: possible defect in normative text.
8. Profiles prp-ap: "T(ap, rdf:type, owl:AnnotationProperty) for each built-in annotation property of OWL 2 RL"; the nine built-in annotation properties include owl:versionInfo, but Appendix 7 has eight facts, "(* <#prp-ap-label> *)" through "(* <#prp-ap-incompatibleWith> *)", without owl:versionInfo (`prp_ap_missing_versionInfo`, `cmp_prp_ap`). Choice: transcribed as printed. Rating: possible defect in normative text.
9. "(* <#cax-dw> *)" appears twice in the simple triple rules of Appendix 7, with the same rule (`cax_dw_twice`). Choice: kept. Rating: narrow.
10. "Forall ?l1 ?l2 ( ?l1[owl:sameAs->l2] :- ?l1 = ?l2 )" (Section 4.4.2, both renderings): "l2" lacks "?". Choice: read as ?l2. Rating: narrow.
11. Profiles eq-diff2 states "T(?z[i], owl:sameAs, ?z[j]) false for each 1 ≤ i < j ≤ n". For a members list with a repeated element (a a), eq-ref gives a owl:sameAs a and the row with i = 1, j = 2 derives false; the RIF rules compare positions lists, and the template skips "any element identical to ?other", so neither derives false (`cmp_eq_diff2_duplicate`). The same holds for eq-diff3, prp-adp and cax-adc. Choice: recorded as a difference. Rating: narrow (an axiom listing the same individual twice).
12. "for(?y in ?l, != x)" (eq-diff2) and "for(?y in ?l, != ?X)" (eq-diff3), Section 8.2: the first lacks "?", the second uses ?X, which is never bound. Choice: "x" read as ?x; ?X read literally as an unbound variable, so nothing is skipped and the template emits rif:error() :- ?a[owl:sameAs->?a] for every member, which eq-ref makes true: every owl:distinctMembers axiom becomes inconsistent (`cmp_eq_diff3`). Rating: possible defect in normative text.
13. "$i$ Used within a for(?elt in ?list){ template } this will be replaced by the index of the current ?elt." (Section 8.2): the base of the index is not stated. The prp-spo2 template uses "?u$0$[?p->?u$length(?pc)$]", which works only with indexes from 0; from 1, the emitted clause has ?u0 unquantified and derives nothing (`cmp_prp_spo2`). Choice: index base is a parameter; 0 used for all other checks. Rating: narrow (ambiguity).
14. The template labelled "(* <#cls-int2> *)" emits "?y[rdf:type->?c] :- And ( ... ?y[rdf:type->?ty] ...)", which is cls-int1; the template for scm-int also emits the cls-int2 rule. Choice: kept as printed; the combined output covers both rows (`cmp_cls_int1`, `cmp_cls_int2`). Rating: narrow.
15. Template prp-key: with "(?c owl:hasKey ?u)" and ?u = rdf:nil the for loop emits no key atoms, so the clause makes every two instances of ?c owl:sameAs (`cmp_prp_key_nil`); the Profiles row needs n ≥ 1 and Appendix 7 derives nothing. Choice: recorded. Rating: narrow (empty key lists).
16. Template prp-key: "Forall ?x ?y ?v ( ... for(?key in ?u) { ?x[?key->?v] ?y[?key->?v] }" uses one ?v for all keys, so x and y are identified only if all key properties have the same value; Profiles prp-key uses ?z[1] ... ?z[n] (`cmp_prp_key`: false for the printed template, true for one variable per key). Rating: possible defect in normative text.
17. Templates prp-adp and cax-adc have the patterns "(?l rdf:type owl:AllDisjointProperties)" and "(?l rdf:type owl:AllDisjointClasses)" and then iterate "for(?x in ?l)", but ?l is the axiom node, whose members are given by owl:members; the for loop finds no list and nothing is emitted (`cmp_prp_adp`, `cmp_cax_adc`). Choice: transcribed as printed; a corrected table adds the owl:members pattern. Rating: possible defect in normative text.
18. Appendix 7 dt-type2 rules have the form "Forall ?s ?p ?lt ( ?lt[rdf:type->rdf:PlainLiteral rdf:type->rdfs:Literal] :- And( ?s[?p->?lt] External( pred:is-literal-PlainLiteral( ?lt )) ))" (Section 7, and likewise for every datatype): literals are typed only when they occur in object position. Profiles dt-type2 applies "for each literal lt". In generalised graphs a literal in subject position only is not typed (`cmp_dt_type2_subject`). Choice: recorded. Rating: narrow (outside the graphs of Theorem 1).
19. dt-not-type is rendered with negative guards, which RIF-DTB makes true only if the value "is in the value space of one of the datatypes in DTS but not in the value space of the datatype ...". An ill-typed literal such as "abc"^^xsd:integer typed xsd:integer is inconsistent by the Profiles row but not detected (`cmp_dt_not_type_illtyped`). Rating: narrow (ill-typed literals).
20. "we can fold the datatype rules directly into the rules which include owl:sameAs in their premise" (Section 4.4.2): Appendix 7 has no dt-eq/dt-diff rules, only eq-diff1-literal1/2. No owl:sameAs or owl:differentFrom triples between literals are derived. Choice: recorded as a difference; detection of the resulting inconsistencies checked (`cmp_dt_eq_diff`). Rating: none (a stated design choice).
21. "Editor's Note: These rules are believed to be correct. ... Mechanical verification will be required before final publication." (Section 8). This translation is such a check; it finds Observations 4, 7, 8, 12, 16 and 17. Rating: none.
22. (PROV-DC, P1) Sections 3.3.1.3 and 3.3.1.4: "prov:wasDerivedFrom _:usedEntity" (resp. _:oldRightsEntity) is followed by another predicate without ";", which is not valid SPARQL. Choice: the evident triples are transcribed. Rating: narrow (example query syntax).
23. (PROV-DC, P2) Sections 3.3.2.3-3.3.2.5, 3.3.2.7: "_:usedEntity a prov:Entity. prov:specializationOf ?document." ends the subject and then continues with a predicate; similarly "_:activity a prov:Activity, prov:Create;" followed by a new subject (3.3.2.2), "prov:specializationOf ?document2;" followed by a new subject (3.3.3.1) and the clean-up query of 3.4. Choice: evident triples transcribed. Rating: narrow (example query syntax).
24. (PROV-DC, P3) The When mappings use "prov:wasGeneratedAtTime ?date;", which is not a PROV-O term (no occurrence in prov-o.ttl); Table 4 maps to prov:generatedAtTime (`complex_uses_wasGeneratedAtTime`). Choice: transcribed as printed. Rating: possible defect in normative text.
25. (PROV-DC, P4) "the mapping is only valid for those literals that have the datatype xsd:dateTime" (Section 3.3.2), but the queries have no FILTER; Example 1's dates are plain literals, so the queries map them anyway (`example1_created_dateCondition`). Choice: the condition is an optional filter. Rating: narrow (ambiguity).
26. (PROV-DC, P5) "(a total of 25 out of 55 terms)" (Section 2.1): Table 2 lists 29 descriptive terms; 29 + 4 + 9 + 12 + dct:provenance = 55 (`table2_counts`). Rating: narrow.
27. (PROV-DC, P6) "The term dct:isReplacedBy would produce a similar mapping, inverting the roles of document and document2." (Section 3.3.3.1): dct:isReplacedBy is neither given a mapping nor listed in Table 9 (`table2_accounted`). Choice: a mapping derived from the sentence. Rating: narrow.
28. (PROV-DC, P7) Table 8 "dct:hasVersion rdfs:subPropertyOf prov:hadRevision Inverse property of dct:isVersionOf." With prov:hadRevision the inverse of prov:wasRevisionOf (PROV-O prov:inverse "hadRevision"), every dct:hasVersion statement yields a prov:wasRevisionOf statement, although Table 6 argues that "West Side Story" is a version (adaptation) of "Romeo and Juliet", but not a revision (`version_becomes_revision`). Rating: possible defect in normative text.
29. (PROV-DC) "dct:provenance is mapped as a subclass" (Table 8 note; it is mapped as a subproperty) and "according to cdt:hasFormat" (Table 4 note; dct:). Rating: narrow (typos).
