# OWL 2 Web Ontology Language: Conformance (Second Edition): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| OWL 2 Web Ontology Language: Conformance (Second Edition) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-conformance/ | `$DATA/semweb-audit-scratch/full/owl-conformance/src/conf.html` (text: `conf.txt`) |
| OWL 2 Profiles (only Theorem PR1 read, to state it) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-profiles/ | `.../src/profiles.html` |
| OWL 2 test case repository export (all test cases, not rejected) | fetched 11 Dec 2026 | https://www.w3.org/2009/11/owl-test/all.rdf | `.../src/all.rdf` |
| OWL errata wiki page | fetched 11 Dec 2026 | https://www.w3.org/2007/OWL/wiki/Errata | `.../src/errata.html` (only "Page Moved"; no entry on Conformance) |

Lean module: `Owl2Verify/SemWeb/Full/OwlConformance.lean`, importing
`Owl2Verify/SemWeb/Full/OwlConformance/{Conformance,TestCases,Sample}.lean`
(namespace `Owl2Verify.SemWeb.Full.OwlConformance`).  No module of `Owl2Verify/SemWeb/Full/` is
imported: the notions taken from other OWL 2 documents are fields of the structure `World`, and the
properties the document assumes of them are fields of `Hyp` (and `Compat`).

## Summary

- Inventory: 67 items (rows below). Full: 45; simplified: 8; parameter: 10; omitted: 4.
- Lean: 1,925 lines in 3 files (+ 14-line top file); 76 theorems and examples (all proved; no
  `sorry`, `axiom`, `native_decide`, `partial`, `opaque`; axiom check in the final message).
- Three most important limits, in plain words:
  1. Everything the document borrows (parsing of documents, the Section 3 restrictions, the profile
     definitions, the two semantics, the datatype map, the RL/RDF rules, Theorem PR1) is a
     parameter, so the translation proves relations between conformance notions, not facts about
     real OWL ontologies. A toy instance shows the parameters and hypotheses are satisfiable.
  2. Run-time conditions (parse failure, exceeding resources, "warning" for incomplete answers) are
     predicates on a checker, not real executions; finite time is modelled as "not Error".
  3. Test documents are strings handed to a parameter `docOf`; only 13 of the 489 test cases of the
     export are stated as data, and the semantic truth of a test can be checked only through the
     parameters, so the sample validates the test-case format, not the entailments themselves.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | RFC 2119 keywords MUST/SHOULD | separate `MustConformant` / `ShouldConformant` | full | MAY clauses are fields |
| 1 | "failing a test proves non-conformance" | `mustSound_passes_must` (contrapositive) | simplified | "passing proves nothing" is not formalised |
| 2.1 | Tools MUST accept RDF/XML | `Tool.Conformant` | full | |
| 2.1 | Publishing tools MUST publish RDF/XML "provided the ontology can be so serialized" | `Tool.Conformant`, `World.serializableRdfXml` | parameter | serializability is a parameter |
| 2.1 | Tools MAY accept other serializations | `Serialization`, `Tool.accepts` | full | |
| 2.1.1 | OWL 2 Full ontology document (RDF/XML) | `ConformsRdf .full` | parameter | "any RDF/XML document" = `isRdfDoc` |
| 2.1.1 | OWL 2 DL ontology document | `ConformsRdf .dl`, `DLParse` | parameter | canonical parsing and Section 3 restrictions are parameters |
| 2.1.1 | EL / QL / RL ontology document | `ConformsRdf (.prof p)` | parameter | profile definitions are a parameter |
| 2.1.1 | Other serializations: "direct consequence" | `ConformsRdf` (Turtle), `ConformsOther` (functional), `fullNonRdf` | simplified | Full-ness for non-RDF serializations is a parameter |
| 2.1.1 | XML document is DL iff schema-valid, parses, restrictions; EL/QL/RL iff profile | `ConformsOther` | full | schema validity `xsdValid` is a parameter |
| 2.1.1 | Note 1: conformance is syntactic; either semantics applies | `World.ont` defined for both semantics | full | |
| 2.1.1 | Note 2: profile datatype subsets, semantics unchanged | `profile_doc_datatypes`, `Hyp.profileDt_sub`, `Hyp.profile_dt`, `profile_doc_no_unsupported` | parameter | |
| 2.1.1 | Relations: EL, QL, RL ⊆ DL ⊆ Full | `el_dl_rdf`, `ql_dl_rdf`, `rl_dl_rdf`, `dl_full_rdf`, `prof_full_rdf`, `conformsRdf_mono`, `conforms_mono` | full | non-RDF case needs `Compat` (see Observations) |
| 2.1.1 | Datatype map conformance | `World.owl2Dt`, `profileDt`, `Checker.supportsDt` | omitted | the document no longer contains any datatype-map conformance clause (change log 5.3); only the datatype note is modelled |
| 2.2 | Tool parameters: documents accepted, semantics applied | `Tool.docClass`, `Tool.sem` | full | the text announces three parameters, lists two |
| 2.2 | Ont(d), direct, RDF/XML | `World.ont .direct` | parameter | `canonicalParse` |
| 2.2 | Ont(d), RDF-Based, RDF/XML | `World.ont .rdfBased` | parameter | `rdfGraph` |
| 2.2 | Ont(d) for other RDF serializations and XML/non-RDF | `World.ont` (match on `Serialization.isRdf`) | full | |
| 2.2 | Tools MUST be consistent with the semantics | `Checker.MustSound` | full | |
| 2.2.1 | Checker input: structures (Direct, with restrictions) or graphs | `World.validInput` | full | |
| 2.2.1 | MUST provide means to determine datatype lexical limits | `Checker.limitExceeded`, `supportsDt` | full | a means = fields |
| 2.2.1 | MUST provide means to determine semantics used | `Tool.sem` | full | |
| 2.2.1 | Result True / False / Unknown / Error; Unknown, Error undesired | `Result`, `Result.desired` | full | |
| 2.2.1 | MUST return Error on parse failure | `Checker.MustErrorOnParse` | full | `parseFails` models the environment |
| 2.2.1 | MUST return Error on unsupported datatype / exceeded limit | `MustErrorOnDatatypes`, `error_on_unsupported_datatype` | full | |
| 2.2.1 | MUST return Error on failed computation | `MustErrorOnFailure`, `sufficientResources` | simplified | resource failure is a predicate |
| 2.2.1 | Full checker: True only if entailed, False only if not entailed, SHOULD NOT Unknown | `MustSound`, `ShouldNotUnknown`, `ShouldConformant .full` | full | |
| 2.2.1 | DL checker | same with `.dl` | full | |
| 2.2.1 | EL checker | same with `.prof .EL` | full | |
| 2.2.1 | QL checker | same with `.prof .QL` | full | |
| 2.2.1 | RL checker: input "Full" documents | `DocClass.checkerInput` (as written), `checkerInputIntended` | full | see Observations |
| 2.2.1 | RL, Direct: SHOULD NOT Unknown | `ShouldConformant` | full | |
| 2.2.1 | RL, RDF-Based: SHOULD NOT Unknown if FO(Ont d1) ∪ R entails FO(Ont d2) | `ShouldNotUnknownRLRdf`, `World.foDerives` | parameter | first-order entailment with the rules R is a parameter |
| 2.2.1 | Note: safe to return False (via Theorem PR1) | `rl_false_safe`, `RdfbImpliesDirect`, `Hyp.pr1` | simplified | needs an extra bridge hypothesis (Observations) |
| 2.2.1 | Terminating | `Checker.Terminating` | simplified | finite time = not Error |
| 2.2.1 | Complete | `Checker.Complete`, `complete_terminating`, `complete_sound_decides` | full | |
| 2.2.1 | Relations between checker classes | `mustSound_antitone`, `shouldNotUnknown_antitone`, `mustConformant_sub`, `literal_rl_implies_dl` | full | |
| 2.2.2 | Query as ontology with variables; answer tuples | `World.substitute`, `World.IsAnswer` | parameter | substitution is a parameter |
| 2.2.2 | Brute-force query answering | `allTuples`, `mem_allTuples`, `bruteForceAnswers` | full | |
| 2.2.2 | Brute force is sound; incomplete if a check is Unknown | `bruteForce_sound`, `bruteForce_complete` | full | |
| 2.2.2 | "implementations SHOULD issue a warning" | none | omitted | not an observable of the model |
| 2.2.2 | Query tools SHOULD be sound and complete (Full, DL, EL, QL) | `QueryTool.Sound`, `CompleteOn`, `ShouldConform` | full | completeness over tuples of terms of O |
| 2.2.2 | RL tools: sound; complete under Direct; complete under RDF-Based + RL/RDF rules within the PR1 scope | `QueryTool.ShouldConform`, `rlScope` | simplified | PR1 constraints read on the instantiated query |
| 3 | Test cases describe inputs and required behaviour | `TestCase`, `TestCase.Truth`, `Checker.MustPass`, `ShouldPass` | full | |
| 3.1 | A test may have several types | `TestCase.types`, `hasType` | full | |
| 3.1.1.1 | Profile and species identification tests | `TestType.profileIdentification`, `TestCase.syntacticTruth` | full | |
| 3.1.1.2 | Syntax translation tests | `TestCase.translationTruth`, `TranslationCorrect` | simplified | structural equivalence is a parameter; no conformance requirement attaches |
| 3.1.2 | Semantic tests; applicability to a semantics | `TestCase.applies`, `semanticTruth` | full | |
| 3.1.2.1 | Entailment test: SHOULD True, SHOULD NOT Unknown, MUST NOT False; consistent | `TestType.mustNot/shouldBe`, `MustPass`, `ShouldPass`, `semanticTruth` | full | |
| 3.1.2.2 | Non-entailment test | same | full | |
| 3.1.2.3 | Consistency test, also via Oin | `consistent_nonEntails_oin`, `nonEntails_oin_consistent`, `mustSound_passes_must` | full | |
| 3.1.2.4 | Inconsistency test, also via Oin | `inconsistent_entails_oin`, `entails_oin_inconsistent`, `mustSound_passes_must` | full | |
| 3.2.1 | `:inputOntology` and subproperties (16 properties, xsd:string values, disjointness) | `InputProp`, `InputProp.le`, `ax321`, `inputProp_le_is_closure`, `inputsDisjoint` | full | |
| 3.2.2 | Test types, subclass axioms, cardinalities, disjointness | `TestType.supers`, `ax322`, `TestCase.wfB` | full | axioms as data and as checks |
| 3.2.3 | `:normativeSyntax`, `:Syntax` individuals | `Syntax`, `ax323`, `isNormative` | full | |
| 3.2.4 | `:semantics`, `:alternativeSemanticsTest` (functional, symmetric, existence) | `ax324`, `alternativesWfB` | full | |
| 3.2.5 | `:species`, FULL for all tests | `Species`, `ax325`, `fullB` | full | |
| 3.2.6 | `:profile`, profile implies DL | `ax326`, `wfB`, `profile_truth_implies_dl` | full | |
| 3.2.7 | `:importedOntology`, IRI, inputs, normative syntax | `ImportedOntology`, `ax327`, `ImportedOntology.wfB` | full | location redirection (Syntax 3.2) is not modelled |
| 3.2.8 | `:status` and its four values | `Status`, `ax328` | full | |
| 3.2.9 - 3.2.13 | identifier, creator, description, specRef, issue | `ax3299`, `TestCase` fields | full | uniqueness of identifiers is only "should", not checked across a repository |
| 3.2.14 | Complete test ontology | `testOntology`, `excerpts_in_complete`, `testOntology_subDataProps` | full | axioms as data; satisfaction is the hand-written `wfB` (no entailment over the ontology, which the text says is not needed) |
| 3.3 | Approved repository vs contributed repository | `approvedRepository` | simplified | the two URLs are not modelled |
| 3.4 | Approval process: approve, reject, defer, extra credit, review | `Decision`, `Decision.apply`, `Status.inRepository`, `expectedToPass` | full | |
| 3.5 | Changes from WebOnt (formatting, test types, process) | none | omitted | informative history; removed types and OBSOLETED status are not modelled |
| 4 | Inconsistent ontology Oin | `inconsistentOntologyFS`, `Hyp.oin_inconsistent`, `oin_conforms`, `oin_valid` | parameter | the data is exact; its inconsistency is a hypothesis |
| 5, 6, 7 | Change log, acknowledgements, references | none | omitted | informative |

## Validation

- `Sample.lean`: 13 test cases transcribed from `all.rdf` (10 approved, 1 extra credit, 2 proposed; includes an imports test, an extra credit
  test, a Direct-only and an RDF-Based-only pair, positive and negative entailment, inconsistency).
  Checked by `decide`: `sample_wf` (every sampled test satisfies the Section 3.2 constraints),
  `sample_approved_complete`, `sample_full`, `sample_alternatives_wf`, `imports011_wf`,
  `thing004_direct_only`, `status_checks`, `entailment_tests_are_consistency_tests`,
  `inconsistency_is_profile_identification`, `bnode_profiles`, `rdfXmlPremise_hierarchy`.
  Negative controls that must fail: `profile_requires_dl`, `cons_incons_disjoint`,
  `entailment_needs_conclusion`, `disjointness_violation`.
- Structure of the test ontology: `excerpts_in_complete`, `testOntology_subDataProps`,
  `inputProp_le_is_closure` (the hierarchy defined directly equals the closure of the 24 printed
  `SubDataPropertyOf` axioms), `species_axiom_differs`.
- All 489 cases of the export were also screened by a script outside Lean for the Section 3.2
  constraints: the 355 approved and 19 extra credit cases have no violation (every one has
  status, species FULL, normative syntax, premise or conclusion as typed, an assertion for each
  semantics, DL and each profile); the 86 proposed and 29 status-less cases have no violation of the
  axioms but 65 + 6 miss profile assertions. No test in the export has type `SyntaxTranslationTest`.
- Section 4 and 2.2 on a toy instance: `toy_hyp`, `toy_compat`, `toyChecker_must`,
  `toy_top_nonEntails_oin`, `toy_oin_entails_oin`, `toy_top_classes`, `toy_top_el_dl`.
- Earlier audit finding PROF-1 (`audit/semweb/owl-profiles.md`) restated on the full model:
  `note_violates_must_if_pr1_fails` (a checker that follows the Note of 2.2.1 violates "MUST
  return False only when ... does not entail" on any pair where PR1 fails).

## Stated claims not proved

- "it follows from Theorem PR1 ... that it is always safe ... to return False": proved only under
  `Hyp.pr1` and the extra `RdfbImpliesDirect`; Theorem PR1 itself is a hypothesis (and is false as
  written per PROF-1).
- "The properties of OWL 2 entailment checkers mean that the resulting answer will always be sound":
  proved (`bruteForce_sound`) for checkers with `MustSound`.
- "all entailment tests are also consistency tests" as a statement about the real test data: only the
  type-closure half is proved; consistency of the actual ontologies depends on the semantics.
- "passing all the tests does not prove conformance": not formalised.
- "Oin is inconsistent under both semantics": hypothesis `oin_inconsistent`.

## Observations

1. 2.2: "A given tool is characterized by three largely independent parameters: ... the ontology
   documents it accepts ...; the semantics it applies". Only two are listed. Choice: two fields
   (`docClass`, `sem`). New (not in the earlier audit).
2. 2.2.1: "An OWL 2 RL entailment checker is an OWL 2 entailment checker that takes OWL 2 Full
   ontology documents as input." The four earlier clauses say EL for EL, QL for QL. Choice: both
   readings, `checkerInput` (as written) and `checkerInputIntended`; `literal_rl_implies_dl` shows the
   literal reading makes an RL checker at least a DL checker. New.
3. 2.2.1 Note: "it is always safe ... to return False if ... Ont(d1) and Ont(d2) satisfy the
   constraints described in Theorem PR1". PR1 concerns Direct Semantics entailment only; the step to
   the RDF-Based Semantics needs `RdfbImpliesDirect`, which is not stated. Choice: explicit
   hypothesis. The consequence of PR1 failing is PROF-1 (earlier audit; here
   `note_violates_must_if_pr1_fails`). The missing bridge is new.
4. 2.2.1/2.2.2: the PR1 constraints are on ontology structures (Profiles), but the text says
   "Ont(d1) and Ont(d2) satisfy the constraints" in the RDF-Based setting where Ont is a graph.
   Choice: read on the Direct structures, and for queries on the instantiated query Q[x/t]. New.
5. 2.1.1, XML paragraph: "it is an OWL 2 EL (respectively QL, RL) ontology document iff the
   resulting instance ... satisfies the definition" omits the DL conditions and the schema check
   that the RDF/XML paragraph has; "EL document is a DL document" for XML then needs `Compat`.
   Also "Full" is defined only for RDF/XML. Choice: `ConformsOther` literal, `fullNonRdf` parameter,
   `Compat`. New.
6. 2.2.1: for the Direct Semantics "Ont(d1) and Ont(d2) denote ontology structures that satisfy all
   of the restrictions", yet a Full checker (any RDF/XML) takes documents that need not. The
   behaviour on Full documents that are not DL is unspecified under the Direct Semantics. Choice:
   `validInput`, with obligations only on valid inputs. New.
7. 3.2.5 vs 3.2.14: 3.2.5 prints `SubClassOf( :TestCase ObjectHasValue( :species :FULL ) )`; 3.2.14
   prints `SubClassOf( ObjectHasValue( :species :DL ) ObjectHasValue( :species :FULL ) )`. Choice:
   `wfB` uses 3.2.14, `fullB` the 3.2.5 "should"; `species_axiom_differs`. New.
8. 3.2.7: property names ":owlXMLInputOntology, or :rdfXMLInputOntology" versus
   `:owlXmlInputOntology` / `:rdfXmlInputOntology` in 3.2.1 and 3.2.14. Choice: the 3.2.14 spelling.
   New.
9. 3.2.4: the alternative-semantics axiom uses `ObjectComplementOf( ObjectHasValue(...) )`, so under
   open-world reasoning it applies to every test without a positive assertion. Choice: "not
   positively asserted". New.
10. 3.3/3.4 vs 3.2.4: "All approved and only approved tests are included" in the repository, but an
    approved test may name a PROPOSED partner (`WebOnt-Thing-004` and `Thing-005`; also
    `I4.6-005-Direct`): the approved repository violates the alternative axiom
    (`sample_approved_alternatives_dangling`). New.
11. 3.4: "Extra credit tests are approved test cases of status EXTRACREDIT" while "All approved and only
    approved tests are included" is stated for APPROVED. Choice: EXTRACREDIT is in the repository.
    New.
12. 3.2.5 and 3.2.6, negative assertion with several inputs: "indicating that it is not" is read
    as "not all inputs are". New.
13. Section 4: "Oin=Ont(din) (see Section 2.3)": there is no Section 2.3 (Ont is introduced in 2.2).
    New (editorial).
14. 3.1.2.3: the "Oin" trick makes a consistency test an entailment check whose expected answer is
    False; with a checker returning Unknown for the unsatisfiability of Oin the test cannot
    discriminate (not a defect, noted). 
15. The export contains no `SyntaxTranslationTest`, though 3.1.1.2 defines the type. New.
