# OWL 2 Web Ontology Language: Conformance (Second Edition): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| OWL 2 Web Ontology Language: Conformance (Second Edition) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-conformance/ | `$DATA/semweb-audit-scratch/full/owl-conformance/src/conf.html` (text: `conf.txt`) |
| OWL 2 Profiles (only Theorem PR1 read, to state it) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-profiles/ | `.../src/profiles.html` |
| OWL 2 test case repository export (all test cases, not rejected) | fetched 11 Dec 2026 | https://www.w3.org/2009/11/owl-test/all.rdf | `.../src/all.rdf` |
| OWL errata wiki page | fetched 11 Dec 2026 | https://www.w3.org/2007/OWL/wiki/Errata | `.../src/errata.html` (only "Page Moved"; no entry on Conformance; the review found erratum 9 on https://www.w3.org/2001/sw/wiki/OWL_Errata, see Observation 1) |
| OWL 2 Structural Specification and Functional-Style Syntax (only Sections 2.3-2.4 lexical rules and 3.7 document grammar, read for the completion pass) | W3C Recommendation, 11 December 2012 | https://www.w3.org/TR/owl2-syntax/ | `$DATA/semweb-audit-scratch/full/owl-datatypes/src/owl2-syntax.txt` (saved by the Datatypes translation) |

Lean module: `Owl2Verify/SemWeb/Full/OwlConformance.lean`, importing
`Owl2Verify/SemWeb/Full/OwlConformance/{Conformance,TestCases,Sample,Sample2,Completion}.lean`
(namespace `Owl2Verify.SemWeb.Full.OwlConformance`).  No module of `Owl2Verify/SemWeb/Full/` is
imported: the notions taken from other OWL 2 documents are fields of the structure `World`, and the
properties the document assumes of them are fields of `Hyp` (and `Compat`).

## Summary

- Inventory: 76 items (rows below). Full: 59; simplified: 3; parameter: 12; omitted: 0; informative: 2.
- Lean: 2,881 lines in 5 files and the 17-line top file; 121 theorems and examples (all proved; no
  `sorry`, `axiom`, `native_decide`, `partial`, `opaque`; `#print axioms` on 43 main theorems shows
  only `propext`, `Classical.choice`, `Quot.sound`).
- Three most important limits, in plain words:
  1. Everything the document borrows (parsing of documents, the Section 3 restrictions, the profile
     definitions, the two semantics, the datatype map, the RL/RDF rules, Theorem PR1) is a
     parameter, so the translation proves relations between conformance notions, not facts about
     real OWL ontologies. A toy instance shows the parameters and hypotheses are satisfiable.
  2. Run-time conditions (parse failure, exceeding resources, "warning" for incomplete answers) are
     predicates on a checker, not real executions; finite time is modelled as "not Error".
  3. Test documents are strings handed to a parameter `docOf`; only 20 of the 489 test cases of the
     export are stated as data, and the semantic truth of a test can be checked only through the
     parameters, so the samples validate the test-case format, not the entailments themselves.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | RFC 2119 keywords MUST/SHOULD | separate `MustConformant` / `ShouldConformant` | full | MAY clauses are fields |
| 1 | "failing a test proves non-conformance"; "passing all the tests does not prove that a given system conforms" | `mustSound_passes_must` (contrapositive), `passing_does_not_prove_conformance` | full | the second half on the toy instance: a checker passes the MUST and SHOULD obligations of a sampled test and is not sound |
| 2.1 | Tools MUST accept RDF/XML | `Tool.Conformant` | full | |
| 2.1 | Publishing tools MUST publish RDF/XML "provided the ontology can be so serialized" | `Tool.Conformant`, `World.serializableRdfXml` | parameter | serializability is a parameter |
| 2.1 | Tools MAY accept other serializations | `Serialization`, `Tool.accepts` | full | |
| 2.1.1 | OWL 2 Full ontology document (RDF/XML) | `ConformsRdf .full` | parameter | "any RDF/XML document" = `isRdfDoc` |
| 2.1.1 | OWL 2 DL ontology document | `ConformsRdf .dl`, `DLParse` | parameter | canonical parsing and Section 3 restrictions are parameters |
| 2.1.1 | EL / QL / RL ontology document | `ConformsRdf (.prof p)` | parameter | profile definitions are a parameter |
| 2.1.1 | Other serializations: "direct consequence" | `ConformsRdf` (Turtle), `ConformsOther` (functional), `fullNonRdf` | parameter | the text only says full-ness of a non-RDF serialization is "a direct consequence of the relevant serialization specification"; that delegated predicate is the explicit field `World.fullNonRdf`, everything else (Turtle, functional syntax, the relations between the classes) is translated |
| 2.1.1 | XML document is DL iff schema-valid, parses, restrictions; EL/QL/RL iff profile | `ConformsOther`, `ConformsOtherLiteral`, `conformsOther_prof_literal` | full | schema validity `xsdValid` is a parameter; corrected in the completion pass: the profile clause is read anaphorically ("the resulting instance" of the DL clause, review NOWLS-40), the literal reading is kept as `ConformsOtherLiteral` |
| 2.1.1 | Note 1: conformance is syntactic; either semantics applies | `World.ont` defined for both semantics | full | |
| 2.1.1 | Note 2: profile datatype subsets, semantics unchanged | `profile_doc_datatypes`, `Hyp.profileDt_sub`, `Hyp.profile_dt`, `profile_doc_no_unsupported` | parameter | |
| 2.1.1 | Relations: EL, QL, RL ⊆ DL ⊆ Full | `el_dl_rdf`, `ql_dl_rdf`, `rl_dl_rdf`, `dl_full_rdf`, `prof_full_rdf`, `conformsRdf_mono`, `conforms_mono`, `compat_nonRdfProfileDL` | full | non-RDF EL/QL/RL ⊆ DL now holds in every world; DL ⊆ Full for non-RDF still needs `Compat.nonRdfFull` (Full is a parameter there) |
| 2.1.1 | Datatype map conformance | `World.owl2Dt`, `profileDt`, `Checker.supportsDt` | informative | the 2012 document no longer contains any datatype-map conformance clause (change log 5.3 says they were removed as redundant), so the row states no requirement; the datatype note is modelled separately |
| 2.2 | Tool parameters: documents accepted, semantics applied | `Tool.docClass`, `Tool.sem` | full | the text announces three parameters, lists two |
| 2.2 | Ont(d), direct, RDF/XML | `World.ont .direct` | parameter | `canonicalParse` |
| 2.2 | Ont(d), RDF-Based, RDF/XML | `World.ont .rdfBased` | parameter | `rdfGraph` |
| 2.2 | Ont(d) for other RDF serializations and XML/non-RDF | `World.ont` (match on `Serialization.isRdf`) | full | |
| 2.2 | Tools MUST be consistent with the semantics | `Checker.MustSound` | full | |
| 2.2.1 | Checker input: structures (Direct, with restrictions) or graphs | `World.validInput` | full | |
| 2.2.1 | MUST provide means to determine datatype lexical limits | `Checker.limitExceeded`, `supportsDt` | full | a means = fields |
| 2.2.1 | MUST provide means to determine semantics used | `Tool.sem` | full | |
| 2.2.1 | Result True / False / Unknown / Error; Unknown, Error undesired | `Result`, `Result.desired` | full | |
| 2.2.1 | "Error indicates that the checker encountered an error condition such as receiving an invalid input" | `Checker.ErrorOnInvalid`, `withInvalidError`, `withInvalidError_errorOnInvalid`, `withInvalidError_mustSound`, `nonDL_rdf_not_validDirect` | full | added in the completion pass (review NOWLS-41); not part of `MustConformant` since "such as" is no MUST |
| 2.2.1 | MUST return Error on parse failure | `Checker.MustErrorOnParse` | full | `parseFails` models the environment |
| 2.2.1 | MUST return Error on unsupported datatype / exceeded limit | `MustErrorOnDatatypes`, `error_on_unsupported_datatype` | full | |
| 2.2.1 | MUST return Error on failed computation | `MustErrorOnFailure`, `sufficientResources` | simplified | stays: whether a computation "fails, for example as a result of exceeding resource limits" is a property of a real run on a machine, which a total Lean function cannot exhibit; it is a predicate supplied with the checker |
| 2.2.1 | Full checker: True only if entailed, False only if not entailed, SHOULD NOT Unknown | `MustSound`, `ShouldNotUnknown`, `ShouldConformant .full` | full | |
| 2.2.1 | DL checker | same with `.dl` | full | |
| 2.2.1 | EL checker | same with `.prof .EL` | full | |
| 2.2.1 | QL checker | same with `.prof .QL` | full | |
| 2.2.1 | RL checker: input "Full" documents | `DocClass.checkerInput` (as written, the faithful reading per review NOWLS-37), `checkerInputIntended` (comparison only), `literal_rl_implies_dl`, `literal_rl_direct_should_dl` | full | see Observation 2 |
| 2.2.1 | RL, Direct: SHOULD NOT Unknown | `ShouldConformant` | full | |
| 2.2.1 | RL, RDF-Based: SHOULD NOT Unknown if FO(Ont d1) ∪ R entails FO(Ont d2) | `ShouldNotUnknownRLRdf`, `World.foDerives` | parameter | first-order entailment with the rules R is a parameter |
| 2.2.1 | Note: safe to return False (via Theorem PR1) | `rl_false_safe`, `RdfbImpliesDirect`, `Hyp.pr1` | simplified | stays: the Note follows only with a bridge hypothesis that no document states (Observation 3, confirmed by review NOWLS-38) |
| 2.2.1 | Terminating | `TimedChecker`, `TimedChecker.TerminatingTimed`, `terminatingTimed_terminating`, `Checker.Terminating` | full | completion pass: "in a finite amount of time (i.e., CPU cycles)" is an answer within some number of cycles of a timed checker; the untimed `Terminating` (finite time = not Error) is kept and is implied |
| 2.2.1 | Complete | `Checker.Complete`, `TimedChecker.CompleteTimed`, `completeTimed_complete`, `completeTimed_terminatingTimed`, `complete_terminating`, `complete_sound_decides`, `toyTimed_complete` | full | |
| 2.2.1 | Relations between checker classes | `mustSound_antitone`, `shouldNotUnknown_antitone`, `mustConformant_sub`, `literal_rl_implies_dl` | full | |
| 2.2.2 | Query as ontology with variables; answer tuples | `World.substitute`, `World.IsAnswer` | parameter | substitution is a parameter |
| 2.2.2 | Brute-force query answering | `allTuples`, `mem_allTuples`, `bruteForceAnswers` | full | |
| 2.2.2 | Brute force is sound; incomplete if a check is Unknown | `bruteForce_sound`, `bruteForce_complete` | full | |
| 2.2.2 | "implementations SHOULD issue a warning" | `bruteForceMayBeIncomplete`, `WarnsWhenIncomplete`, `bruteForce_complete_of_no_unknown`, `toy_no_warning` | full | the warning is a predicate of the implementation; the theorem shows that without an Unknown (and without Error) the brute-force answer is complete, so the warning condition is exact |
| 2.2.2 | Query tools SHOULD be sound and complete (Full, DL, EL, QL) | `QueryTool.Sound`, `CompleteOn`, `ShouldConform` | full | completeness over tuples of terms of O |
| 2.2.2 | RL tools: sound; complete under Direct; complete under RDF-Based + RL/RDF rules within the PR1 scope | `QueryTool.ShouldConform`, `rlScope` | simplified | stays: "Ont(O) and Ont(Q) satisfy the constraints described in Theorem PR1" names a graph and a query with variables, where PR1 speaks of ontologies; read on the parsed structures and the instantiated query Q[x/t] (Observation 4, review NOWLS-39) |
| 3 | Test cases describe inputs and required behaviour | `TestCase`, `TestCase.Truth`, `Checker.MustPass`, `ShouldPass` | full | |
| 3.1 | A test may have several types | `TestCase.types`, `hasType` | full | |
| 3.1.1.1 | Profile and species identification tests | `TestType.profileIdentification`, `TestCase.syntacticTruth` | full | |
| 3.1.1.2 | Syntax translation tests | `TestCase.translationTruth`, `TranslationCorrect` | parameter | structural equivalence (Syntax specification) is the parameter `structEquiv`; no conformance requirement attaches (was "simplified"; the only missing piece is the delegated notion) |
| 3.1.1.2 | "Tests of this type specify multiple input ontology documents, and indicate which of the provided syntactic forms are normative" | `TestCase.syntaxTranslationWfB`, `syntaxTranslation_shape` | full | added in the completion pass |
| 3.1.2 | Semantic tests; applicability to a semantics | `TestCase.applies`, `semanticTruth` | full | |
| 3.1.2.1 | Entailment test: SHOULD True, SHOULD NOT Unknown, MUST NOT False; consistent | `TestType.mustNot/shouldBe`, `MustPass`, `ShouldPass`, `semanticTruth` | full | |
| 3.1.2.2 | Non-entailment test | same | full | |
| 3.1.2.3 | Consistency test, also via Oin | `consistent_nonEntails_oin`, `nonEntails_oin_consistent`, `mustSound_passes_must` | full | |
| 3.1.2.4 | Inconsistency test, also via Oin | `inconsistent_entails_oin`, `entails_oin_inconsistent`, `mustSound_passes_must` | full | |
| 3.1.2.3, 3.1.2.4 | "Entailment checkers that directly support consistency checking SHOULD determine Ont(d) to be consistent, and MUST NOT determine Ont(d) to be inconsistent" (and dually) | `ConsistencyOp`, `ConsistencyOp.MustSound`, `MustPass`, `ShouldPass`, `ConsistencyOp.mustSound_passes` | full | added in the completion pass |
| 3.2 | Dedicated namespace `http://www.w3.org/2007/OWL/testOntology#` for all elements | `testOntologyNamespace`, `testOntology_local_names` | full | added in the completion pass; the design claim that the ontology and all test documents are OWL 2 DL documents is listed under "Stated claims not proved" |
| 3.2.1 | `:inputOntology` and subproperties (16 properties, xsd:string values, disjointness) | `InputProp`, `InputProp.le`, `ax321`, `inputProp_le_is_closure`, `inputsDisjoint` | full | |
| 3.2.2 | Test types, subclass axioms, cardinalities, disjointness | `TestType.supers`, `ax322`, `TestCase.wfB` | full | axioms as data and as checks |
| 3.2.3 | `:normativeSyntax`, `:Syntax` individuals | `Syntax`, `ax323`, `isNormative` | full | |
| 3.2.4 | `:semantics`, `:alternativeSemanticsTest` (functional, symmetric, existence) | `ax324`, `alternativesWfB` | full | |
| 3.2.5 | `:species`, FULL for all tests | `Species`, `ax325`, `fullB` | full | |
| 3.2.6 | `:profile`, profile implies DL | `ax326`, `wfB`, `profile_truth_implies_dl` | full | |
| 3.2.7 | `:importedOntology`, IRI, inputs, normative syntax | `ImportedOntology`, `ax327`, `ImportedOntology.wfB` | full | |
| 3.2.7 | "Tools that execute tests off-line can simulate imports by assuming that a document containing any of the provided normative-syntax input ontologies is located at the given IRI" | `ImportedOntology.normativeInputs`, `TestCase.redirect`, `TestCase.resolveImport`, `imports011_redirect`, `imports013_redirect` | full | added in the completion pass |
| 3.2.8 | `:status` and its four values | `Status`, `ax328` | full | |
| 3.2.9 - 3.2.13 | identifier, creator, description, specRef, issue | `ax3299`, `TestCase` fields, `identifiersUniqueB`, `samples_identifiers_unique` | full | uniqueness ("should") is checked on a repository since the completion pass |
| 3.2.14 | Complete test ontology | `testOntology`, `excerpts_in_complete`, `testOntology_subDataProps` | full | axioms as data; satisfaction is the hand-written `wfB` (no entailment over the ontology, which the text says is not needed) |
| 3.2.14 | Document header: three prefix declarations, ontology IRI, two ontology annotations | `testOntologyIRI`, `testOntologyPrefixes`, `testOntologyAnnotations`, `testOntologyHeaderText`, `testOntology_header` | full | added in the completion pass; see Observation 18 |
| 3.3 | Approved repository vs contributed repository | `approvedRepository`, `Repository`, `Repository.url`, `Repository.contents`, `approved_sub_contributed` | full | URLs from the References section links |
| 3.4 | Approval process: approve, reject, defer, extra credit, review | `Decision`, `Decision.apply`, `Status.inRepository`, `expectedToPass` | full | |
| 3.5.1 | Formatting changes: new IRIs in a dedicated namespace; all data in a single file | `testOntologyNamespace`, `TestCase` (inputs as strings in one record) | full | added in the completion pass |
| 3.5.2 | Changes to test types (removed types and where their tests went) | `WebOntTestType`, `WebOntTestType.toOwl2`, `webont_type_changes` | full | the four kept WebOnt types are inferred (3.5.2 names only new and removed types) |
| 3.5.3 | "Status of each test no longer includes OBSOLETED" | `Status.name`, `no_obsoleted_status` | full | |
| 4 | Inconsistent ontology Oin | `inconsistentOntologyFS`, `Hyp.oin_inconsistent`, `oin_conforms`, `oin_valid` | parameter | the data records the printed text, including the `Namespace` line; its inconsistency is a hypothesis |
| 4 | d_in "in the functional-style syntax" | `dinPrinted`, `lexF`, `parsePrefixes`, `headerPrefixes`, `fssHeaderOk`, `fssPrefixRulesOk`, `din_printed_not_fss`, `din_without_namespace_fss`, `din_prefix_owl_breaks_table2` | full | the document header of Syntax 3.7 (prefix declarations up to `Ontology(`) is recognised, the lexical rules of Syntax 2 (whitespace, comments, delimiters, full IRIs) are translated, and `prefixName` is SPARQL `PNAME_NS` with `PN_PREFIX`, `PN_CHARS_BASE`, `PN_CHARS_U`, `PN_CHARS` transcribed from the SPARQL 1.1 grammar (`prefixNameOk`, `prefixName_examples`); the `Ontology` body (where quoted strings occur) belongs to the Structural Specification and is not part of this item |
| 5, 6, 7 | Change log, acknowledgements, references | none | informative | informative |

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
- Completion pass, `Sample2.lean`: 7 more test cases transcribed from `all.rdf` (4 approved, 2
  proposed, 1 without status; one with two normative syntaxes and a `specRef`, one approved test
  asserted not DL, a test whose only input uses `:rdfXmlInputOntology`, and the two further approved
  tests with proposed partners named by review NOWLS-45, with those partners).  Checked:
  `sample2_wf`, `sample2_alternatives_wf`, `sample2_approved_complete`, `fs2rdf_two_normative`,
  `nothing_ext_direct_nonDL`, `imports013_shape`.  The metadata of `rdfbased-sem-class-nothing-ext`
  was also compared by hand with the export.
- Completion pass, both samples (20 tests): `samples_identifiers_unique`; and
  `samples_dangling_alternatives` reproduces the review's count of NOWLS-45: exactly the four
  approved tests WebOnt-Thing-004, WebOnt-I4.6-005-Direct, WebOnt-equivalentClass-008-Direct and
  WebOnt-miscellaneous-302-Direct have a partner outside the approved repository (expected list
  taken from the review report, which counted it on the export).
- Completion pass, Section 4 / review NOWLS-51: `din_printed_not_fss` (the text as printed fails
  the Syntax 3.7 header grammar at `Namespace`), `din_without_namespace_fss`,
  `din_prefix_owl_breaks_table2`; positive control from the suite `stringIntegerClash_header`; lexer
  check `lex_comment_example`.
- Completion pass, Section 3.2.14: `testOntology_header` (three prefix declarations parsed from the
  printed header), `testOntology_local_names` (37 declarations, the number of `Declaration(` lines
  printed in 3.2.14).
- Completion pass, other new items: `passing_does_not_prove_conformance` (Section 1),
  `toyTimed_complete` (2.2.1), `toy_no_warning` (2.2.2), `imports011_redirect`,
  `imports013_redirect` (3.2.7), `syntaxTranslation_shape` (3.1.1.2), `webont_type_changes`,
  `no_obsoleted_status` (3.5), `approved_sub_contributed` (3.3).

## Stated claims not proved

- "it follows from Theorem PR1 ... that it is always safe ... to return False": proved only under
  `Hyp.pr1` and the extra `RdfbImpliesDirect`; Theorem PR1 itself is a hypothesis (and is false as
  written per PROF-1).
- "The properties of OWL 2 entailment checkers mean that the resulting answer will always be sound":
  proved (`bruteForce_sound`) for checkers with `MustSound`.
- "all entailment tests are also consistency tests" as a statement about the real test data: only the
  type-closure half is proved; consistency of the actual ontologies depends on the semantics.
- "passing all the tests does not prove conformance": proved since the completion pass, on the
  toy instance (`passing_does_not_prove_conformance`), for one test; not as a statement about the
  real approved repository.
- Section 3.2: "the presented test case ontology and all test case documents using it conform to
  the definition of OWL 2 DL ontology documents": not proved (the DL restrictions are a parameter);
  the printed 3.2.14 header even breaks a Syntax 3.7 rule (Observation 18).
- "Oin is inconsistent under both semantics": hypothesis `oin_inconsistent`.

## Observations

1. 2.2: "A given tool is characterized by three largely independent parameters: ... the ontology
   documents it accepts ...; the semantics it applies". Only two are listed. Choice: two fields
   (`docClass`, `sem`). New (not in the earlier audit). Review (2nd round): KNOWN, NOWLS-36 (erratum 9 on https://www.w3.org/2001/sw/wiki/OWL_Errata, Parsia, 30 Jul 2014; still in the live document).
2. 2.2.1: "An OWL 2 RL entailment checker is an OWL 2 entailment checker that takes OWL 2 Full
   ontology documents as input." The four earlier clauses say EL for EL, QL for QL. Choice: both
   readings, `checkerInput` (as written) and `checkerInputIntended`; `literal_rl_implies_dl` shows the
   literal reading makes an RL checker at least a DL checker. New. Review (2nd round):
   CONFIRMED-NARROW, NOWLS-37: Full input is deliberate for the RDF-Based branch (Profiles 4.2: the
   RL/RDF rules "can also be used with arbitrary RDF graphs"; the Note presupposes wider input), so
   the "intended" RL-documents reading is wrong there; only the Direct branch is odd: at SHOULD level a
   Direct-Semantics RL checker is a complete DL checker. Corrected: `checkerInput` is now the
   translation, `checkerInputIntended` is documented as a comparison map only, and
   `literal_rl_direct_should_dl` states the Direct-branch residue. Not in any erratum.
3. 2.2.1 Note: "it is always safe ... to return False if ... Ont(d1) and Ont(d2) satisfy the
   constraints described in Theorem PR1". PR1 concerns Direct Semantics entailment only; the step to
   the RDF-Based Semantics needs `RdfbImpliesDirect`, which is not stated. Choice: explicit
   hypothesis. The consequence of PR1 failing is PROF-1 (earlier audit; here
   `note_violates_must_if_pr1_fails`). The missing bridge is new. Review (2nd round): CONFIRMED-NARROW, NOWLS-38 (informal Note, gap in justification; whether the bridge fails on some PR1 pair was not established).
4. 2.2.1/2.2.2: the PR1 constraints are on ontology structures (Profiles), but the text says
   "Ont(d1) and Ont(d2) satisfy the constraints" in the RDF-Based setting where Ont is a graph.
   Choice: read on the Direct structures, and for queries on the instantiated query Q[x/t]. New. Review (2nd round): CONFIRMED-NARROW, NOWLS-39 (category slip; the intended object, the structure parsed from the RL document, is clear).
5. 2.1.1, XML paragraph: "it is an OWL 2 EL (respectively QL, RL) ontology document iff the
   resulting instance ... satisfies the definition" omits the DL conditions and the schema check
   that the RDF/XML paragraph has; "EL document is a DL document" for XML then needs `Compat`.
   Also "Full" is defined only for RDF/XML. Choice: `ConformsOther` literal, `fullNonRdf` parameter,
   `Compat`. New. Review (2nd round): CONFIRMED-NARROW, NOWLS-40: "the resulting instance" continues
   the DL clause of the same sentence, and Profiles requires the Section 11 global restrictions of
   every profile ontology; only the typing constraints of Syntax 5.8 are not repeated, a small
   wording gap. Corrected: `ConformsOther` now reads the profile clause anaphorically (schema
   validity, successful parse with the Section 3 restrictions, and the profile), the old reading is
   `ConformsOtherLiteral`, and `Compat.nonRdfProfileDL` is a theorem (`compat_nonRdfProfileDL`).
6. 2.2.1: for the Direct Semantics "Ont(d1) and Ont(d2) denote ontology structures that satisfy all
   of the restrictions", yet a Full checker (any RDF/XML) takes documents that need not. The
   behaviour on Full documents that are not DL is unspecified under the Direct Semantics. Choice:
   `validInput`, with obligations only on valid inputs. New. Review (2nd round): refuted, NOWLS-41: such input is invalid ("Unknown and Error are not desired responses for valid inputs") and Error is the stated response ("Error indicates ... receiving an invalid input"). No Lean theorem claimed this as a defect; the Error response is now modelled (`Checker.ErrorOnInvalid`).
7. 3.2.5 vs 3.2.14: 3.2.5 prints `SubClassOf( :TestCase ObjectHasValue( :species :FULL ) )`; 3.2.14
   prints `SubClassOf( ObjectHasValue( :species :DL ) ObjectHasValue( :species :FULL ) )`. Choice:
   `wfB` uses 3.2.14, `fullB` the 3.2.5 "should"; `species_axiom_differs`. New. Review (2nd round): CONFIRMED-NARROW, NOWLS-42 (no effect: all approved tests assert FULL).
8. 3.2.7: property names ":owlXMLInputOntology, or :rdfXMLInputOntology" versus
   `:owlXmlInputOntology` / `:rdfXmlInputOntology` in 3.2.1 and 3.2.14. Choice: the 3.2.14 spelling.
   New. Review (2nd round): CONFIRMED-NARROW, NOWLS-43 (typo; the export uses the 3.2.14 spelling).
9. 3.2.4: the alternative-semantics axiom uses `ObjectComplementOf( ObjectHasValue(...) )`, so under
   open-world reasoning it applies to every test without a positive assertion. Choice: "not
   positively asserted". New. Review (2nd round): CONFIRMED-NARROW, NOWLS-44 (no effect).
10. 3.3/3.4 vs 3.2.4: "All approved and only approved tests are included" in the repository, but an
    approved test may name a PROPOSED partner (`WebOnt-Thing-004` and `Thing-005`; also
    `I4.6-005-Direct`): the approved repository violates the alternative axiom
    (`sample_approved_alternatives_dangling`). New. Review (2nd round): CONFIRMED-NARROW, NOWLS-45,
    larger than reported: four approved tests have a proposed partner (also
    `WebOnt-equivalentClass-008-Direct` and `WebOnt-miscellaneous-302-Direct`); all four are now in
    the samples (`samples_dangling_alternatives`). No effect on harnesses.
11. 3.4: "Extra credit tests are approved test cases of status EXTRACREDIT" while "All approved and only
    approved tests are included" is stated for APPROVED. Choice: EXTRACREDIT is in the repository.
    New. Review (2nd round): refuted, NOWLS-46: "Extra credit tests are approved test cases" makes them part of "approved" (the choice made here). No Lean theorem claims a defect.
12. 3.2.5 and 3.2.6, negative assertion with several inputs: "indicating that it is not" is read
    as "not all inputs are". New. Review (2nd round): refuted, NOWLS-47: the positive value is defined as "all input ontologies are ...", the negative assertion is its negation, no ambiguity (the reading used here). No Lean theorem claims a defect.
13. Section 4: "Oin=Ont(din) (see Section 2.3)": there is no Section 2.3 (Ont is introduced in 2.2).
    New (editorial). Review (2nd round): CONFIRMED-NARROW, NOWLS-48: the 2009 edition had a Section 2.3 (on XSD dependencies), removed in 2012 (change log 5.1); a dangling reference.
14. 3.1.2.3: the "Oin" trick makes a consistency test an entailment check whose expected answer is
    False; with a checker returning Unknown for the unsatisfiability of Oin the test cannot
    discriminate (not a defect, noted). Review (2nd round): refuted, NOWLS-49 (not a defect, as said). No Lean theorem claims a defect. 
15. The export contains no `SyntaxTranslationTest`, though 3.1.1.2 defines the type. New. Review (2nd round): refuted, NOWLS-50: a defined test type need not have tests. No Lean theorem claims a defect.
16. Section 4: "This appendix provides an ontology document din in the functional-style syntax
    ... `Namespace( owl =  <http://www.w3.org/2002/07/owl#> )`". `Namespace( ... = ... )` is not in
    the Syntax 3.7 grammar (`prefixDeclaration := 'Prefix' '(' prefixName '=' fullIRI ')'`), and
    Syntax 3.7 says a document "MUST NOT declare a prefix name listed in Table 2", which includes
    `owl:`. Choice: the printed text is data (`dinPrinted`); `din_printed_not_fss` shows it fails the
    header grammar, `din_without_namespace_fss` that the document without the first line is fine.
    Found by the reviewer, not by the first translation (the coverage row said "the data is exact"):
    review NOWLS-51, CONFIRMED-NARROW; OWL API and horned-owl reject the text.
17. 3.1.2, 3.2.4 vs 2.2.1, on the test data: 89 approved tests of the export assert that their input
    is NOT an OWL 2 DL document (negative `:species :DL`) and at the same time that they are
    applicable under the Direct Semantics (positive `:semantics :DIRECT`), for example
    `rdfbased-sem-class-nothing-ext` (`nothing_ext_direct_nonDL`). Under 2.2.1 Direct-Semantics
    inputs "denote ontology structures that satisfy all of the restrictions", so such a premise is
    invalid input, for which Error is the stated response (review NOWLS-41), while 3.1.2.4 says a
    conforming checker "SHOULD return True". Choice: no change to the model; `nonDL_rdf_not_validDirect`
    and `errorOnInvalid_fails_should` show that a checker answering Error on invalid input cannot meet
    the SHOULD obligation of such a test (the MUST NOT obligation is met). New (counted by a script on
    `all.rdf`: 89 approved, 74 proposed, 2 without status).
18. 3.2.14 vs Syntax 3.7: the complete test ontology is printed with `Prefix( xsd: = <...> )` and
    `Prefix( rdfs: = <...> )`, but Syntax 3.7 says an ontology document "MUST NOT declare a prefix
    name listed in Table 2" (`rdf:`, `rdfs:`, `xsd:`, `owl:`). The same holds for 35 of the 60 approved
    test cases with functional-style inputs in the export (e.g. `string-integer-clash`, checked by
    `stringIntegerClash_header`). Choice: data as printed; `testOntology_header` shows the header
    parses and breaks the rule. Related to review NOWLS-24 (FSS must not declare the standard
    prefixes, OWL/XML must) and the parenthesis of NOWLS-51; the 3.2.14 and test-suite instances are
    new.

## Completion pass (December 2026)

Counts: before 67 rows (full 45, simplified 8, parameter 10, omitted 4), 1,939 lines, 76 theorems;
after 76 rows (full 58, simplified 5, parameter 11, omitted 2), 2,847 lines in 6 files, 121
theorems and examples.  New files `Sample2.lean` and `Completion.lean`; no declaration was renamed
or deleted.

Corrections from the review (audit/semweb/newdefects/owl-syntax.md, NOWLS-36 to NOWLS-51):
- NOWLS-40: `ConformsOther` (profile clause of the XML paragraph) now includes the schema and DL
  parse conditions ("the resulting instance" of the DL clause); the old reading is
  `ConformsOtherLiteral`; `compat_nonRdfProfileDL` proves the second field of `Compat`.  The toy
  instance proofs were adjusted (`toy_hyp`, `toy_compat`).
- NOWLS-37: the doc comment of `DocClass.checkerInputIntended` no longer calls the RL-documents
  reading "the evident intent"; the literal `checkerInput` is the translation; new
  `literal_rl_direct_should_dl` states the residue the review confirms.
- NOWLS-41 (refuted): Observation 6 marked; the stated Error response is modelled
  (`Checker.ErrorOnInvalid`, `withInvalidError`), and `validInput`'s doc comment says so.
- NOWLS-45: Observation 10 corrected to four approved tests; the two missing ones and their partners
  added to the data, and the count checked.
- NOWLS-48: Observation 13 completed (Section 2.3 existed in 2009).
- NOWLS-51: the Section 4 coverage row no longer says "the data is exact"; the printed text is
  checked against the functional-style document grammar; new Observation 16.
- NOWLS-46, -47, -49, -50 (refuted): Observations 11, 12, 14, 15 marked; no Lean theorem claimed
  them as defects.  Every other observation carries its review verdict.
- `Sample.lean` header comment corrected (10 approved, 1 extra credit, 2 proposed).

Rows moved to full: Section 1 (both halves), 2.2.1 Terminating, 2.2.2 warning, 3.3 repositories,
3.5 (split into 3.5.1, 3.5.2, 3.5.3).  Row 3.1.1.2 moved from simplified to parameter (only the
delegated structural equivalence is missing).

Rows added (9): 2.2.1 Error on invalid input; 3.1.1.2 shape of syntax translation tests; 3.1.2.3/4
direct consistency checking; 3.2 dedicated namespace; 3.2.7 offline import redirection; 3.2.14
document header; Section 4 text against the functional-style grammar; and the two extra 3.5 rows.

Still simplified, with reason:
- 2.1.1 Full for non-RDF serializations: the text only refers to "the relevant serialization
  specification"; nothing to transcribe.
- 2.2.1 Error on failed computation: whether a run exceeds resource limits is a property of a real
  execution, given as a predicate.
- 2.2.1 Note "safe to return False": follows only with a bridge hypothesis that no document states
  (NOWLS-38).
- 2.2.2 RL query tools: the PR1 scope is read on the instantiated query, because the text applies
  PR1 to a graph and to a query with variables (NOWLS-39).
- Section 4 as functional-style text: only the document header is recognised; the `Ontology` body is
  the Structural Specification, and SPARQL `PN_PREFIX` needs Unicode character classes.

Informative:
- 2.1.1 datatype-map conformance: the clause no longer exists in the 2012 document (change log 5.3).
- Sections 5, 6, 7: change log, acknowledgements, references (informative; the two repository URLs
  are taken into 3.3).
