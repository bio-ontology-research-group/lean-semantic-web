# Semantic Sensor Network Ontology: Lean translation coverage

## Documents

| Item | Detail |
|---|---|
| Specification | Semantic Sensor Network Ontology, W3C Recommendation, 19 October 2017 (updated in place 8 December 2017) |
| URL | https://www.w3.org/TR/vocab-ssn/ |
| Saved file | `$DATA/semweb-audit-scratch/full/sosa-ssn/src/ssn.html` (text: `ssn.txt`) |
| Ontology files | `sosa.ttl`, `ssn.ttl`, `ssn-system.ttl`, `sampling.ttl` (http://www.w3.org/ns/sosa/, .../ssn/, .../ssn/systems/, .../sosa/sampling/) |
| Alignment files | `ssn-dul.ttl`, `ssn-ssnx.ttl`, `sosa-om.ttl`, `sosa-oboe.ttl`, `sosa-prov.ttl` |
| Errata | https://www.w3.org/2017/10/vocab-ssn-errata.html (8 January 2019), saved as `errata.html` |

All saved files are in the directory above. Lean sources: `Owl2Verify/SemWeb/Full/SosaSsn.lean` and `Owl2Verify/SemWeb/Full/SosaSsn/*.lean`.

## Summary

- Inventory: the table of contents lists 94 terms (SOSA/SSN observation, actuation, sampling, feature, result, procedure, platform modules; the System Capabilities module; the Sample Relations module). The table below has 56 rows, one per section or group of terms; terms are grouped, so counts are per row.
- Status of the 56 rows: 50 full, 0 simplified, 2 parameter, 4 omitted (before the completion pass: 54 rows, 37 full, 7 simplified, 2 parameter, 8 omitted).
- Lean: 5405 lines in 15 files (the top-level file included); 123 theorems (6 in the syntax file, 10 in the engine, 22 and 14 in the two check files, 22 and 11 on the examples, 11 in the consistency file, 27 on the served files); the five alignment files are transcribed triple by triple from the served Turtle; 16 example data sets from the earlier pass plus Examples 1, 2, 3, 11, 13, 15, 18, 20, 22, 24 and the corrected Example 23.
- The three most important limits:
  1. The engine types the examples with forward chaining over rules whose left side is a named class; it is proved sound, not complete, so "no violation" means "none found by the rules" (one check, property-not-of-feature, is proved complete).
  2. External ontologies (DUL, OBOE, PROV-O, O&M, ISO sampling, SKOS, OWL-Time) and datatypes are parameters: only the terms the files use are assumed declared. Consistency is proved in Lean for every module and served alignment file, but with the external ontologies as bare names (their own axioms are not included).
  3. The figures, the O&M examples of Appendix B.12 (a separate file), the prose of Sections 7.1 and 7.2 and the purely editorial errata are not transcribed.

## Coverage table

Status: full, simplified, parameter, omitted. "Core.lean" etc. are in `Owl2Verify/SemWeb/Full/SosaSsn/`. Counts in the Summary are per term.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction (non-normative); namespaces | `Ns`, `Ns.iri`, `Nm.iri` in Syntax.lean | full | Section 1 is prose without formal content; the document has no conformance section; namespace IRIs in `Ns.iri` |
| 2 | Modularisation: SOSA independent | `sosa_imports_nothing`, `sosa_closure_file` | full | Proved on the served file |
| 2 | SSN imports SOSA | `ssn_closure_file` | full | |
| 2 | Vertical modules (SOSA, SSN, System Capabilities) and horizontal modules (Sample Relations, alignments) | `specModules`, `Layer`, `Lib.downwardSpec`, `import_tables_wellformed` | full | Downward-import discipline checked for the document's imports and the files' imports |
| 2 | Imports of the five alignment modules | `fileLib`, `docLib` in Modules.lean | full | Two tables: as the document states, as the files declare |
| 2 | Alignments independent of SOSA and SSN | `core_independent_of_alignments` | full | |
| 2 | "Lower level modules are logically consistent on their own" | `pointI`, `Ax.ptB`, `Ax.ptB_sound` (Consistency.lean); `core_modules_consistent`, `sosa_consistent`, `ssn_consistent`, `system_consistent`, `sampling_consistent`, `system_closure_all_classes_satisfiable`, `served_dul_oboe_prov_consistent`, `served_om_consistent` (FileChecks.lean) | full | Proved with one-element models and a proved decision procedure; every named class of the core modules is satisfiable; external ontologies are parameters (their own axioms are not part of the claim) |
| 2 | Signature closure of imports | `doc_core_modules_closed`, `file_modules_closed`, `dul_file_does_not_import_ssn`, `dul_doc_undeclared`, `ssnx_doc_missing_system_import`, `prov_invokedBy_undeclared` | full | Findings in Observations |
| 3 | DL label of SOSA (ALI(D)) | `sosa_is_ALID` | full | Computed from the axioms |
| 3 | DL label of SSN (ALRIN(D)) | `ssn_is_ALRIND`, `system_within_ALRIND` | full | |
| 3 | Role restrictions of OWL 2 DL on the modules | `core_modules_role_restrictions` | full | Section 11.2 simple roles and regular hierarchy, own implementation |
| 4.1 | Namespaces, suggested prefixes, "available at" | `Ns.iri`, `prefixTables`, `prefix_tables_match`, `ontology_iris_are_namespaces` | full | Prefix tables of 4.1, 5.1, 5.2, 6.1.1, 6.2.1, 6.3.2, 6.4.1, 6.5.1 |
| 4.2 | Overview: 19 classes, 36 object properties, 2 data properties | `overviewClasses`, `overviewObjectProps`, `overviewDataProps`, `overview_*_match` | full | Two entries commented out in the HTML are left out |
| 4.3 | Observation module: ObservableProperty, Observation, observedProperty, phenomenonTime, Sensor, observes, isObservedBy, madeObservation, madeBySensor, Stimulus, isProxyFor, wasOriginatedBy, detects (13 terms) | `sosaOnto`, `ssnOnto` in Core.lean | full | Declarations, definitions, domain/rangeIncludes, restrictions, inverses, chains; annotation axioms are logically empty |
| 4.4 | Actuation: ActuatableProperty, Actuation, actsOnProperty, isActedOnBy, Actuator, madeActuation, madeByActuator (7 terms) | Core.lean | full | |
| 4.5 | Sampling: Sample, hasSample, isSampleOf, Sampling, Sampler, madeSampling, madeBySampler (7 terms) | Core.lean, `isSampleOf_functional_entails_hasSample_invFunctional` | full | Functionality and inverse functionality proved |
| 4.6 | Feature of interest and property: FeatureOfInterest, hasFeatureOfInterest, isFeatureOfInterestOf, Property, hasProperty, isPropertyOf, forProperty (7 terms) | Core.lean | full | |
| 4.7 | Result: Result, hasResult, isResultOf, hasSimpleResult, resultTime (5 terms) | Core.lean | full | Correction: the `rdfs:range` of resultTime is the single datatype `xsd:dateTime` (`Ax.dataRange`), not a union as first stated; the datatype's value space is the parameter `Interp.dtype` (row 6.x) |
| 4.8 | Procedure: Procedure, usedProcedure, implements, implementedBy, hasInput, Input, hasOutput, Output (8 terms) | Core.lean, `observation_used_procedure` | full | Chain of usedProcedure proved to apply |
| 4.9 | Platform and System: Platform, hosts, isHostedBy, System, hasSubSystem, Deployment, deployedSystem, hasDeployment, deployedOnPlatform, inDeployment (10 terms) | Core.lean | full | Chains of hosts/usedProcedure kept |
| 4.x | Annotations `rdfs:isDefinedBy`, creator, `voaf:Vocabulary` | `sosaDefinedBy`, `ssnDefinedBy`, `ssnSystemDefinedBy`, `samplingDefinedBy` (AlignFiles.lean), `core_isDefinedBy`; creator and voaf of the core files as `Ax.annot`/`Ax.decl` in Core.lean | full | Metadata, no logical content; `core_isDefinedBy` finds one inconsistent triple (observation 18) |
| 4.x | Labels, comments, definitions, examples (annotation text) | `Ax.annot` axioms (Core.lean, AlignFiles.lean) | full | Every annotation triple of the nine served files is transcribed as an annotation assertion with no logical meaning, which is what the document gives them |
| 4.x | Section prose "should" conditions (4.3.2.3, 4.4.2.3) | `ObservedPropertyOfFeature`, `ActsOnPropertyOfFeature`, `graphI`, `propertyNotOfFeature`, `propertyNotOfFeature_complete`, `observedPropertyOfFeature_of_check` (ExamplesMore.lean) | full | Conditions on interpretations; the data check is proved complete for 4.3.2.3 on the graph reading of the facts |
| 5.1 | System Capabilities: 23 classes (as in the table of contents, 5.1.2.x) | `ssnSystemOnto` | full | 23 classes counted by `system_module_counts` |
| 5.1 | System Capabilities: 8 properties (as in the table of contents) | `ssnSystemOnto` | full | |
| 5.1 | Consequence of the subproperty axioms: a System with an operating range is a FeatureOfInterest | `system_with_range_is_FOI` | full | Proved in Lean; the document does not state it |
| 5.2 | Sample Relations: SampleRelationship, RelationshipNature, relatedSample, natureOfRelationship, specialization of Sample | `samplingOnto`, `sampling_module_counts` | full | |
| 5.2 | Imports of sampling.ttl (SOSA and SKOS) | `sampling_file_imports` | full | The text says it depends on SSN |
| 6.1 | DUL alignment: class, complex class and property rows; served file | `dulClassRows`, `dulComplexRows`, `dulPropertyRows`, `dulRows` (as printed); `dulFileAxioms`, `dulFileImports` (served); `served_dul_errata7`, `served_dul_undeclared` | full | Printed (pre-erratum) rows and the served file (errata 7 applied) both transcribed |
| 6.2 | SSNX alignment: equivalent/sub classes, complex classes, equivalent/sub properties, chains, observes rows; the whole served file (old SSN) | `ssnxRows` (as printed), `ssnxRowsFile` (printed minus one chain), `ssnxFileAxioms`, `ssnxFileImports` (served, 728 entries: every triple of the file, old SSN included), `served_ssnx_vs_printed`, `served_ssnx_simple`, `served_ssnx_regular` | full | Was simplified (rest of old SSN not transcribed); the served file is now transcribed triple by triple |
| 6.3 | O&M alignment, including the file-only `disjointUnion` axioms; utility classes 6.3.3 | `omUtilityDecls`, `omClassRows`, `omPropertyRows`, `omFileOnlyRows`, `omRows`; `omFileAxioms` (served); `served_om_vs_printed`, `served_om_procedure_partition` | full | The served file writes the disjoint union on a blank-node class (observation 17) |
| 6.4 | OBOE alignment | `oboeRows`, `ssn_with_oboe_not_dl`; `oboeFileAxioms` (served), `served_oboe_vs_printed`, `served_ssn_with_oboe_not_dl` | full | Both readings of the printed table kept; the served file follows the sentence |
| 6.5 | PROV-O alignment | `provRows`, `prov_invokedBy_undeclared`; `provFileAxioms` (served), `served_prov_vs_printed`, `served_prov_closed` | full | `sosa:invokedBy` is a stale printed row; not in the served file |
| 6.x | External ontologies DUL, OBOE, PROV-O, ISO sampling, SKOS, OWL-Time, old SSN | `externalOntos`, `timeAxioms` | parameter | Only terms the rows use are assumed declared |
| 6.x | Datatypes and lexical-to-value map (`xsd:dateTime` and others) | `Interp.DV`, `dtype`, `lit` | parameter | |
| 7.1, 7.2 | Location and forecasts (prose, notes) | none | omitted | Advice that points to other vocabularies; no formal content |
| 7.3 | Quantity values: Examples 1, 2, 3; "a sosa:Result would be a qudt:QuantityValue / om:Measure or om:Point" | `ex1`, `ex2`, `ex3`, `quantityBridge`, `ex1_ex2_checks`, `ex3_clean` | full | The "would be" sentence as an optional bridging parameter |
| 7.4 | Examples 4 and 5 (generic vs specific properties); merge forces equalities | `ex4`, `ex5`, `ex4_ex5_merged_equalities` | full | Text claim reproduced |
| 7.5 | Examples 6 and 7 (generic vs specific systems) | `ex6`, `ex7`, `ex6_ex7_merged_equalities` | full | |
| App. B.1 | Example 8 iPhone barometer | `ex8`, `ex8_core_one_informal_violation` | full | |
| App. B.2 | Example 9 Coal Oil Point | `ex9`, `ex9fixed`, `ex9_printed_17_unknown_terms` | full | Printed namespace defect |
| App. B.3 | Example 10 apartment | `ex10`, `ex10_two_unknown_terms` | full | |
| App. B.3 | Example 11 (SOSA-only view) | `ex11`, `fixErrata59`, `ex10_ex11_errata_5_9` | full | Was omitted |
| App. B.4 | Example 12 tree height | `ex12`, `ex12_slash_hash_mismatch` | full | |
| App. B.4 | Example 13 (SOSA-only view) | `ex13`, `ex13_ex15_use_ssn_term` | full | Was omitted; uses `ssn:Property` without the `ssn:` prefix |
| App. B.5 | Examples 14 and 15 seismographs | `ex14`, `ex14_clean`, `ex15`, `ex13_ex15_use_ssn_term` | full | Example 15 was omitted |
| App. B.6 | Example 16 sunspots | `ex16`, `ex16_clean` | full | |
| App. B.7 | Examples 17 and 18 wind sensor | `ex17`, `ex17_clean`, `ex18`, `ex18_ex20_ex22_known` | full | Example 18 was omitted |
| App. B.8 | Examples 19 and 20 ice core | `ex19`, `ex19_clean`, `ex20`, `ex18_ex20_ex22_known` | full | Example 20 was omitted |
| App. B.9 | Examples 21 and 22 DHT22 description | `ex21`, `ex21_clean`, `ex22`, `ex18_ex20_ex22_known` | full | schema.org values are dropped under the same rule as QUDT and geo triples in every example (only SOSA/SSN triples are typed); Example 22 was omitted |
| App. B.10 | Examples 23 and 24 DHT22 deployment; errata entry 2 | `ex23`, `ex23_four_informal_violations`, `ex23fixed`, `ex23_errata2`, `ex24`, `ex24_unknown_hasProperty` | full | Example 24 was omitted |
| App. B.11 | Example 25 IP68 | `ex25`, `ex25_unknown_observes`, `ex25_property_gap` | full | Was simplified only because Example 24 was missing |
| App. B.12 | O&M examples | none | omitted | The examples are a separate RDF file linked from the text, not part of the document |
| Figures 1 to 23 | Diagrams | none | omitted | Pictures of the axioms already transcribed; errata 4 concerns two of them |
| App. C/D | Errata 2, 5, 6, 7, 9 (content-bearing corrections) | `ex23fixed`, `fixErrata59`, `served_ssnx_vs_printed`, `served_dul_errata7` | full | Applied and checked |
| App. C/D | Errata 1, 3, 4, 8, 10; change history | none | omitted | Turtle punctuation, spelling, figures, a QUDT property name (QUDT triples are not transcribed) and a broken link; the change history is narrative |

## Validation

- Compile: every file compiles with zero errors and zero warnings, in dependency order ending with `SosaSsn.lean`; `#print axioms` on all 123 theorems shows only propext, Classical.choice, Quot.sound; no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by` or `extern`. Large checks use `decide +kernel`.
- Data checks cross-checked against the Turtle: restriction rows in HTML (19 MIN, 12 EXACTLY, 70 ONLY) against the files (19 MIN, 12 cardinality, 67 ONLY plus 3 nested); the 80 `subClassOf` of ssn.ttl; counts of axioms by kind (`ssn_axiom_counts`, `sosa_axiom_counts`).
- Served alignment files (completion pass): the five files are transcribed in full (`AlignFiles.lean`, 728 entries for the old-SSN file) and compared row by row with the printed tables (`served_ssnx_vs_printed`, `served_oboe_vs_printed`, `served_prov_vs_printed`, `served_om_vs_printed`, `served_dul_errata7`); imports as served (`served_imports_match_fileLib`); every module closed under its imports (`served_modules_closed`); the old-SSN file is simple-role-clean and regular (`served_ssnx_simple`, `served_ssnx_regular`).
- Consistency (completion pass): a proved decision procedure for one-element models (`Ax.ptB_sound`, `consistent_of_ptB`); SOSA, SSN, System Capabilities, Sample Relations and every served alignment file are consistent (`sosa_consistent` and the following theorems), and every class of the System Capabilities closure is satisfiable (`system_closure_all_classes_satisfiable`).
- Namespaces and annotations: the prefix tables of Sections 4.1, 5.1, 5.2 and 6.x.1 against the translation (`prefix_tables_match`, `ontology_iris_are_namespaces`); `rdfs:isDefinedBy` of every term (`core_isDefinedBy`).
- Soundness of the typing engine: `closureF_sound`, `closureF_entailed`; the property-not-of-feature check is also proved complete (`propertyNotOfFeature_complete`).
- Entailments proved from the axioms: inverse symmetry, `hasSample` inverse functional, observation and procedure through the chain of `usedProcedure`, System-with-range is a FeatureOfInterest, the O&M procedure partition.
- Examples: results in `Examples.lean` and `ExamplesMore.lean`; expected values come from the document's text around each example and the errata.
- External (not Lean): OWL API 5.1.9 OWL 2 DL profile check and HermiT 1.4.6 on merged ontologies (imports stripped), in scratch only. Observations resting on it are marked [external].

## Stated claims not proved

- "Lower level modules ... are logically consistent on their own" (Section 2): now proved in Lean for each module and served alignment file, with the external ontologies as bare names (their own axioms are not included, so consistency together with full DUL, PROV-O or OBOE is not proved). [external] HermiT also found SOSA, SOSA+SSN and SOSA+SSN+System Capabilities consistent with no unsatisfiable classes.
- The document's statement that merging Examples 4 and 5 identifies the individuals: proved only for the pairs found by `forced` (2 pairs), under the printed triples.
- Completeness of the example typing: not claimed except for the property-not-of-feature check.

## Observations

Already in earlier audit means the same defect class was recorded in the earlier audit (`audit/semweb/owl-structural.md`); new means not found there.

1. Quote 6.4.3 (OBOE): `sosa:hasFeatureOfInterest` is the right side of an OBOE property chain; SSN restricts it by `EXACTLY 1`. Choice: both kept as data. Result: non-simple role in a cardinality restriction, so SSN + OBOE alignment is not OWL 2 DL (`ssn_with_oboe_not_dl`, Lean). [external] OWL API reports `UseOfNonSimplePropertyInCardinalityRestriction` three times; HermiT throws. New; possible specification defect. Review (NVOCB-1): confirmed, narrow (Section 6.4 is non-normative); the same holds for the served OBOE file (`served_ssn_with_oboe_not_dl`); the reviewer also found that OBOE core declares `oboe:usesMethod` a data property, so SOSA + OBOE alone has punning violations.
2. Quote 6.2.3 table: first chain `oldssn:hasMeasurementCapability ∘ oldssn:forProperty ⊑ oldssn:observes`. The served file lacks it. With `observes ⊑ forProperty` it makes the hierarchy irregular (`ssnx_text_irregular`, Lean); the file is regular (`ssnx_file_regular`). [external] OWL API reports `UseOfPropertyInChainCausesCycle`. New; possible specification defect (text and file disagree). Review (NVOCB-2): confirmed, narrow; the change log says the chain was removed deliberately, so the table is stale and the file is right (`served_ssnx_regular`).
3. 6.2: `oldssn:sensingMethodUsed ≡ sosa:usedProcedure` with `qualifiedCardinality 1`: non-simple by the text of Section 11.2 (`ssnx_nonsimple_cardinality`, Lean). [external] OWL API does not flag it (the earlier audit records that OWL API treats equivalent properties pairwise). Already in earlier audit as a class of gap; this instance is new. Review (NVOCB-3), correction: the `qualifiedCardinality` row on `sensingMethodUsed` is printed in 6.2.2 only; the served SSNX file has `allValuesFrom` there and no violation (`served_ssnx_simple`); `ssnxRowsFile` was wrongly described as the served file and is now documented as "printed rows minus one chain". The remark that OWL API does not flag the equivalence case was wrong: on a minimal input OWL API, HermiT and JFact all reject it.
4. Section 2 says the DUL alignment imports SSN; the file imports DUL and Sample Relations only (`dul_file_does_not_import_ssn`, Lean: 15 undeclared names). New. Review (NVOCB-4): confirmed, narrow (Section 2 is non-normative). The 15 names counted by `dul_file_does_not_import_ssn` come from the printed rows (13 SSN names and 2 old-SSN names); the served file uses the 13 SSN names only (`served_dul_undeclared`).
5. Section 2 says only one horizontal module depends on SSN, the Sample Relations module; the served file imports SOSA and SKOS only, while System Capabilities imports SSN. New. Review (NVOCB-5): confirmed, no effect.
6. 6.5 table prints `sosa:invokedBy ⊑ prov:wasAssociatedWith`; no such term exists (`prov_invokedBy_undeclared`). New. Review (NVOCB-6): a stale row; the change log renamed `invokedBy` to `madeByActuator`, the same table has the `madeByActuator` row, and the served file has no `invokedBy` (`served_prov_closed`, `served_prov_vs_printed`).
7. 6.4 OBOE: table says `Measurement ⊑ Observation` while the file says equivalent; the table says "equivalent property" for hasValue/usesProtocol/usesMethod while the sentence below and the file say sub-property (the equivalence would make usesProtocol ≡ usesMethod). Both kept in `oboeClassRows`/`oboePropertyRowsTable`/`oboePropertyRowsText`. New. Review (NVOCB-7): confirmed; the served file follows the sentence (`served_oboe_vs_printed`).
8. 6.2.3: `oldssn:hasSurvivalRange ⊑ sosa:hasResult` printed, not in the file; `hasValue ≡ hasResult` and `observationResult ≡ hasResult` still printed as equivalences although errata 6 and 7 say relaxed. New. Review (NVOCB-8): known (errata 6, 7); the errata say "the change is made both in the specification and in the file", but the Recommendation text was last modified 8 December 2017 and still prints the old rows; the served files carry the corrections (`served_ssnx_vs_printed`, `served_dul_errata7`).
9. 6.3 (O&M): the file's `disjointUnion` axioms on `sosa:Procedure`-related utility classes are not in the printed table; 6.3 is not marked non-normative while 6.1, 6.2, 6.4 and 6.5 are. New. Review (NVOCB-9): confirmed, not tested by the reviewer; the consequence (every procedure is exactly one of the three utility classes) is proved on the served file (`served_om_procedure_partition`). See also observation 17.
10. Derived: `Property ⊑ ∀isPropertyOf.FeatureOfInterest` plus `hasOperatingRange ⊑ hasProperty` forces any System with an operating range to be a FeatureOfInterest (`system_with_range_is_FOI`, Lean); the same for survival ranges (errata 7). New. Review: refuted, the entailment is intended (w3c/sdw-sosa-ssn issue 571: the feature of interest of a system capability is the system itself); the doc comment of `system_with_range_is_FOI` now says it is an entailment, not a defect.
11. Terms: "Sub property of Chain" for `sosa:hosts` and `sosa:usedProcedure` reads backwards (the chain is a sub-property of the property). 5.2.1.4 says range `sampling:SampleRelationship`, the file says `sampling:RelationshipNature`. New (editorial). Review (NVOCB-11): confirmed, editorial.
12. Examples: Example 9 uses `http://www.w3.org/ns/sosa#` and `sosa:hasSample <COPR_SL>` (undefined name) (`ex9_printed_17_unknown_terms`); Example 12 mixes `tree/124/height` and `tree/124#height` and `tree/125#height isPropertyOf tree/124` (`ex12_slash_hash_mismatch`); Example 23 `Room145Deployment deployedOnPlatform <Room245/east>` should be Room145 (not in errata, new) and the `hosts` chain then gives `Room245/south hosts PCBBoard1`; Example 21 `NormalOperatingCondition` vs `NormalTemperatureCondition`, `Repeatability` vs `Precision`; Example 25 uses `ssn:observes` (not defined; `sosa:observes` is); the battery observation's property is not a property of its feature (`ex25_property_gap`). Errata items 1 to 10 are already known (syntax errors in Examples 10 to 14 and 23, `actuationMadeBy`, `hasSimplResult`, `numericalValue`). Review (NVOCB-12): confirmed, editorial; the Example 25 `ssn:observes` slip is w3c/sdw-sosa-ssn issue 574 (open), the `sosa:hasProperty` slip (Example 24) issue 81.
13. Section 7.5 text says `ex:Temperature` where `ex:TemperatureSensor` is meant. New (editorial). Review (NVOCB-13): confirmed, editorial.
14. Choices stated: the engine keeps open-world gaps (missing fillers of MIN/EXACTLY) separate from violations; a gap is not an error. Review: refuted, no defect claimed (a modelling choice of the translation).
15. Examples 1 and 2 use the prefix `rdfs:` without declaring it; Examples 13 and 15 use `ssn:Property` in views that declare only `sosa:`; Example 22 ends a statement with `.` before `rdfs:comment`, so the Turtle does not parse. Choice: transcribed with the evident intent (`ex1_ex2_checks`, `ex13_ex15_use_ssn_term`, `ex18_ex20_ex22_known`). Not in the errata. New (editorial).
16. The served DUL alignment file imports `http://www.w3.org/ns/sosa/sampling` (no final slash), while the Sample Relations ontology IRI ends in a slash (`served_dul_sampling_import_iri`, Lean). An OWL tool resolving imports by IRI will not find the module. New; minor file defect.
17. The served O&M alignment file states `owl:disjointUnionOf` on a blank-node class that is equivalent to `sosa:Procedure`; OWL 2 `DisjointUnion` takes a named class, so the triple is outside the OWL 2 DL mapping as written. Choice: read as intended, the blank class is declared and the partition of `sosa:Procedure` follows (`served_om_procedure_partition`, Lean). New; possible file defect (see observation 9).
18. The System Capabilities file gives `ssn-system:qualityOfObservation rdfs:isDefinedBy ssn:`, although the term's IRI is in the systems namespace (5.1.2.32) and every other systems term points to the systems ontology (`core_isDefinedBy`, Lean: this is the only mismatch). New; file slip.
19. The 6.3 table prints `iso19156-sp:SF_Specimen.processingDetails ⊑ sosa:isResultOf`; the served file has `iso19156-sp:PreparationStep.processingDetails ⊑ sosa:isResultOf` instead (`served_om_vs_printed`, Lean). Text and file disagree; which one is meant was not checked against ISO 19156. New; possible specification defect.

## Completion pass (December 2026)

Rows moved to full: 1 (namespaces and IRIs), 2 (module consistency, now proved), 4.1, 4.7, the `rdfs:isDefinedBy`, label and should-condition rows of Section 4, 6.1 to 6.5 (served alignment files transcribed and compared with the printed tables), Examples 11, 13, 15, 18, 20, 22, 24 (plus 1, 2, 3 checked), and Examples 21 and 25.

Rows added: 7.3 (full); Appendix C/D split into the content-bearing errata 2, 5, 6, 7, 9 (full) and errata 1, 3, 4, 8, 10 with the change history (omitted).

Corrections: Example 10 transcription completed (the `qudt:QuantityValue` typing and the two `madeObservation` triples were missing); the 4.7 note (the range of `resultTime` is `xsd:dateTime`); the documentation of `ssnxRowsFile` (it is the printed table minus the first chain, not the served file; the served file is `ssnxFileAxioms`); the documentation of `dul_file_does_not_import_ssn` (15 names from the printed rows, 13 in the served file), `prov_invokedBy_undeclared` (a stale row), `ssnx_nonsimple_cardinality` (printed table only; the served file is clean) and `system_with_range_is_FOI` (an intended entailment). Review notes NVOCB-1 to NVOCB-14 are added to observations 1 to 14; observations 10 and 14 are marked refuted and no theorem claims them as defects. No declaration was renamed or deleted.

What remains: Sections 7.1 and 7.2 (advice prose with no formal content), Appendix B.12 (a separate RDF file not part of the document), the figures (pictures of transcribed axioms) and the editorial errata with the change history stay omitted; the external ontologies and the datatype value spaces stay parameters, because their own axioms are other specifications.

