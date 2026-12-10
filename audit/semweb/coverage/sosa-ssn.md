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

- Inventory: the table of contents lists 94 terms (SOSA/SSN observation, actuation, sampling, feature, result, procedure, platform modules; the System Capabilities module; the Sample Relations module). The table below has 54 rows, one per section or group of terms; terms are grouped, so counts are per row.
- Status of the 54 rows: 37 full, 7 simplified, 2 parameter, 8 omitted.
- Lean: 3227 lines in 11 files (the top-level file included); 74 theorems (6 in the syntax file, 10 in the engine, 22 and 14 in the two check files, 22 on the examples); 16 example data sets transcribed as data (Examples 4 to 10, 12, 14, 16, 17, 19, 21, 23, 25, with Example 9 in two variants).
- The three most important limits:
  1. The engine types the examples with forward chaining over rules whose left side is a named class (all of SOSA and SSN has that form except the property-chain and domain/range axioms, which are handled separately); it is proved sound, not complete, so "no violation" means "none found by the rules".
  2. External ontologies (DUL, OBOE, PROV-O, O&M, ISO sampling, SKOS, OWL-Time, old SSN beyond the rows of the table) and datatypes are parameters: only the terms the specification uses are assumed declared. Consistency of the ontologies (satisfiability) is not proved in Lean; it rests on an external HermiT run.
  3. The old SSN vocabulary file, the figures, the O&M examples of Appendix B.12 and the annotations `rdfs:isDefinedBy`, creator and `voaf` typing are not transcribed.

## Coverage table

Status: full, simplified, parameter, omitted. "Core.lean" etc. are in `Owl2Verify/SemWeb/Full/SosaSsn/`. Counts in the Summary are per term.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction, namespaces, conformance | `Ns`, `Nm` in Syntax.lean | simplified | Namespaces as an enumeration; prose not formalised |
| 2 | Modularisation: SOSA independent | `sosa_imports_nothing`, `sosa_closure_file` | full | Proved on the served file |
| 2 | SSN imports SOSA | `ssn_closure_file` | full | |
| 2 | Vertical modules (SOSA, SSN, System Capabilities) and horizontal modules (Sample Relations, alignments) | `specModules`, `Layer`, `Lib.downwardSpec`, `import_tables_wellformed` | full | Downward-import discipline checked for the document's imports and the files' imports |
| 2 | Imports of the five alignment modules | `fileLib`, `docLib` in Modules.lean | full | Two tables: as the document states, as the files declare |
| 2 | Alignments independent of SOSA and SSN | `core_independent_of_alignments` | full | |
| 2 | "Lower level modules are logically consistent on their own" | none | omitted | Needs a model or a reasoner; see Stated claims |
| 2 | Signature closure of imports | `doc_core_modules_closed`, `file_modules_closed`, `dul_file_does_not_import_ssn`, `dul_doc_undeclared`, `ssnx_doc_missing_system_import`, `prov_invokedBy_undeclared` | full | Findings in Observations |
| 3 | DL label of SOSA (ALI(D)) | `sosa_is_ALID` | full | Computed from the axioms |
| 3 | DL label of SSN (ALRIN(D)) | `ssn_is_ALRIND`, `system_within_ALRIND` | full | |
| 3 | Role restrictions of OWL 2 DL on the modules | `core_modules_role_restrictions` | full | Section 11.2 simple roles and regular hierarchy, own implementation |
| 4.1 | Namespaces and prefix tables | `Ns` | full | |
| 4.2 | Overview: 19 classes, 36 object properties, 2 data properties | `overviewClasses`, `overviewObjectProps`, `overviewDataProps`, `overview_*_match` | full | Two entries commented out in the HTML are left out |
| 4.3 | Observation module: ObservableProperty, Observation, observedProperty, phenomenonTime, Sensor, observes, isObservedBy, madeObservation, madeBySensor, Stimulus, isProxyFor, wasOriginatedBy, detects (13 terms) | `sosaOnto`, `ssnOnto` in Core.lean | full | Declarations, definitions, domain/rangeIncludes, restrictions, inverses, chains; annotation axioms are logically empty |
| 4.4 | Actuation: ActuatableProperty, Actuation, actsOnProperty, isActedOnBy, Actuator, madeActuation, madeByActuator (7 terms) | Core.lean | full | |
| 4.5 | Sampling: Sample, hasSample, isSampleOf, Sampling, Sampler, madeSampling, madeBySampler (7 terms) | Core.lean, `isSampleOf_functional_entails_hasSample_invFunctional` | full | Functionality and inverse functionality proved |
| 4.6 | Feature of interest and property: FeatureOfInterest, hasFeatureOfInterest, isFeatureOfInterestOf, Property, hasProperty, isPropertyOf, forProperty (7 terms) | Core.lean | full | |
| 4.7 | Result: Result, hasResult, isResultOf, hasSimpleResult, resultTime (5 terms) | Core.lean | simplified | The `rdfs:range` of resultTime (a union of datatypes) is kept as a data range; datatypes are parameters |
| 4.8 | Procedure: Procedure, usedProcedure, implements, implementedBy, hasInput, Input, hasOutput, Output (8 terms) | Core.lean, `observation_used_procedure` | full | Chain of usedProcedure proved to apply |
| 4.9 | Platform and System: Platform, hosts, isHostedBy, System, hasSubSystem, Deployment, deployedSystem, hasDeployment, deployedOnPlatform, inDeployment (10 terms) | Core.lean | full | Chains of hosts/usedProcedure kept |
| 4.x | Annotations `rdfs:isDefinedBy`, creator, `voaf:Vocabulary` | none | omitted | Metadata; not logical |
| 4.x | Labels, comments, definitions, examples (annotation text) | `Ax.annot` axioms | simplified | Transcribed as annotation assertions with no logical meaning |
| 4.x | Section prose "should" conditions (4.3.2.3, 4.4.2.3) | `propertyNotOfFeature` | simplified | Checked on examples only |
| 5.1 | System Capabilities: 23 classes (as in the table of contents, 5.1.2.x) | `ssnSystemOnto` | full | 23 classes counted by `system_module_counts` |
| 5.1 | System Capabilities: 8 properties (as in the table of contents) | `ssnSystemOnto` | full | |
| 5.1 | Consequence of the subproperty axioms: a System with an operating range is a FeatureOfInterest | `system_with_range_is_FOI` | full | Proved in Lean; the document does not state it |
| 5.2 | Sample Relations: SampleRelationship, RelationshipNature, relatedSample, natureOfRelationship, specialization of Sample | `samplingOnto`, `sampling_module_counts` | full | |
| 5.2 | Imports of sampling.ttl (SOSA and SKOS) | `sampling_file_imports` | full | The text says it depends on SSN |
| 6.1 | DUL alignment: class, complex class and property rows | `dulClassRows`, `dulComplexRows`, `dulPropertyRows`, `dulRows` | full | Rows as printed (pre-erratum); file rows are relaxed per errata 6 |
| 6.2 | SSNX alignment: equivalent/sub classes, complex classes, equivalent/sub properties, three chains, observes rows | `ssnxRows`, `ssnxRowsFile`, `ssnx_text_irregular`, `ssnx_file_regular` | simplified | Rows from the table; the rest of old SSN (ssn-ssnx.ttl beyond the table) is not transcribed |
| 6.3 | O&M alignment, including the file-only `disjointUnion` axioms | `omClassRows`, `omPropertyRows`, `omFileOnlyRows`, `omRows` | full | |
| 6.4 | OBOE alignment | `oboeRows`, `ssn_with_oboe_not_dl` | full | Both readings (Measurement as sub-class or equivalent; properties as sub or equivalent) are kept |
| 6.5 | PROV-O alignment | `provRows`, `prov_invokedBy_undeclared` | full | `sosa:invokedBy` is printed but declared nowhere |
| 6.x | External ontologies DUL, OBOE, PROV-O, ISO sampling, SKOS, OWL-Time, old SSN | `externalOntos`, `timeAxioms` | parameter | Only terms the rows use are assumed declared |
| 6.x | Datatypes and lexical-to-value map (`xsd:dateTime` and others) | `Interp.DV`, `dtype`, `lit` | parameter | |
| 7.1 to 7.3 | Modelling advice (prose) | none | omitted | Not formalisable |
| 7.4 | Examples 4 and 5 (generic vs specific properties); merge forces equalities | `ex4`, `ex5`, `ex4_ex5_merged_equalities` | full | Text claim reproduced |
| 7.5 | Examples 6 and 7 (generic vs specific systems) | `ex6`, `ex7`, `ex6_ex7_merged_equalities` | full | |
| App. B.1 | Example 8 iPhone barometer | `ex8`, `ex8_core_one_informal_violation` | full | |
| App. B.2 | Example 9 Coal Oil Point | `ex9`, `ex9fixed`, `ex9_printed_17_unknown_terms` | full | Printed namespace defect |
| App. B.3 | Example 10 apartment | `ex10`, `ex10_two_unknown_terms` | full | |
| App. B.3 | Example 11 | none | omitted | No SOSA/SSN triple beyond Example 10 |
| App. B.4 | Example 12 tree height | `ex12`, `ex12_slash_hash_mismatch` | full | |
| App. B.4 | Example 13 | none | omitted | Context only |
| App. B.5 | Example 14 seismographs | `ex14`, `ex14_clean` | full | |
| App. B.6 | Example 16 sunspots | `ex16`, `ex16_clean` | full | Example 15 omitted |
| App. B.7 | Example 17 wind sensor | `ex17`, `ex17_clean` | full | Example 18 omitted |
| App. B.8 | Example 19 ice core | `ex19`, `ex19_clean` | full | Example 20 omitted |
| App. B.9 | Example 21 DHT22 description | `ex21`, `ex21_clean` | simplified | schema.org property values left out |
| App. B.10 | Example 23 DHT22 deployment | `ex23`, `ex23_four_informal_violations` | full | Example 22 omitted |
| App. B.11 | Example 25 IP68 | `ex25`, `ex25_unknown_observes` | simplified | Example 24 omitted |
| App. B.12 | O&M examples | none | omitted | Non-SOSA |
| Figures 1 to 23 | Diagrams | none | omitted | |
| App. C | Change history and errata | none | omitted | Used as input; errata 1 to 10 recorded in Observations |

## Validation

- Compile: every file compiles with zero errors; `#print axioms` on 15 main theorems shows only propext, Classical.choice, Quot.sound (the engine soundness theorems: propext, Quot.sound); no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by` or `extern`. Large checks use `decide +kernel`.
- Data checks cross-checked against the Turtle: restriction rows in HTML (19 MIN, 12 EXACTLY, 70 ONLY) against the files (19 MIN, 12 cardinality, 67 ONLY plus 3 nested); the 80 `subClassOf` of ssn.ttl; counts of axioms by kind (`ssn_axiom_counts`, `sosa_axiom_counts`).
- Soundness of the typing engine: `closureF_sound`, `closureF_entailed` (every derived fact holds in every model of the axioms).
- Entailments proved from the axioms: inverse symmetry, `hasSample` inverse functional, observation and procedure through the chain of `usedProcedure`, System-with-range is a FeatureOfInterest.
- Examples: results in `Examples.lean`.
- External (not Lean): OWL API 5.1.9 OWL 2 DL profile check and HermiT 1.4.6 on merged ontologies (imports stripped), in scratch only. Observations resting on it are marked [external].

## Stated claims not proved

- "Lower level modules ... are logically consistent on their own" (Section 2): not proved in Lean. [external] HermiT found SOSA, SOSA+SSN and SOSA+SSN+System Capabilities consistent with no unsatisfiable classes.
- The document's statement that merging Examples 4 and 5 identifies the individuals: proved only for the pairs found by `forced` (2 pairs), under the printed triples.
- Completeness of the example typing: not claimed.

## Observations

Already in earlier audit means the same defect class was recorded in the earlier audit (`audit/semweb/owl-structural.md`); new means not found there.

1. Quote 6.4.3 (OBOE): `sosa:hasFeatureOfInterest` is the right side of an OBOE property chain; SSN restricts it by `EXACTLY 1`. Choice: both kept as data. Result: non-simple role in a cardinality restriction, so SSN + OBOE alignment is not OWL 2 DL (`ssn_with_oboe_not_dl`, Lean). [external] OWL API reports `UseOfNonSimplePropertyInCardinalityRestriction` three times; HermiT throws. New; possible specification defect.
2. Quote 6.2.3 table: first chain `oldssn:hasMeasurementCapability ∘ oldssn:forProperty ⊑ oldssn:observes`. The served file lacks it. With `observes ⊑ forProperty` it makes the hierarchy irregular (`ssnx_text_irregular`, Lean); the file is regular (`ssnx_file_regular`). [external] OWL API reports `UseOfPropertyInChainCausesCycle`. New; possible specification defect (text and file disagree).
3. 6.2: `oldssn:sensingMethodUsed ≡ sosa:usedProcedure` with `qualifiedCardinality 1`: non-simple by the text of Section 11.2 (`ssnx_nonsimple_cardinality`, Lean). [external] OWL API does not flag it (the earlier audit records that OWL API treats equivalent properties pairwise). Already in earlier audit as a class of gap; this instance is new.
4. Section 2 says the DUL alignment imports SSN; the file imports DUL and Sample Relations only (`dul_file_does_not_import_ssn`, Lean: 15 undeclared names). New.
5. Section 2 says only one horizontal module depends on SSN, the Sample Relations module; the served file imports SOSA and SKOS only, while System Capabilities imports SSN. New.
6. 6.5 table prints `sosa:invokedBy ⊑ prov:wasAssociatedWith`; no such term exists (`prov_invokedBy_undeclared`). New.
7. 6.4 OBOE: table says `Measurement ⊑ Observation` while the file says equivalent; the table says "equivalent property" for hasValue/usesProtocol/usesMethod while the sentence below and the file say sub-property (the equivalence would make usesProtocol ≡ usesMethod). Both kept in `oboeClassRows`/`oboePropertyRowsTable`/`oboePropertyRowsText`. New.
8. 6.2.3: `oldssn:hasSurvivalRange ⊑ sosa:hasResult` printed, not in the file; `hasValue ≡ hasResult` and `observationResult ≡ hasResult` still printed as equivalences although errata 6 and 7 say relaxed. New.
9. 6.3 (O&M): the file's `disjointUnion` axioms on `sosa:Procedure`-related utility classes are not in the printed table; 6.3 is not marked non-normative while 6.1, 6.2, 6.4 and 6.5 are. New.
10. Derived: `Property ⊑ ∀isPropertyOf.FeatureOfInterest` plus `hasOperatingRange ⊑ hasProperty` forces any System with an operating range to be a FeatureOfInterest (`system_with_range_is_FOI`, Lean); the same for survival ranges (errata 7). New.
11. Terms: "Sub property of Chain" for `sosa:hosts` and `sosa:usedProcedure` reads backwards (the chain is a sub-property of the property). 5.2.1.4 says range `sampling:SampleRelationship`, the file says `sampling:RelationshipNature`. New (editorial).
12. Examples: Example 9 uses `http://www.w3.org/ns/sosa#` and `sosa:hasSample <COPR_SL>` (undefined name) (`ex9_printed_17_unknown_terms`); Example 12 mixes `tree/124/height` and `tree/124#height` and `tree/125#height isPropertyOf tree/124` (`ex12_slash_hash_mismatch`); Example 23 `Room145Deployment deployedOnPlatform <Room245/east>` should be Room145 (not in errata, new) and the `hosts` chain then gives `Room245/south hosts PCBBoard1`; Example 21 `NormalOperatingCondition` vs `NormalTemperatureCondition`, `Repeatability` vs `Precision`; Example 25 uses `ssn:observes` (not defined; `sosa:observes` is); the battery observation's property is not a property of its feature (`ex25_property_gap`). Errata items 1 to 10 are already known (syntax errors in Examples 10 to 14 and 23, `actuationMadeBy`, `hasSimplResult`, `numericalValue`).
13. Section 7.5 text says `ex:Temperature` where `ex:TemperatureSensor` is meant. New (editorial).
14. Choices stated: the engine keeps open-world gaps (missing fillers of MIN/EXACTLY) separate from violations; a gap is not an error.
