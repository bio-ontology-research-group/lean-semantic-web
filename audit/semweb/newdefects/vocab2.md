# SOSA/SSN, ORG and DCAT 3: audit of translation observations

Auditor group `vocab2`, ids `NVOCB-1` to `NVOCB-34`. Date of all runs and downloads: 2026-12-10.
Inputs, scripts and raw outputs: `semweb_ext/newdefects/vocab2/` (`run_all.sh` reproduces every run; outputs are in `out/`).
Naming used below: SSN-n, ORG-n, DCAT-n are the observation numbers in `audit/semweb/coverage/sosa-ssn.md` (1 to 14) and `org-dcat.md` (ORG 1 to 8, DCAT 9 to 20).

## Summary

34 observations (14 SOSA/SSN, 8 ORG, 12 DCAT). No observation is CONFIRMED-NORMATIVE: the SOSA/SSN alignments and Section 2 are marked non-normative, the ORG and DCAT RDF files are declared non-normative by their documents, and the remaining defects sit in examples, notes or editorial rows.

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 0 | |
| CONFIRMED-NARROW | 21 | 1-7, 9, 11-13, 15, 16, 21, 23-25, 29-32 |
| KNOWN | 5 | 8, 17, 18, 26, 28 |
| ALREADY AUDITED | 0 | (no earlier audit covers these three vocabularies) |
| REFUTED | 8 | 10, 14, 19, 20, 22, 27, 33, 34 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 2 | 15, 28 |
| DIVERGENT-CONSTRUCTED | 6 | 1, 2, 4, 23, 24, 26 |
| UNIFORM-REPAIR / FOLLOWS-TEXT | 0 | |
| NO-EFFECT | 11 | 3, 5, 6, 8, 10, 16, 17, 18, 21, 27, 30 |
| NOT-TESTED | 4 | 7, 9, 25, 29 |
| not applicable (editorial, or refuted, no Part B) | 11 | 11, 12, 13, 14, 19, 20, 22, 31, 32, 33, 34 |

What matters most, in plain words:

1. **ORG (NVOCB-15).** The served `org.ttl` gives `org:hasUnit` the domain, `org:unitOf` the range and `org:hasRegisteredSite` the domain `org:FormalOrganization`; the ORG document (normative) says `org:Organization` and adds that units "can be large and complex containing other Units" and are not legal entities. With the served file, HermiT, JFact, Whelk, ELK (domain only), OWL-RL and the W3C GLD Working Group's own "inference closure" all type the unit `unit1` of the Working Group's published ORG validation sample as a `org:FormalOrganization`, and the Cabinet Office of ORG Example 1.1 as well; with the document's domains none does. Real consequence on W3C-published data, no inconsistency.
2. **DCAT 3 (NVOCB-28, known, partly fixed).** The document accepts `xsd:double` for `dcat:spatialResolutionInMeters` (6.8.13, change log), but the served RDF file still says `rdfs:range xsd:decimal`, 6.6.5 still says decimal, and DCAT-AP's SHACL shapes require `xsd:decimal`. A JSON-LD plain number becomes `xsd:double`; HermiT and Openllet then report the data inconsistent and pySHACL with the DCAT-AP 3.0.1 shapes reports a violation. Users have reported the JSON-LD side (w3c/dx-dcat#57).
3. **DCAT 3 primary topic (NVOCB-26, known).** The served file still says `foaf:primaryTopic` exactly 1 on `dcat:CatalogRecord` while the document says "at most one". The DCAT maintainers fixed this in the source repository on 2026-11-13 (w3c/dx-dcat PR 502, issue 34) by deleting the restriction, but that version is not yet at `https://www.w3.org/ns/dcat`. The fix does not state "at most one" either, so the document's "functional" is represented in no file.

Also worth knowing: the DCAT 3 Note in 6.4.15 ("use of this property ... entails that the context resource is a member of the class prov:Entity") is false: PROV-O gives `prov:qualifiedInfluence` the domain Activity or Agent or Entity (NVOCB-23). The translator's claim that Example 61 violates the file's domains is wrong (the Lean example is mis-transcribed; NVOCB-27). The translator's claim that OWL API does not flag equivalence with a non-simple property is wrong on a minimal case (NVOCB-3).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NVOCB-1 | SSN 6.4.3 (non-normative) | OBOE chain on `sosa:hasFeatureOfInterest` plus SSN `exactly 1` on it is not OWL 2 DL | CONFIRMED-NARROW | Not reported; persists in the 2023 editor's draft; sdw-sosa-ssn#528 leaves alignments out | DIVERGENT-CONSTRUCTED |
| NVOCB-2 | SSN 6.2.3 (non-normative) | Printed chain `hasMeasurementCapability, forProperty` is absent from the file and irregular with `observes ⊑ forProperty` | CONFIRMED-NARROW | Change log says the chain was removed; SSNX section retired in the editor's draft (#154, #351) | DIVERGENT-CONSTRUCTED (patched input only) |
| NVOCB-3 | SSN 6.2.2 (non-normative) | `sensingMethodUsed ≡ usedProcedure` with `qualifiedCardinality 1` is non-simple | CONFIRMED-NARROW | Not reported | NO-EFFECT |
| NVOCB-4 | SSN 2 (non-normative) | Section 2 says the DUL alignment imports SSN; the file imports DUL and Sample Relations only | CONFIRMED-NARROW | Fixed by redesign in the editor's draft (#357) | DIVERGENT-CONSTRUCTED |
| NVOCB-5 | SSN 2 (non-normative) | "Only one horizontal module depends on SSN" while the file of that module imports SOSA and SKOS only | CONFIRMED-NARROW | Not reported | NO-EFFECT |
| NVOCB-6 | SSN 6.5 (non-normative) | Table row `sosa:invokedBy ⊑ prov:wasAssociatedWith` names a term renamed to `madeByActuator` | CONFIRMED-NARROW | Rename recorded in the change log; absent from the editor's draft | NO-EFFECT |
| NVOCB-7 | SSN 6.4 (non-normative) | OBOE table says subclass and "equivalent property" where file and sentence say equivalent class and sub-property | CONFIRMED-NARROW | Not reported | NOT-TESTED |
| NVOCB-8 | SSN 6.1, 6.2.3 (non-normative) | Rows relaxed by errata 6 and 7 are still printed in the Recommendation; `hasSurvivalRange ⊑ hasResult` printed, not in file | KNOWN | Errata 6, 7 (https://www.w3.org/2017/10/vocab-ssn-errata.html); text last modified 2017-12-08 | NO-EFFECT |
| NVOCB-9 | SSN 6.3 | File has `sosa:Procedure ≡ disjointUnionOf(...)` not in the table; 6.3 lacks the non-normative marker | CONFIRMED-NARROW | Not reported | NOT-TESTED |
| NVOCB-10 | SSN 5.1, 4.6 | A System with `hasOperatingRange` is entailed to be a FeatureOfInterest | REFUTED | Intended: sdw-sosa-ssn#571 states the capability's feature of interest is the system itself | NO-EFFECT |
| NVOCB-11 | SSN 4.9, 5.2 | "Sub property of Chain" reads backwards; 5.2.1.4 range `SampleRelationship` vs `RelationshipNature` | CONFIRMED-NARROW (editorial) | Not reported | n/a |
| NVOCB-12 | SSN App. B | Slips in Examples 9, 12, 21, 23, 25 | CONFIRMED-NARROW (editorial) | Example 25 `ssn:observes` is sdw-sosa-ssn#574 (open); hasProperty slip is #81 | n/a |
| NVOCB-13 | SSN 7.5 | Text says `ex:Temperature` for `ex:TemperatureSensor` | CONFIRMED-NARROW (editorial) | Not reported | n/a |
| NVOCB-14 | SSN, translator's choices | Gaps are kept separate from violations | REFUTED (no defect claimed) | | n/a |
| NVOCB-15 | ORG 5.2.3, 5.4.1 vs file | `hasUnit`, `unitOf`, `hasRegisteredSite` domain/range `FormalOrganization` in file, `Organization` in document | CONFIRMED-NARROW | Not reported (errata page has 4 entries, none on this; no tracker issue found) | WRONG-OR-DIVERGENT-REAL |
| NVOCB-16 | ORG 1.1 (non-normative) | Example 1.1 is not valid Turtle (stray full stop, undeclared prefix) and leaves the post untyped | CONFIRMED-NARROW (editorial) | Not on the errata page | n/a |
| NVOCB-17 | ORG 2.4 | Result of the example has the wrong direction | KNOWN | ORG erratum 4 (accepted) | NO-EFFECT |
| NVOCB-18 | ORG 5.3 | `holds`/`heldBy` sub-property rows | KNOWN | ORG erratum 1 (file already corrected) | NO-EFFECT |
| NVOCB-19 | ORG 2.2 | `org:roleProperty` is an annotation property in the file, a rule in the text | REFUTED | | n/a |
| NVOCB-20 | ORG 5.2 | Reading of "transitive super property of" | REFUTED | | n/a |
| NVOCB-21 | ORG file | Ten disjointness axioms, `hasKey`, equivalence, `org:Head` only in the file | CONFIRMED-NARROW | Not reported | NO-EFFECT |
| NVOCB-22 | ORG 2.2 | No disjointness for `org:Post` | REFUTED | | n/a |
| NVOCB-23 | DCAT 6.4.15, 6.13, 15 | `qualifiedRelation ⊑ prov:qualifiedInfluence` and `Relationship ⊑ prov:EntityInfluence` missing from the file; the Note claiming a `prov:Entity` entailment is false | CONFIRMED-NARROW | Not reported (searched dx-dcat, dxwg) | DIVERGENT-CONSTRUCTED |
| NVOCB-24 | DCAT 6.6.3 | `inSeries` range `DatasetSeries` missing from the file | CONFIRMED-NARROW | Not reported | DIVERGENT-CONSTRUCTED |
| NVOCB-25 | DCAT 6.4.28, 6.15 | `version` range Literal and `startDate`/`endDate` date datatypes missing or weaker in the file | CONFIRMED-NARROW | Not reported | NOT-TESTED |
| NVOCB-26 | DCAT 6.5.5 | `primaryTopic` exactly 1 in the file, "at most one" in the document | KNOWN | w3c/dx-dcat#34 (opened 2024-02-08), fixed in repository by PR 502 on 2026-11-13, not deployed | DIVERGENT-CONSTRUCTED |
| NVOCB-27 | DCAT 6, 6.9, App. C | File adds domains the document "does not specify"; Example 61 violates them | REFUTED (as stated) | w3c/dx-dcat#451 (domains policy) | NO-EFFECT |
| NVOCB-28 | DCAT 6.6.5, 6.8.13 | `spatialResolutionInMeters` range decimal in 6.6.5 and in the file, decimal or double in 6.8.13 | KNOWN | w3c/dx-dcat#57; DCAT-AP#206; change log item for issue 1536 | WRONG-OR-DIVERGENT-REAL |
| NVOCB-29 | DCAT 6.4.31, 6.4.32 | Definition of `first`/`last` does not match Example 38 | CONFIRMED-NARROW | w3c/dx-dcat#73 (closed 2022) | NOT-TESTED |
| NVOCB-30 | DCAT 7 | Inverse table: six inverse properties are not declared in the file | CONFIRMED-NARROW | Not reported | NO-EFFECT |
| NVOCB-31 | DCAT App. C | Example 40 has a comma where a semicolon belongs | CONFIRMED-NARROW (editorial) | Not reported | n/a |
| NVOCB-32 | DCAT 12 | Example 37 lists only the series in the catalogue, against "SHOULD be included in a catalog" | CONFIRMED-NARROW (example) | Not reported | n/a |
| NVOCB-33 | DCAT 11 | Version properties said to have domain `dcat:Resource` | REFUTED | | n/a |
| NVOCB-34 | DCAT errata | The errata page is empty | REFUTED (no claim) | Errata moved to w3c/dx-dcat (#514, closed) | n/a |

## Details

### NVOCB-1: SSN plus the OBOE alignment is not OWL 2 DL
- Source observation: `coverage/sosa-ssn.md`, observation 1.
- Spec text: "The feature of interest is linked to the oboe:Observation that contains a oboe:Measurement, rather than to the oboe:Measurement directly, so a property-chain axiom is required to express the alignment. sosa:hasFeatureOfInterest property-chain axiom [oboe:measurementFor, oboe:ofEntity]" (Section 6.4.3, headed "This section is non-normative", https://www.w3.org/TR/vocab-ssn/). SSN (served `ssn.ttl`) states `sosa:Observation`, `sosa:Actuation` and `sosa:Sampling` subClassOf `owl:cardinality 1` on `sosa:hasFeatureOfInterest`.
- Review: the chain makes `hasFeatureOfInterest` non-simple (OWL 2 Structural Specification, 11.2), and non-simple properties may not occur in cardinality restrictions. The defect needs both files: the OBOE alignment imports only SOSA, and SOSA has no cardinality restriction, so SOSA + OBOE is fine on this point (checked). The section is non-normative and the translator's claim is exact, so the verdict is CONFIRMED-NARROW. Separately the OBOE core ontology that the alignment imports declares `oboe:usesMethod` as a data property while the alignment treats it as an object sub-property of `sosa:usedProcedure`, and the alignment uses `rdfs:member` as an object property: OWL API reports eight further DL violations (illegal punning, reserved vocabulary) even on SOSA + OBOE without SSN.
- Lean: `ssn_with_oboe_not_dl` (violations of simple-role restrictions = exactly `hasFeatureOfInterest`) and `sosa_with_oboe_dl` express this faithfully; they match the tool output.
- Prior knowledge: the 2023 editor's draft (https://github.com/w3c/sdw-sosa-ssn, `ssn/rdf/ontology/alignments/sosa-oboe.ttl`) keeps the same chain and now puts `oboe-core:Observation ⊑ =1 sosa:hasFeatureOfInterest` inside the alignment: the same defect (checked below). Issue #528 (https://github.com/w3c/sdw-sosa-ssn/issues/528, closed 2026-09-30) records that every core module is outside OWL 2 DL and says the alignment modules "are left out" of the check. Issue #151 (update OBOE alignment) is closed without this point. Nothing in w3c/sdw (old repository) or the mailing list found.
- Minimal input: `nvocb1-oboe-data.ttl` (one OBOE measurement of one observation of one entity, consistent); `nvocb1-control-data.ttl` (two features asserted directly, no chain).
- Implementations (input = SOSA + SSN + OBOE alignment + OBOE core + data, imports merged by `merge.py`):

| Tool | Result |
|---|---|
| OWL API 4.5.29 `OWL2DLProfile` | not in profile: 3 x UseOfNonSimplePropertyInCardinalityRestriction on `hasFeatureOfInterest` (plus the OBOE-core punning violations) |
| HermiT 1.4.5.456 | refuses: IllegalArgumentException "Non-simple property ... hasFeatureOfInterest ... appears in the cardinality restriction" |
| JFact 4.0.4 | refuses: ReasonerInternalException "Non simple role used as simple" |
| Openllet 2.6.5 | NullPointerException in `Role.getInverse()` (not isolated; also without the chain, fine on SOSA+SSN+OBOE-core without the alignment) |
| ELK 0.6.0 | runs, consistent, infers the OBOE and SOSA types (ignores the cardinality: outside EL) |
| Whelk (ROBOT 1.9.11) | runs, consistent |
| 2023 editor's draft alignment + core | HermiT refuses with the same message; ELK runs; Openllet consistent |
| Control (SSN only, two distinct features asserted, no chain) | HermiT, JFact, Openllet: inconsistent; ELK, Whelk: consistent (cardinality unsupported) |

- Field evidence: none found (searched sdw-sosa-ssn and sdw issues; no user report of loading SSN with the OBOE alignment).
- Impact class: DIVERGENT-CONSTRUCTED. Who is affected: a user who loads `ssn` and the OBOE alignment together into a DL reasoner (OBOE-based biodiversity data); the DL reasoners HermiT and JFact refuse, the EL reasoners silently drop the cardinality.

### NVOCB-2: SSNX chain printed but absent from the file
- Source observation: sosa-ssn.md, 2.
- Spec text: "oldssn:observes equivalent property sosa:observes property chain axiom ( oldssn:hasMeasurementCapability oldssn:forProperty ) property chain axiom ( oldssn:madeObservation oldssn:observedProperty )" (6.2.3, non-normative). Change log: "Changed ssn:observes to sosa:observes, removed sub-property chain for sosa:observes and defined it as sub-property of ssn:forProperty".
- Review: the served `ssn-ssnx.ttl` has only the `madeObservation, observedProperty` chain. The change log shows the removal of the other chain was deliberate, so the table is stale. With the chain added, `observes ⊑ forProperty` and `hasMeasurementCapability ∘ forProperty ⊑ observes` need `forProperty ≺ observes ≺ forProperty`: not regular. Verdict CONFIRMED-NARROW (non-normative; the file is right).
- Lean: `ssnx_text_irregular`, `ssnx_file_regular`, `ssnx_file_is_text_minus_chain1` express this; tool output agrees.
- Prior knowledge: SSNX section retired in the editor's draft (https://github.com/w3c/sdw-sosa-ssn/issues/154 "Retire SSNX alignment module?", https://github.com/w3c/sdw-sosa-ssn/issues/351, both closed 2024/2025). The old SSN 2011 file is `SRIQ`, not examined.
- Minimal input: `nvocb2-ssnx-chain-patch.ttl` added to the import closure of the served SSNX file (SSNX + System Capabilities + SSN + SOSA + DUL alignment + DUL + Sample Relations).
- Implementations:

| Tool | Served file | With the printed chain added |
|---|---|---|
| OWL API 4.5.29 profile | in DL except one SKOS declaration | UseOfPropertyInChainCausesCycle on `oldssn:forProperty` |
| HermiT 1.4.5.456 | consistent, no unsatisfiable class | accepts, consistent |
| ELK 0.6.0, Whelk | consistent | accept |
| JFact 4.0.4 | fails on DUL `HasKey` (unrelated) | not run further |
| Openllet 2.6.5 | did not finish in 2.5 minutes on the DUL closure | not run |

- Field evidence: none; no served file contains the chain, so no published data is affected.
- Impact class: DIVERGENT-CONSTRUCTED on the patched input only (the profile checker rejects what HermiT accepts); NO-EFFECT on the served files.

### NVOCB-3: `sensingMethodUsed` non-simple in a number restriction
- Source observation: sosa-ssn.md, 3.
- Spec text: row of 6.2.2: `[ a owl:Restriction ; owl:onProperty oldssn:sensingMethodUsed ; owl:qualifiedCardinality "1" ; owl:onClass oldssn:Sensing ]` and 6.2.3 `oldssn:sensingMethodUsed equivalent property sosa:usedProcedure`.
- Review: `sosa:usedProcedure` is the end of three chains, so by 11.2 (equivalence propagates) `sensingMethodUsed` is non-simple. But the served SSNX file contains only `allValuesFrom` on `sensingMethodUsed`; the `qualifiedCardinality` row appears in the document only. The translator's remark that OWL API does not flag the equivalence case is wrong: on a minimal case OWL API reports it and HermiT and JFact refuse. Verdict CONFIRMED-NARROW (document row only, non-normative).
- Lean: `ssnx_nonsimple_cardinality` is computed on `ssnxRowsFile` which includes the qualified restriction as a row, so it describes the document, not the served file; the statement itself is faithful to 11.2.
- Prior knowledge: none found.
- Minimal input: `nvocb3-equiv-nonsimple.ttl` (`P ≡ Q`, `Q` end of a chain, `≤1 P`).
- Implementations: OWL API: UseOfNonSimplePropertyInCardinalityRestriction; HermiT 1.4.5.456: IllegalArgumentException; JFact: "Non simple role used as simple"; ELK: consistent; Openllet: consistent.
- Field evidence: none. Impact class: NO-EFFECT (the row is in no served file).

### NVOCB-4: DUL alignment does not import SSN
- Source observation: sosa-ssn.md, 4.
- Spec text: "For example, the Dolce-UltraLite Alignment Module imports the SSN Ontology which itself imports the SOSA Ontology." (Section 2, non-normative). Served `https://www.w3.org/ns/ssn/dul` has `owl:imports` DUL and `sosa/sampling` only.
- Review: confirmed. Import closure of the file: DUL, Sample Relations, SOSA, SKOS. The alignment's rows use SSN terms (`ssn:Property`, `ssn:System`, `ssn:Deployment`, `ssn:hasProperty`, ...), which are therefore undeclared in the closure. The alignment is reached through the SSNX alignment, which imports System Capabilities and thus SSN, so the common path works. Non-normative section, hence CONFIRMED-NARROW.
- Lean: `dul_file_does_not_import_ssn`: faithful (15 undeclared names, which matches the 16 OWL API violations minus one SKOS declaration).
- Prior knowledge: the editor's draft rebuilt the alignment on SOSA instead of SSN (https://github.com/w3c/sdw-sosa-ssn/issues/357, closed 2025-08-13); its `sosa-dul.ttl` imports `sosa:` and DUL.
- Minimal input: the served files (checksums in `out/served-file-checksums.txt`).
- Implementations: OWL API profile on the import closure of the DUL alignment: 16 DL violations (10 undeclared object properties, 6 undeclared classes, 15 of them SSN terms); with SSN added: 3 (SKOS concept, two old-SSN terms used in the printed DUL row).
- Field evidence: none. Impact class: DIVERGENT-CONSTRUCTED (profile checker output differs between the closure and the document's picture; no reasoner difference).

### NVOCB-5, NVOCB-6, NVOCB-7: one-paragraph notes
- NVOCB-5 (Section 2: "Only one horizontal module that is dependent on the SSN ontology ... the Sample Relations Module"): served `sampling.ttl` imports SOSA and SKOS only and uses no `ssn:` term; the System Capabilities module imports SSN. Real inconsistency between a non-normative sentence and the files; no effect.
- NVOCB-6 (6.5 table row `sosa:invokedBy ⊑ prov:wasAssociatedWith`): the same table also has `sosa:madeByActuator ⊑ prov:wasAssociatedWith`, the served `sosa-prov` file has only `madeByActuator`, and the change log says "Renamed invokes and invokedBy to madeActuation and madeByActuator". A stale duplicate row; the Lean theorem `prov_invokedBy_undeclared` is true but the cause is a stale row. The editor's draft file has no `invokedBy`.
- NVOCB-7 (6.4 OBOE): the table says `oboe:Measurement` subclass of `sosa:Observation` and "equivalent property" for `hasValue`, `usesProtocol`, `usesMethod`, then a sentence says these three are sub-properties; the served file has equivalent class and sub-properties. Following the table's equivalences literally would make `usesProtocol ≡ usesMethod`. Internal inconsistency in a non-normative section; not tested (the file is the sensible reading).

### NVOCB-8: rows relaxed by errata 6 and 7 are still printed
- Source observation: sosa-ssn.md, 8 (and the "pre-erratum" remark of table row 6.1).
- Spec text: errata page: "Note: the change is made both in the specification and in the file containing SSN-SSNX." (errata 6) and "... in the files containing the DUL alignment and SSN-SSNX" (errata 7). Recommendation 6.2.3 still prints `oldssn:hasValue equivalent property sosa:hasResult`, `oldssn:observationResult equivalent property sosa:hasResult`, 6.1.2 still prints `sosa:FeatureOfInterest subclass of owl:unionOf ( dul:Event dul:Object dul:InformationEntity )`, and prints `oldssn:hasSurvivalRange sub-property of sosa:hasResult`.
- Review: the TR was last modified 2017-12-08 (HTTP `Last-Modified`), so the errata's statement about the specification is not true of the served text; the files were corrected (`hasValue` and `observationResult` are sub-properties in the served file). The `hasSurvivalRange ⊑ hasResult` row is in neither errata nor file. Verdict KNOWN (errata 6 and 7 give the corrected axioms), the discrepancy between errata and text is a small new point.
- Lean: rows are kept as printed; faithful.
- Prior knowledge: https://www.w3.org/2017/10/vocab-ssn-errata.html (errata 6, 7, dated 2018-02-26).
- Minimal input: `nvocb8-survivalrange-patch.ttl` added to the SSNX closure.
- Implementations: HermiT, Whelk: consistent, no unsatisfiable class with the extra row (the pre-erratum unsatisfiability described in errata 6 and 7 was not re-created: the `≡` and union rows would have to be restored; not done).
- Field evidence: none. Impact class: NO-EFFECT.

### NVOCB-9: O&M file-only `disjointUnionOf` (not tested)
- Spec text: 6.3.4 gives `OM_Process ≡ Union(sosa:Sensor, sosa-om:ObservationProcedure)` and a similar row for `SF_Process`; the served `sosa-om` file additionally asserts `sosa:Procedure ≡ disjointUnionOf(ActuationProcedure, ObservationProcedure, SamplingProcedure)` and pairwise disjointness of the three utility classes. 6.3 does not carry the "This section is non-normative" marker that 6.1, 6.2, 6.4 and 6.5 carry.
- Review: confirmed against the files. Consequence: a `sosa:Procedure` typed as both an observation and a sampling procedure is inconsistent; any procedure must be one of the three. CONFIRMED-NARROW (file stronger than the table; marker missing). NOT-TESTED: the alignment imports the ISO 19156 OWL files, which do not resolve; no data found that types procedures twice.

### NVOCB-10: System with an operating range is entailed to be a FeatureOfInterest
- Source observation: sosa-ssn.md, 10.
- Spec text: `ssn-system:hasOperatingRange` "Sub property of ssn:hasProperty" (5.1.2.20); `ssn:Property` subclass of `isPropertyOf only FeatureOfInterest` (4.6.2.4).
- Review: the entailment is real (Lean `system_with_range_is_FOI`; all tools below reproduce it) but intended: the editor's draft states that the axiomatization "entails that the feature of interest of the system capability is the system itself" (https://github.com/w3c/sdw-sosa-ssn/issues/571). Nothing in the Recommendation says a System is not a FeatureOfInterest. REFUTED as a defect.
- Minimal input: `nvocb10-system-range.ttl`.
- Implementations: HermiT, JFact, Whelk infer `sosa:FeatureOfInterest` for the thermometer; ELK does not (universal restriction outside EL); Openllet consistent (types not printed: the jgrapht jar is missing for Openllet's classifier).
- Impact class: NO-EFFECT.

### NVOCB-11 to NVOCB-14: editorial one-liners
- NVOCB-11: "Sub property of Chain" for `sosa:hosts` and `sosa:usedProcedure` reads backwards; 5.2.1.4 prints `Range Includes sampling:SampleRelationship` for `natureOfRelationship`, the file has `sampling:RelationshipNature`. Confirmed (file and text read). Not known.
- NVOCB-12: Example 25 `ssn:observes` is already proposed as an erratum (https://github.com/w3c/sdw-sosa-ssn/issues/574, open; the `sosa:hasProperty` slip is #81 and the same issue). The other slips (Example 9 namespace and `COPR_SL`, Example 12 `/` versus `#`, Example 23 `Room245/east`, Example 21 names) were not found in any tracker.
- NVOCB-13: 7.5 `ex:Temperature` for `ex:TemperatureSensor`; not found in any tracker.
- NVOCB-14: states a modelling choice of the translation; no defect claimed.

### NVOCB-15: ORG file has `FormalOrganization` where the document has `Organization`
- Source observation: org-dcat.md, ORG 1.
- Spec text: 5.2.3 "Property: hasUnit ... Domain: org:Organization Range: org:OrganizationalUnit"; "Property: unitOf ... Domain: org:OrganizationalUnit Range: org:Organization"; 5.4.1 "hasRegisteredSite ... Domain: org:Organization"; 5.2.3 for `OrganizationalUnit`: "the unit would not be regarded as a legal entity in its own right ... Units can be large and complex containing other Units" (https://www.w3.org/TR/vocab-org/). The document states that the Turtle and RDF/XML files are "non-normative formats". The served `https://www.w3.org/ns/org` has `rdfs:domain org:FormalOrganization` on `hasUnit` and `hasRegisteredSite` and `rdfs:range org:FormalOrganization` on `unitOf`.
- Review: confirmed in the served file. Consequences with RDFS/OWL semantics: whoever has a unit, is a unit of, or has a registered site is a `FormalOrganization`. That contradicts the document for a unit that contains units, and for the registered site of a unit. The file is non-normative, so CONFIRMED-NARROW; the file is nonetheless what every reasoner and the WG's own validation process load.
- Lean: `docNotInFile_eq`, `ex11_formal_inferred_by_file`: faithful.
- Prior knowledge: ORG errata (https://www.w3.org/2001/sw/wiki/Org_Errata, four entries) has nothing; search in w3c repositories and the web found no report. (A web-search summary suggested a user report in an Amazon Neptune blog; the example notebook was fetched and contains none of the terms, so it is not cited.)
- Minimal input: `nvocb-org1-nested.ttl` (a unit inside a unit, a unit with a registered site, the Cabinet Office typed `org:Organization` as in Example 1.1); `nvocb-org1-gld-validation-sample.ttl` (the Working Group's published sample data of the ORG Validation Suite, https://www.w3.org/2011/gld/wiki/ORG_Validation_Suite.html, non-breaking spaces replaced); `nvocb-org1-docreading.py` builds the document-reading ontology (the three domains/range changed).
- Implementations (types inferred for `unit1` of the sample; "doc" = document-reading ontology):

| Tool | Served file | Document reading |
|---|---|---|
| HermiT 1.4.5.456 | `unit1` is FormalOrganization | not |
| JFact 4.0.4 | yes | not |
| Whelk (ROBOT 1.9.11) | yes | not |
| ELK 0.6.0 | yes (domain); misses the range-based types: it ignores property assertions | not |
| owlrl 7.6.2 (OWL-RL) | yes | not |
| rdflib 7.6.0 running the Validation Suite's own SPARQL UPDATE closure | yes | not |

  Nested units: `comms` (a unit that has a unit) is typed FormalOrganization by HermiT, JFact, Whelk, OWL-RL and the closure; the Cabinet Office, typed only `org:Organization` in Example 1.1, becomes FormalOrganization via `unitOf`. No inconsistency arises (the file has no disjointness between the two classes).
- Field evidence: the sample data above is the WG's own, so the wrong typing occurs on W3C-published data and in the suite's own inference procedure; I found no third-party dataset (reference.data.gov.uk, source of Example 1.1, is not reachable from here) and no user report.
- Impact class: WRONG-OR-DIVERGENT-REAL, with the caveat that the published data is the Working Group's sample and the specification's own example. Who is affected: anyone running RDFS or OWL inference with the served `org.ttl` on organisation charts with units that have units or a registered site.

### NVOCB-16 to NVOCB-22: ORG, shorter notes
- NVOCB-16: Example 1.1 has a full stop after the post label, the undeclared prefix `central-government:` and no `rdf:type org:Post` for the post (inferred from `postIn`). Typo; not on the errata page.
- NVOCB-17: erratum 4 (direction of the 2.4 result) is on https://www.w3.org/2001/sw/wiki/Org_Errata, accepted; text unchanged.
- NVOCB-18: erratum 1 (sub-property rows of `holds`/`heldBy`), accepted; the served file is already corrected.
- NVOCB-19: nothing in the text contradicts the file typing `org:roleProperty` as an annotation property. REFUTED.
- NVOCB-20: the reading "transitive super property" as stated is the plain one. REFUTED.
- NVOCB-21: ten disjointness axioms among the backbone classes, `hasKey` on `org:identifier`, an `OrganizationalCollaboration` equivalence and `org:Head` exist only in the non-normative file. HermiT finds the Working Group's sample consistent with all of them; no data of the field tested. CONFIRMED-NARROW, NO-EFFECT.
- NVOCB-22: the file states no disjointness for `org:Post`, as 2.2 says. REFUTED.

### NVOCB-23: DCAT statements about PROV missing from the file; the Note on `prov:Entity` is false
- Source observation: org-dcat.md, DCAT 9.
- Spec text: "Sub-property of: prov:qualifiedInfluence" (6.4.15); "Sub-class of: prov:EntityInfluence" (6.13); Note in 6.4.15: "Since this property is a sub-property of prov:qualifiedInfluence, use of this property on an individual entails that the context resource is a member of the class prov:Entity" (https://www.w3.org/TR/vocab-dcat-3/). Served `dcat.ttl` has neither statement. Notes are non-normative (the document says so in its conformance paragraph).
- Review: the omission is confirmed. The Note is false even with the missing statements: PROV-O gives `prov:qualifiedInfluence` the domain `unionOf(Activity, Agent, Entity)`, so nothing makes the subject an `prov:Entity` (only `prov:qualifiedAttribution`, with domain `prov:Entity`, does). CONFIRMED-NARROW.
- Lean: `exQualified_ok` last two conjuncts; faithful for the omission; the Lean file adds the statements as `dcatCheckOnt` (a repair, not the served file).
- Prior knowledge: searched w3c/dx-dcat and w3c/dxwg issues for `qualifiedInfluence`, `EntityInfluence`: nothing.
- Minimal input: `nvocb-dcat9-example54.ttl` (qualified relation, Example 54), `nvocb-dcat9-example53.ttl` (qualified attribution, Example 53), `nvocb-dcat9-doc-statements.ttl`, PROV-O 2013 file.
- Implementations: with the served file `dcat:Relationship` has no `prov:` super-class (HermiT); with the two statements added it has `prov:EntityInfluence` and `prov:Influence`. For Example 54 (qualified relation) HermiT, Whelk, ELK infer no `prov:Entity` in either reading; for Example 53 (qualified attribution) HermiT infers `prov:Entity` in both.
- Field evidence: none. Impact class: DIVERGENT-CONSTRUCTED.

### NVOCB-24: `dcat:inSeries` range missing from the file
- Source: DCAT 10. Spec text: "Range: dcat:DatasetSeries" (6.6.3); the served file has no range for `inSeries`.
- Review: confirmed. With the document's range, the object of `inSeries` is typed `DatasetSeries`; with the file it is not. Non-normative file; CONFIRMED-NARROW. Lean: `inSeries_range_document_only`, faithful.
- Minimal input: `nvocb-dcat10-inseries.ttl` + `nvocb-dcat10-doc-statement.ttl`.
- Implementations: untyped `ex:budget`: HermiT and Whelk infer `DatasetSeries` only under the document reading; ELK infers nothing in either (ignores property assertions).
- Prior knowledge: none (issues #173, #159 on the series model are unrelated). Impact class: DIVERGENT-CONSTRUCTED.

### NVOCB-25: `version` range, `startDate`/`endDate` datatypes (not tested)
- Document: range `rdfs:Literal` for `dcat:version` (6.4.28); four date datatypes for `startDate`, `endDate` (6.15.2, 6.15.3). File: no range for `version`; `rdfs:Literal` for the two dates. The file is weaker, so it cannot make valid data inconsistent; the difference only removes entailments. CONFIRMED-NARROW, NOT-TESTED (no divergence conceivable beyond NVOCB-24's pattern).

### NVOCB-26: `foaf:primaryTopic` exactly 1 in the file
- Source: DCAT 12.
- Spec text: "foaf:primaryTopic property is functional: each catalog record can have at most one primary topic, i.e., describes one cataloged resource." (6.5.5, https://www.w3.org/TR/vocab-dcat-3/). Served file (`https://www.w3.org/ns/dcat`, same bytes as `dcat3.ttl`): `dcat:CatalogRecord` subClassOf `owl:cardinality 1` on `foaf:primaryTopic`.
- Review: confirmed. A record without a topic is consistent but entailed to have one; "at most one" is entailed in both. Non-normative file: the document itself lists the RDF as "non-normative formats" and says the HTML is the normative text. Verdict KNOWN, because the maintainers recorded and fixed it.
- Lean: `record_primaryTopic_document_vs_file`: faithful.
- Prior knowledge: https://github.com/w3c/dx-dcat/issues/34 (opened 2024-02-08 "primaryTopic > incoherency in cardinality", closed 2026-11-13); fix in https://github.com/w3c/dx-dcat/pull/502 (merged 2026-11-13) removes the restriction in `TR/rdf/dcat3.ttl` of the repository (gh-pages branch: confirmed by diff against the served file). The served `https://www.w3.org/ns/dcat` and `dcat3.ttl` still carry the restriction on 2026-12-10. The repository fix removes everything, so no file states "at most one"/functional. DCAT-AP 3.0.1's SHACL shapes require `minCount 1` for `foaf:primaryTopic` on the record (https://github.com/SEMICeu/DCAT-AP, `releases/3.0.1/shacl/dcat-ap-SHACL.ttl`), which is the file's reading.
- Minimal input: `nvocb-dcat12-record.ttl` (test class "record without any primary topic"), `nvocb-dcat12-twotopics.ttl`.
- Implementations:

| Tool | Served file: "record without topic" satisfiable? | Repository fix: satisfiable? | Two distinct topics |
|---|---|---|---|
| HermiT 1.4.5.456 | no | yes | served: inconsistent; fix: consistent |
| Openllet 2.6.5 | no | yes | served: inconsistent; fix: consistent |
| ELK 0.6.0, Whelk | yes (exact cardinality not used) | yes | consistent |

- Field evidence: https://github.com/w3c/dx-dcat/issues/34 (user report by the issue author). Impact class: DIVERGENT-CONSTRUCTED. Who is affected: users of the served DCAT 3 file with a DL reasoner on catalogue records whose topic is not given; and, after the repository fix is deployed, anyone relying on the document's "functional".

### NVOCB-27: "file adds domains the document does not specify; Example 61 violates them"
- Source: DCAT 13.
- Spec text: Note in 6.1: "Where possible, properties defined by DCAT do not have specified domains in order to leave the property open for use with any kind of resources." The document itself gives `Domain: dcat:DataService` for `dcat:endpointURL` and `dcat:endpointDescription` (6.9.1, 6.9.2) and `Domain: dcat:Distribution` for `accessURL`, `downloadURL`, `byteSize`, `mediaType`.
- Review: two errors in the observation. (a) The note is hedged ("Where possible") and is a Note; the document gives domains for `endpointURL` and `endpointDescription`, which the file also gives. The residual difference is five properties with a domain in the file and none in the document: `servesDataset`, `compressFormat`, `packageFormat`, `bbox`, `centroid`. (b) Example 61 does not give the dataset `endpointURL` or `servesDataset`: the three services (typed `dcat:DataService`) carry them; the dataset only has a `dcterms:Location` with `dcat:bbox`. The Lean example `exCourts` types the dataset with those two properties and so mis-transcribes the example; `exCourts_violates` is true of that graph only. HermiT on the served file and each of the 46 Turtle-parsable examples of the document: all consistent, no DataService or Distribution type inferred for anything not intended (`out/dcat-examples-hermit-summary.txt`; Example 61: dataset typed `Dataset`, services `DataService`).
- Prior knowledge: domain policy discussed in https://github.com/w3c/dx-dcat/issues/451 (closed 2019).
- Verdict REFUTED as stated; the residual file/document difference is CONFIRMED-NARROW and has no observable effect on the 46 examples. Impact class: NO-EFFECT.

### NVOCB-28: `dcat:spatialResolutionInMeters` is decimal in 6.6.5 and in the file, decimal or double in 6.8.13
- Source: DCAT 14.
- Spec text: 6.6.5 "Range: rdfs:Literal typed as xsd:decimal"; 6.8.13 "Range: xsd:decimal or xsd:double"; change log: "The recommended range of properties 6.6.5 Property: spatial resolution and 6.8.13 Property: spatial resolution has been extended to include xsd:double in addition to xsd:decimal - see Issue #1536." Served file: `rdfs:range xsd:decimal`.
- Review: two normative property tables disagree, the change log says both were extended, and the RDF file did not follow. JSON-LD turns a plain number such as 10.5 into `xsd:double`, which is the reason for the change. In OWL 2 an `xsd:double` literal is not in the value space of `xsd:decimal`, so the file makes such data inconsistent. Verdict KNOWN (the root issue was discussed; the residue was not corrected); the inconsistency between 6.6.5 and 6.8.13 is itself a defect in normative text, but the issue trail shows it was seen, so KNOWN is the weaker choice.
- Lean: `spatialResolution_double`: faithful.
- Prior knowledge: https://github.com/w3c/dx-dcat/issues/57 (JSON-LD incompatibility, closed 2023-07-11; the reporter's requirement was that JSON-LD DCAT-AP data pass the DCAT-AP SHACL check), https://github.com/SEMICeu/DCAT-AP/issues/206 and https://github.com/w3c/dx-dcat/issues/117 (range wording).
- Minimal input: `nvocb-dcat14-double.ttl`, `nvocb-dcat14-decimal-control.ttl`, `nvocb-dcat14-plain-number.jsonld`.
- Implementations:

| Tool | `10.5` as `xsd:double` | `10.5` as `xsd:decimal` |
|---|---|---|
| HermiT 1.4.5.456 | inconsistent | consistent |
| Openllet 2.6.5 | inconsistent | consistent |
| ELK 0.6.0, Whelk | consistent (datatype range not checked) | consistent |
| JFact 4.0.4 | exception "Unreachable situation" on both (the file itself) | same |
| pySHACL 0.40.2 + DCAT-AP 3.0.1 shapes | violation "Value is not Literal with datatype xsd:decimal" | no violation of this shape |
| rdflib 7.6.0 JSON-LD parser | plain JSON number 10.5 becomes `"10.5"^^xsd:double` | |

- Field evidence: https://github.com/w3c/dx-dcat/issues/57 (user report of JSON-LD DCAT-AP failing validation).
- Impact class: WRONG-OR-DIVERGENT-REAL. Who is affected: publishers of JSON-LD DCAT with numeric resolutions, and anyone reasoning over the served file.

### NVOCB-29 to NVOCB-34: shorter notes
- NVOCB-29 (6.4.31, 6.4.32): the definition "The first resource in an ordered collection ..., to which the current resource belongs" reads as a property of a member; Example 38 states `ex:budget dcat:first ex:budget-2018` on the series. Ambiguity with an intended reading from the example. Issue https://github.com/w3c/dx-dcat/issues/73 (closed 2022) shows the wording was found hard. NOT-TESTED.
- NVOCB-30 (7): the served file contains six `owl:inverseOf` statements (`isDistributionOf`, `inCatalog`, `next`, `nextVersion`, `isVersionOf`, `seriesMember`) on properties it never declares; the file as a whole is not in OWL 2 DL (863 OWL API violations, mostly undeclared annotation properties and datatypes of the external vocabularies, `out/nvocb-dcat-served-file-profile.txt`). No reasoner effect observed.
- NVOCB-31: the dataset-series example (Example 40) has `dcterms:issued "2019-01-01"^^xsd:date ,` followed by `dcterms:modified`: a comma for a semicolon; rdflib rejects the block. Not in the issue tracker.
- NVOCB-32: Example 37 puts only the series in the catalogue; 6.4 says "The instances of this class SHOULD be included in a catalog". An example against a SHOULD; harmless.
- NVOCB-33: the version properties (6.4.24 to 6.4.28) have no `Domain` row in the document and no `rdfs:domain` in the file, so the claim that they have domain `dcat:Resource` is wrong; versioning of records and distributions is not blocked. REFUTED.
- NVOCB-34: the errata page was empty; errata moved to https://github.com/w3c/dx-dcat/tree/gh-pages/errata (issue 514, closed 2026-11-17). No claim. REFUTED.

## Tools and versions

| Tool | Version | Source |
|---|---|---|
| Java | OpenJDK 21.0.11 | system |
| ROBOT (carries the next five) | 1.9.11 | `$DATA/semweb-audit-scratch/vocabularies/wild/jars/robot.jar` |
| OWL API (profile checker) | 4.5.29 | in ROBOT |
| HermiT | 1.4.5.456 | in ROBOT |
| ELK | 0.6.0 (elk-owlapi) | in ROBOT |
| JFact | 4.0.4 | in ROBOT |
| Whelk | version not recorded in the jar | in ROBOT 1.9.11 |
| Openllet | 2.6.5 (with OWL API 5.1.20, commons-rdf, from the earlier audits' jars) | `vocabularies/wild/jars/openllet-dist-2.6.5.jar` |
| rdflib / owlrl / pySHACL | 7.6.0 / 7.6.2 / 0.40.2 | `$DATA/semweb-audit-scratch/shacl/venv` |

Driver: `semweb_ext/newdefects/vocab2/Tool.java` (loads files, merges, profile check and reasoner calls) and `merge.py` (merges RDF files, drops `owl:imports` and extra ontology headers so each file is loaded together with its schema; loading data and schema as separate ontologies made OWL API read undeclared properties as annotation properties). Exact commands: `run_all.sh`; two items are not in that script: the 46-example HermiT sweep (`dcat-examples-extract0.py`, `dcat-examples-extract.py`, a per-example HermiT run with `merge.py` and `Tool.java`, `dcat-examples-analyse.py`; result in `out/dcat-examples-hermit-summary.txt`) and the Openllet isolation (`nvocb1-iso.py`). Downloaded: served ontologies from `www.w3.org/ns/...` (checksums in `out/served-file-checksums.txt`), the OBOE core ontology and DUL from their import URLs, PROV-O from the earlier audit, the GLD ORG validation sample, the 2023 editor's draft from https://github.com/w3c/sdw-sosa-ssn (gh-pages), the repository DCAT 3 file from https://github.com/w3c/dx-dcat (gh-pages), DCAT-AP 3.0.1 shapes from https://github.com/SEMICeu/DCAT-AP. Served files are byte-identical to the translators' saved copies.

## Not done

- No third-party published data for ORG (reference.data.gov.uk is unreachable from here) and no public DCAT catalogue dump (data.europa.eu, data.gov) was validated; DCAT evidence rests on the 46 examples of the REC, the DCAT-AP shapes and the issue trackers. No public SOSA/SSN observation data was run.
- Openllet did not finish on the DUL import closure within 2.5 minutes (killed) and its type output needs a missing jgrapht jar, so it appears only where `consistent` or satisfiability was enough.
- The pre-erratum DUL/SSNX axioms (errata 6 and 7) were not rebuilt and rerun; the O&M `disjointUnionOf` (NVOCB-9), OBOE table readings (NVOCB-7), `dcat:first` (NVOCB-29) and the date/version ranges (NVOCB-25) were not tested.
- The SHACL 1.2/ORG/DCAT profile guidance and the JSON-LD context files of DCAT were not examined.
- Mailing-list archives (public-gld-comments, public-sdw-comments, public-dxwg-comments) were not searched directly; only GitHub trackers, the ORG errata page and web search.
- The Lean files were not compiled or edited; only the statements were read.
