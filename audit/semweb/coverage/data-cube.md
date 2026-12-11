# The RDF Data Cube Vocabulary: Lean translation coverage

## Documents

* The RDF Data Cube Vocabulary, W3C Recommendation 16 January 2014 (editors Richard Cyganiak and Dave Reynolds), `https://www.w3.org/TR/vocab-data-cube/`, saved as `$DATA/semweb-audit-scratch/full/data-cube/src/cube.html` (text `cube.txt`).
* The published vocabulary file `http://purl.org/linked-data/cube`, fetched as Turtle (`src/cube.ttl`, version "0.2", last modified 2013-07-26).
* Errata page `https://www.w3.org/2011/gld/data-cube-errata` (`src/errata.html`, text `errata.txt`): one erratum, "Typos in document" (editorial, accepted), "three typos as noted in the message"; the message is not on the page.
* Lean: `Owl2Verify/SemWeb/Full/DataCube.lean` and the parts `Owl2Verify/SemWeb/Full/DataCube/{Sparql,Vocab,Normalize,Constraints,Example,Violations,DocExamples,ValidationVocab,ValidationIc,ValidationNorm,ValidationObs}.lean`. The parts do not import any other module of the library (other agents were editing `Owl2Verify/SemWeb/Full/` at the same time), so RDF graphs and the SPARQL fragment are defined locally in `Sparql.lean`.
* There is no earlier audit of this document (`audit/semweb/` has no Data Cube report).
* Scratch material (sources, generator script for the two data tables `docTerms` and `cubeTtl`, test files) is under `$DATA/semweb-audit-scratch/full/data-cube/`; `Vocab.lean` was generated from the saved sources by `gen/gen_vocab.py` and then not edited by hand.

## Summary

* Inventory: 84 items. Full: 60; simplified: 12; parameter: 3; omitted: 9. The omitted items are non-normative text, recommendations with SHOULD and no constraint, the appendices, the errata and one statement of 6.5 that no constraint enforces.
* Lean: 2808 lines in 12 files; 77 theorems (kernel-checked by `decide +kernel`, or proved by induction), 26 build-time `#guard` checks, about 285 definitions, about 70 graph definitions: the document's examples (Appendix C and Examples 1 to 17), six small good cubes, and 26 minimal violating graphs (one or two for each of IC-0 to IC-21). No `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`; the checked theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
* The three most important limits: (1) the SPARQL queries are run by my own evaluator for the fragment the document uses (bag semantics, substitution `NOT EXISTS`, value equality of numbers only), never compared with a real SPARQL engine, and IC-0 depends on a small datatype map that I supply; (2) the large checks (Appendix C with 206 triples, the 265-triple comparison with the published file) are build-time `#guard` evaluations, not kernel proofs, because the kernel runs out of memory on them; only graphs of 20 to 35 triples are proved; (3) the SDMX vocabularies and the code list of Example 14 are external: the declaration of `sdmx-dimension:sex` is my reconstruction from section 8.1, and the RDFS closure is six rules, not the full RDFS entailment.
* Possible new specification defects: Observation 12 (the IC-20 and IC-21 templates check every hierarchical dimension against every parent-child property, so a correct cube with two hierarchies is rejected), Observation 11 (IC-17 uses the select alias `?count` in `HAVING`, which on my reading of SPARQL 1.1 never matches), Observation 16 (an undeclared measure can stand in for a missing declared one in IC-17), Observation 2 (Phase 1 is weaker than the RDFS closure it is declared interchangeable with).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 2, 5.1 to 5.3 | Introduction, audience, SDMX background, cube model and slices in prose | - | omitted | non-normative, no formal content |
| 1.1 | Vocabulary index: the 15 classes | `indexClasses`, `index_classes` | full | equal as a set to the 15 classes of section 12 |
| 1.1 | Vocabulary index: the 21 properties | `indexProperties`, `index_properties` | full | equal as a set to the 21 properties of section 12 |
| 3 | Namespaces `qb`, `skos`, `scovo`, `foaf`, `owl`, `rdf`, `rdfs`, `dct` | `nsQb`, `nsSkos`, `nsScovo`, `nsOwl`, `nsRdf`, `nsRdfs`, `foaf`, `dct`, `qb`, `skos`, ... | full | IRI constructors |
| 3 | Namespaces `void`, `org`, `admingeo`, `interval`, `eg` | `orgNs`, `admingeo`, `interval`, `nsEg` | simplified | `void` unused; the others occur only in non-normative examples |
| 4 | Conformance: an interchange is conformant if the graphs are well-formed or well-formed abbreviated Data Cubes | `wellFormed`, `wellFormedAbbreviated` | full | |
| 4 | Conformance: do not use other vocabularies' terms "instead of ones defined in this vocabulary that could reasonably be used" | - | omitted | judgement, not formalisable |
| 5.4 | The life expectancy table (24 values) | `columns`, `areas`, `appendixC`, `lifeValue`, `table_cells` | full | non-normative data; three cells looked up after normalization |
| 6.1 | Component properties: dimension, attribute, measure as sub-classes of `qb:ComponentProperty` | `docTerms` | full | |
| 6.1 | `qb:concept` optional; values described by `rdfs:range` | `docTerms`, IC-4, IC-5 | full | |
| 6.1 | `qb:codeList` value may be `skos:ConceptScheme`, `skos:Collection` or `qb:HierarchicalCodeList` | `graphRange`, `codeList_entry` | full | the `owl:unionOf` range |
| 6.2 | SDMX content-oriented guidelines (`sdmx-concept`, `sdmx-code`, `sdmx-dimension`, `sdmx-attribute`, `sdmx-measure`) | `sdmxDimension` ..., `sexDeclaration`, `sexCodeList` | parameter | external, explicitly not part of the specification; used as IRIs; the declaration of `sdmx-dimension:sex` is my reconstruction |
| 6.3 | Examples 1 to 3 (dimensions and measure) | `ex1to3` | full | non-normative |
| 6.4 | Data structure definition and component specification | `docTerms`, `componentsOf`, `dimensionsOf`, `measuresOf`, `attributesOf` | full | |
| 6.4 | `qb:componentRequired` only on attributes, default optional | IC-6, IC-13 | full | |
| 6.4 | `qb:order` (integers, no semantics) | `docTerms` | full | no semantics to translate |
| 6.4 | Attachment levels (`qb:componentAttachment`, subclasses of `qb:Attachable`) | `p2_dataset`, `p2_slice`, `slice_attribute_pushed_down` | simplified | the text allows `qb:DataSet`, `qb:Slice`, `qb:Observation` and `qb:MeasureProperty`; the algorithm handles two (Observation 1) |
| 6.4 | Example 4 | `ex4` | full | |
| 6.5 | Multiple measures, multi-measure approach; Examples 5, 6 | IC-14, `ex5_6`, `ex5_6_ok` | full | |
| 6.5 | Measure dimension approach, `qb:measureType`; Examples 7, 8 | IC-15 to IC-17, `usesMeasureDimension`, `ex7`, `ex8`, `ex8Fixed`, `measureDimCube` | full | |
| 6.5 | "the set of allowed measures is assumed to be those measures declared within the DSD" (implicit code list of `qb:measureType`) | `undeclared_measure_passes` | omitted | no check is defined; the translation shows that no constraint enforces it (Observation 16) |
| 6.5 | The two approaches "cannot be mixed within the same data set" | IC-14, IC-16 | simplified | covered only through IC-14 and IC-16; no separate check |
| 7.1 | Data set typed `qb:DataSet`, `qb:structure`, observations typed `qb:Observation`, `qb:dataSet` | IC-1, IC-2, `docTerms` | full | |
| 7.1 | Examples 9 and 10 (normalized and abbreviated) | `ex9`, `ex10`, `ex9_ok`, `ex10_expands_to_ex9` | simplified | the first three observations only; the document elides the rest with "..." |
| 7.2 | Slices: `qb:Slice`, `qb:slice`, `qb:observation`, `qb:sliceStructure`, `qb:SliceKey`, `qb:sliceKey` | `docTerms`, IC-7 to IC-10, IC-18, `sliceKeyDimensions` | full | |
| 7.2 | Slice key components "must be dimensions" | `sliceKeyNonDimensions`, `slice_key_on_measure` | simplified | a check is given, but no numbered constraint exists (Observation 8) |
| 7.2 | Examples 11 to 13 | `ex11_12`, `ex11_12_ok`, `appendixC` | simplified | Example 13 is the structure of Appendix C; Example 12 is encoded with its DSD name corrected (Observation 7) |
| 7.2 | `qb:ObservationGroup` as arbitrary group, `qb:observationGroup` | `docTerms` | full | |
| 8.1 | Coded values, code lists, Examples 14 and 15 | `sexCodeList`, `ex15`, IC-19 | full | |
| 8.2 | Hierarchical code lists SHOULD use `skos:narrower` | - | omitted | recommendation (SHOULD) with no formal content |
| 8.3 | `qb:HierarchicalCodeList`: roots, `qb:parentChildProperty`, inverse form via `owl:inverseOf`; Examples 16 and 17 | `hierarchyNodes`, IC-20, IC-21, `ex16`, `ex17`, `ex16_instances`, `ex17_instances` | full | |
| 8.3 | A hierarchy "must have at least one" root (12.10) | `rootlessHierarchies`, `rootless_hierarchy` | simplified | a check is given, but no numbered constraint exists (Observation 8) |
| 8.3 | Use SKOS where the code list "is already available" (SHOULD) | - | omitted | recommendation |
| 8.4 | Aggregation: no constraints, out of scope | - | omitted | no formal content |
| 9 | Recommended metadata terms (SHOULD) | `recommendedMetadata`, `missingMetadata`, `appendixC_metadata` | simplified | presence check only |
| 9.1, 9.2 | `dct:subject` classification, publisher as `foaf:Agent`, Examples 18 and 19 | `appendixC` (the triples) | omitted | recommendations; no check of the types |
| 10 | Normalized and abbreviated cubes | `isNormalized`, `normalize` | full | normalized read as: the algorithm adds nothing |
| 10.1 | Phase 1, statement 1 to 6 (type and property closure) | `p1_observation`, `p1_dataSet`, `p1_slice`, `p1_dimension`, `p1_measure`, `p1_attribute`, `phase1` | full | one test each: `p1_*_test` |
| 10.1 | Phase 2, three statements (dataset attachments, slice attachments, dimension values on slices) | `p2_dataset`, `p2_slice`, `p2_sliceDimensions`, `phase2`, `normalize` | full | `normalize_mono` (proved), `p2_*` tests |
| 10.1 | "Data Cube processors MAY apply full RDFS closure in place of the update operation" | `rdfsStep`, `rdfsClosure`, `normalizeWith`, `phase1_implied_by_rdfs` | simplified | six RDFS rules (rdfs2, 3, 5, 7, 9, 11) only, not full RDFS closure |
| 10.1 | SPARQL 1.1 Update semantics of `INSERT ... WHERE` and `;` | `Update`, `Update.apply`, `applyUpdates` | simplified | own evaluator for the fragment used; no other forms |
| 11 | Well-formed Data Cube; well-formed abbreviated Data Cube | `hasDataSet`, `wellFormed`, `wellFormedAbbreviated` | full | |
| 11.1 | "ASK ... returns true if that graph contains one or more Data Cube instances which violate the constraint"; prefix bindings | `violated`, `violations`, `ask` | full | |
| 11.1 | IC-0 Datatype consistency (RDF D-entailment with a datatype map) | `DatatypeMap`, `xsdDatatypeMap`, `ic0Violated`, `datatypesCovered` | parameter | the datatype map is a parameter; the supplied map covers `xsd:string`, `boolean`, `integer`, `int`, `decimal`, `date` (date lexical form simplified) |
| 11.1 | IC-1 Unique DataSet | `ic1`, `ic1_violation`, `ic1_violation_two` | full | |
| 11.1 | IC-2 Unique DSD | `ic2`, `ic2_violation`, `ic2_violation_two` | full | |
| 11.1 | IC-3 DSD includes measure | `ic3`, `ic3_violation` | full | |
| 11.1 | IC-4 Dimensions have range | `ic4`, `ic4_violation` | full | prose and query differ (Observation 14) |
| 11.1 | IC-5 Concept dimensions have code lists | `ic5`, `ic5_violation` | full | |
| 11.1 | IC-6 Only attributes may be optional | `ic6`, `ic6_violation` | full | |
| 11.1 | IC-7 Slice keys must be declared | `ic7`, `ic7_violation` | full | |
| 11.1 | IC-8 Slice keys consistent with DSD | `ic8`, `ic8_violation` | full | the typo of the earlier draft is corrected in the text (Appendix B) |
| 11.1 | IC-9 Unique slice structure | `ic9`, `ic9_violation`, `ic9_violation_two` | full | |
| 11.1 | IC-10 Slice dimensions complete | `ic10`, `ic10_violation` | full | |
| 11.1 | IC-11 All dimensions required | `ic11`, `ic11_violation` | full | |
| 11.1 | IC-12 No duplicate observations (sub-select, `MIN`, `BIND`) | `ic12`, `ic12_violation` | full | evaluated, with value equality simplified (Observation 5) |
| 11.1 | IC-13 Required attributes | `ic13`, `ic13_violation` | full | |
| 11.1 | IC-14 All measures present | `ic14`, `ic14_violation` | full | |
| 11.1 | IC-15 Measure dimension consistent | `ic15`, `ic15_violation` | full | |
| 11.1 | IC-16 Single measure on measure dimension observation | `ic16`, `ic16_violation` | full | |
| 11.1 | IC-17 All measures present in measures dimension cube (nested sub-selects, `COUNT`, `HAVING`) | `ic17`, `ic17_violation`, `ic17_strict_reading` | full | `HAVING` sees the alias `?count`; the other reading is a configuration flag (Observation 11) |
| 11.1 | IC-18 Consistent data set links | `ic18`, `ic18_violation` | full | |
| 11.1 | IC-19 Codes from code list (two queries: scheme, collection) | `ic19a`, `ic19b`, `ic19_violation`, `ic19_violation_collection` | full | needs the code list in the graph (Observation 13); `skos:memberList` materialization (SKOS S36) is delegated: not done |
| 11.1 | IC-20 Codes from hierarchy: instantiation query and template | `ic20Instantiation`, `ic20Template`, `ic20_violation` | full | template not tied to the hierarchy (Observation 12) |
| 11.1 | IC-21 Codes from hierarchy (inverse): instantiation query and template | `ic21Instantiation`, `ic21Template`, `ic21_violation` | full | |
| 12.1 | `qb:DataSet` | `docTerms`, `cubeTtl` | full | subclass of `qb:Attachable`, equivalent to `scovo:Dataset` |
| 12.2 | `qb:Observation`, `qb:dataSet`, `qb:observation` | `docTerms`, `cubeTtl` | full | domains, ranges, equivalence `scovo:Item` |
| 12.3 | `qb:ObservationGroup`, `qb:Slice`, `qb:slice`, `qb:observationGroup` | `docTerms`, `cubeTtl` | full | |
| 12.4 | `qb:Attachable`, `qb:ComponentProperty`, `qb:DimensionProperty`, `qb:AttributeProperty`, `qb:MeasureProperty`, `qb:CodedProperty` | `docTerms`, `cubeTtl` | full | |
| 12.5 | `qb:measureType` | `docTerms`, `cubeTtl` | full | |
| 12.6 | `qb:DataStructureDefinition`, `qb:structure`, `qb:component` | `docTerms`, `cubeTtl` | full | |
| 12.7 | `qb:ComponentSpecification`, `qb:ComponentSet`, `qb:componentProperty`, `qb:order`, `qb:componentRequired`, `qb:componentAttachment`, `qb:dimension`, `qb:measure`, `qb:attribute`, `qb:measureDimension` | `docTerms`, `cubeTtl` | full | |
| 12.8 | `qb:SliceKey`, `qb:sliceStructure`, `qb:sliceKey` | `docTerms`, `cubeTtl` | full | |
| 12.9 | `qb:concept`, `qb:codeList` | `docTerms`, `cubeTtl` | full | union range checked by `codeList_entry` |
| 12.10 | `qb:HierarchicalCodeList`, `qb:hierarchyRoot`, `qb:parentChildProperty` | `docTerms`, `cubeTtl` | full | |
| 12 | The stated meaning of each term (domain, range, subclass, subproperty, equivalence) as RDFS consequences | `rdfsStep`, `rdfsClosure`, `rdfsClosed` | simplified | six rules; no `owl:` reasoning |
| 12 | The comments (stated meaning in words) of the 36 terms | `DocTerm.comment` of `docTerms` | full | verbatim strings |
| Turtle file | The published vocabulary `http://purl.org/linked-data/cube` (265 triples) | `cubeTtl` | full | generated from the saved file; annotation triples (labels, comments, ontology header) included |
| Turtle file | Comparison of document and file, term by term | `structuralDiffs`, `fileOnly`, `docOnly`, `typedInFile`, `commentDiffs`, `commentDiffsNormalized`, `disjointViolations` | full | results in Validation |
| Appendix A, B, D | Acknowledgements, change history, references | - | omitted | no formal content |
| Appendix C | Complete example Data Cube (206 triples, 24 observations) | `appendixC`, `sexDeclaration`, `sexCodeList`, `runningExample` | full | checked raw, normalized, and without its supporting declarations |
| Errata | One erratum (typos), page `https://www.w3.org/2011/gld/data-cube-errata` | - | omitted | the three typos are described only in a linked message that was not retrievable from the page; no change to a formal item can be derived |
| SPARQL 1.1 | The SPARQL query and update language (delegated) | `Sparql.lean`: `Term`, `GP`, `Ex`, `Sel`, `evalGP`, `evalSel`, `ask`, `Update` | simplified | fragment used by the document only; value equality and aggregation reduced to what the queries need |
| RDF Semantics, SKOS | D-entailment, RDFS entailment, SKOS S36 (delegated) | `DatatypeMap`, `rdfsStep` | parameter | datatype map is a parameter; RDFS rules reduced; S36 not implemented |

## Validation

Kernel-checked theorems (`decide +kernel`, no extra axioms; small graphs, 20 to 35 triples):

* Every one of IC-0 to IC-21 has a minimal violating graph, and exactly that constraint fires: `ic0_violation` ... `ic21_violation` (`ValidationIc`; IC-1, IC-2, IC-9 and IC-19 have a second graph for the second arm or query). The graphs `v0` ... `v21` are the base cube `baseCube` with a few triples added or removed.
* The good cubes are well-formed: `baseCube_wellFormed`, `measureDimCube_wellFormed`, `hierCube_wellFormed`, `hierCubeInv_wellFormed`, `schemeCube_wellFormed`, `collectionCube_wellFormed`.
* Normalization (10.1): one test per Phase 1 statement (`p1_observation_test` ... `p1_attribute_test`), dataset attachment and slice attachment of Phase 2 (`p2_dataset_attachment`, `p2_slice_attachment`, `slice_attribute_pushed_down`), types supplied by Phase 1 (`p1_types_observations`), the abbreviated graph `tiny` violates IC-3 and IC-8 and its normalization violates nothing (`tiny_raw_violations`, `tiny_normalized_violations`), `tiny_wellFormedAbbreviated`, `tiny_not_wellFormed`, `tiny_idempotent`, `tiny_not_normalized`.
* Structure: `normalize_mono` (normalization only adds triples), `mem_add`, `mem_addAll`.
* Examples 16 and 17: the instantiation queries of IC-20 and IC-21 return `spatial:contains` and `spatial:within` (`ex16_instances`, `ex17_instances`), Example 16 has eleven roots.
* Vocabulary: index against section 12 (`index_classes`, `index_properties`, `counts`), `codeList_entry`.
* Observations 11, 12, 8, 14, 16: `ic17_strict_reading`, `ic17_with_aliases`, `twoHierCube_ic20`, `twoHierCube_intended`, `slice_key_on_measure`, `rootless_hierarchy`, `no_dimension_no_duplicates`, `untyped_dsd_ic3`, `ic4_undeclared_dimension`, `undeclared_measure_passes`.

Build-time checks with `#guard` (the compiled evaluator, not a kernel proof; the kernel runs out of memory on these graphs because every IRI comparison unfolds a string):

* The running example, Appendix C (206 triples, 24 observations): as it stands it violates exactly IC-3 and IC-8 (`appendixC_raw`); its normalization violates nothing (`appendixC_normalized`); it is a well-formed abbreviated cube and the datatype map covers its datatypes (`appendixC_wellFormed`); 24 observations and 6 slices (`appendixC_counts`); cells of the table of 5.4 found after normalization (`table_cells`) and not before (`abbreviated_has_no_period_on_obs`); without the declaration of `sdmx-dimension:sex` IC-4 fails (`appendixC_needs_sex_declaration`); code list handling (`appendixC_code_list`); metadata (`appendixC_metadata`).
* Examples 9, 10, 5/6, 8 (verbatim and corrected), 11/12, 16: `ex9_ok`, `ex10_expands_to_ex9`, `ex10_raw`, `ex5_6_ok`, `ex8_verbatim`, `ex8_fixed_ok`, `ex8_without_vocabulary`, `ex11_12_ok`, `ex16_ic4`.
* Document against the published file (265 triples): the structural fields of all 36 entries agree except `owl:equivalentProperty scovo:dataset` on `qb:dataSet` (`doc_vs_file_structure`); the six statements only the file makes (`file_only_statements`); no statement of the document is missing from the file (`doc_statements_in_file`); all terms typed (`typedInFile`); 31 of 36 comments differ textually, 10 beyond case, spacing and punctuation (`comment_differences`).
* Phase 1 is contained in the RDFS closure on `tiny` (`phase1_implied_by_rdfs`) and strictly weaker in general (`phase1_weaker_than_rdfs`); the disjointness statements of the file are not constraints of the document (`disjointness_only_in_file`).

No official test suite exists for the Data Cube vocabulary; no SPARQL engine was available on the machine, so the evaluator was not compared with one.

## Stated claims not proved

* 10.1: "These closure operations are implied by the RDFS semantics of the Data Cube vocabulary": checked on one graph (`phase1_implied_by_rdfs`), not proved; the converse is false (`phase1_weaker_than_rdfs`).
* 5.2: "A set of values for all the dimension components is sufficient to identify a single observation": the intent of IC-12; not a theorem of the model.
* Appendix C: "It passes all the integrity checks": checked (`appendixC_normalized`) at build time, not as a kernel theorem.
* IC-16: "by IC-15 this will be the measure corresponding to its qb:measureType": not proved.
* 11: that the constraints together characterise "well-formed" in any sense beyond their definition: nothing to prove.
* Termination and idempotence of the normalization algorithm: shown on `tiny` only; monotonicity is proved in general (`normalize_mono`).
* No general theorem about the SPARQL evaluator (its agreement with the SPARQL 1.1 algebra) is proved. A general proof that the strict reading makes IC-17 vacuous was attempted and abandoned: the equation lemmas of the mutual structural recursion could not be generated.

## Observations

None of these is in the earlier audit (`audit/semweb/` has no Data Cube report). Numbers are referenced from the Lean docstrings.

1. **Attachment levels.** 6.4: "The classes which can be used as such attachment levels are all subclasses of qb:Attachable." 12.7: "this might be an qb:DataSet, qb:Slice or qb:Observation, or a qb:MeasureProperty." 10: "Specifically they may be attached to a qb:DataSet or qb:Slice." `qb:MeasureProperty` is not a subclass of `qb:Attachable`, and Phase 2 has a rule only for `qb:DataSet` and `qb:Slice`. Choice: the algorithm is transcribed as written; an attachment of `qb:Observation` pushes nothing (`slice_attribute_pushed_down`). The third statement of Phase 2 pushes every dimension value of every slice, whether or not the slice key lists it or the component declares `qb:Slice`.
2. **Phase 1 is weaker than RDFS.** 10.1: "These closure operations are implied by the RDFS semantics ... Data Cube processors MAY apply full RDFS closure in place of the update operation defined here." Appendix B: "Added missing closure rule to infer rdf:type of qb:DataSet from its use in a qb:Observation." The domains of `qb:structure` and `qb:slice` also give `qb:DataSet`, and `qb:sliceStructure` gives `qb:Slice`; Phase 1 does not use them, so the two options are not interchangeable (`phase1_weaker_than_rdfs`: a data set with only `qb:structure` is not typed by Phase 1). Choice: Phase 1 as the default; full RDFS (six rules) as `normalizeWith`.
3. **The file says more than the document.** The file has four `owl:disjointWith` statements between `qb:DimensionProperty`, `qb:AttributeProperty` and `qb:MeasureProperty` and `owl:equivalentProperty scovo:dataset` on `qb:dataSet`; section 12 has neither. 31 of 36 comments differ (for example 12.4 "Abstract super-class of all properties" against the file's "Abstract super-property"; 12.5 "being given by the observation" against "being given by the obsValue (or other primary measure)"; 12.8 "slice key" against "sub-key"; 12.10 adds "Note that a child may have more than one parent."). The disjointness is not checked by any constraint: a property typed as dimension and measure passes IC-0 to IC-21 (`disjointness_only_in_file`). Choice: both kept as data, the difference computed.
4. **IC-0 needs a datatype map.** "using a datatype map containing all the datatypes used within the graph": the map is not specified. Choice: a parameter `DatatypeMap`; inconsistency means an ill-typed literal of a recognised datatype; `datatypesCovered` states the side condition.
5. **IC-12 reading.** "No two qb:Observations in the same qb:DataSet may have the same value for all dimensions." The query compares only dimensions that both observations have, so a data set whose DSD declares no dimension never has duplicates (`no_dimension_no_duplicates`), and `=` is SPARQL value equality (1 and 1.0 are equal values). Choice: evaluated as written.
6. **Example 8.** `sdmx-dimension:refTime "30-07-2010"^^xsd:date` on `eg:obs2b`, while `eg:obs2a` has `"2010-07-30"`: the lexical form is not an `xsd:date` (IC-0), and the two observations are at different points of the cube, so IC-17 fails (`ex8_verbatim`: violations 0 and 17). Choice: both versions encoded (`ex8`, `ex8Fixed`).
7. **Examples 11 to 13.** Example 11 defines `eg:dsd-le-slice1`, Example 12 uses `qb:structure eg:dsd-le-slice2`; in Examples 11 and 13 the comma-separated blank-node list is followed by `;` and another `[ ... ]`, which is not Turtle. Choice: encoded as intended (`ex11_12`).
8. **Requirements without a constraint.** 7.2: slice keys list "the component properties (which must be dimensions)"; 12.10: "A hierarchy may have multiple roots but must have at least one." No IC checks either (`slice_key_on_measure`, `rootless_hierarchy`). Choice: separate checks `sliceKeyNonDimensions`, `rootlessHierarchies`, not part of `wellFormed`.
9. **Well-formed before or after Phase 1.** 11: "A well-formed RDF Data Cube is an a RDF graph describing one or more instances of qb:DataSet for which each of the integrity checks defined here passes." IC-3 and IC-8 look for `qb:componentProperty`, but every example (4, 5, 7, 10, Appendix C) writes `qb:dimension`, `qb:measure`, `qb:attribute`; as they stand they violate IC-3 (and Appendix C also IC-8), and pass after Phase 1 (`tiny_raw_violations`, `appendixC_raw`, `ex10_raw`). The definition applies the constraints to the graph as given. Choice: `wellFormed` on the graph as given; `wellFormedAbbreviated` after normalization.
10. **`qb:measureType` and IC-4.** Phase 1 types `qb:measureType` as `qb:DimensionProperty` when a DSD uses `qb:dimension qb:measureType` (Example 7); IC-4 then needs `rdfs:range` in the graph, which only the vocabulary file supplies. Example 8 without the file's statement violates IC-4 (`ex8_without_vocabulary`). The document does not say the vocabulary must be merged into the graph (it says so only for code lists, IC-19).
11. **IC-17 uses a select alias in `HAVING`.** `HAVING (?count != ?numMeasures)` where `?count` is `(COUNT(?obs2) AS ?count)` of the same select clause. In SPARQL 1.1 section 18.2.4 the select expressions are evaluated after `HAVING`, so on my reading `?count` is unbound there and the filter is an error: the query never returns true (`ic17_strict_reading`, `ic17_strict_example8`). Engines that accept the alias give the intended result (`ic17_with_aliases`). Choice: evaluator flag `Cfg.havingSeesAliases`, default true. Not checked against an engine (none available).
12. **IC-20 and IC-21 templates do not tie `$p` to the hierarchy of the dimension.** The instantiation query returns every IRI parent-child property of every hierarchical code list, and each instance is checked against every hierarchical dimension: `?list qb:hierarchyRoot/<$p>* ?v` with `?list` unrelated to `$p`. A cube with two dimensions coded by hierarchies with different properties, in which every value is reachable from the root of its own hierarchy, fails IC-20 (`twoHierCube_ic20`, `twoHierCube_intended`). Also, a hierarchy whose `qb:parentChildProperty` is a blank node without an IRI `owl:inverseOf` produces no instance, so nothing is checked. Possible specification defect. Choice: transcribed as written.
13. **IC-19 is vacuous without the code list.** "The following integrity check queries must be applied to an RDF graph which contains the definition of the code list": without `?list a skos:ConceptScheme` (or `skos:Collection`) in the graph the patterns match nothing and the constraint passes (`appendixC_code_list`).
14. **IC-4 prose and query.** "Every dimension declared in a qb:DataStructureDefinition must have a declared rdfs:range." The query checks every `?dim a qb:DimensionProperty`, declared in a DSD or not (`ic4_undeclared_dimension`). Choice: the query.
15. **Example 16** declares `eg:geoDimension a qb:DimensionProperty` without `rdfs:range`, which violates IC-4 (`ex16_ic4`); the example is a fragment.
16. **The measures allowed on a measure dimension are not enforced.** 6.5: "the set of allowed measures is assumed to be those measures declared within the DSD." IC-17 counts the observations at a point (`COUNT(?obs2)`) against the number of declared measures, not the declared measures present: an observation for an undeclared measure takes the place of a missing declared one, and the cube passes IC-0 to IC-21 (`undeclared_measure_passes`). Possible specification defect.
