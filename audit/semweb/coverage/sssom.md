# SSSOM and OBO Graphs: Lean translation coverage

## Documents

- SSSOM specification, development edition ("dev" in the site's version list; the last release is "1.0", whose pages were also saved and compared where the text differs), https://mapping-commons.github.io/sssom/ (redirects to the dev edition): spec-intro, spec-model, spec-formats, spec-formats-tsv, spec-formats-json, spec-formats-rdf, spec-formats-owl, spec-support, spec-support-hashing, chaining-rules, inference, and the guidance pages record-identifiers, mapping-predicates, mapping-justifications, confidence-model. Fetched 11 December 2026. The dev edition is work in progress towards model version 1.1 (draft-like); the saved text of that date is what is translated. Saved under `semweb-audit-scratch/full/sssom/src/dev/` (HTML and text) and `src/v1.0/`.
- SSSOM LinkML schema `sssom_schema.yaml`, branch master, https://raw.githubusercontent.com/mapping-commons/sssom/master/src/sssom_schema/schema/sssom_schema.yaml, fetched 11 December 2026 (1,554 lines), saved as `src/sssom_schema.yaml`. The generated class pages (Mapping, MappingSet, MappingRegistry, MappingSetReference, ExtensionDefinition, Prefix) of the dev site were also saved and compared slot by slot.
- OBO Graphs, https://github.com/geneontology/obographs, raw files of branch master fetched 11 December 2026: README.md, README-owlmapping.md, schema/README.md, schema/obographs-schema.json, schema/subschemas/obographs-graph-schema.json and obographs-meta-schema.json, examples basic, logicalDefinitionTest, equivNodeSetTest, abox, obsoletion_example, nucleus, tree (saved under `src/obographs/`). OBO Graphs has no versioned specification; the README is the specification.
- No other `Owl2Verify/SemWeb/Full/` module is imported and nothing was copied from one.

## Summary

- Rows: 137, of which 9 are informative and 128 normative.
- full: 109; simplified: 12; parameter: 7; omitted: 0; informative: 9.
- Lean: 18 files, 5,066 lines (`Owl2Verify/SemWeb/Full/Sssom.lean` and `Owl2Verify/SemWeb/Full/Sssom/*.lean`).
- 103 theorems and 61 `example` checks; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`.
- Main results: every published SSSOM example and hashing test vector is reproduced (`hash_example`, `hash_tv1`-`hash_tv5`; `foodon_canonical`: the FOODON example is read and written back character for character; `rdf_example`: the RDF example graph); `condense_then_propagate`; `splitPipes_joinPipes` (list escaping round-trips); `chainStep_sound`; `doc_tables_agree` (published class pages = schema); OBO Graphs `edge_roundtrip` and all five transcribed examples.
- Three most important limits:
  1. YAML is not parsed in general: a reference parser for the block/flow subset the examples use (`refYaml`, a parameter `YamlParser`), and the list of forbidden YAML features is checked on a few syntactic marks only.
  2. The OWL meaning of mappings covers only what the OWL/RDF page states (annotation assertion, `SubClassOf(S, P some O)`, property assertion, `EquivalentClasses`, `SubClassOf`) over a small OWL fragment; SKOS predicates have no formal semantics, and whether a predicate is an annotation or object property, and an entity a class or individual, is a parameter.
  3. SSSOM/JSON is "currently unspecified" (only a JSON value type is given); NCName and URI syntax are checked in ASCII-level approximations (not by the XML Namespaces and RFC 3986 grammars); "support" of SSSOM/TSV is read as reading and round-trip writing, proved for the reference implementation on the FOODON example only; the guidance pages (mapping predicates, justifications, record identifiers) are not translated beyond `record_id` uniqueness and the confidence defaults.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| spec-intro | Three normative sections; BCP 14 key words | - | informative | Editorial; each keyword is translated where it occurs. |
| spec-intro, IRI prefixes | Prefix table used in the text | `schemaPrefixes`, `builtinPrefixes`, `schemaIri` | full | |
| spec-model, Overview | Classes `MappingSet`, `Mapping`, `MappingRegistry`, `MappingSetReference`, `ExtensionDefinition`, `Prefix` | `Cls`, `Cls.slots`, `MappingSet`, `Rec`, `Registry`, `ExtDef` | full | Records are slot/value lists typed by `Slot`. |
| schema | Every slot: name, range, multivalued, required, recommended, slot_uri, bounds, key, inlined | `Slot`, `Slot.range`, `multivalued`, `required`, `recommended`, `slotUri`, `bounds`, `isKey`, `inlined` | full | 79 slots incl. `slot_name`, `property`, `type_hint`. |
| schema | Slots of each class, in schema order; `slot_usage` (license required on sets, added_in on sets) | `mappingSlots`, `mappingSetSlots`, `mappingRegistrySlots`, `mappingSetReferenceSlots`, `prefixSlots`, `extensionDefinitionSlots`, `requiredIn`, `addedInClass` | full | |
| schema | Enumerations `sssom_version_enum`, `entity_type_enum`, `predicate_modifier_enum`, `mapping_cardinality_enum` with `meaning` | `Version`, `EntityType`, `PredicateModifier`, `Cardinality`, `EnumName.values`, `EnumName.meaningOf` | full | |
| schema | Types `EntityReference`, `NonRelativeURI`, `ncname`, `uriorcurie`, `uri`, `date`, `double` | `Range`, `atomFits`, `isNonRelativeURI`, `isNCName`, `parseDate`, `parseDec` | simplified | NCName ASCII-only; NonRelativeURI checks only `scheme ":"`; doubles without exponent. |
| schema | `NonRelativeURI` examples (4 valid, 3 invalid) | checks in `Curie` | full | |
| schema | Numeric bounds (confidence etc. 0..1; reviewer_agreement -1..1) | `boundsOk`, `Dec.inRange` | full | |
| schema | `mapping_justification` pattern and `any_of` agree | `justificationPattern`, `justificationAnyOf`, `justification_pattern_eq_anyOf` | full | |
| schema | Six `rules` of `Mapping` (subject/object id or label, NoTermFound, literal types) | `mappingRulesOk`, `literalMappingOk` | full | |
| schema | `predicate_type` must not be `rdfs literal` / `composed entity expression` | `predicateTypeOk`, `forbiddenAsPredicateType` | full | |
| schema | `unique_keys` of `record_id`; "every record ... unique, non-empty value" | `recordIdsOk` | full | |
| schema | `added_in` annotations | `Slot.addedIn`, `EntityType.addedIn`, `Cardinality.addedIn`, `added_in_1_1` | full | |
| schema | Slot `examples:` values | `schemaExamples`, `exampleFits`, `schema_examples_fit` | full | 94 values; 4 do not fit (Observation 4). |
| schema | Descriptions of slots (informal meaning) | - | informative | Prose without checkable content. |
| schema / dev class pages | Slots tables (cardinality, recommended, range) of the six classes | `docTable`, `doc_tables_agree` | full | Agree with the schema (key slot read as required). |
| spec-model, Overview | "mandatory slots" of a mapping | `mandatory_slots`, `MappingOk` | full | Literal mappings use labels instead of ids. |
| spec-model, Identifiers | Identifiers are IRIs, CURIEs expand through `curie_map` | `expandCurie`, `effectivePrefixes`, `curiesResolvableIn` | full | |
| spec-model, Propagatable slots | The two kinds of set slots; list of propagatable slots | `Slot.propagated`, `propagatableSlots`, `prosePropagatable`, `propagatable_prose_vs_schema` | full | Prose 19 vs schema 20 (Observation 1). |
| spec-model, Propagatable slots | A set value MUST be interpreted as if every mapping had it | `effectiveMappings`, `foodon_propagated` | full | |
| spec-model, Propagatable slots | Non-propagatable slots describe the set | `Slot.propagated` | full | |
| spec-model, Propagation | Only if no record has a value; copy and remove | `canPropagate`, `propagateSlot`, `propagate`, `propagateSlot_get`, `propagateSlot_other` | full | |
| spec-model, Condensation | Only if all records share the value and the set has none or the same; set and remove | `canCondense`, `condenseSlot`, `condense`, `condense_then_propagate` | full | Empty set: Observation 15. |
| spec-model, When to perform | SHOULD support; MUST NOT dissociate; parser propagates, writer condenses | `Capabilities.mustOk`, `shouldOk`, `readTsvL`, `writeCanonicalL` | full | |
| spec-model, Predicates | Allowed and common mapping predicates (table) | `statedMeaning` | simplified | Only the OWL predicates have a formal meaning. |
| spec-model, Predicates | Predicate modifier `Not` negates | `PredicateModifier`, `negChain`, `negated_mapping_asserts` | simplified | No formal semantics of negation (Observation 11). |
| spec-model, Literal mappings | `rdfs literal` type, labels instead of ids | `literalMappingOk`, `subjKey` | full | |
| spec-model, Unmapped entities | `sssom:NoTermFound`, placement, SHOULD give source | `noTermFound`, `noTermFoundPlacementOk`, `noTermFoundSourceShould` | full | |
| spec-model, Cardinality | Computing `mapping_cardinality` per scope; Uberon examples | `computeCard`, `cardinalitiesOk`, `uberon_whole_set`, `uberon_by_predicate`, `uberon_by_object_source` | full | |
| spec-model, Cardinality | Unknown names in `cardinality_scope` ignored; NoTermFound gives `n:0`/`0:n`/`0:0` | `sameScope`, `computeCard` | full | |
| spec-model, Defined extensions | `slot_name` (NCName, not a standard slot), `property`, `type_hint`; uniqueness | `ExtDef`, `extDefNameOk`, `extDefsUnique`, `extDefsOk`, `ext_defs_validated` | full | |
| spec-model, Defined extensions | Defaults: property `http://sssom.invalid/` + name, type `xsd:string` | `invalidPrefix`, `extProperty`, `extTypeHint`, `implicitDef` | full | |
| spec-model, Undefined extensions | MAY support; implicit definition | `ReadOpts.undefinedExt`, `undefined_extension_kept` | full | |
| spec-model, Extension values | General restrictions; typed restrictions per `type_hint` | `extValuesOk`, `typeHintCheck`, `typeHintLexOk`, `parseDouble`, `dateTimeLexOk`, `extAtom` | full | At most one value per extension slot; values are atoms (never lists or maps). The MAY checks of the type-hint table on the value as written: integer, floating number (decimal with optional exponent), `true`/`false`, ISO 8601 date, ISO 8601 date and time with time zone; other hints impose nothing (recognising more types is a MAY). Checked on valid and invalid values of each hint. |
| spec-model, Versioning rules | Minor/major compatibility; SHOULD accept older minor | `Version.le`, `shouldAccept`, `compliantAlso` | full | |
| spec-model, sssom_version | Reading (A) MAY reject unknown, (B) absent means 1.0 | `declaredVersion` | full | |
| spec-model, sssom_version | Writing (A) lowest version defining all slots used; (B) MAY omit | `requiredVersion`, `versionDeclOk`, `derived_example`, `tv2_version` | full | |
| spec-model, sssom_version | `sssom_version: 1.0` is self-contradictory | `version_1_0_contradictory` | full | |
| spec-model, Model changes 1.1 | Six changes | `model_changes_1_1` | full | |
| spec-model, Model changes 1.1 | 1.0 sets: SHOULD accept strings in `see_also`, relative URIs | `atomFitsV` | full | |
| MappingRegistry | Registry and references | `Registry`, `registryOk` | full | |
| confidence (schema) | Missing confidence default | `confidenceOrDefault`, `ConfidenceDefaults`, `confidenceOrDefault_defaults` | full | The confidence guide's defaults: a missing `confidence` (of positive and negated mappings), `mapping_set_confidence` or `registry_confidence` is 1.0; checked on a positive record, a `Not` record, a reference, and a stated value. |
| spec-formats | Formats list | `Implementation`, `SupportsTsv`, `refImpl`, `foodon_roundtrip` | simplified | "Implementations MUST support the SSSOM/TSV format": "support" is not defined; read as reading every file as the format specifies (`readTsvL`) and writing every set read as a file that reads back to the same set. The reference implementation's round trip is proved on the FOODON example only. |
| TSV, Structure | Metadata block then mappings block | `splitBlocks`, `readEmbeddedL` | full | |
| TSV, Metadata block | `#` prefix; optional spaces, same number on every line | `metaSpacingOk`, `stripMeta` | simplified | Read as "at least k spaces" (Observation 9). |
| TSV, Metadata block | YAML content; only declared slots of `MappingSet` | `metaFromYaml`, `YamlParser`, `refYaml` | parameter | Reference parser for the subset used. |
| TSV, Multi-valued single value | MAY scalar; parsers SHOULD accept | `scalar_multivalued_accepted` | full | |
| TSV, Forbidden YAML features | Anchors, tags, multi-documents etc. MUST NOT; parsers MAY reject | `yamlForbidden`, `anchor_rejected` | simplified | Syntactic marks only. |
| TSV, Mappings block | Header row, one row per mapping, cells by slot | `readRow`, `readMappings` | full | |
| TSV, Quoting | RFC 4180-style double quotes | `parseTsv`, `quoteCell`, `needsQuote` | full | |
| TSV, Multi-valued slots | `|` separator; `\|` and `\\` escapes | `splitPipes`, `joinPipes`, `splitPipes_joinPipes` | full | |
| TSV, External metadata | Separate YAML file; no `#` lines; naming | `readExternal`, `externalMetaOk`, `recommendedName`, `foodon_external_same` | full | |
| TSV, Encoding | UTF-8, no BOM, LF | `noBom`, `lfOnly`, `toL` | full | |
| TSV, Identifiers | Undeclared non-built-in prefixes MUST be rejected; built-ins MUST NOT be redefined differently | `tsvIdentifiersOk`, `builtinsConsistent`, `undeclared_prefix_rejected` | full | |
| TSV, Non-standard slots | Columns of defined extensions read; invalid definitions ignored | `validExtDefs`, `extDefOf`, `ext_defs_validated` | full | |
| TSV, Compatibility pre-1.0 | `match_type` table; other values MUST be errors | `matchTypeMap`, `legacyRow`, `legacy_logical_not_admitted` | full | Observation 2. |
| TSV, Compatibility pre-1.0 | `match_term_type` table | `matchTermTypeMap`, `legacy_row` | full | |
| TSV, Compatibility pre-1.0 | `semantic_similarity_score` / `_measure` renamed | `legacyRow` | full | |
| TSV, Canonical general | UTF-8, LF, embedded metadata | `writeCanonicalL` | full | |
| TSV, Canonical metadata | No space after `#`; slot order; plain style when possible; curie_map only used prefixes, sorted | `writeMetaLines`, `plainOk`, `dqStyle`, `usedPrefixes` | simplified | Indentation width chosen (2); plain-style test simplified (Observation 13). |
| TSV, Canonical mappings | Column order, sort rows, floats to 3 digits rounding half up | `writeMappingsBlockL`, `ltRow`, `atomText`, `formatFloat` | full | Integral floats written `1` (Observation 7). |
| TSV, Canonical | Condense before writing | `writeCanonicalL` | full | |
| TSV, Examples | FOODON example (embedded and external) | `foodon_reads`, `foodon_valid`, `foodon_canonical` | full | Tabs restored (Observation 10). |
| TSV, Invalid examples | Two illegal blocks | `illegal1_rejected`, `illegal2_rejected` | full | |
| JSON | "currently unspecified" | `Json` | informative | The text states no requirement ("The JSON serialisation format is currently unspecified"); `Json` is only the value type. |
| RDF, RDF formats | Any RDF concrete syntax | `Term`, `Triple` | parameter | Graphs as triple lists; syntax not modelled. |
| RDF, Slots | Predicate is `slot_uri` or `sssom:` + name | `slotPredicate`, `predicates_injective` | full | |
| RDF, Values | EntityReference, NonRelativeURI as IRIs; date; double | `valueTerm`, `doubleLex` | full | |
| RDF, Values | Enumerations: `meaning` IRI else `xsd:string` | `valueTerm` | full | |
| RDF, Values | String-typed slots | `valueTerm` | simplified | Not stated; `xsd:string` chosen (Observation 12). |
| RDF, Values | Slots typed as SSSOM objects | `toRdf`, `extDefTriples` | full | |
| RDF, Multi-valued | One triple per value, no containers | `slotTriples`, `multivalued_one_triple_each` | full | |
| RDF, Extension slots | Property and type hint; Uriorcurie as resource | `extValueTerm` | full | |
| RDF, Mapping object | `owl:Axiom`; `record_id` or blank node | `mappingNode` | full | |
| RDF, MappingSet object | Named by `mapping_set_id`; `sssom:mappings`; no `curie_map` triples | `setNode`, `toRdf` | full | |
| RDF, ExtensionDefinition | Blank node, `sssom:ExtensionDefinition` | `extDefTriples` | full | |
| RDF, Identifiers | For convertible files MUST declare all CURIE-map prefixes, SHOULD write CURIEs | `RdfDoc`, `toRdfDoc`, `RdfDeclaresCurieMap`, `toRdfDoc_declares`, `termText`, `RdfWritesCuries`, `termText_curies` | full | An RDF document is prefix declarations plus the graph; for convertible files the writer declares every CURIE-map prefix, and every IRI a declared prefix covers is written as that CURIE. Checked on the RDF example (`FOODON:00002473`, `KF_FOOD:F001`, expanding back). |
| RDF, Extension definitions | MAY be omitted for RDF-only use; SHOULD be included for convertible files | `toRdf` | full | Always included. |
| RDF, Propagation | Either form allowed; SHOULD use the propagated form for generic RDF applications | `toRdfFor`, `RdfGenericPropagated`, `toRdfFor_generic`; `toRdf`, `rdf_example` | full | The writer for generic RDF applications writes the propagated form; checked: the condensed example set written for generic use gives the page's graph. |
| RDF, Direct triples | MAY inject; SHOULD NOT for literal, negated, NoTermFound | `directTripleAllowed`, `directTriples` | full | |
| RDF, Direct triples | Readers MUST NOT use them | `fromRdf`, `rdf_reader_ignores_direct` | full | |
| RDF, Compatibility | anyURI literals, string enums, blank-node set MAY be accepted | `RdfReadOpts`, `atomOfTerm`, `findSet` | full | |
| RDF, Reading | Building records from a graph | `fromRdf`, `fromRdfFull`, `atomOfTermFull`, `readSlotsFull`, `readExtDefs`, `readExt`, `extAtomOfTerm`, `fromRdfDoc`, `rdf_example_read` | full | The full reader also reads `xsd:double` literals (with exponents), the extension definitions and the extension values of the set and of each mapping, and the CURIE map from the prefix declarations. Checked: the page's graph gives confidences 0.95 and 1.0 and `ext_fooable` true / false; TSV to RDF and back keeps confidences and extension values. |
| RDF, Examples | TSV set and Turtle graph | `rdfExampleTsv`, `rdfExampleGraph`, `rdf_example` | full | One missing type triple (Observation 12). |
| OWL/RDF | Annotation property: `AnnotationAssertion(meta, P, S, O)` | `owlAxiom`, `owl_example_annotation` | full | |
| OWL/RDF | Object property, classes: `SubClassOf(meta, S, P some O)` | `owlAxiomCore`, `owl_example_some` | full | |
| OWL/RDF | Object property, individuals: `ObjectPropertyAssertion` | `owl_example_individuals` | full | |
| OWL/RDF | `owl:equivalentClass`, `rdfs:subClassOf` | `equivalentClass_meaning`, `subClassOf_meaning`, `owl_example_subclass` | full | |
| OWL/RDF | Which case applies | `Kinds`, `predKindOf`, `entKindOf` | parameter | Text does not say (Observation 11). |
| OWL/RDF | Metadata as axiom annotations, one per list value; set metadata as ontology annotations | `metaAnns`, `ontologyAnns` | full | |
| OWL/RDF | OWL semantics of the generated axioms | `Interp`, `Ax.sat` | simplified | Fragment of the Direct Semantics. |
| spec-support | SHOULD support Mapping Sameness Identifier | `MsiStandard`, `Implementation.msi`, `OffersMsi`, `offersMsi_of` | parameter | The Mapping Sameness Identifier of a record (a proposed external standard) is an argument; the SHOULD is the predicate that the implementation offers a function giving exactly that identifier. |
| Hashing, Step 0 | Propagate condensed slots | `tsvHashes` (via `readTsvL`) | full | |
| Hashing, Step 1 | Canonical S-expression: slots, order, exclusions, netstrings | `recordSexp`, `slotSexp`, `netstring`, `sexp_example` | full | |
| Hashing, Step 1 | Multi-valued values sorted; extension slots | `slotSexp`, `extSexp`, `hashExtAtom` | full | Observation 8. |
| Hashing, Step 2 | FNV-1a 64 | `fnv1a64` | full | Constants checked. |
| Hashing, Step 3 | Uppercase base16 | `hashText` | full | Byte order: Observation 5. |
| Hashing, floats | Up to 3 digits, half away from zero; table | `formatFloat`, `Rounding.halfAway`, `rounding_rules_differ` | full | Observation 6. |
| Hashing, Example and test vectors | Example and five vectors | `hash_example`, `hash_tv1`-`hash_tv5` | full | |
| Chaining | Mapping quadruples | `Quad` | full | |
| Chaining, Transitivity | Transitive and non-transitive predicates; T1; T1-EX | `transitivePreds`, `nonTransitivePreds`, `Derives.t1`, `t1_example` | full | |
| Chaining, Role chains | RCE1, RCE2 | `Derives.rce1`, `Derives.rce2` | full | |
| Chaining, Role chains | RCE-N1..N4 left to a reasoner | `ReasonerOnly`, `rceN1_sound`, `rceN2_sound` | full | |
| Chaining, Inverse | RI1-RI5 | `inversePairs`, `Derives.inv` | full | Observation 14. |
| Chaining, Generalisation | RG1, RG2 | `generalisationPairs`, `Derives.gen` | full | Observation 14. |
| Chaining | Executable step and soundness | `chainStep`, `chainStep_sound` | full | |
| Inference, Background | Triples, quadruples, records | `Quad`, `inferredRecord` | full | |
| Inference, Evidence | `semapv:MappingChaining` / `MappingInversion`; `derived_from` | `inferredRecord`, `inference_chain`, `inference_inversion_not_a_rule` | simplified | How quadruple identifiers are made is a parameter. |
| Inference, Negative example | Chaining with a negated mapping | `negChain`, `inference_negative` | simplified | Not a stated rule (Observation 14). |
| Inference, Examples | The record tables | `derivedTsv`, `derived_example` | full | Second table lacks `mapping_set_id` (Observation 16). |
| record-identifiers | Uniqueness scope | `recordIdsOk` | full | |
| record-identifiers | Generation methods (guidance) | - | informative | No normative keywords. |
| mapping-predicates | Guide to choosing predicates | - | informative | No normative keywords. |
| mapping-justifications | Guide to justifications | - | informative | No normative keywords. |
| confidence-model | Guide to confidence | - | informative | No normative keywords. |
| index | Overview and introductory example | - | informative | Introduction; its example table is the TSV example translated in `TsvExamples`. |
| OBO, JSON | JSON values | `J` | full | Numbers kept as text. |
| OBO, schema | `obographs-schema.json` | `ST`, `metaST`, `docST`, `valid` | full | Keywords used: type, properties, items, enum. |
| OBO, schema | Subschemas agree with the main schema | - | informative | The saved README says only that the schema is derived from the object model and which properties Basic OBO Graphs uses; no requirement. The subschemas were compared outside Lean (same content). |
| OBO, schema | No required properties; others allowed | `nothing_required` | full | |
| OBO, README | GraphDocument, graphs | `GraphDocument`, `Graph`, `decDoc` | full | |
| OBO, README | Nodes: id, lbl, type, propertyType, meta | `Node`, `NodeType`, `PropType` | full | |
| OBO, README | Edges sub/pred/obj | `Edge`, `decEdge` | full | |
| OBO, README | Meta: definition, subsets, xrefs, synonyms, comments, basicPropertyValues, version, deprecated | `Meta`, `PV`, `decMeta`, `PVN`, `MetaN`, `decPVN`, `decMetaN`, `decMetaFull`, `decMetaN_forget` | full | Nested `meta` of property values (definition, xrefs, synonyms, basicPropertyValues) is kept by `decMetaN`, which agrees with `decMeta` once nesting is forgotten (`decMetaN_forget`); checked on a synonym with its own comment and xref. |
| OBO, README | equivalentNodesSets | `EquivalentNodesSet`, `equivalent_nodes_example` | full | |
| OBO, README | logicalDefinitionAxioms | `LogicalDefinitionAxiom`, `logical_definition_example` | full | |
| OBO, schema | domainRangeAxioms, propertyChainAxioms | `DomainRangeAxiom`, `PropertyChainAxiom`, `abox_example` | full | |
| OBO, README | JSON-LD context for CURIEs | - | parameter | Identifiers kept as written. |
| OBO, README | Edges = SubClassOf of two forms (and SubPropertyOf) | `edgeAx`, `basic_edges` | full | |
| OBO, owlmapping | Nodes from declarations and labels | `nodeOf`, `fromOwl` | full | |
| OBO, owlmapping | SubClassOf named / some; SubPropertyOf; InverseOf; facts; class assertion | `axEdge`, `edge_roundtrip` | full | |
| OBO, owlmapping | Value restriction; existential class assertion ("UNIMPLEMETED") | `MapOpts.unimplemented` | parameter | Off by default. |
| OBO, owlmapping | Universal restrictions not in edges; `allValuesFromEdges` | `only_not_an_edge`, `onlyEdgeOf` | simplified | Placed as in the schema (Observation 18). |
| OBO, owlmapping | Logical definitions | `ldaOf`, `logical_definition_edges` | full | Placement: Observation 17. |
| OBO, owlmapping | Property chains; domain and range | `chainOf`, `domainOf`, `rangeOf` | full | Grouped per property. |
| OBO, owlmapping | Meta corresponds to annotations / reification; synonyms from OBO scopes | `OboVocab`, `synonymOfObo`, `Ann`, `metaAnns`, `nodeMetaAxioms`, `axiomMetaAxioms` | parameter | Each element of a `meta` object becomes an OWL annotation (xrefs and nested meta as annotations on it); meta of documents, graphs and nodes as annotation assertions, of edges and axioms as axiom annotations (reification). The annotation properties and the SCOPE-to-predicate table of the OBO format specification (5.8) are an argument; checked on the README synonym example (EXACT gives `hasExactSynonym`). |
| OBO, examples | basic, logicalDefinitionTest, equivNodeSetTest, abox, obsoletion; README example | `examples_valid`, `readme_subj`, `basic_edges`, `abox_example`, `obsoletion_example` | full | nucleus.json and tree.json not transcribed. |

## Validation

- Every published SSSOM example used as a check, with the expected values taken from the text: the hashing example and five test vectors (exact hexadecimal hashes and, where printed, S-expressions); the FOODON TSV example (read, embedded = external, valid, canonical form identical to the published text); the two invalid examples; the RDF example (the writer gives the published triples plus one); the four OWL/RDF examples; T1-EX; the inference page's chaining, inversion and negative examples; the Uberon cardinality tables; the seven `NonRelativeURI` examples; the 94 slot examples of the schema; the six published class tables.
- OBO Graphs: five example files transcribed term by term (by a script from the JSON) and checked against the schema, decoder and OWL mapping; the README inline example.
- Every theorem is proved by `decide +kernel` or by tactic proofs; `#print axioms` on 33 main theorems (scratch file outside the repository) shows only `propext`, `Classical.choice`, `Quot.sound`.
- Added checks: the RDF page's graph read back with doubles and extension values, and the TSV example written to RDF and read back; the example's identifiers written as CURIEs with declared prefixes; the condensed example written for generic RDF applications; the confidence guide's defaults; the type-hint table on valid and invalid values; the README-owlmapping synonym example; a synonym with nested `meta`.
- Not checked: nucleus.json and tree.json (size); the 1.0 edition beyond the differences listed in spec-model.

## Stated claims not proved

- "a set compliant with a minor version X.Y is also compliant with any minor version X.Y+n": stated as `compliantAlso` for 1.0/1.1 only.
- RCE-N3, RCE-N4 ("hold true" for properties): no property semantics; RCE-N1, RCE-N2 are proved.
- Hashing rationale: the identifier is stable under re-serialisation; only the vectors are checked.
- That the canonical writer's output reads back to the same set for every set (SSSOM/TSV support); proved on the FOODON example only (`foodon_roundtrip`).
- OBO Graphs: "intended to satisfy 99% of bioinformatics use cases" and the README's comparisons are not formalised.

## Observations

1. spec-model, "Propagatable slots": "For convenience, here is the current list of propagatable slots" lists 19 slots; the schema marks 20 as `propagated: true`, the extra one being `mapping_tool_id` (added in 1.1). Choice: the schema's list. Rating: narrow (ambiguity between prose list and schema).
2. spec-formats-tsv, "`match_type` slot": the value `Logical` converts to `semapv:LogicalMatching`, but the schema's pattern for `mapping_justification` does not admit that term (it has `semapv:LogicalReasoning`), so a converted pre-1.0 file fails validation (`legacy_logical_not_admitted`). Choice: translated as written. Rating: possible defect in normative text.
3. spec-model, "Defined extensions": "Extensions are defined in the `extension_definition` slot of the `MappingSet` object"; the schema slot is `extension_definitions`. Choice: the schema name. Rating: narrow.
4. sssom_schema.yaml, examples of `subject_type`, `object_type` ("owl:Class") and `predicate_type` ("owl:AnnotationProperty", "owl:ObjectProperty") are not permissible values of `entity_type_enum` (those are `owl class` etc.; the CURIEs are their meanings). Choice: values as in the enum. Rating: narrow (schema).
5. spec-support-hashing, Step 3: "Encode the hash computed in step 2 into uppercase hexadecimal" does not say in which byte order the 64-bit value is written; the example and test vectors use little-endian bytes (`hash_example`; big-endian gives "31307805B02F440A", `hash_example_big_endian`). Choice: little-endian, as the vectors. Rating: possible defect in normative text.
6. spec-formats-tsv, canonical mappings block: "rounding up if both neighbours are equidistant", while hashing requires "rounding half away from zero"; the two differ on negative ties (`rounding_rules_differ`: -0.7835 gives -0.783 and -0.784). Choice: each rule where it is stated. Rating: narrow (ambiguity).
7. spec-formats-tsv: "MUST serialise floating point values with up to three digits as needed after the decimal point" does not say how a value with no fractional part is written; the FOODON example writes `1`. Choice: `1`. Rating: narrow.
8. spec-support-hashing, Step 1: "S-expression built in Step 2 above" refers to Step 1; the order of conversion and sorting of multi-valued values and the unit of netstring lengths (octets) are implicit; test vector 5 uses `xsd:float`, whose row in the type table is "unspecified". Choices: convert then sort; octets; float as double. Rating: narrow (editorial, ambiguity).
9. spec-formats-tsv, "Metadata block": "if so, every line MUST have the same number of space characters" cannot hold literally for YAML with indentation (`#  - x` under `# key:`), and the inference page's example uses `# ` and `#   `. Choice: every line has at least the first line's number of spaces, which are removed. Rating: possible defect in normative text.
10. spec-formats-tsv and others, examples: the TSV examples are rendered with runs of spaces, not tabs. Choice: tabs restored. Rating: narrow (example).
11. spec-formats-owl: "SubclassOf(meta, S, P some O)" and "EquivalentClass(meta, S, O)" are not OWL functional-syntax names (SubClassOf, EquivalentClasses); the page gives no case for `predicate_modifier: Not` (`negated_mapping_asserts`: a negated mapping would be asserted positively) and does not say how to know whether a predicate is an annotation or object property or whether subject and object are classes or individuals. Choices: OWL names; parameters `Kinds`, overridden by the type slots. Rating: possible defect in normative text (negation).
12. spec-formats-rdf, "Representation of slot values" has rules for entity references, URIs, dates, doubles, enumerations and objects, but none for string, ncname or uriorcurie slots, although the example writes `slot_name` as a plain literal; the Turtle example omits the `rdf:type sssom:ExtensionDefinition` triple that "Representation of an ExtensionDefinition object" requires. Choices: `xsd:string` literals; the type triple is written. Rating: narrow (example, ambiguity).
13. spec-formats-tsv, canonical metadata: "MUST serialise scalar values in YAML “plain style” ... whenever possible" leaves open strings such as `1.1` that plain style would read as numbers, and the indentation width is not given. Choice: quote such values; 2 spaces. Rating: narrow (ambiguity).
14. chaining-rules: RG1 "`owl:equivalentTo`" and RG2 "`owl:subClassOf`" are not OWL/RDFS terms (`owl:equivalentClass`, `rdfs:subClassOf`); "This excludes the exact predicates for which inverse rules are redundant" is followed by RI3 for `semapv:crossSpeciesExactMatch`; the rules do not mention negated mappings, which the inference page chains. Choices: names as written; RI3 kept; negative chaining as a separate function. Rating: narrow (editorial, ambiguity).
15. spec-model, "Condensation": with an empty set "all mapping records in the set have the same value" holds vacuously. Choice: no condensation for an empty set. Rating: narrow (ambiguity).
16. inference, examples: the first table uses `derived_from` (added in 1.1) without `sssom_version`, as does hashing test vector 2 with `record_id`, so "MUST be set to the lowest version that defines all the slots effectively used" is not met (`derived_example`, `tv2_version`); the negative example's metadata has no `mapping_set_id`. Choice: translated as published, reported. Rating: narrow (example).
17. OBO Graphs README-owlmapping: "All logical definitions go in a logicalDefinitionAxioms array object, placed immediately under the meta object", but the schema and `logicalDefinitionTest.json` put it under the graph (`logical_definition_example`). Choice: the schema. Rating: narrow (ambiguity between prose and schema).
18. OBO Graphs: the README's examples use edge key "subj", the schema and all example files "sub"; since the schema requires nothing and allows other properties, the README example is valid but its edges have no subject (`readme_subj`). README-owlmapping puts `allValuesFromEdges` at the top level, the schema inside `domainRangeAxioms`; two patterns are marked "STATUS: UNIMPLEMETED". Choices: the schema; the unimplemented patterns behind an option. Rating: narrow (example, schema).
