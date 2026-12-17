# Linked Data Modeling Language (LinkML) Specification: Lean translation coverage

## Documents

- "Linked Data Modeling Language: Specification", authors Chris Mungall and Harold Solbrig, community specification of the LinkML project. The preamble says: "This is a draft specification open from comments to all"; Part 1 calls it "a functional draft specification". It carries no version number or date. Site version "latest", https://linkml.io/linkml-model/latest/docs/specification/00preamble/ and the parts linked from it: 01introduction, 02instances, 03schemas, 04derived-schemas, 05validation, 06mapping. Fetched 12 December 2026.
- The pages are rendered from the Markdown sources in the `linkml-model` repository, branch main, `linkml_model/model/docs/specification/*.md` (last commit touching the folder: 21 August 2026). Both the HTML pages and the Markdown files were saved; headings and a sample of distinctive sentences agree between the two. The Markdown is what was translated. A seventh source file, `07codegen.md`, is not linked from the preamble and was not used.
- Saved under `semweb-audit-scratch/full/linkml/src/` (`*.html`, `*.md`, plain-text extracts `*.txt`).
- Delegated documents, also saved there and used only as data: the metamodel `meta.yaml` and the type schema `types.yaml` (main branch, fetched 12 December 2026). These supply the metaslots marked inheritable, which metaslots are inlined, and the URIs of the default types. The SPARQL 1.0 Recommendation (https://www.w3.org/TR/rdf-sparql-query/) supplies the PN_LOCAL productions [95]-[100] that ElementName cites.
- There is no errata page. There is no earlier fragment module or audit report for LinkML (`LeanSemanticWeb/Logic/*.lean`, `defects/logic/*.md`), so nothing is re-stated from an earlier audit. No other `LeanSemanticWeb/Specs/` module is imported, and nothing was copied from one.

## Summary

- Normative items in the inventory: 146 (one row each in the coverage table).
- full: 103; simplified: 16; parameter: 11; omitted: 2; informative: 14.
- Observations: 47, of which 23 are rated possible defects in normative text.
- Lean: 8 files, 3,454 lines. The entry point is `LeanSemanticWeb/Specs/LinkMl.lean`; the parts are `LeanSemanticWeb/Specs/LinkMl/{Instances,Metamodel,Functions,Derivation,Validation,Mapping,Examples}.lean`.
- 50 theorems and 48 `example` checks. There is no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- Schemas are represented as the specification represents them: as Part 2 instances of the metaclass `SchemaDefinition`. Every algorithm of Part 4, the validation procedure of Part 5 and the mappings of Part 6 are total executable functions. Closures and import loading run for a bounded number of rounds ("fuel"), which is the number of schema elements plus 2.
- In ten places the text as written gives results that contradict its own examples or are evidently unintended. For each, the switch `Env.literal` (by tag) selects between the reading as written and the evident intent. Theorems show the specification's examples failing under the reading as written and passing under the intended one.
- The three most important limits:
  1. No concrete syntax is read except the functional instance syntax. YAML and JSON text are not parsed: schemas are written directly as instances, and JSON values are a Lean datatype. The metamodel used for "schema validation" is built from the six normative-subset tables, not from the full `meta.yaml`, so non-normative metaslots such as `description` are not applicable there.
  2. Where the text is defective, the "intended" reading is my reading. The checks of the specification's examples (derived URIs, the DesignatedType example, `Integer^23`) pass only under it.
  3. Delegated items are parameters with simple defaults: the RFC 3987 URI test, the CURIE prefix (NCName) and reference (irelative-ref) tests, regular-expression matching, evaluation of `equals_expression`, ISO date and time syntax, schema retrieval and YAML loading, ontology graphs for `reachable_from`, `SafeCamel`/`SafeSnake`/`Safe`, and `CombinePattern`. The specification does not define when an instance satisfies a class expression (rules, preconditions); a simplified reading is used.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Preamble | Abstract, notes, status, license | - | informative | Editorial. |
| 1 Introduction | Instances are trees; atomic types or objects typed by classes; schemas are themselves instances | `Instance`, `isSchemaInstance` | full | |
| 1 Conventions | RFC 2119 key words | - | informative | Editorial; each MUST/SHOULD is translated where it occurs. |
| 1 BNF | Notation table | - | informative | Notation table: it explains the meta-notation of the grammar and states no requirement. |
| 1 BNF | Meta-production `<NT>List ::= [ <NT> { ',' <NT>List } ]` | `NTList`, `ntlist_allows_empty_element`, `ntlist_allows_trailing_comma`, `parseInstList`, `parseAssignList` | full | The parser follows the rule as written (Observation 1). |
| 1 Outline | Six parts | - | informative | Editorial. |
| 2 Instances | Instance := None, InstanceOfClass, AtomicInstance, CollectionInstance; AtomicInstance := Type, Enum, Reference | `Instance` | full | |
| 2 Names | ClassDefinitionName, TypeDefinitionName, EnumDefinitionName, SlotDefinitionName := ElementName | `String`, `isElementName` | full | |
| 2 Names | ElementName: PN_LOCAL of SPARQL, not a keyword terminal | `pnCharsBase`, `pnCharsU`, `pnChars`, `pnLocalTail`, `pnLocal`, `keywords`, `isElementName` | full | Full Unicode ranges of SPARQL 1.0 [95]-[100]. |
| 2 Names | Names MUST NOT be shared across definition types | `namesNotShared`, `duplicateNames` | full | |
| 2 Objects | InstanceOfClass, Assignment | `Instance.obj` | full | |
| 2 Objects | No SlotDefinitionName twice (key) | `Instance.wf`, `combined_wf` | full | |
| 2 Atomic | InstanceOfType, InstanceOfEnum, InstanceOfReference, PermissibleValue, ObjectReference | `Instance.typ`, `Instance.enum`, `Instance.ref` | full | |
| 2 Atomic values | AtomicValue, QuotedString, StringValue (escapes) | `AtomicValue`, `isStringValue`, `readStrBody`, `escapeStr` | full | |
| 2 Atomic values | NumberValue, FloatingPointValue, Exponent, DecimalValue, IntegerValue | `Num`, `NumKind`, `isFloatingPointValue`, `isFloatBody`, `isExponent`, `isDecimalValue`, `isIntegerValue`, `readNumber` | simplified | The grammar is checked exactly. Values are kept as m × 10^e with their production; a leading `+` and the case of `e`/`f` are not kept. |
| 2 Atomic values | NonNegativeInteger, PositiveInteger, Digits, Digit, NonZero, Zero | `isNonNegativeInteger`, `isPositiveInteger`, `isDigits`, `isDigitC` | full | |
| 2 Atomic values | BooleanValue | `isBooleanValue`, `AtomicValue.bool` | full | |
| 2 Atomic values | Five atomic value examples | examples after `readNumber`, `parseAtomic` | full | |
| 2 Atomic examples | `Integer^23`, `Integer^"ABC"`, `PhoneNumber^"..."`, `Person&"SSN:456"` | examples after `parse` | full | |
| 2 Collections | CollectionInstance; four examples | `Instance.coll`, examples after `parse` | full | The two examples containing `...` are checked only in part (`[Integer^5, None]`). |
| 2 None | `None`; an assignment to None equals its omission | `Instance.none`, `normalize`, example | full | |
| 2 Combined Example | The Person instance | `combinedText`, `combinedExample`, `combined_as_printed_fails`, `combined_fixed_parses`, `combined_render_parse` | full | As printed it does not parse (Observation 3). |
| 2 Identity | Identity table, six rows | `identN`, `identL`, `ident` | full | |
| 2 Identity | ClassDefinition instances: normalize, then match all assignments regardless of order | `normalize`, `identA`, `ident` | simplified | The partner of an assignment is the one with the same slot name (names are keys), plus equal slot-name sets. |
| 2 Identity | Assignment identity conditions | `identA`, `assignmentIdentLiteral` | full | The "either is None" clause is given separately (Observation 5). |
| 2 Accessor | PathComponent, Identifier, Path | `PathComponent`, `Path`, `parsePath`, `parsePathComps` | full | Observations 6, 7. |
| 2 Accessor | Path interpretation, steps 1-2 | `stepPath`, `evalPath` | parameter | Which slot is the identifier of a class is a parameter `idSlot`. |
| 2 Accessor | Four path examples | example after `evalI`, `path_height_unit`, `path_relationships`, `stepPathIndex` | full | Observations 8, 9. |
| 2 | Functional syntax as a whole | `Instance.render`, `parse`, `parseInst`, `parseNamed` | full | |
| 3 Basics | Schemas support parsing, validation, inference | - | informative | Overview. |
| 3 Metamodel | Every schema is an instance of SchemaDefinition; metaclasses and metaslots | `isSchemaInstance`, `MetaClass`, `MetaClass.name` | full | |
| 3 Metamodel | The metamodel (`meta.yaml`), the SpecificationSubset | `metamodel`, `rowSlot`, `rowRange`, `inlinedMetaslots` | simplified | Built from the six normative tables; which metaslots are inlined is taken from `meta.yaml`. |
| 3 YAML representation | YAML is the canonical serialization | - | omitted | YAML is not parsed (limit 1). |
| 3 Analogies | Analogies to other frameworks | - | informative | Informative. |
| 3 SchemaDefinition | Normative metaslots table, 14 rows | `schemaDefinitionRows`, `table_sizes`, `tables_nodup` | full | |
| 3 SchemaDefinition | UML and the two skeleton examples | - | informative | Informative; they consist of `...`. |
| 3 ClassDefinition | Normative metaslots table, 24 rows | `classDefinitionRows` | full | |
| 3 ClassDefinition | Class definitions are instantiable | `MetaClass.instantiable` | full | |
| 3 ClassExpressions | Triad `<D>Expression`, `Anonymous<D>Expression`, `<D>Definition` | `triad` | simplified | Names only; the meaning of expressions is in `satisfies`. |
| 3 ClassDefinition | Class definition examples (functional syntax, YAML) | `classExample`, `class_example` | full | Elisions left out. |
| 3 SlotDefinition | Normative metaslots table, 57 rows | `slotDefinitionRows` | full | |
| 3 SlotDefinition | Not instantiable; every assignment must use a schema slot; a slot must have a name | `MetaClass.instantiable`, ApplicableSlot in `memberChecks` | full | |
| 3 SlotDefinition | Slot definition example | - | informative | An example (mostly `...`); the same slots occur in `completeSchemaFS`. |
| 3 EnumDefinition | Normative metaslots table, 19 rows | `enumDefinitionRows` | full | |
| 3 EnumDefinition | Enums are instantiable by permissible values | `MetaClass.instantiable`, `pvs` | full | |
| 3 TypeDefinition | Normative metaslots table, 20 rows | `typeDefinitionRows` | full | |
| 3 TypeDefinition | Types are instantiable | `MetaClass.instantiable` | full | |
| 3 Default Types | The 14 default types | `defaultTypesListed`, `typesYaml`, `typesSchema`, `default_types_in_types_yaml` | parameter | The URIs are delegated to `types.yaml` (Observation 14). |
| 3 ClassDefinitionReference | References are derived elements | `Instance.ref`, `refColl` | simplified | "derived from derivation rules -- see next section", but no rule derives them (Observation 27). |
| 3 Prefix | A prefix maps a short name to a URI | `prefixMap` | full | |
| 3 Prefix | Normative metaslots table, 2 rows | `prefixRows` | full | |
| 3 Prefix | Prefix examples (functional syntax, YAML) | `prefixExampleFun`, `prefixExampleYaml`, `prefix_examples_differ` | full | Observation 13. |
| 3 Complete Schema Example | UML, YAML and functional-syntax forms | `completeSchemaFS`, `completeSchemaYamlPersonSlots`, `complete_example_forms_differ`, `complete_example_unresolved`, `complete_example_against_metamodel` | full | Elisions left out (Observations 11, 12, 46). |
| 4 Introduction | The derived schema, materialized or a view | `deriveSchema` | full | Materialized. |
| 4 Informative Example | `person.yaml`, `core.yaml` | `personYaml`, `personYamlWith`, `coreYaml`, `exampleLoader`, `example_imports`, `example_person_as_printed`, `example_person_fixed`, `example_derived_age`, `example_namedthing_uri` | full | Observations 28, 29. |
| 4 Functions | **L** | `L` | full | |
| 4 Functions | **K** | `K`, `nameOf` | full | |
| 4 URI and CURIE | A CURIE conforms to W3C CURIE; a URI conforms to RFC 3987 | `isCurieSyntax`, `Env.isUri`, `absUriSimple` | parameter | Default: `scheme ":" ...`. |
| 4 URI and CURIE | **URI**(s, v) | `toUri` | full | Both readings (Observation 16). |
| 4 URI and CURIE | **CURIE**(s, v) | `toCurie` | full | Both readings (Observation 16). |
| 4 URI and CURIE | Decomposition `curie := [[prefix] ':'] reference`, prefix NCName, reference irelative-ref | `splitCurie`, `isNCName`, `Env.isNCNameP`, `Env.isIRelativeRef` | parameter | `prefix := NCName` (XML Namespaces) and `reference := irelative-ref` (RFC 3987) are the explicit arguments `Env.isNCNameP` and `Env.isIRelativeRef`; the decomposition around the colon is translated (checks in `Examples.lean`). |
| 4 URI and CURIE | Expansion by concatenation | `expandCurie` | full | The empty prefix uses `default_prefix`. |
| 4 URI and CURIE | Contraction; the shortest reference is canonical | `contract` | full | Ties: first declared prefix. |
| 4 Resolve | Resolve table for slot, class, enum and type references | `resolve`, `refColl` | full | `<D>Reference` spellings accepted too. |
| 4 Resolve | Schema resolution: import map, URL, CURIE, local file `.yaml`; load YAML | `Location`, `locate`, `resolveSchema`, `Env.loader`, `Env.importMap` | parameter | Retrieval and parsing are delegated. |
| 4 Resolve | Resolve examples | example after `look` | full | |
| 4 Lookup | **i**.slot, resolving references and collections of references | `get`, `look` | full | |
| 4 Closure | **C**(e, f) and **C***(e, f) | `InClosure`, `iterClosure`, `closure`, `rclosure`, `closure_sound`, `iterClosure_sound` | full | Read as least fixpoint; bounded rounds. |
| 4 Parents | **P**(e) = L(is_a) ∪ L(mixins) ∪ {Any} | `parents`, `collOf` | full | |
| 4 Ancestors | **A**, **A*** | `ancestors`, `rancestors`, `fuelOf` | full | |
| 4 Imports closure | **I**(s) = C*(s, s.imports) | `importClosureL`, `importStep`, `importsOf`, `unresolvedImports` | full | Locations relative to the importing schema. |
| 4 Element URIs | Element URI / Model URI table, five rows; default when unset | `ElemKind`, `ElemKind.uriSlot`, `modelUri`, `elementUri`, `pvUri` | full | Observation 17. |
| 4 Element URIs | `SafeCamel`, `SafeSnake`, `Safe` | `Env.safeCamel`, `Env.safeSnake`, `Env.safe`, `safeCamelDefault`, `safeSnakeDefault` | parameter | Not defined in the text. |
| 4 Applicable Slots | **ApplicableSlots**, **DirectSlots** | `applicableSlots`, `directSlots` | full | |
| 4 Combine Slots | `CombineSlots(s1, s2)` over all metaslots | `combineSlots`, `keysOf` | full | |
| 4 Combine Slots | `CombineSlotsMetaslots` table, ten rows in order | `combineMeta`, `rangeMeet`, `metaslotMany`, `metaslotBoolean`, `numOf` | full | Range row: Observation 22. |
| 4 Combine Slots | `CombinePattern` | `Env.combinePattern` | parameter | Not defined in the text. |
| 4 Combine Schemas | `CombineSchemas`, `CombineElements` | `combineSchemas`, `combineElements` | full | Observations 19, 20. |
| 4 Derived Slot | `DerivedSlot(m, s, c)` | `derivedSlot` | full | |
| 4 Derived Slot | "only metaslots marked inheritable are propagated" | `inheritableMetaslots`, `inheritable` | parameter | The list comes from `meta.yaml` (`inherited: true`). |
| 4 Derived Slot | `ApplySlotUsage` | `applySlotUsage`, `member` | full | Both readings (Observation 23). |
| 4 Derived Slot | `AddMissingValues`, two rows | `addMissingValues` | full | Both readings (Observation 24). |
| 4 Derived Slot | **PK**(c), used but not defined | `pk` | simplified | The applicable slot marked `identifier` or `key`. |
| 4 Permissible Values | `PVs(e)` | `pvs`, `diffS` | full | Observation 26. |
| 4 Permissible Values | `ResolveQuery(q)`; graph presentation of an ontology | `resolveQuery`, `graphAncestors`, `Env.asGraph` | parameter | The ontology graph is delegated. |
| 4 Rule | Ensure metamodel ids are unique | `uniqueIdsLiteral`, `uniqueIdsLiteral_unsatisfiable`, `uniqueIds` | full | Observation 18. |
| 4 Rule | Populate schema metadata (`from_schema`, `default_range`) | `populateMetadata`, `mapColl` | full | |
| 4 Rule | Combine import closure; **Aggregate**; duplicate names are an error | `aggregate`, `restoreMetadata`, `deriveSchema` | full | Observation 20. |
| 4 Rule | Derived attributes | `deriveAttributes` | full | |
| 4 Rule | Derived class and slot URIs, with example | `deriveUris`, `uriExample`, `uri_example`, `uri_example_literal` | full | Observation 21. |
| 4 Rule | Derived permissible values ("TODO") | - | informative | The section holds only "TODO"; the saved text states nothing. |
| 4 Rule | Patterns from structured patterns (interpolation, `^...$`) | `patternOf`, `interpolate`, `splitBrace`, `settingOf`, `slotPattern`, `derivePatterns` | full | Observation 25. |
| 4 Structural conformance | Each referenced entity must be present | `unresolvedRefs`, `resolvable` | full | |
| 4 Structural conformance | ClassDefinition rules (10 bullets) | `classFindings`, `duplicateNames`, `Finding` | simplified | The "may" bullets have no content; "consistent with the validation rules" is left to metamodel validation. |
| 4 Structural conformance | SlotDefinition rules (9 bullets) | `slotFindings` | simplified | As above. |
| 4 Structural conformance | TypeDefinition rules | `typeFindings`, `isXsd`, `default_types_not_all_xsd` | full | Observation 15. |
| 4 Structural conformance | EnumDefinition rules | `enumFindings` | full | |
| 4 Structural conformance | ClassDefinitionReference rules | - | omitted | `class_references` does not exist (Observation 27). |
| 4 Structural conformance | Metamodel conformance: asserted and derived schemas valid against **MM** | `validate`, `metamodel`, `complete_example_against_metamodel` | simplified | Normative-subset metamodel only. |
| 5 Introduction | Validation takes an instance and a schema and runs on the derived schema | `validate` | full | |
| 5 Introduction | Output requirements (MUST, SHOULD, MAY bullets) | `Report`, `Report.mustOk`, `mkReport`, `mkReport_mustOk` | simplified | MAY items (recommendations, line numbers, profile restriction) not modelled (Observation 30). |
| 5 Types of checks | Table, 15 rows | `Check`, `CheckType`, `checkTypesTable`, `checkTypesTable_length`, `Check.type` | full | Observation 31. |
| 5 Types of checks | INFERENCE checks: MAY fill in values; an error only if inconsistent | EqualsExpression and StringSerialization in `memberChecks` | simplified | Values are not filled in. |
| 5 Procedure | `Validate(i, m, t)` | `validate`, `validateI`, `validateA`, `validateL` | full | Observation 36. |
| 5 Procedure | Matching: `=` and `in` rows, collections, `[...]` | `checks` | full | |
| 5 Core checks | Table, 11 rows | `checks`, `memberChecks` | full | Observations 35, 41, 44. |
| 5 Core checks | **Unique** by primary key | `uniqueOk` | full | |
| 5 Deprecation checks | Table, 5 rows | `checks`, `memberChecks` | full | Observation 45. |
| 5 Atomic checks | Table, 7 rows | `memberChecks` | full | Observation 37. |
| 5 Atomic checks | **Conforms**, `!~`, **Eval** | `conforms`, `VEnv.regexMatch`, `VEnv.eval`, `VEnv.isoOk` | parameter | Regular expressions, expression language and ISO syntax are delegated. |
| 5 Atomic checks | **Stringify** | `stringify`, `atomText` | full | Template `{slot}` interpolation. |
| 5 Class checks | Table, 5 rows | `memberChecks`, `designatedTypeFails` | full | Observation 34. |
| 5 Class checks | `Norm` table, 4 rows | `normOne`, `norm` | full | |
| 5 Class checks | DesignatedType example | `orgSchema`, `orgInstance`, `designated_type_example`, `designated_type_example_literal` | full | |
| 5 Class checks | DesignatedType in inference mode (MAY) | - | informative | The sentence says an inference engine "may choose" to assign values: a pure permission. |
| 5 Enum checks | Permissible | `memberChecks` (enum case) | full | |
| 5 | "Rules", "Uniqueness checks", "Classification Rule evaluation", "Inference of new values" | - | informative | Headings with no text below them in the saved source. |
| 5 Boolean combinations | any_of, exactly_one_of, none_of, all_of and the stated special cases | `anyOf`, `exactlyOneOf`, `noneOf`, `allOf`, `boolean_stated`, `noneOf_two`, `noneOf_two_not_xor` | full | Observation 32. |
| 5 Rule evaluation | Preconditions satisfied, then postconditions applied | `satisfies`, `ruleChecks` | simplified | Satisfaction of a class expression is not defined in the text. |
| 5 TypeDefinitions | Four bullets: decimals, ints, dates/times, booleans | `conforms`, `xsdIn`, `integer_examples`, `integer_examples_literal` | full | Observation 33. |
| 5 Schema Validation | A schema is validated as an instance of the metamodel | `metamodel`, `complete_example_against_metamodel` | simplified | As for metamodel conformance. |
| 5 Metamodel refinement | Slot values outside the metamodel are invalid; annotations are tag-value pairs | `annotationsOf`, ApplicableSlot | full | |
| 5 Annotation validation | Valid by default; `instantiates` makes all annotations validated; example | `annotationsValid`, `reviewSchema`, `reviewedPerson`, `annotation_example` | full | Observation 38. |
| 6 Introduction | Five realizations; only 1-3 covered | `Realization`, `Realization.covered` | full | |
| 6 Terminology, Implementations | Mapping, dumping, conversion, lossy; reference implementation | - | informative | Definitions of terms and a pointer to the reference implementation; no requirement (no MUST, SHOULD or MAY). |
| 6 JSON or YAML | JSON as the canonical YAML mapping | - | informative | The note says JSON mapping "can also be used" for YAML and leaves a direct YAML mapping open: a permission. |
| 6 JSON Overview | Inputs of serialization and parsing | `toJson`, `parseJson` | full | |
| 6 JSON | **tr**<sub>J</sub> table, 9 rows | `trJ`, `trJA`, `trJL`, `atomJson`, `combined_json` | full | Observation 41. |
| 6 JSON | `object`, `number`, `string` per json.org | `Json`, `Json.beq` | simplified | A datatype, not text. |
| 6 Collection Forms | Four forms | `Form`, `trJ`, `keyOf`, `dropKey`, `otherValue`, `form_json` | full | Observation 40. |
| 6 Collection Forms | Form selection by `inlined_as_dict`, `inlined_as_simple_dict`, `inlined_as_expanded_dict` | `formOf`, `inlinedAsDict` | full | Observation 39. |
| 6 Collection Forms | Calculation before 1.5 | `formPre15` | full | |
| 6 Normalization | Table, 12 rows; singleton repair | `normalizationTable`, `normalization_table_facts`, `singletonRepair` | full | |
| 6 Normalization | Parser and validator MUST, SHOULD, MAY | `ParserCaps`, `ValidatorCaps`, `mustOk`, `shouldOk`, `forms_normalize` | simplified | Stated as properties of capability records; `fromJ` implements the non-repair normalizations. |
| 6 Mapping from JSON | **tr**<sup>-1</sup><sub>J</sub>(obj, target) | `fromJ`, `fromJL`, `fromJA`, `dictEntries`, `atomInst`, `combined_json_roundtrip` | full | |
| 6 Mapping from JSON | Deepening by a `designates_type` slot (three bullets) | `deepen` | full | |
| 6 Mapping from JSON | Induced slot for each assignment | `attrOf`, `rangeOf` | full | |
| 6 RDF | Two translations; both use prefixes; "semantic content ... equivalent" | `toTriples`, `toJsonLd` | full | The equivalence is not proved. |
| 6 RDF | CURIE syntax (three productions) | `splitCurie`, `Env.isNCNameP`, `Env.isIRelativeRef` | parameter | As in Part 4: the three productions are translated, with the NCName and irelative-ref tests as explicit arguments. |
| 6 RDF | Mapping functions Literal, Node, Pred, Subj | `literalT`, `nodeT`, `predT`, Subj in `trR` | full | |
| 6 RDF | Direct translation **Tr**<sub>R</sub>, 6 rows and the `<s p L(o)>` template | `Term`, `Triple`, `trR`, `trRA`, `trRL`, `combined_rdf` | full | Observation 42. |
| 6 JSON-LD | Instance mapping with `@context` | `toJsonLd` | full | |
| 6 JSON-LD | Context table, 8 rows | `CtxVal`, `slotCtx`, `contextOf`, `ctxJson` | full | Observation 43. |
| 6 Typed Objects | Typed object table, 6 rows | `TObj`, `trO`, `trOA`, `trOL` | simplified | Collections are kept as lists, not JSON forms. |
| 6 Typed Objects | `REF` and its example | `refName`, `ref_person` | full | |
| 6 Typed Objects | MAY simplify atomic class names | - | informative | A pure permission (MAY). |

## Validation

- Part 1: the meta-production accepts `a,,b` and `a,` (`ntlist_allows_empty_element`, `ntlist_allows_trailing_comma`).
- Part 2: every syntactically complete example is parsed (`Integer^23`, `Integer^"ABC"`, the phone number, `Person&"SSN:456"`, the collections, `Person(address=None)`, `Person()`); the atomic value examples are checked; the Combined Example fails as printed (`combined_as_printed_fails`) and parses with the comma inserted (`combined_fixed_parses`); rendering and parsing round-trip on it (`combined_render_parse`); identity examples; all four path examples (`path_height_unit`, `path_relationships`).
- Part 3: table sizes and uniqueness (`table_sizes`, `tables_nodup`); default types against `types.yaml` (`default_types_in_types_yaml`); prefix examples (`prefix_examples_differ`); class definition example (`class_example`); complete schema example (`complete_example_forms_differ`, `complete_example_unresolved`, `complete_example_against_metamodel`).
- Part 4: the informative example (imports closure `example_imports`, Person as printed and fixed, a derived attribute with `from_schema`, `default_range`, the NamedThing class URI); the Resolve example; CombineSlots rows (example after `combineSlots`); the derived URI example (`uri_example`); a constructed structured-pattern case (example after `derivePatterns`, the expected value is computed by hand from the rule); `closure_sound`; `uniqueIdsLiteral_unsatisfiable`; `default_types_not_all_xsd`.
- Part 5: the DesignatedType example (`designated_type_example`); the Part 2 statements on `Integer^23` / `Integer^"ABC"` (`integer_examples`); the annotation example (`annotation_example`); the Boolean special cases (`boolean_stated`, `noneOf_two_not_xor`); core checks, UniqueKey, Required/Recommended and a rule on a schema constructed for the Combined Example (`combined_valid`, `core_checks`, `required_recommended`, rule example). The schema `personSchema` is not from the specification. The specification gives the Combined Example without a schema, so `combined_valid` is a consistency check of the translation, not a claim of the specification.
- Part 6: JSON of the Combined Example (`combined_json`) and reading it back (`combined_json_roundtrip`); the four collection forms (`form_json`) and their normalization (`forms_normalize`); deepening (example after `parseJson`); the 12-row table (`normalization_table_facts`); direct RDF translation of the Combined Example, ten triples (`combined_rdf`); JSON-LD context entries; `REF(Person)` = `PersonId` (`ref_person`).
- Readings as written: `example_imports_literal`, `uri_example_literal`, `relationship_literal_inlined`, `integer_examples_literal`, `required_recommended`, `designated_type_example_literal`.
- There is no official test suite in the specification; none was used.

## Stated claims not proved

- Part 2: that identity is an equivalence relation, implied by "identical". It is checked on examples only, and `identA` assumes it (partner by slot name).
- Part 2/6: that rendering and parsing of the functional syntax are inverse. Shown on the Combined Example only.
- Part 4: that the closure is reached in the number of rounds used. Only soundness is proved (`closure_sound`); completeness for the fuel `fuelOf` is not.
- Part 4: "Both the asserted and derived schema should be valid instances of the LinkML metamodel" and "some of these rules may be derivable from ... validation rules in part 5". Not proved.
- Part 6: "The semantic content of both [RDF translations] is equivalent". JSON-LD to RDF is not modelled here.
- Part 6: that the Repair=False normalizations "indicate alternative valid serializations". Shown for one example (`forms_normalize`).
- Part 6: "Mapping to JSON is potentially lossy". Not a theorem; the round trip with the schema is shown for one example.

## Observations

1. Part 1, BNF: "`<NT>List ::= [ <NT> { ',' <NT>List } ]`". The inner `<NT>List` may be empty, so the rule derives `a,,b` and `a,` (`ntlist_allows_empty_element`). Choice: the parser follows the rule (empty elements and trailing commas accepted after a first element). Rating: narrow (ambiguity).
2. Part 2, "Instance Accessor Syntax": "if the path extension is `.<s>` then *r* must be an **InstanceOfClass*" and "then *r* must be an **InstanceOfCollection**". The variable is called `i` in the surrounding text, and the production is called CollectionInstance. Choice: `i` and CollectionInstance. Rating: narrow.
3. Part 2, "Combined Example": "`Measurement(value=Decimal^170.2` / `unit=UnitCode["cm"])`" has no comma between the two assignments, so the example does not parse (`combined_as_printed_fails`). Choice: comma inserted. Rating: narrow (example).
4. Part 2, "Identity conditions" table: the EnumDefinition row writes `<EnumDefinitionName>[<AtomicValue>` without `]`, and the Collection row has the condition "`i1=j`". Choice: `]` and `i1=j1`. Rating: narrow.
5. Part 2: "Two slot value assignments are identical if either (1) either is None (b) slot and value match". Clause (1) makes `a=None` identical to `b=5` (example after `assignmentIdentLiteral`), whatever the slot. Choice: assignments are compared after normalization, which removes None assignments, so clause (1) is never used. Rating: possible defect in normative text.
6. Part 2: "**Path** := **VariableName** [ **PathComponent** ]". Square brackets mean zero or one, but the prose says "followed by zero or more **PathComponent**s", and the examples use two and three components. Choice: zero or more. Rating: possible defect in normative text (grammar).
7. Part 2: ElementName is PN_LOCAL, which allows `.` inside names (`isElementName "i.height"` holds), so the path `i.height.unit` could be one name. Choice: in paths a name ends at `.`. Rating: narrow (ambiguity).
8. Part 2, path examples: "`i.height.unit` == `String^"cm"`", but the Combined Example assigns `unit=UnitCode["cm"]` (`path_height_unit`). Choice: the value as assigned. Rating: narrow (example).
9. Part 2: "if the path extension is `[<key>]` ... the value is equals to the member of that list that has a slot with the role of *identifier* whose value is `<key>`", but the example `i.relationships[0].related_to` uses a position, and `FamilialRelationship` has no identifier. Under the normative reading the path has no value (`path_relationships`). Choice: identifier lookup as normative; the positional reading is given as `evalPathIndex`. Rating: narrow (example contradicts rule).
10. Cross-references: Part 2 says "Part 6 describes schema-level validation" and "must have an *identifier* (see Part 6)"; Part 6 says "See the Part 5 for rules for generating CURIEs and URIs". Validation is Part 5 and URIs are in Part 4. Choice: none needed. Rating: narrow.
11. Part 3, SchemaDefinition table: it lists `slot_definitions` and no `types`, while the UML, the examples, the Resolve table (`m.slots`, `m.types`) and CombineSchemas use `slots` and `types`. Validated against the table, the complete example fails on `slots` and `types` (`complete_example_against_metamodel`). Choice: `slots` and `types` are used for schemas; the metamodel built from the table keeps `slot_definitions`. Rating: possible defect in normative text.
12. Part 3, "Complete Schema Example": the YAML form gives `Person` the slots id, name, height, date_of_birth, occupation, knows; the functional form gives id, name, height, age, knows, job, and defines neither `height`, `age` nor `job` (`complete_example_forms_differ`, `complete_example_unresolved`). Choice: transcribed as printed. Rating: narrow (example).
13. Part 3, Prefix examples: the functional form has `schema` = `http://schema.org`, the YAML form `http://schema.org/` (`prefix_examples_differ`). Choice: transcribed as printed. Rating: narrow (example).
14. Part 3, "Default Types" lists 14 capitalised names (`Boolean`, `Integer`, ...), while `types.yaml` has 19 lower-case types; `date_or_datetime`, `curie`, `jsonpointer`, `jsonpath`, `sparqlpath` are not listed (`default_types_in_types_yaml`). The functional-syntax examples use the capitalised names (`String^"..."`). Choice: `types.yaml` as data. Rating: narrow.
15. Part 4, TypeDefinition conformance: "`t` must have a mapping to an xsd type provided via `t.uri`". `types.yaml` maps `objectidentifier` to `shex:iri`, `nodeidentifier` to `shex:nonLiteral` and `date_or_datetime` to `linkml:DateOrDatetime`, so the rule rejects the default types the specification lists (`default_types_not_all_xsd`). Choice: the rule as written. Rating: narrow (delegated schema against rule).
16. Part 4, URI and CURIE functions: "**URI**(*s*, *v*) ... if the input is already a URI, then return it; if the input is a CURIE, then expand it". Every CURIE whose prefix is a valid URI scheme (`bar:A`, `linkml:types`) is also an absolute URI, so read in this order no CURIE is ever expanded. The same holds for **CURIE**, since `http://...` matches the CURIE grammar, and for schema resolution ("if *V* is a URL ... if *V* is a CURIE"). As written, `linkml:types` is never found (`example_imports_literal`), and the derived URI example fails (`uri_example_literal`). Choice: a CURIE with a declared prefix is expanded first (tag `uri` for the reading as written). Rating: possible defect in normative text.
17. Part 4, Element URI table: the TypeDefinition row uses `e.uri`, but the TypeDefinition metaslot table calls the slot `type_uri`; `types.yaml` uses `uri`. Choice: `uri`. Rating: narrow.
18. Part 4, "Rule: Ensure Metamodel ids are unique": "not exists m' in **I**(*m*) and m' in **I**(*m*) and m'.id == m'.id". This compares a schema with itself, so no schema satisfies the rule: the closure is reflexive and never empty (`uniqueIdsLiteral_unsatisfiable`). Choice: schemas from distinct locations must have distinct ids (`uniqueIds`). Rating: possible defect in normative text.
19. Part 4, `CombineElements`: "E1ids = { e.id for e in E1 }". Elements have no `id` metaslot; their identifier is `name`. Choice: **K**(e) = `e.name`. Rating: possible defect in normative text.
20. Part 4, `CombineSchemas`: it builds a new schema from `classes`, `types`, `slots`, `enums`, `subsets` only. The derived schema therefore has no `prefixes`, `default_prefix`, `default_range` or `settings`, which the later rules (derived URIs, structured patterns) and Part 6 read from *m*. Choice: the root's metadata and all prefixes and settings are restored (tag `combineSchemas` for the reading as written). Rating: possible defect in normative text.
21. Part 4, "Rule: Derived Class and Slot URIs": "if a class_uri or slot_uri is not specified, then this is derived", but the example gives "`A.class_uri` = `http://example.org/bar/A`" for an asserted `bar:A`, and an expanded URI for `B`, whereas the Element URI table gives a CURIE. Choice: all class and slot URIs are expanded, as in the example (`uri_example`); tag `deriveUris` fills only missing values with CURIEs. Rating: possible defect in normative text (rule against its example).
22. Part 4, CombineSlots table, range row: "**A***(*r1*) ∩ **A***(*r2*)" is a set, but `range` holds one element. Since **P** adds `Any` to every element, two unrelated ranges (`string`, `integer`) combine to `Any` instead of a conflict. Choice: the most specific member of the intersection, else the set as a collection (`rangeMeet`). Rating: possible defect in normative text.
23. Part 4, `ApplySlotUsage`: "for s' in { c.slot_usage, c.attributes} / s' = CombineSlots(d, s')". The result is assigned to the loop variable, so `d` never changes; the loop also ranges over whole collections rather than the entries for `s`. In addition, `d` starts with `alias=s` and has precedence, so an `alias` in `slot_usage` can never apply. Choice: `d := CombineSlots(d, c.slot_usage[s])`, then the same for `attributes`, then mixins, then `is_a` (tag `applySlotUsage` for the no-op reading). Rating: possible defect in normative text.
24. Part 4, `AddMissingValues`: "`PK(c)=None` → `s.inlined=True`". **PK** is not defined, and `c` is the class that owns the slot. Read so, every slot of a class without a key is inlined, including references such as `related_to=Person&"SSN:456"` in the Combined Example, which then fail the Inlined check (`relationship_literal_inlined`). Choice: the slot's range class (tag `addMissingValues` for the reading as written); **PK** = the applicable slot marked identifier or key. Rating: possible defect in normative text.
25. Part 4, structured patterns: "the value of `s.syntax` is *interpolated*" and "the value of `s.syntax` is used directly". `syntax` belongs to the pattern expression `p`, not to the slot. Choice: `p.syntax`. Rating: possible defect in normative text.
26. Part 4, `PVs(e)`: it has no return statement; it subtracts `minus` before adding `concepts` and `reachable_from`; it iterates over `reachable_from`, which is 0..1; and it ignores `include`, which the EnumDefinition table lists. `ResolveQuery` filters on `g.relationship_types` for `q.relationship_types`. Choice: the order as written, with `include` unused (`pvs`). Rating: possible defect in normative text.
27. Part 4/Part 3: "ClassDefinitionReferences are ... derived from derivation rules -- see next section", and conformance rules range over `m^D.class_references`. No rule derives them, and no such metaslot exists. Choice: references are `C&V` instances; the rules are omitted. Rating: narrow.
28. Part 4, informative example: `Person` has "`is_a: NameThing`" but `core.yaml` defines `NamedThing`, so Person inherits neither `id` nor `name`, and the reference does not resolve (`example_person_as_printed`). Choice: both versions checked. Rating: narrow (example).
29. Part 4, informative example: the prefix `person: https://w3id.org/linkml/examples/person` has no trailing `/`, so the derived class URI of `NamedThing` is `https://w3id.org/linkml/examples/personNamedThing` (`example_namedthing_uri`). Choice: as written. Rating: narrow (example).
30. Part 5: "The output MUST include a boolean slot indicating whether the input can be demonstrated to be false". Instances are not true or false. Choice: the Boolean says whether an ERROR result was found (`Report.mustOk`). Rating: narrow (wording).
31. Part 5: the check tables use `UniqueKey`, `Abstract`, `Mixin`, `ApplicableSlot`, `DesignatedType`, `Permissible` and the deprecation checks, none of which is in "Types of checks"; that table has `TypeDesignator`, which no check table uses. Choice: DesignatedType = TypeDesignator (INFERENCE); the others have an unspecified type, so they do not set the Boolean. Rating: possible defect in normative text.
32. Part 5, Boolean combinations: none_of "for lists of length 2 this is the same as the logical XOR operator". none_of `[false, false]` is true and XOR is false; none_of of two operands is NOR (`noneOf_two_not_xor`, `noneOf_two`). Choice: the definition ("there does not exist a member ... true"). Rating: possible defect in normative text.
33. Part 5, "Validation of TypeDefinitions": "for xsd floats, doubles, and decimals, AtomicValue must be a decimal". Taken as the DecimalValue production, this rejects FloatingPointValue and IntegerValue for `xsd:float`. The sentence is also printed twice in one line. Choice: any number (tag `decimal` for DecimalValue only); other XSD types impose no condition. Rating: narrow (ambiguity).
34. Part 5, DesignatedType: the fail condition is "`∃ v ∈ L(<V>): v ∉ Norm(A*(<Class>), ts.range)`", with `<Class>` the instance's class, which asks for an ancestor of that class. The example computes `A*(ClassDefinition&Business)` (the designated class), concludes "`String^"Business"` ∉ { ..., `String^"Business"`, ... }", and says it "will pass". Read as written the example fails (`designated_type_example_literal`). Choice: the designated class must have the instance's class among its ancestors (`designated_type_example`). Rating: possible defect in normative text.
35. Part 5, core checks: both Recommended rows have the fail condition "`<slot>.required=True`", so every missing required value is also reported as Recommended, and `recommended` is never checked (`required_recommended`). Choice: `<slot>.recommended=True` (tag `recommended` for the reading as written). Rating: possible defect in normative text.
36. Part 5, `Validate(i, m, t)`: the recursive call `Validate(i', mD, DerivedSlot(s', <Class>))` passes a slot where a range `t` is expected, passes the derived schema to be derived again, and calls `DerivedSlot` with two arguments instead of three. Members of collections are never descended into, so `relationships=[FamilialRelationship(...)]` would not be validated. Choice: the value is checked against the derived attribute; class instances inside collections are validated (tag `collections` for the reading as written). Rating: possible defect in normative text.
37. Part 5, atomic checks: Datatype has the fail condition "**Conforms**(`<Value>`, `<Type>.uri`)", without negation. As written, `Integer^23` fails and `Integer^"ABC"` passes, the opposite of what Part 2 says (`integer_examples_literal`). Choice: fail when it does not conform (tag `datatype` for the reading as written). Rating: possible defect in normative text.
38. Part 5, annotation example: `Reviewable` has "`slots: description: an expert review of a schema element / review: string`". `slots` takes a list of names; this map is the form of `attributes` (or a description misplaced as a slot). Choice: read as the attribute `review` with range `string`. Rating: narrow (example).
39. Part 5/6: the collection forms are selected by `inlined_as_dict` and `inlined_as_expanded_dict`, which are in neither the normative tables nor `meta.yaml` (which has `inlined`, `inlined_as_list`, `inlined_as_simple_dict`). Part 4 `AddMissingValues` also tests `inlined_as_dict`. Choice: the explicit value, else `inlined` and not `inlined_as_list`; unset counts as False. Rating: possible defect in normative text.
40. Part 6, SimpleDict: "`object( K(i1): tr(V(i1)), ... )`". **V** is not defined, and **K** is defined (Part 4) only for metamodel instances (`v.name`). The CompactDict row has an unbalanced `{`. Choice: **K** = primary-key value, **V** = the single non-key value. Rating: narrow.
41. Part 6 **tr**<sub>J</sub> table and Part 5 NodeKind row: atomic type instances are written `<TypeDefinitionName>&<...>` and `<Type>&<Value>`, which is the syntax of InstanceOfReference; Part 2 writes type instances with `^`. Choice: `^`. Rating: possible defect in normative text.
42. Part 6, direct translation: "`<Enum>[<PV>]` *where* `PV.meaning=None` → `Literal(V, Type)`". `V` and `Type` are unbound in this row. Choice: the permissible value as an `xsd:string` literal. Rating: possible defect in normative text.
43. Part 6, JSON-LD context table: the rows for inlined slots (`s.inlined=True`) give the same `@id=URI(<s.slot_uri>)` as the general rows, so the condition has no effect; the class row writes `@id=URI(<s.class_uri>)` for a class `c`; `s.type.uri` is not defined. Choice: the class's `class_uri`; `@type` = the uri of the range when the range is a type. Rating: narrow.
44. Part 5, core checks: Inlined and Referenced test "`<slot>.range.inlined`", but `inlined` is a slot metaslot, not a class metaslot. Choice: `<slot>.inlined`. Rating: possible defect in normative text.
45. Part 5, deprecation checks: they test `deprecated`, which is not among the normative metaslots of any table. Choice: the metaslot is read where present. Rating: narrow.
46. Part 3, functional-syntax examples: `Prefix(prefix_prefix=Ncname("linkml") prefix_reference=Uri(...))` uses a call syntax the grammar does not have and omits commas; references are written `SlotDefinitionReference&"id"`, `SlotDefinition&"id"` and `String^"String"` for the same purpose; `name=SlotDefinition&"id"` and `description=SlotDefinition&"..."` give names and descriptions as references. Choice: read as `Ncname^"..."` with commas; both reference spellings resolve (`refColl`). Rating: narrow (examples).
47. Part 3: the TypeDefinition table gives `minimum_value` and `maximum_value` the range `xsd:integer`, the SlotDefinition table `linkml:Any`, and the SlotDefinition UML `Decimal`. Choice: any number is compared by value. Rating: narrow.
