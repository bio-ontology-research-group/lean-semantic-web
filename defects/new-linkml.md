# LinkML specification (parts 1 to 6): audit of translation observations

## Summary

23 observations reviewed (all rated "possible defect in normative text" by the translator), ids NLML-1 to NLML-23.

- Verdicts: CONFIRMED-NORMATIVE 3 (NLML-5, NLML-10, NLML-16); CONFIRMED-NARROW 16; KNOWN 4 (NLML-4, NLML-13, NLML-15, NLML-20); REFUTED 0.
- Impact classes: UNIFORM-REPAIR 12; DIVERGENT-CONSTRUCTED 4; WRONG-OR-DIVERGENT-REAL 1; NO-EFFECT 1; NOT-TESTED 5 (text-only slips or no implementation exists); FOLLOWS-TEXT 0.
- Tested with the reference implementation family only (linkml 1.12.1, linkml-runtime 1.12.1, and the generators and validators that ship with them). No second independent implementation of LinkML exists on PyPI or npm, so "two or more independent tools" was met only in the sense of several independent code paths inside it (SchemaView, SchemaLoader-based generators, JSON Schema validation, pydantic, the Python dataclass runtime, the RDF dumper).
- Results that matter most:
  1. The document's own reference implementation rejects `inlined_as_dict`, the metaslot on which Part 6 builds its collection forms (NLML-20, known, issues linkml#4011 and #4012, still open).
  2. The DesignatedType check (NLML-16) is written so that its own worked example fails. The reference implementation's two validation paths disagree with each other on it: JSON Schema accepts only the class's own name, the Python runtime accepts the class name or a subclass name; both reject an ancestor name, which the literal text would accept.
  3. Two-operand `none_of` is described as XOR (NLML-15). It is NOR in the definition one line above and in the only tool that evaluates it (JSON Schema output). Already reported in linkml#4106 with an open fix, linkml-model PR #288.
  4. The duplicate-name and unique-id rules of Part 4 (NLML-5, NLML-6) are not enforced: SchemaView, `merge_imports`, gen-python and gen-json-schema pick four different winners for the same duplicated class (user report linkml#3912, open).

All Part 4 to 6 slips with an obvious intended reading are CONFIRMED-NARROW, as the brief asks when in doubt.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NLML-1 | `linkml` Obs 5; LinkML specification part 2, section Identity conditions | Assignment identity sentence is garbled and its clause (1) would make `a=None` identical to `b=5` | CONFIRMED-NARROW | none found | NOT-TESTED |
| NLML-2 | `linkml` Obs 6; LinkML specification part 2, section Instance Accessor Syntax | Path grammar uses square brackets (zero or one) while prose and examples need zero or more components | CONFIRMED-NARROW | none found | NOT-TESTED |
| NLML-3 | `linkml` Obs 11; LinkML specification part 3, section SchemaDefinition normative subset | Table lists `slot_definitions` and no `types`, while all examples use `slots` and `types` | CONFIRMED-NARROW | partly explained in meta.yaml (alias); linkml#1594 | UNIFORM-REPAIR |
| NLML-4 | `linkml` Obs 16; LinkML specification part 4, section URI and CURIE functions | A CURIE with a declared prefix is also a URI, so "if already a URI return it" never expands | KNOWN | linkml#3906 (open) | UNIFORM-REPAIR |
| NLML-5 | `linkml` Obs 18; LinkML specification part 4, rule Ensure Metamodel ids are unique | Formula compares each schema with itself, so no schema satisfies the rule | CONFIRMED-NARROW (second review, 13 Dec 2026: the sentence before the formula states the intended rule, the formula has a typo) | none found | DIVERGENT-CONSTRUCTED |
| NLML-6 | `linkml` Obs 19; LinkML specification part 4, algorithm Combine Schemas (CombineElements) | Uses `e.id`, but elements have no `id` metaslot (identifier is `name`) | CONFIRMED-NARROW | rule behaviour reported in linkml#3912 (open), the `id` slip itself not | DIVERGENT-CONSTRUCTED |
| NLML-7 | `linkml` Obs 20; LinkML specification part 4, algorithm Combine Schemas | Derived schema is built without prefixes, default_prefix, default_range, settings | CONFIRMED-NARROW | none found; related linkml#4135, #4140 | UNIFORM-REPAIR |
| NLML-8 | `linkml` Obs 21; LinkML specification part 4, rule Derived Class and Slot URIs | Rule says derive only missing URIs as CURIEs, example shows expanded URIs, also for an asserted one | CONFIRMED-NARROW | none found | NO-EFFECT |
| NLML-9 | `linkml` Obs 22; LinkML specification part 4, algorithm Combine Slots (range row) | Range row yields a set (and always contains Any) where a single range is needed | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-10 | `linkml` Obs 23; LinkML specification part 4, algorithm Calculate Derived Slot (ApplySlotUsage) | Result is assigned to the loop variable so `d` never changes; alias in slot_usage can never win | CONFIRMED-NORMATIVE | related linkml#3917, #3654 (open) | UNIFORM-REPAIR |
| NLML-11 | `linkml` Obs 24; LinkML specification part 4, AddMissingValues | PK is undefined and `PK(c)` is read on the owner class, inlining every reference from a keyless class | CONFIRMED-NARROW | related linkml#3927 (open) | UNIFORM-REPAIR |
| NLML-12 | `linkml` Obs 25; LinkML specification part 4, rule Generation of patterns from structured patterns | Text reads `s.syntax`, but `syntax` belongs to the pattern expression `p` | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-13 | `linkml` Obs 26; LinkML specification part 4, algorithm Calculate Permissible Values | PVs has no return, wrong order, loops over a single query, ignores include; ResolveQuery uses wrong names | KNOWN | linkml-model PR #296 (open, partial) | DIVERGENT-CONSTRUCTED |
| NLML-14 | `linkml` Obs 31; LinkML specification part 5, Types of checks | Check tables use names not in the "Types of checks" table, and TypeDesignator is never used | CONFIRMED-NARROW | none found | NOT-TESTED |
| NLML-15 | `linkml` Obs 32; LinkML specification part 5, Boolean combinations of expressions | none_of of two operands is called XOR but is NOR | KNOWN | linkml#4106, linkml-model PR #288 (open) | UNIFORM-REPAIR |
| NLML-16 | `linkml` Obs 34; LinkML specification part 5, Class Checks (DesignatedType) | Fail condition asks for ancestors of the instance's class, the example computes the designated class's ancestors | CONFIRMED-NORMATIVE | none found; related linkml#3701 | DIVERGENT-CONSTRUCTED |
| NLML-17 | `linkml` Obs 35; LinkML specification part 5, Core checks | Both Recommended rows have the fail condition `required=True` | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-18 | `linkml` Obs 36; LinkML specification part 5, Validation procedure for instances | Recursive call has wrong argument kinds and never descends into collection members | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-19 | `linkml` Obs 37; LinkML specification part 5, Atomic Checks | Datatype fail condition is Conforms(...) without negation | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-20 | `linkml` Obs 39; LinkML specification part 6, section Collection Forms | Collection forms are selected by `inlined_as_dict` and `inlined_as_expanded_dict`, which the metamodel lacks | KNOWN | linkml#4011, #4012 (open) | WRONG-OR-DIVERGENT-REAL |
| NLML-21 | `linkml` Obs 41; LinkML specification part 6, tr_J table | Atomic type instances written with `&` (reference syntax) instead of `^` | CONFIRMED-NARROW | none found | NOT-TESTED |
| NLML-22 | `linkml` Obs 42; LinkML specification part 6, Direct translation to RDF | Enum value without meaning returns Literal(V, Type) with V and Type unbound | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NLML-23 | `linkml` Obs 44; LinkML specification part 5, Core checks (Inlined, Referenced) | Tests `<slot>.range.inlined`, but `inlined` is a slot metaslot not a class metaslot | CONFIRMED-NARROW | none found | NOT-TESTED |

## Details

### Common facts for all entries

- Document status: "Linked Data Modeling Language: Specification" by C. Mungall and H. Solbrig is repository documentation of the `linkml-model` repository (not a W3C or other standards-body document). Preamble: "This is a draft specification open from comments to all." Part 1: "functional draft specification". It carries no version, no errata page and no conformance section. Normativity by the document's own words: Part 2 calls its abstract syntax "a normative abstract functional-style syntax"; Part 3 marks tables as "Normative subset"; Parts 4 to 6 contain rules and algorithms without a marking, and RFC 2119 words are used only sparingly (Part 6). I treat the rules, algorithms and check tables of Parts 4 to 6 as normative, and the worked examples and the "Informative Example" as informative.
- Current version: on 12 December 2026 I fetched all seven `*.md` sources and `meta.yaml` from `https://raw.githubusercontent.com/linkml/linkml-model/main/linkml_model/model/docs/specification/` and `.../schema/meta.yaml`. All are byte-identical to the saved copies (`diff -q` empty). The last commit touching the specification folder is 79ea85e, 21 August 2026 ("Mixin inheritance clarification (#270)"). So none of the passages has been corrected on main.
- Issue trackers searched (read only): `https://github.com/linkml/linkml-model/issues` and pull requests, and `https://github.com/linkml/linkml/issues` (open and closed; many specification issues live in the second, titles starting "Specification:"). Open specification pull requests: linkml-model #285, #288, #296. Search terms: specification, the section names, none_of, XOR, slot_definitions, CombineSchemas, DerivedSlot, structured_pattern, inlined_as_dict, ApplySlotUsage, CURIE/URI, recommended, DesignatedType, type_designator, reachable_from, unique_keys. Only hits that concern the observation are cited; "none found" means no matching issue, pull request or mailing item was found, which is an absence of evidence only. The successor is the same document (no versioned successor draft exists).
- Saved spec files are under `<scratch>/full/linkml/src/`. File names below are relative to that directory.
- Implementation versions: linkml 1.12.1, linkml-runtime 1.12.1 (the version the open issues refer to), Python 3.12.12. The Lean modelling choices behind each theorem are the translator's switches `Env.literal`/`veLit`; the theorems cited express the stated reading faithfully (they evaluate the literal formula against the intended one), but they are only as good as the modelling of the surrounding functions, which I did not recompile.

### NLML-1: Assignment identity sentence (None clause)

- Source observation: `linkml.md` Obs 5.
- Spec text: "Two slot value assignments are identical if either (1) either is None (b) slot and value match" (file 02instances.md, section Identity conditions for ClassDefinition Instances; https://linkml.io/linkml-model/latest/docs/specification/02instances/).
- Review: The sentence is garbled ("(1) ... (b)"). Read literally, clause (1) makes any assignment with value None identical to any other assignment. Against that: the paragraph above states "prior to comparison, the representation is first *normalized* and all assignments whose value is `None` are removed", so no None assignment ever reaches this clause, and the formal condition printed directly after ("Assignment identity conditions") requires equal values and the same slot name. A careful reader takes the second formula. Editorial garble with a clear intended reading: CONFIRMED-NARROW.
- Lean: `assignmentIdentLiteral` and the `example` after it show that the literal clause makes `a=None` identical to `b=5`. It states exactly the literal reading; it holds by construction, so it proves nothing beyond the reading.
- Prior knowledge: none found in linkml-model or linkml issues.
- Minimal input: none.
- Implementations: NOT-TESTED. No implementation of the functional-syntax identity relation exists (the specification states it is not implemented as such, Part 6 "As the functional syntax is only intended for specification purposes").
- Field evidence: none.
- Impact class: NOT-TESTED; no implementation is affected.

### NLML-2: Path grammar bracket versus prose

- Source observation: `linkml.md` Obs 6.
- Spec text: "**Path** := **VariableName** [  **PathComponent** ]" (file 02instances.md, section Instance Accessor Syntax), together with "An path is a name of a variable denoting an instance followed by zero or more **PathComponent**s."
- Review: Part 1's BNF table says square brackets mean "zero or one", curly braces "zero or more". The grammar therefore admits at most one component, but the next sentence says "zero or more" and the examples `i.height.unit` and `i.relationships[0].related_to` have two components. The grammar and the prose cannot both hold; the intended reading is clear (curly braces). It is a normative grammar but with prose and examples agreeing on one reading: CONFIRMED-NARROW.
- Lean: `Path`, `parsePath`, `parsePathComps` implement zero or more; `path_height_unit` and `path_relationships` check the examples. Faithful to the chosen reading.
- Prior knowledge: none found.
- Minimal input: none (the path `i.height.unit` is the input).
- Implementations: NOT-TESTED, no implementation of this path syntax found in linkml or linkml-runtime (searched package sources for the grammar; none).
- Field evidence: none.
- Impact class: NOT-TESTED.

### NLML-3: SchemaDefinition table: `slot_definitions` and missing `types`

- Source observation: `linkml.md` Obs 11.
- Spec text: "An index to the collection of all slot definitions in the schema" (the description in the row for `slot_definitions`, file 03schemas.md, section SchemaDefinition: Normative subset metaslots). Skeleton in the same file: "slots=[...]," and "types=[...],". Metamodel comment, file meta.yaml, slot `slot_definitions`: "note the formal name of this element is slot_definitions, but it has alias slots, which is the canonical form used in yaml/json serializes of schemas."
- Review: The metamodel (delegated document, `meta.yaml`) states that the formal name is `slot_definitions` with alias `slots`, canonical in YAML and JSON. So the table is correct for the formal name, but Part 3 never says so, and the examples then use `slots`. `types` is missing from the table because in `meta.yaml` it is in `BasicSubset` but not in `SpecificationSubset`; yet Part 3, Part 4 (`m.types`) and every schema importing `linkml:types` use it. The result: a document that validates its own complete example against the table fails. Ambiguity with a clearly intended reading: CONFIRMED-NARROW.
- Lean: `complete_example_against_metamodel` shows `slots` and `types` rejected as inapplicable when the metamodel is built from the table. This expresses the defect faithfully, and it depends on the translator's choice to build the metamodel from the six tables only.
- Prior knowledge: closed issue https://github.com/linkml/linkml/issues/1594 ("do any schemas actually use the slot_definitions keyword, as opposed to slots"; answer "Use slots"). No issue about the missing `types` row.
- Minimal input: `cases/nlml11_slots.yaml` (uses `slots`, `types`), `cases/nlml11_slotdefs.yaml` (uses `slot_definitions`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-runtime `yaml_loader` into `SchemaDefinition`, SchemaView | 1.12.1 | `slots` and `types` load; `slot_definitions` rejected |

  Decisive line (outputs/NLML-3.linkml-runtime.txt): `ERROR TypeError SchemaDefinition.__init__() got an unexpected keyword argument 'slot_definitions'`; for the schema with `slots`: `loaded; slots: ['s1'] | types: ['Code']`.
- Field evidence: linkml#1594 above.
- Impact class: UNIFORM-REPAIR. All serializations use `slots` and `types`, as the examples do; the table's formal name is never used as a key. Affects authors of validators built from the table.

### NLML-4: URI and CURIE functions (CURIE is also a URI)

- Source observation: `linkml.md` Obs 16.
- Spec text: "if the input is already a URI, then return it" and "if the input is a CURIE, then expand it using the prefix map in *s*; this is known as *expansion*" (file 04derived-schemas.md, section URI and CURIE functions). Resolve: "if *V* is a URL, then retrieve from this location" / "if *V* is a CURIE, then expand using the rules below".
- Review: "a URI is a string that conforms to rfc3987", "a CURIE ... conforms to the W3 CURIE specification". `linkml:types` and `bar:A` match both. Read top to bottom, the first bullet always fires. The text gives no precedence between the two and no rule for which prefix is a scheme. This is exactly the ambiguity in the open issue linkml#3906. The intended reading is not stated in the document; I accept the translator's reading (declared prefix first) as what every implementation does (below). KNOWN rather than NORMATIVE because it is reported and open.
- Lean: `example_imports_literal` and `uri_example_literal` fail under the literal order; they express the reading as written.
- Prior knowledge: https://github.com/linkml/linkml/issues/3906 "Specification: Define parsing and serializing for uriorcurie" (open, Aug 2026): "`xsd:string` is a valid URI and a valid CURIE. If it is provided as a `uriorcurie`, how should a parser decide ...". Related, open: https://github.com/linkml/linkml/issues/2213 (wrong XSD type for URIorCURIE).
- Minimal input: `cases/nlml21_uris.yaml`; `cases/imp/main.yaml` (imports `loc:other` with `loc: ./`, where `loc` is also a syntactically valid URI scheme).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-runtime SchemaView `expand_curie`, Namespaces `uri_for` | 1.12.1 | declared prefix expanded; unknown prefix or full URI returned unchanged |
| SchemaView import resolution | 1.12.1 | `loc:other` and `linkml:types` resolved by CURIE expansion |

  Decisive lines (outputs/NLML-4.schemaview.txt): `expand_curie('bar:A') = 'http://example.org/bar/A'`; `expand_curie('urn:isbn:123') = 'urn:isbn:123'`; (outputs/NLML-4.schemaview-import.txt): `class FromOther present: True`.
- Field evidence: linkml#3906 comments (an SSSOM-Java rule set is cited as the sensible option, and mapping-commons/sssom#448); the thread says LinkML does not define where prefixes come from.
- Impact class: UNIFORM-REPAIR. The tested implementation expands declared prefixes first. Only one implementation family was available; others (linkml-java, linkml-scala) not tested.

### NLML-5: Metamodel ids unique rule compares a schema with itself

- Source observation: `linkml.md` Obs 18.
- Spec text: "not exists m' in **I**(*m*) and m' in **I**(*m*) and m'.id == m'.id" (file 04derived-schemas.md, section Rule: Ensure Metamodel ids are unique), preceded by "Each **m'** in **I**(*m*) must have a unique identifier, `m'.id`."
- Review: The formula quantifies one variable twice and compares it with itself, so it is false for every non-empty closure, and `I` is reflexive (`C*`), hence non-empty. The rule as written is therefore unsatisfiable by any schema, including the specification's own example, and the derivation procedure cannot proceed if a derivation rule is a precondition. The prose says what is meant (distinct schemas have distinct ids). Two readings (literal: all schemas fail; prose: only schemas with clashing ids fail) give different results on every input, so this is a normative rule that cannot be met: CONFIRMED-NORMATIVE.
- Lean: `uniqueIdsLiteral_unsatisfiable` proves the unsatisfiability under the literal formula; `uniqueIds` is the intended version. The first statement expresses the defect faithfully (the proof does not depend on the model beyond the reflexive closure).
- Prior knowledge: none found. (linkml#3988 "Schemas may be valid only when imported" is unrelated.)
- Minimal input: `cases/dup/main.yaml` imports `a.yaml` and `b.yaml`, which both carry `id: https://example.org/same`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView (`imports_closure`) | 1.12.1 | two schemas with the same id are accepted silently |
| gen-python, gen-json-schema | 1.12.1 | generate without error |

  Decisive line (outputs/NLML-5.schemaview.txt): `schema ids in closure: ['https://w3id.org/linkml/types', 'https://example.org/same', 'https://example.org/same', 'https://example.org/main2']`.
- Field evidence: none for this rule. Related duplicate-element reports under NLML-6.
- Impact class: DIVERGENT-CONSTRUCTED. Under the literal rule every schema is rejected, under the intended rule this input is rejected, and the implementation accepts it. Affects implementers who want to enforce the rule.

### NLML-6: CombineElements uses `e.id`

- Source observation: `linkml.md` Obs 19.
- Spec text: "E1ids = { e.id for e in E1 }" (file 04derived-schemas.md, section Algorithm: Combine Schemas). Also: "When copying an element `x` from an import into *m<sup>D</sup>*, the name `x.name` must be unique - if the same name has been used in another model, the derivation procedure fails, and an error is thrown."
- Review: Elements (`ClassDefinition`, `SlotDefinition`, ...) have no `id` metaslot in the metamodel; their identifier is `name` (Part 4 itself says "the identifier SlotDefinitionName is always `name`" for K). The rule right below Combine Import Closure says `x.name`. So the slip is clear and its intended reading is stated in the document: CONFIRMED-NARROW. The consequence of the rule it implements (duplicate names are an error) is a real divergence, below.
- Lean: `K`/`CombineElements` use `name`; the Lean model chooses the intended key by definition. Not a theorem about the slip.
- Prior knowledge: https://github.com/linkml/linkml/issues/3912 "SchemaView violates LinkML's own specification regarding multiple definitions" (open, Aug 2026) quotes this pseudocode (with `e.id`, reading it as the name) and the "must be unique" sentence and notes the implementation overrides instead of raising an error; https://github.com/linkml/linkml/issues/4289 (open): `gen-python` raises on a re-declared imported class, `gen-json-schema` silently drops the imported slots. The `e.id` slip itself is not reported.
- Minimal input: `cases/dup/main.yaml`, `a.yaml`, `b.yaml` (class `Dup` defined in both imports).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `all_classes` | 1.12.1 | no error; `Dup` from `b` wins |
| SchemaView `merge_imports` | 1.12.1 | no error; `Dup` from `a` wins |
| gen-python | 1.12.1 | no error; model contains `only_in_a` |
| gen-json-schema | 1.12.1 | no error; description "defined in b" |

  Decisive lines: `Dup.description: defined in b | attributes: ['only_in_b']` and `merge_imports -> Dup attrs: ['only_in_a']` (outputs/NLML-6.schemaview.txt); `"description": "defined in b",` (outputs/NLML-6.gen-json-schema.txt).
- Field evidence: linkml#3912 (also reports a third behaviour in SchemaLoader) and linkml#4289, both open.
- Impact class: DIVERGENT-CONSTRUCTED for the rule the pseudocode states (three tools pick different winners where the text requires an error; the tested paths do not raise). The id-versus-name slip alone has no observable effect.

### NLML-7: CombineSchemas drops prefixes and settings

- Source observation: `linkml.md` Obs 20.
- Spec text: "m.subsets = CombineElements(m1.subsets, m2.subsets)" (last line of the CombineSchemas pseudocode, file 04derived-schemas.md, section Algorithm: Combine Schemas), and "*m<sup>D</sup>* = **Aggregate**(**CombineSchemas**, **I**(*m*))" (Rule: Combine Import Closure).
- Review: `m = SchemaDefinition()` is filled with five element collections only, so `m^D` has no `id`, `prefixes`, `default_prefix`, `default_range`, `settings`. Part 4's own rules use `m.default_prefix` and `m.settings` of the asserted `m`, so they do not need `m^D` to carry them; but Part 6 walks the derived schema for `e.prefixes`, and Part 5 says validation takes `m^D`. The text also says the derived schema "may be a dynamic view". A gap, not a contradiction, and the repair is evident: CONFIRMED-NARROW.
- Lean: `combineSchemas` tag shows the literal derived schema loses the prefixes; the reading as written is modelled explicitly. Faithful to the literal pseudocode.
- Prior knowledge: none found for this algorithm. Related: https://github.com/linkml/linkml/issues/4135 and https://github.com/linkml/linkml/issues/4140 (open): which schema's `settings` interpolate structured patterns after imports.
- Minimal input: `cases/imp/main2.yaml` importing `cases/imp/other2.yaml`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `merge_imports` | 1.12.1 | root metadata and all prefixes kept; imported `settings` dropped; root `default_range` applied to imported elements |

  Decisive lines (outputs/NLML-7.schemaview.txt): ` prefixes: ['linkml', 'mn', 'oth', 'schema', 'shex', 'xsd']`, ` settings: ['root_setting']`, ` n.range of FromOther2 attribute n (induced): string` (the imported schema declares `default_range: integer`).
- Field evidence: linkml#4135 and #4140 are about the settings aspect.
- Impact class: UNIFORM-REPAIR for prefixes and metadata (the tested merge restores them). The imported `settings` and `default_range` are not carried, which differs from per-schema reading of the metamodel but is not decided by the text.

### NLML-8: Derived URIs: rule versus example

- Source observation: `linkml.md` Obs 21.
- Spec text: "For each class or slot, if a class_uri or slot_uri is not specified, then this is derived using the rules specified" and "`A.class_uri` = `http://example.org/bar/A`" (file 04derived-schemas.md, section Rule: Derived Class and Slot URIs; the example has `class_uri: bar:A` asserted for `A`).
- Review: The rule derives a value only if none is asserted, and the Element URI table gives a CURIE (`<m.default_prefix>:<SafeCamel(e.name)>`). The example shows an expanded URI for an asserted CURIE and for a derived one. The structural conformance rule requires only `UriOrCurie`, and the document says URIs "can be contracted to CURIEs". So the example is loose, the rule is not contradicted in a way that changes validity: CONFIRMED-NARROW (example against rule).
- Lean: `uri_example` and `uri_example_literal` encode the example under the two readings. Fine.
- Prior knowledge: none found.
- Minimal input: `cases/nlml21_uris.yaml` (the spec's example schema).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `get_uri` | 1.12.1 | `expand=False` gives CURIE (`bar:A`, `foo:B`), `expand=True` gives the example's values |

  Decisive lines (outputs/NLML-8.schemaview.txt): `class A class_uri asserted: bar:A | get_uri expand=False: bar:A | expand=True: http://example.org/bar/A`; `class B class_uri asserted: None | get_uri expand=False: foo:B | expand=True: http://example.org/foo/B`. After `merge_imports` the class URIs are not materialised (`B.class_uri = None`).
- Field evidence: none.
- Impact class: NO-EFFECT. Both forms are available on request; the derived values are computed, not stored.

### NLML-9: CombineSlots range row

- Source observation: `linkml.md` Obs 22.
- Spec text: "**A***(*r1*) ∩ **A***(*r2*)" (range row of the CombineSlotsMetaslots table, file 04derived-schemas.md, section Algorithm: Combine Slots).
- Review: **A** applies **P**, which adds `Any` to every element, so the intersection of two unrelated ranges contains `Any` and is never empty; it is a set while `range` holds one value; for types, `A` through `is_a`/`mixins` does not apply (types use `typeof`). So the row does not define a value. The text elsewhere gives no example. Under-specification with an evident intent (the more specific range wins), CONFIRMED-NARROW.
- Lean: `rangeMeet` implements a repaired reading; no theorem about the defect.
- Prior knowledge: none found.
- Minimal input: `cases/nlml22_23_24.yaml` (class `Child` narrows `v` from string to integer; slot `w2 is_a w` with integer versus string).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `induced_slot` | 1.12.1 | the most specific (usage or sub-slot) range replaces the ancestor's range |

  Decisive lines (outputs/NLML-9.schemaview.txt): `Child  induced v.range: integer`, `slot w2 is_a w: ... induced w2 range: integer`. No conflict reported for string versus integer.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation family). The implementation overrides rather than intersects.

### NLML-10: ApplySlotUsage is a no-op and the alias cannot apply

- Source observation: `linkml.md` Obs 23.
- Spec text: "for s' in { c.slot_usage, c.attributes}" followed by "s' = CombineSlots(d, s')"; and in DerivedSlot "d = SlotDefinition(name=s, alias=s)" (file 04derived-schemas.md, section Algorithm: Calculate Derived Slot). Prose: "The `ApplySlotUsage` function iteratively combines the value of the `slot_usage` and `attributes`".
- Review: The result of CombineSlots is stored in the loop variable and `d` is never updated, so as written ApplySlotUsage changes nothing and DerivedSlot ignores slot_usage and attributes, contradicting the prose just above. The loop also ranges over whole collections, not the entry for `s`. Even after repairing the assignment, `CombineSlots(d, s')` gives `d` precedence and `d` starts with `alias=s`, so an `alias` set in `slot_usage` can never take effect. Two readings give different derived slots on any schema with a slot_usage (literal: unchanged slot; prose: usage applied), so a normative algorithm does not do what the normative prose says: CONFIRMED-NORMATIVE. (The alias point alone would be NARROW.)
- Lean: tag `applySlotUsage` selects the no-op reading; the repaired function is the default. The model is the translator's; the no-op is plain from the text.
- Prior knowledge: none on the pseudocode. Related, open: https://github.com/linkml/linkml/issues/3917 (is_a versus mixin order for slot inheritance), https://github.com/linkml/linkml/issues/3654 (meaning of `alias` in a class context is undocumented).
- Minimal input: `cases/nlml22_23_24.yaml` (`Child.slot_usage.v` with `range: integer` and `alias: vv`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `induced_slot` | 1.12.1 | slot_usage applied, including `alias` |

  Decisive line (outputs/NLML-10.schemaview.txt): `Child induced v: range=integer alias=vv name=v`.
- Field evidence: the two open issues above concern the order and `alias`, not the no-op.
- Impact class: UNIFORM-REPAIR (one implementation family): it applies slot_usage and lets its alias win, against the literal text. Affects anyone implementing DerivedSlot from the pseudocode.

### NLML-11: AddMissingValues, undefined PK

- Source observation: `linkml.md` Obs 24.
- Spec text: "`PK(c)=None`" (second row of the AddMissingValues table, file 04derived-schemas.md, section Algorithm: Calculate Derived Slot, with postcondition `s.inlined=True`). `PK` is also used in 06mapping.md ("`PK(ClassDefinitionName)`").
- Review: `PK` is not defined anywhere. In `AddMissingValues(s, c)` the only `c` in scope is the owner class (DerivedSlot's `c`). Reading the owner class makes every slot of a class without an identifier inlined, including references like `related_to=Person&"SSN:456"`, which would then fail the Inlined check of Part 5; that cannot be intended. The intended reading (range class has no key) matches the metamodel description of `inlined` ("keyed or identified slot appears ... by value") and Part 6's use of PK on a class name. An undefined helper with one sensible reading: CONFIRMED-NARROW (when in doubt).
- Lean: `relationship_literal_inlined` shows the literal reading failing the Combined Example's reference. It states the literal reading and its consequence correctly.
- Prior knowledge: https://github.com/linkml/linkml/issues/3927 (open): `induced_slot()` does not materialise `inlined`, while `is_inlined()` applies "range class has no identifier, so inlined". Not about the specification text.
- Minimal input: `cases/nlml22_23_24.yaml` (class `Relationship` has no key; `related_to` has range `Person` with identifier; `note` has range `Keyless`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `is_inlined` | 1.12.1 | decided by the range class: reference to keyed `Person` not inlined, `Keyless` inlined |
| SchemaView `induced_slot` | 1.12.1 | `inlined` stays None (not materialised) |

  Decisive lines (outputs/NLML-11.schemaview.txt): `slot related_to range Person | induced.inlined: None | sv.is_inlined: False`; `slot note range Keyless | induced.inlined: None | sv.is_inlined: True`.
- Field evidence: linkml#3927.
- Impact class: UNIFORM-REPAIR. The implementation follows the range-class reading.

### NLML-12: Structured patterns use `s.syntax`

- Source observation: `linkml.md` Obs 25.
- Spec text: "If `p.interpolated` is True, then the value of `s.syntax` is *interpolated*, by replacing all occurrences of braced text `{VAR}`" and "If `p.interpolated` is not True, then the value of `s.syntax` is used directly." (file 04derived-schemas.md, section Rule: Generation of patterns from structured patterns).
- Review: In `meta.yaml`, `syntax` has `domain: pattern_expression`; a slot has `structured_pattern` (a pattern expression) but no `syntax`. The sentence's own first line names `p`. A slip with an evident meaning: CONFIRMED-NARROW.
- Lean: reading `p.syntax`; faithful as a repair, no theorem about the defect.
- Prior knowledge: none on the text. Related open issues on settings scope: linkml#4135, linkml#4140.
- Minimal input: `cases/nlml25_pattern.yaml`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `materialize_patterns` | 1.12.1 | uses `structured_pattern.syntax`, interpolates with `settings`, anchors unless `partial_match` |

  Decisive line (outputs/NLML-12.schemaview.txt): `quantity -> pattern: '^(?:\\d+[\\.\\d+] \\S+)$'`. For `interpolated: false` the implementation escapes the text (`raw -> pattern: '\\{float\\}x'`) instead of using it "directly"; a further small deviation from the wording.
- Field evidence: none about the slip.
- Impact class: UNIFORM-REPAIR.

### NLML-13: Calculate Permissible Values

- Source observation: `linkml.md` Obs 26.
- Spec text: "for e' in e.minus:" and "for q in e.reachable_from:" (file 04derived-schemas.md, section Algorithm: Calculate Permissible Values); "G = FilterEdges(p in g.relationship_types)".
- Review: The pseudocode `PVs` has no return; `minus` is applied before `concepts` and `reachable_from` add their values; `reachable_from` is 0..1 in the metamodel but is looped over; `include`, listed in the EnumDefinition table (and in `meta.yaml` as "included, after subtracting the minus set"), is not used; `ResolveQuery` filters on `g.` while taking `q`. The doc is internally inconsistent, and several repairs are obvious; the order question (minus before adding) is semantic. The maintainers have an open fix.
- Lean: tag `pvs` fixes the order as written with `include` unused. Faithful to the pseudocode.
- Prior knowledge: https://github.com/linkml/linkml-model/pull/296 "docs(spec): fixes for Calculate Permissible Values algorithm" (open, 28 Nov 2026) adds `include`, makes `reachable_from` conditional, and fixes the `r`/`q` and `g`/`q` typos; it does not add a return statement or reorder `minus`. Related: linkml-model PR #285 (open, open and dynamic enum semantics). So: KNOWN, partly fixed in an unmerged pull request, not on main.
- Minimal input: `cases/nlml26_enum.yaml` (inherits, minus, include, concepts).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView `induced_enum` | 1.12.1 | only own `permissible_values`; `inherits`, `minus`, `include` ignored |
| gen-json-schema | 1.12.1 | `Derived` enum is `["D"]`; enums built only from `include`/`minus` get no value list |
| gen-pydantic | 1.12.1 | `Derived` has only `D`; `Minus` and `Inc` become plain strings |

  Decisive lines: `Derived ['D']` and `Minus []` (outputs/NLML-13.schemaview.txt); `Derived {"description": "", "enum": ["D"], ...}` (outputs/NLML-13.generators.txt). By the specification (any reading) `Derived` is {A, B, C, D} and `Minus` is {A, C}.
- Field evidence: https://github.com/linkml/linkml/issues/1685 (open since Oct 2023, enum inheritance not implemented in several tools), https://github.com/linkml/linkml/issues/4304 (open, gen-pydantic builds an enum from its own values only), https://github.com/linkml/linkml/issues/2343 (open, no induction from `reachable_from`). These report that the algorithm's `inherits`, `include`, `minus` parts are not implemented; they do not concern the pseudocode defects.
- Impact class: DIVERGENT-CONSTRUCTED. Three generators agree with one another but differ from the specification on a constructed schema; the specific pseudocode defects (no return, ordering) cannot show in an implementation that does not implement the procedure.

### NLML-14: Check names not in "Types of checks"

- Source observation: `linkml.md` Obs 31.
- Spec text: "`TypeDesignator`" (last row of the "Types of checks" table, file 05validation.md, section Types of checks, with type INFERENCE); the check tables then use `UniqueKey`, `Abstract`, `Mixin`, `ApplicableSlot`, `DesignatedType`, `Permissible` and the `Deprecated...` names.
- Review: Confirmed by reading: none of those names is in the first table and `TypeDesignator` is used in no check table. The first table is a summary of check types (ERROR, WARNING, INFERENCE); the omission leaves the severity of several checks unspecified, but no check result is contradicted. CONFIRMED-NARROW.
- Lean: `DesignatedType = TypeDesignator` mapping in the model; no defect theorem.
- Prior knowledge: none found. (linkml#4106 concerns empty Rules and Uniqueness sections of the same part, not this.)
- Minimal input: none.
- Implementations: NOT-TESTED; the severity per check is a reporting detail and the implementation has no check registry in this form.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NLML-15: none_of for two operands is not XOR

- Source observation: `linkml.md` Obs 32.
- Spec text: "for lists of length 2 this is the same as the logical XOR operator" (file 05validation.md, section Boolean combinations of expressions), after "none_of: true if there does not exist a member of the operands that evaluates to true".
- Review: The definition gives NOR for two operands; the length-2 line is false (none_of of two false operands is true; XOR is false). The same section says for exactly_one_of that exactly one operand is true, which is XOR for two. Normative internal contradiction, already reported by a maintainer-acknowledged issue and with an open fix; not corrected on main. Verdict KNOWN (it would otherwise be CONFIRMED-NORMATIVE).
- Lean: `noneOf_two_not_xor` and `noneOf_two` are faithful (pure Boolean statements).
- Prior knowledge: https://github.com/linkml/linkml/issues/4106 (open): "Two-operand `none_of` is ¬(a ∨ b), i.e. NOR; XOR is two-operand `exactly_one_of`", with the maintainers asking for a pull request; https://github.com/linkml/linkml-model/pull/288 (open, 22 Oct 2026) "fix none_of to NOR".
- Minimal input: `cases/nlml32_noneof.yaml` (slot-level, operands `equals_string: a` and `equals_string: b`), data `x: c` where both operands are false; `cases/nlml32_classlevel.yaml` (class-level).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-validate (JSON Schema plugin) | 1.12.1 | `x=c` valid (NOR), `x=a` and `x=b` invalid; class-level `p=z q=z` valid |
| gen-pydantic | 1.12.1 | none_of ignored: a, b and c all accepted |
| gen-shacl | 1.12.1 | no constraint emitted |

  Decisive lines: `x=c` -> `No issues found`, and `'a' should not be valid under {'anyOf': [{'const': 'a'}, {'const': 'b'}]} in /x` (outputs/NLML-15.linkml-validate.txt); `x=c x='c'` (outputs/NLML-15.gen-pydantic.txt). XOR would make `x=c` invalid and `x=a` valid.
- Field evidence: linkml#2400, #3433, #4234 (open): SHACL, OWL and pydantic generators drop none_of. These explain why only one tool evaluates it.
- Impact class: UNIFORM-REPAIR. The only tool that evaluates none_of follows the definition (NOR), not the XOR sentence; the other generators do not evaluate it at all.

### NLML-16: DesignatedType fail condition versus its example

- Source observation: `linkml.md` Obs 34.
- Spec text: "`∃ v ∈ L(<V>): v ∉ Norm(A*(<Class>), ts.range)`" (Class Checks table, file 05validation.md, section Class Checks); the example concludes "This will pass the `DesignatedType` check, because:" ... "* `String^"Business" ∉ { ..., String^"Business", ... }`".
- Review: `<Class>` in the row is the class of the instance (`Organization`), so the check requires each designated value to be an ancestor-or-self of the instance's class. In the example the instance class is `Organization` and the value is "Business", a subclass; the example instead computes `A*(ClassDefinition&Business)`, the ancestors of the designated class, and then writes `∉` between two sets that contain the same element (so its last line is false as written). Under the table as written the example fails (Business is not an ancestor of Organization) and an ancestor value such as "Thing" would pass; under the example's computation the designated class must have the instance's class among its ancestors (subclass or same class passes, ancestor fails). The two readings differ on concrete values. Both the table and the worked example are normative-style text for validators, and they contradict each other: CONFIRMED-NORMATIVE.
- Lean: `designated_type_example` (intended passes) and `designated_type_example_literal` (literal fails) express the contradiction; depend on the translator's `Norm` and class-check model, which follow the table.
- Prior knowledge: none on this check. Related: https://github.com/linkml/linkml/issues/3701 (open, optionally allow unrecognised designated type and fall back to base class), closed linkml-model PR #262.
- Minimal input: `cases/nlml34_designated.yaml` and `cases/nlml34_org_{Business,Organization,Thing,Person}.yaml` (instance of class Organization, with `type` equal to a descendant, the class itself, an ancestor, an unrelated class).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-validate (JSON Schema) | 1.12.1 | Organization ok; Business, Thing, Person rejected (`type` must equal `Organization`) |
| linkml-runtime yaml_loader with gen-python classes | 1.12.1 | Business loads as an instance of `Business`; Organization ok; Thing and Person rejected |

  Decisive lines: `'Business' is not one of ['Organization'] in /type` (outputs/NLML-16.linkml-validate.txt); `type=Business -> Business type slot: Business` and `type=Thing ERROR Wrong type designator value: class Organization has no subclass with ['class_name']='Thing'` (outputs/NLML-16.gen-python.txt). Literal text would accept Thing and reject Business; the worked example accepts Business and rejects Thing.
- Field evidence: none about this check.
- Impact class: DIVERGENT-CONSTRUCTED. The two validation paths of the reference implementation disagree on "Business" (the example's own value), and both reject the ancestor value that the literal table would accept.

### NLML-17: Recommended checks test `required`

- Source observation: `linkml.md` Obs 35.
- Spec text: "`Recommended`  | `<slot>.required=True`" (the two Recommended rows of the Core checks table, file 05validation.md, section Core checks; the exact row is "| `=`   | `None`                             | `Recommended`  | `<slot>.required=True`").
- Review: The Recommended check has the fail condition of the Required check in both rows, so a missing required value is also reported as a warning and `recommended` is never consulted, although the "Types of checks" table lists Recommended as a WARNING and the metamodel has a `recommended` metaslot. Copy-and-paste slip, one sensible repair: CONFIRMED-NARROW.
- Lean: `required_recommended` shows the double report under the literal rows; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/nlml35_recommended.yaml` with `nlml35_data_empty.yaml` and `nlml35_data_reqonly.yaml`; driver `cases/run35.py`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml.validator JsonschemaValidationPlugin + RecommendedSlotsPlugin | 1.12.1 | missing required slot: error only; missing recommended slot: warning |

  Decisive lines (outputs/NLML-17.linkml-validator.txt): `ERROR jsonschema validation 'req' is a required property in /` and `WARN recommended slots Slot 'rec' is recommended on class 'C' in /`; with only `req` given, `rec` is still reported; `req` never appears as recommended.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (single implementation).

### NLML-18: Validate recursion

- Source observation: `linkml.md` Obs 36.
- Spec text: "Validate(i', mD, DerivedSlot(s', <Class>))" (file 05validation.md, section Validation procedure for instances).
- Review: `Validate(i, m, t)` takes a range `t` as third argument but is called with a slot; `mD` is passed where `m` is expected (and derived again); `DerivedSlot` takes three arguments (m, s, c) and gets two. The recursion only enters `<Class>(...)` instances; the sentence below ("If `i` is a Collection, then the match is performed against all members") covers matching of checks to members, but the recursion does not descend into the class instances inside a collection. The pseudocode is sloppy with a clear intent (check each value against the derived attribute and descend into members); CONFIRMED-NARROW.
- Lean: tag `collections` selects the no-descent reading. Faithful to the pseudocode.
- Prior knowledge: none found.
- Minimal input: `cases/nlml36_nested.yaml` with `nlml36_ok.yaml`, `nlml36_bad_nested.yaml` (error inside an inlined list member).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-validate (JSON Schema) | 1.12.1 | error inside a list member is found at `/relationships/0/since` |

  Decisive line (outputs/NLML-18.linkml-validate.txt): `'ABC' is not of type 'integer', 'null' in /relationships/0/since`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (single implementation): members of collections are validated.

### NLML-19: Datatype fail condition not negated

- Source observation: `linkml.md` Obs 37.
- Spec text: "**Conforms**(`<Value>`, `<Type>.uri`)" (Atomic Checks table, row Datatype, file 05validation.md, section Atomic Checks; column "Fail Condition").
- Review: Every other row of the column states a condition under which the check fails; here the condition is conformance. As written `Integer^23` fails and `Integer^"ABC"` passes, the opposite of Part 2 ("If `Integer` is a TypeDefinition mapped to the XSD type for integers, then this will be invalid"). Missing negation: CONFIRMED-NARROW.
- Lean: `integer_examples` and `integer_examples_literal`, faithful.
- Prior knowledge: none found.
- Minimal input: `cases/nlml36_bad_age.yaml` against `cases/nlml36_nested.yaml` (`age` is an integer).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-validate (JSON Schema) | 1.12.1 | `age: ABC` rejected, `age: 23` accepted |

  Decisive line (outputs/NLML-19.linkml-validate.txt): `'ABC' is not of type 'integer', 'null' in /age`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (trivially; no implementation follows the literal table).

### NLML-20: Collection forms use `inlined_as_dict` and `inlined_as_expanded_dict`

- Source observation: `linkml.md` Obs 39.
- Spec text: "* If `s.inlined_as_dict == False` then the form is `List`" (file 06mapping.md, section Collection Forms); also "`s.inlined_as_dict=True`" in AddMissingValues (04derived-schemas.md) and "This includes checking collections using `inlined_as_dict`." (05validation.md).
- Review: The collection-form rules select forms with `inlined_as_dict` and `inlined_as_expanded_dict`. Neither exists in `meta.yaml` (which has `inlined`, `inlined_as_list`, and `inlined_as_simple_dict` with `status: testing`, not in the normative subset table), and the section's claim that the latter two were "added to the metamodel in LinkML 1.5" is not true for `inlined_as_expanded_dict`. Reference implementation and metamodel agree with each other, not with the specification. Normative section against its own metamodel; the maintainers' reading is that it is an error (see issue). Verdict KNOWN.
- Lean: the translator's choice (explicit value, else `inlined` and not `inlined_as_list`) is a repair; no defect theorem.
- Prior knowledge: https://github.com/linkml/linkml/issues/4011 "Clarify correctness of mention to `inlined_as_dict`" and https://github.com/linkml/linkml/issues/4012 "Clean-up 'Collection Forms' specification section" (both open, Sept 2026; a participant writes that the whole section is "unreliable"); related: https://github.com/linkml/linkml/issues/4006, #4007, #4020 (precedence of `inlined` and `inlined_as_list`), #4017.
- Minimal input: `cases/nlml39_inlined_as_dict.yaml`, `nlml39_inlined_as_simple_dict.yaml`, `nlml39_inlined_as_list_false.yaml`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| SchemaView (loads SlotDefinition) | 1.12.1 | `inlined_as_dict` and `inlined_as_simple_dict`: TypeError; `inlined_as_list: false` loads |
| linkml-lint | 1.12.1 | `inlined_as_dict` is an error (valid-schema) |

  Decisive lines (outputs/NLML-20.schemaview.txt): `SchemaView: ERROR TypeError SlotDefinition.__init__() got an unexpected keyword argument 'inlined_as_dict'`; (outputs/NLML-20.linkml-lint.txt): `error    In classes > Container > attributes > items: Additional properties are not allowed ('inlined_as_dict' was unexpected)  (valid-schema)`.
- Field evidence: linkml#4011 and #4012.
- Impact class: WRONG-OR-DIVERGENT-REAL. A schema written to the specification's own metaslot is rejected by the specification's reference implementation, and users have reported it. Affects schema authors and implementers who follow Part 6.

### NLML-21: Atomic instances written with `&` in Part 6

- Source observation: `linkml.md` Obs 41.
- Spec text: "`<TypeDefinitionName>&<StringValue>`" (tr_J table, file 06mapping.md, section Mapping to JSON: Overview); Part 5's NodeKind row uses "`<Type>&<Value>`".
- Review: Part 2 defines `&` for references (InstanceOfReference) and `^` for type instances. The type rows in Part 6 (and the NodeKind and Deprecated rows of Part 5) use `&`; the same table already has separate `<ClassDefinitionName>&<StringValue>` rows. Editorial slip with a single intended reading: CONFIRMED-NARROW.
- Lean: `^` used. No defect theorem.
- Prior knowledge: none found.
- Minimal input: none. Implementations: NOT-TESTED (typo, no behaviour). Field evidence: none.
- Impact class: NOT-TESTED.

### NLML-22: Direct RDF translation, enum without meaning

- Source observation: `linkml.md` Obs 42.
- Spec text: "`<Enum>[<PV>]` *where* `PV.meaning=None`" with result "`Literal(V, Type)`" (file 06mapping.md, section Direct Translation of instance graphs to RDF).
- Review: `V` and `Type` appear nowhere in that row; the row after it uses `PV.meaning`. The intended result is a literal of the value's text; the datatype is not stated (xsd:string is the evident choice). Underspecified row with a clear intent: CONFIRMED-NARROW.
- Lean: translated as a plain `xsd:string` literal; choice of the translator.
- Prior knowledge: none found.
- Minimal input: `cases/nlml42_enum_rdf.yaml`, `cases/nlml42_data.yaml`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| linkml-runtime rdflib_dumper | 1.12.1 | value without meaning: plain string literal; with meaning: the meaning URI |

  Decisive lines (outputs/NLML-22.rdflib_dumper.txt): `ex:status "ACTIVE" .` and `ex:status2 sct:123 ;`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one dumper; the JSON-LD context path was only inspected, not run on data).

### NLML-23: `<slot>.range.inlined`

- Source observation: `linkml.md` Obs 44.
- Spec text: "`<slot>.range.inlined=True`" (Inlined row of the Core checks table, file 05validation.md, section Core checks); the Referenced row has "`<slot>.range.inlined=False`".
- Review: `inlined` is a slot metaslot (`domain: slot_definition` in `meta.yaml`), and `range` is a class, so `range.inlined` does not exist. Typo with one reading (`<slot>.inlined`): CONFIRMED-NARROW.
- Lean: `<slot>.inlined`. No defect theorem.
- Prior knowledge: none found. Minimal input, implementations, field evidence: none; NOT-TESTED (typo; the implementations' inlining decision is shown under NLML-11).
- Impact class: NOT-TESTED.

## Tools and versions

- Python 3.12.12 venv at `<scratch>/newdefects/new-linkml/venv` (about 220 MB; package cache deleted).
- linkml 1.12.1, linkml-runtime 1.12.1, jsonschema 4.26.0, pydantic 2.14.4, rdflib 7.6.0 (all from PyPI).
- `gh` (read-only issue and pull request queries on linkml/linkml and linkml/linkml-model); `curl` for raw files from GitHub.
- No Lean compilation was run.

## Not done

- No second, independent LinkML implementation was run: none exists on PyPI or npm (linkml-java, linkml-scala and Rust generators are not installable packages in a form usable here). All tests are of the reference implementation family.
- NLML-1, 2, 14, 21, 23: NOT-TESTED, no implementation of the relation, the path syntax or the check registry exists, or the entry is a typo.
- The JSON-LD context route of Part 6 (NLML-22) and the SHACL output (NLML-15, NLML-17) were not run on instance data.
- The claim that no mailing-list or Stack Overflow item exists is not checked beyond the GitHub trackers; LinkML has no mailing list I could search.
