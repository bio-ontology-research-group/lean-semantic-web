# JSON-LD 1.1 Processing Algorithms and API (second half: compaction, flattening, RDF conversion): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| JSON-LD 1.1 Processing Algorithms and API | W3C Recommendation, 16 July 2020 | https://www.w3.org/TR/json-ld11-api/ | `$DATA/semweb-audit-scratch/full/jsonld-rdf/src/json-ld11-api.html` (text: `json-ld11-api.txt`) |
| Errata page | dynamic page listing GitHub issues labelled ErratumRaised | https://w3c.github.io/json-ld-api/errata/ | `src/errata.html`; issue list `src/errata-issues.json` (29 issues); bodies of #549, #555, #586, #630, #674 in `src/issue-*.json` |
| JSON-LD 1.1 test suite (manifests and a sample of cases) | as served on 10 Dec 2026 | https://w3c.github.io/json-ld-api/tests/ | `src/tests/` (toRdf, fromRdf, flatten, compact manifests and the files of the cases checked) |

Scope of this module (as assigned): §4.3 Inverse Context Creation, §4.4 Term Selection, §6
Compaction Algorithms (6.1 Compaction, 6.2 IRI Compaction, 6.3 Value Compaction), §7 Flattening
Algorithms (7.1–7.4), §8 RDF Serialization/Deserialization Algorithms (8.1–8.6), the parts of §1.4
and §9 these algorithms use. §4.1–4.2 (context processing) and §5 (expansion) belong to another
agent and are parameters here; the active context is a data structure transcribed from §4.1.

Lean files: `Owl2Verify/SemWeb/Full/JsonLdRdf.lean` (imports all parts) and
`Owl2Verify/SemWeb/Full/JsonLdRdf/{Json,Context,Compaction,Flatten,ToRdf,FromRdf,Defaults,Tests,TestsCompact,TestsToRdf,TestsFromRdf}.lean`,
namespace `Owl2Verify.SemWeb.Full.JsonLdRdf`.

## Summary

- Inventory: 198 items (table below, one row per numbered step or step group, definition,
  data structure, option, error code and delegated operation).
- Status: 173 full, 12 simplified, 9 parameter, 4 omitted.
- Lean: about 3,300 lines in 12 files; 39 named theorems and 21 `example`s. All but two are
  proved by `decide +kernel`: the kernel runs the algorithm on the input and compares the
  result with the expected value through a hand-written decidable equality on JSON values
  (`JValue.decEq`). The two structural lemmas (`mget_mset`,
  `generateBlankNodeIdentifier_stable`) are proved with `simp` and induction. Axioms used:
  `propext`, `Classical.choice`, `Quot.sound` only.
- Every algorithm is an executable total function; recursion uses fuel (sized from the input's
  nesting depth or the number of triples) and running out of fuel returns the error
  `outOfFuel` instead of a result.
- The three most important limits, in plain words:
  1. Context processing and expansion are not part of this module. Every test starts from an
     expanded document and a hand-built active context, so a mistake in that hand translation
     would not be caught here.
  2. Numbers are exact decimals. The IEEE double rounding that real processors apply before
     writing `xsd:double` values, JSON canonicalisation (JCS) and JSON parsing are parameters;
     the instances used in the tests are simple stand-ins, not translations of RFC 8785 or
     ECMAScript number formatting.
  3. The spec's algorithms mutate shared maps through references. The model replaces
     references by explicit paths (node map position, or graph/node/property/index) and defers
     deletions; this is argued equivalent in the file headers and checked on the list tests
     (including one where triple order makes the difference visible), but the equivalence is
     not proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.4 | JSON-LD internal representation (arrays, maps, strings, numbers, booleans, null) | `JValue`, `JMap` | full | maps are ordered key lists; uniqueness of keys kept by `mset` |
| 1.4 | number ("long or double") | `JNum` | simplified | exact decimal `m × 10^e`; the long/double distinction is expressed by `JNum.hasNonZeroFraction` |
| 1.4 | scalar | `JValue.isScalar` | full | |
| 1.4 | blank node identifier ("begin with _:") | `isBlankNodeId` | full | |
| 1.4 | value object | `JValue.isValueObject` | full | |
| 1.4 | list object | `JValue.isListObject` | full | |
| 1.4 | graph object / simple graph object | `JValue.isGraphObject`, `JValue.isSimpleGraphObject` | full | |
| 1.4 | node object | `JValue.isNodeObject` | simplified | expanded-form reading: map without `@value`, `@list`, `@set` (the "top-most map with only @graph and @context" clause concerns unexpanded input) |
| 1.4 | keyword (JSON-LD 1.1 keywords and §1.4.2 `@preserve`) | `keywords`, `isKeyword` | full | list includes framing keywords used by `@preserve` documents |
| 1.4 | "Two maps are considered equal if they have equivalent map entries" | `jEquivF`, `jEquiv`, `containsEquiv`, `indexOfEquiv` | full | numbers compared by value (syntactic equality `JValue.decEq` is used only by the checks) |
| 1.4.1 | add value, steps 1–3 | `addValue`, `addValueOne` | full | |
| 1.4.1 | IRI compacting (defaults vocab true, reverse false) | `iriCompacting` | full | |
| 1.4.1 | IRI expanding | — | omitted | belongs to expansion (other agent); only use here is "a key expanding to @id" (`expandsToKeyword`) |
| 4.1 | active context fields (term definitions, base IRI, original base URL, inverse context, vocabulary mapping, default language, default base direction, previous context) | `ActiveContext` | full | null term definitions kept as `(term, none)` |
| 4.1 | term definition fields (IRI mapping, prefix, protected, reverse property flags, base URL, context, container, direction, index, language, nest, type mappings) | `TermDefinition` | full | language/direction mappings `Option (Option String)` to keep "present but null" |
| 4.1 | inverse context reset to null when context changes | `ActiveContext.getInverse` | simplified | cache honoured if present, otherwise recomputed; the reset discipline is the caller's (context processing) |
| 4.1.2 | Context Processing algorithm | `CompactParams.processContext` | parameter | other agent's part |
| 4.3.2 | step 1 result; step 2 default language | `inverseContextCreation` | full | |
| 4.3.2 | step 3 order "shortest term first ... lexicographically least" | `sortShortLex` | full | |
| 4.3.2 | step 3.1 null definition skipped | `inverseContextCreation` | full | |
| 4.3.2 | step 3.2 container key (sorted concatenation or @none) | `inverseContextStep` | full | |
| 4.3.2 | steps 3.3–3.9 container map / type-language map initialisation | `inverseContextStep` | full | a definition without IRI mapping is skipped (cannot occur for a non-null definition) |
| 4.3.2 | step 3.10 reverse property | `inverseContextStep` | full | |
| 4.3.2 | step 3.11 type mapping @none | `inverseContextStep` | full | |
| 4.3.2 | step 3.12 type mapping | `inverseContextStep` | full | |
| 4.3.2 | step 3.13 language and direction mapping | `inverseContextStep` | full | |
| 4.3.2 | step 3.14 language mapping | `inverseContextStep` | full | |
| 4.3.2 | step 3.15 direction mapping | `inverseContextStep` | full | |
| 4.3.2 | step 3.16 default base direction | `inverseContextStep` | full | see Observation 9 |
| 4.3.2 | step 3.17 otherwise | `inverseContextStep` | full | |
| 4.3.2 | step 4 return | `inverseContextCreation` | full | |
| 4.4.2 | steps 1–2 inverse context | `termSelection` via `getInverse` | full | |
| 4.4.2 | step 3 container map | `termSelection` | full | |
| 4.4.2 | step 4 (4.1–4.4) search containers × preferred values | `termSelection` | full | |
| 4.4.2 | step 5 return null | `termSelection` | full | |
| 6.1.2 | inputs and defaults (compactArrays, ordered false) | `compaction` | full | |
| 6.1.2 | step 1 type-scoped context | `compactionF` | full | |
| 6.1.2 | step 2 scalar | `compactionF` | full | null is also returned as is |
| 6.1.2 | step 3 (3.1–3.4) arrays | `compactionF` | full | |
| 6.1.2 | step 4 map | `compactionF` | full | |
| 6.1.2 | step 5 previous context | `compactionF` | full | |
| 6.1.2 | step 6 property-scoped context | `compactionF` | full | through the parameter |
| 6.1.2 | step 7 value compaction / @json | `compactionF` | full | |
| 6.1.2 | step 8 list in @list container | `compactionF` | full | |
| 6.1.2 | steps 9–10 inside reverse, result | `compactionF` | full | |
| 6.1.2 | step 11 type-scoped contexts | `compactionF` | full | through the parameter |
| 6.1.2 | step 12 ordering of entries | `compactionF` (`orderedIf`) | full | |
| 6.1.2 | step 12.1 @id | `compactionF` | full | |
| 6.1.2 | step 12.2 @type (2.1–2.6) | `compactionF` | full | |
| 6.1.2 | step 12.3 @reverse | `compactionF` | full | |
| 6.1.2 | step 12.4 @preserve | `compactionF` | full | "continue" supplied, Observation 5 |
| 6.1.2 | step 12.5 @index in @index container | `compactionF` | full | |
| 6.1.2 | step 12.6 @direction/@index/@language/@value | `compactionF` | full | |
| 6.1.2 | step 12.7 empty array | `compactionF`, `getNestResult`, `putNestResult` | full | |
| 6.1.2 | steps 12.8.1–12.8.3 item active property, nest result, invalid @nest value | `compactionF`, `getNestResult` | full | |
| 6.1.2 | steps 12.8.4–12.8.6 container, as array, compacted item | `compactionF` | full | |
| 6.1.2 | step 12.8.7 list objects | `compactionF` | full | `@index-value` read as `@index`, Observation 4 |
| 6.1.2 | step 12.8.8.1 @graph + @id container | `compactionF` | full | |
| 6.1.2 | step 12.8.8.2 @graph + @index container | `compactionF` | full | |
| 6.1.2 | step 12.8.8.3 @graph container, simple graph object | `compactionF` | full | |
| 6.1.2 | step 12.8.8.4 other graph objects | `compactionF` | full | |
| 6.1.2 | steps 12.8.9.1–12.8.9.3 map object, container key, index key | `compactionF` | full | container key chosen in the order @language, @index, @id, @type |
| 6.1.2 | step 12.8.9.4 language map | `compactionF` | full | |
| 6.1.2 | step 12.8.9.5 index map with @index | `compactionF` | full | |
| 6.1.2 | step 12.8.9.6 property-valued index | `compactionF`, `takeFirstValue` | full | as written (errata #674 open) |
| 6.1.2 | step 12.8.9.7 id map | `compactionF` | full | |
| 6.1.2 | step 12.8.9.8 type map (incl. 8.4 re-compaction) | `compactionF`, `takeFirstValue`, `expandsToKeyword` | simplified | "a key expanding to @id" checked as the keyword itself or a keyword alias of it (no general IRI expansion) |
| 6.1.2 | steps 12.8.9.9–12.8.9.10 @none key, add value | `compactionF` | full | |
| 6.1.2 | step 12.8.10 otherwise | `compactionF` | full | |
| 6.1.2 | step 13 return | `compactionF` | full | |
| 6.2.2 | inputs and defaults (value null, vocab and reverse false) | `iriCompaction`, `iriCompactionF` | full | fuel 2 covers the one level of recursion in step 4.16.1 |
| 6.2.2 | step 1 null var | `iriCompactionF` | full | |
| 6.2.2 | steps 2–3 inverse context | `iriCompactionF` | full | |
| 6.2.2 | step 4 condition (vocab and var in inverse context) | `iriCompactionF` | full | |
| 6.2.2 | step 4.1 default language | `iriCompactionDefaultLanguage` | full | |
| 6.2.2 | step 4.2 @preserve | `iriCompactionF` | full | |
| 6.2.2 | steps 4.3–4.4 containers, type/language | `iriCompactionF` | full | |
| 6.2.2 | step 4.5 @index | `iriCompactionF` | full | |
| 6.2.2 | step 4.6 reverse | `iriCompactionF` | full | |
| 6.2.2 | step 4.7 (4.7.1–4.7.8) list objects | `iriCompactionF`, `listCommonTypeLanguage` | full | |
| 6.2.2 | step 4.8 (4.8.1–4.8.7) graph objects | `iriCompactionF` | full | |
| 6.2.2 | step 4.9 (4.9.1–4.9.3) value / node objects | `iriCompactionF` | full | |
| 6.2.2 | step 4.10 @none | `iriCompactionF` | full | |
| 6.2.2 | step 4.11 @index, @index@set | `iriCompactionF` | full | |
| 6.2.2 | step 4.12 @language, @language@set | `iriCompactionF` | full | |
| 6.2.2 | step 4.13 @null | `iriCompactionF` | full | |
| 6.2.2 | steps 4.14–4.15 preferred values, @reverse | `iriCompactionF` | full | |
| 6.2.2 | step 4.16 @id / @reverse with @id value | `iriCompactionF` | full | |
| 6.2.2 | step 4.17 type/language value, @none, empty list @any | `iriCompactionF` | full | |
| 6.2.2 | step 4.18 @any | `iriCompactionF` | full | |
| 6.2.2 | step 4.19 underscore suffixes | `iriCompactionF` | full | |
| 6.2.2 | steps 4.20–4.21 term selection | `iriCompactionF` | full | |
| 6.2.2 | step 5 vocabulary mapping suffix | `iriCompactionF` | full | |
| 6.2.2 | steps 6–8 compact IRI | `iriCompactionF` | full | precedence of step 7.3 chosen, Observation 6 |
| 6.2.2 | step 9 IRI confused with prefix | `iriCompactionF` | full | |
| 6.2.2 | step 10 relative IRI | `iriCompactionF` + `CompactParams.makeRelative` | parameter | RFC 3986 relative reference computation is a parameter |
| 6.2.2 | step 11 return var | `iriCompactionF` | full | |
| 6.3.2 | step 1 result | `valueCompaction` | full | |
| 6.3.2 | steps 2–3 inverse context | `valueCompaction` | full | not used by later steps |
| 6.3.2 | step 4 language | `valueCompaction` | full | |
| 6.3.2 | step 5 direction | `valueCompaction` | full | |
| 6.3.2 | step 6 @id values | `valueCompaction` | full | |
| 6.3.2 | step 7 matching @type | `valueCompaction` | full | |
| 6.3.2 | step 8 type mapping @none / non-matching @type | `valueCompaction` | full | arrays of types (node objects) compacted element-wise |
| 6.3.2 | step 9 non-string @value | `valueCompaction` | simplified | applied only when `@value` exists, Observation 7 |
| 6.3.2 | step 10 matching language and direction | `valueCompaction` | simplified | same guard; case-insensitive comparison by ASCII lower-casing |
| 6.3.2 | steps 11–12 compact keys, return | `valueCompaction` | full | |
| 7.1.2 | identifier map reset | `flattening` (fresh `IdentifierIssuer`) | full | |
| 7.1.2 | steps 1–3 node map | `flattening` | full | |
| 7.1.2 | step 4 (4.1–4.4) named graphs | `flattening` | full | |
| 7.1.2 | steps 5–7 flattened | `flattening`, `onlyId` | full | |
| 7.2.2 | inputs and defaults (active graph @default, nulls) | `nodeMapGeneration` | full | |
| 7.2.2 | step 1 arrays | `nodeMapGenerationF` | full | |
| 7.2.2 | step 2 graph and subject node | `nodeMapGenerationF` | full | missing graph entry created, Observation 2 (errata #549) |
| 7.2.2 | step 3 relabel @type | `relabelTypes` | full | |
| 7.2.2 | step 4 value objects | `nodeMapGenerationF`, `addUnlessEquivalent` | full | no-op without a subject node, Observation 12 |
| 7.2.2 | step 5 list objects | `nodeMapGenerationF`, `appendTo` | full | |
| 7.2.2 | steps 6.1–6.2 id | `nodeMapGenerationF`, `NMState.relabel` | full | |
| 7.2.2 | steps 6.3–6.4 node | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.5 reverse relationship | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.6 reference | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.7 @type | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.8 @index, conflicting indexes | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.9 @reverse | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.10 @graph | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.11 @included | `nodeMapGenerationF` | full | |
| 7.2.2 | step 6.12 remaining properties "ordered by property" | `nodeMapGenerationF` | full | sorted by code point, Observation 3 (errata #586) |
| 7.3 | Merge Node Maps steps 1–3 | `mergeNodeMaps` | full | "merge" read as add-unless-equivalent, Observation 13 |
| 7.4.2 | steps 1–4 | `generateBlankNodeIdentifier` | full | |
| 7.4.2 | "generate a new unique blank node identifier" | `IdentifierIssuer.fresh` | full | counter scheme `_:b<n>` of the note |
| 8.1 | well-formed IRI (RFC 3987 ABNF) | `RdfParams.isWellFormedIri` | parameter | |
| 8.1 | well-formed blank node identifier (Turtle BLANK_NODE_LABEL) | `RdfParams.isWellFormedBNode` | parameter | |
| 8.1 | well-formed literal / language tag (BCP 47 §2.2.9) | `RdfParams.isWellFormedLang` | parameter | |
| 8.1.2 | step 1 graphs ordered by name | `deserializeJsonLdToRdf` | full | |
| 8.1.2 | step 1.1 skip ill-formed graph names | `deserializeJsonLdToRdf` | simplified | not applied to `@default`, Observation 1 |
| 8.1.2 | step 1.2 triples / RdfDataset.add | `deserializeJsonLdToRdf` | full | |
| 8.1.2 | steps 1.3, 1.3.1 subjects ordered, ill-formed skipped | `deserializeJsonLdToRdf` | full | |
| 8.1.2 | step 1.3.2.1 @type | `deserializeProperty` | full | |
| 8.1.2 | steps 1.3.2.2–1.3.2.4 keywords, blank node properties, ill-formed | `deserializeProperty` | full | |
| 8.1.2 | step 1.3.2.5 (5.1–5.3) values and list triples | `deserializeProperty` | full | |
| 8.2.2 | steps 1–2 node objects | `objectToRdfF` | full | |
| 8.2.2 | step 3 list objects | `objectToRdfF` | full | |
| 8.2.2 | steps 4–5 value, datatype | `objectToRdfF` | full | |
| 8.2.2 | step 6 ill-formed datatype | `objectToRdfF` | full | |
| 8.2.2 | step 7 ill-formed language | `objectToRdfF` | full | |
| 8.2.2 | step 8 @json | `objectToRdfF` + `RdfParams.canonicalJson` | parameter | JCS canonicalisation is a parameter |
| 8.2.2 | step 9 booleans | `objectToRdfF` | full | |
| 8.2.2 | step 10 doubles | `objectToRdfF` | full | formatting through `NumberFormatting` |
| 8.2.2 | step 11 integers | `objectToRdfF` | full | |
| 8.2.2 | step 12 xsd:string / rdf:langString | `objectToRdfF` | full | |
| 8.2.2 | step 13 (13.1–13.3) base direction (i18n-datatype, compound-literal) | `objectToRdfF` | simplified | rdf:value/rdf:language/rdf:direction objects made `xsd:string` literals, Observation 11 |
| 8.2.2 | steps 14–15 literal | `objectToRdfF` | full | a value still not a string gives null |
| 8.3.2 | steps 1–4 | `listToRdfF` | full | |
| 8.4.2 | inputs and defaults (ordered, rdfDirection, useNativeTypes, useRdfType) | `serializeRdfAsJsonLd` | full | processing mode added as an input (used by §8.5) |
| 8.4.2 | steps 1–4 initialisation | `SerState` | full | `usages` kept per graph outside the nil node |
| 8.4.2 | steps 5.1–5.6 per graph | `serializeRdfAsJsonLd` | full | default graph iterated first; each graph read as a set of triples |
| 8.4.2 | steps 5.7.1–5.7.2 subject node | `serializeTriple`, `SerState.ensureNode` | full | |
| 8.4.2 | step 5.7.3 compound literal subjects | `serializeTriple` | full | |
| 8.4.2 | step 5.7.4 object node | `serializeTriple` | full | |
| 8.4.2 | step 5.7.5 rdf:type | `serializeTriple` | full | |
| 8.4.2 | step 5.7.6 value | `serializeTriple` | full | |
| 8.4.2 | steps 5.7.7–5.7.8 append unless equivalent, reference | `serializeTriple`, `ValueRef` | simplified | reference to the existing equivalent item when not appended, Observation 10 |
| 8.4.2 | step 5.7.9 usages of rdf:nil | `serializeTriple` | full | |
| 8.4.2 | steps 5.7.10–5.7.11 referenced once | `serializeTriple`, `RefOnce` | full | |
| 8.4.2 | step 6.1 (6.1.1–6.1.6) compound literals | `processCompoundLiterals`, `processCompoundLiteral`, `rewriteClReference` | simplified | first `@value` of the rdf:value/language/direction entries, Observation 11 |
| 8.4.2 | steps 6.2–6.3 graphs with rdf:nil | `processLists` | full | |
| 8.4.2 | step 6.4.1–6.4.3 well-formed list node walk | `traverseList`, `isWellFormedListNode` | full | fuel = number of triples + 2 |
| 8.4.2 | steps 6.4.4–6.4.7 head rewrite, removal | `processLists`, `resolveRefs` | full | removal deferred, list items resolved at output (header note) |
| 8.4.2 | steps 7–9 result | `serializeRdfAsJsonLd`, `resolveNode` | full | |
| 8.5.2 | step 1 IRIs and blank nodes | `rdfToObject` | full | |
| 8.5.2 | steps 2.1–2.3 | `rdfToObject` | full | |
| 8.5.2 | step 2.4.1 xsd:string | `rdfToObject` | full | |
| 8.5.2 | step 2.4.2 xsd:boolean | `rdfToObject` | full | |
| 8.5.2 | step 2.4.3 xsd:integer / xsd:double | `rdfToObject` + `NumberFormatting.lexicalToNumber` | simplified | fall-through reading of step 2.4, Observation 8; lexical check is a parameter |
| 8.5.2 | step 2.5 JSON literal, invalid JSON literal | `rdfToObject` + `RdfParams.parseJson` | full | parsing is a parameter |
| 8.5.2 | step 2.6 i18n datatype | `rdfToObject` | full | |
| 8.5.2 | step 2.7 language-tagged string | `rdfToObject` | full | |
| 8.5.2 | step 2.8 datatype | `rdfToObject` | full | |
| 8.5.2 | steps 2.9–2.11 | `rdfToObject` | full | |
| 8.6 | coercion of numbers, booleans, strings | `objectToRdfF` steps 9–12 | full | |
| 8.6 | canonical lexical form of an integer | `canonicalIntegerDecimal` (`NumberFormatting.toIntegerLexical`) | full | exact on decimals |
| 8.6 | canonical lexical form of a double (mantissa, E, exponent, 0.0E0, 15 digits) | `canonicalDoubleDecimal` (`NumberFormatting.toDoubleLexical`) | simplified | exact decimal rounding, ties away from zero; the IEEE rounding of the JSON number is not done |
| 8.6 | "xsd:double's value space is defined by the IEEE double-precision 64-bit floating point type" | `NumberFormatting` | parameter | |
| 8.6 | canonical lexical form of booleans | `objectToRdfF` step 9 | full | |
| 8.6 | canonical lexical form of a JSON literal | `RdfParams.canonicalJson` | parameter | |
| 8.6 | XML Schema lexical spaces of xsd:integer / xsd:double | `parseDecimalLexical` | full | INF/NaN map to "no JSON number" |
| 8.6 | "forward slashes MUST NOT be backslash-escaped" | — | omitted | JSON serialisation of output is outside the algorithms |
| 9.1 | compact() steps 4–9 | `compactApi` | full | steps 1–3 and 10 (promises, remote documents, serialisation) omitted, see next row; expansion is a parameter |
| 9.1 | promises, remote documents, documentLoader, serialisation (compact/flatten/toRdf/fromRdf steps 1–3 and last) | — | omitted | not algorithmic content |
| 9.1 | expand() | `expand` argument of the API functions | parameter | other agent's part |
| 9.1 | flatten() steps 4–6 | `flattenApi` | full | |
| 9.1 | toRdf() steps 2–6 | `toRdfApi` | full | |
| 9.1 | fromRdf() step 2 | `fromRdfApi` | full | |
| 9.2 | RdfDataset (defaultGraph, add, iterable) | `RdfDataset`, `RdfDataset.add` | full | `graphName MUST be well-formed` checked by the caller (§8.1 step 1.1) |
| 9.2 | RdfGraph (add, iterable), RdfTriple, RdfLiteral | `RdfGraph`, `RdfGraph.add`, `RdfTriple`, `RdfObject`, `RdfLiteral` | full | `add` keeps set semantics |
| 9.3 | JsonLdOptions members used here (base, compactArrays, compactToRelative, ordered, processingMode, produceGeneralizedRdf, rdfDirection, useNativeTypes, useRdfType) | `JsonLdOptions`, `RdfDirection` | full | WebIDL defaults |
| 9.3 | documentLoader, expandContext, extractAllScripts, frameExpansion | — | omitted | expansion and loading options |
| 9.6.2 | error codes raised in §6–§8 (invalid @nest value, IRI confused with prefix, conflicting indexes, invalid JSON literal, invalid language-tagged string, invalid base direction) | `JsonLdError` | full | |

Counts: 198 rows; full 173, simplified 12, parameter 9, omitted 4.

## Validation

All checks are in `Owl2Verify/SemWeb/Full/JsonLdRdf/Tests.lean` (examples, structural facts),
`TestsCompact.lean`, `TestsToRdf.lean` and `TestsFromRdf.lean`, and are proved by
`decide +kernel` (the algorithm is run on the input), unless noted.

Document examples:
- §4.3/§4.4 Example 14 (inverse context of a language-map term): `example14_inverse`;
  Example 15: `example15_term_selection`; Example 16: `example16_inverse`; Example 17:
  `example17_term_selection`, `example17_iri_compaction`; Example 18:
  `example18_term_selection`, `example18_iri_compaction`; Example 19:
  `example19_term_selection`.
- §8.6 Example 22 (canonical JSON literal `[56,{"1":[],"10":null,"d":true}]`, with the test
  instance of the JCS parameter): `example22_canonical_json`.
- §8.6 statement "An xsd:double with a value of 2.0 will ... result in an xsd:integer with a
  value of 2": `double_two_roundtrips_to_integer`.
- §8.6 canonical forms: zero, 5.3, 10^21, rounding to 15 fraction digits, integer form,
  `INF` (unnamed `example`s).

Test-suite cases (input transcribed by hand in expanded form; contexts as active contexts):
- compact: #t0005 `compact_t0005` and through compact() `compact_api_t0005`; #t0009
  `compact_t0009`; #t0029 `compact_t0029`; #te002 (error "IRI confused with prefix")
  `compact_te002`; #t0001 `compact_api_t0001_literal` (shows the text and the test disagree,
  Observation 14).
- flatten: #t0001 (example), #t0037 `flatten_t0037`, #te001 (error "conflicting indexes")
  `flatten_te001`; blank node relabelling and flatten() with a context (examples).
- toRdf: #t0001 `toRdf_t0001`, #t0004 `toRdf_t0004`, #t0013 `toRdf_t0013`, #t0015
  `toRdf_t0015`, #t0022 `toRdf_t0022`, #tli02 `toRdf_tli02`, #tjs01 `toRdf_tjs01`;
  rdfDirection i18n-datatype and compound-literal, produceGeneralizedRdf false (examples).
- fromRdf: #t0001 `fromRdf_t0001`, #t0002 `fromRdf_t0002`, #t0004 `fromRdf_t0004`, #t0010
  `fromRdf_t0010`, #t0017 `fromRdf_t0017`, #t0018 `fromRdf_t0018`, #t0028 `fromRdf_t0028`,
  #t0022 `fromRdf_t0022` (named graph, duplicate triple), #tjs01 `fromRdf_tjs01`, #tjs08 (error "invalid JSON literal", example), #tli01
  `fromRdf_tli01` and with the triples reversed `fromRdf_tli01_reversed`; a named graph,
  compound-literal decoding, and a toRdf→fromRdf round trip of a list (examples).

Structural facts: `mget_mset` (reading back a set entry), `generateBlankNodeIdentifier_stable`
(§7.4: a relabelled identifier keeps its label), `inverse_empty` (empty context, empty inverse
context).

Earlier audit: there is no earlier JSON-LD fragment module or report
(`audit/semweb/README.md` lists JSON-LD as not audited), so no earlier finding is re-stated.

## Stated claims not proved

- §4.4.1: "Ties between terms that have the same mappings are resolved by first choosing the
  shortest terms, and then by choosing the lexicographically least term ... these ties are
  resolved automatically because they were previously resolved when the Inverse Context
  Creation algorithm was used" (only checked on examples).
- §6.1: compaction "must result in shortening any applicable IRIs to terms or compact IRIs, any
  applicable keywords to keyword aliases, and any applicable JSON-LD values expressed in
  expanded form to simple values"; and the usual expectation that expanding a compacted
  document gives back the expanded input (needs the expansion algorithm).
- §7.4: generated blank node identifiers are "unique" and existing ones are "consistently
  remapped ... avoiding collisions" (not proved; true for the counter scheme only if every
  input label is relabelled, which Node Map Generation does).
- §8.1 note: "all blank node identifiers will be normalized using the Generate Blank Node
  Identifier algorithm and automatically adhere to this form".
- §8.2 note to step 11: "It follows from the previous step that value has no non-zero
  fractional part" (true by construction of `objectToRdfF`, not stated as a theorem).
- §8.6: the informal round-tripping statements ("lossless data round-tripping cannot be
  guaranteed"); only the 2.0 example is checked.
- Adequacy of the fuel bounds (an input that runs out of fuel gives `outOfFuel`; none of the
  checked cases does).
- Equivalence of the path/deferred-deletion model of references with the spec's reference
  semantics (§7.2, §8.4).

## Observations

1. §8.1.2 step 1.1: "If graph name is not well-formed, continue with the next graph name-graph
   pair." The node map key of the default graph is `@default`, which is neither an IRI nor a
   blank node identifier, so the step read literally drops the whole default graph. Choice:
   the check is not applied to `@default`. Not in the errata list; new (editorial).
2. §7.2.2 step 2: "Reference the map which is the value of the active graph entry of node map"
   — when step 6.10 recurses with a new graph name, and when toRdf() step 4 starts from "a new
   map node map" without an `@default` entry, that entry does not exist. Choice: create it
   empty. Already raised as errata issue #549 (open).
3. §7.2.2 step 6.12: "for each key-value pair property-value in element ordered by property".
   Choice: code-point order, which fixes blank node numbering. Already raised as errata #586
   (open; its reporter notes toRdf test c019 passes only without sorting).
4. §6.1.2 step 12.8.7.2.2: "If expanded item contains the entry @index-value, then add an entry
   ... and value is value." There is no `@index-value` entry and no variable *value*. Choice:
   the `@index` entry and its value. Not in the errata list; new (editorial).
5. §6.1.2 step 12.4: "Add compacted value as the value of @preserve in result unless expanded
   value is an empty array." Unlike every other keyword branch it does not say "continue", so
   read literally `@preserve` falls through to steps 12.7–12.8 and is processed again as a
   property. Choice: continue after 12.4. Not in the errata list; new (editorial).
6. §6.2.2 step 7.3: "If either compact IRI is null, candidate is shorter or the same length but
   lexicographically less than compact IRI and candidate does not have a term definition in
   active context, or if that term definition has an IRI mapping that equals var and value is
   null, set compact IRI to candidate." The grouping of "and"/"or" is not determined. Choice:
   (compact IRI null or candidate better) and (no term definition for candidate, or its IRI
   mapping equals var and value is null). New (ambiguity).
7. §6.3.2 steps 9–10 speak of "the value associated with the @value entry" but the algorithm
   is also called (from §6.1 step 7) on node objects that have `@id` and other entries; such a
   value has no `@value`, and step 9 ("the value of the @value entry is not a string") is then
   true of a missing value. Choice: steps 9–10 apply only when `@value` exists (the result
   stays a map and compaction continues). Related to errata #653 (open, "Value compaction seems
   to do a lot of unnecessary work"); the specific gap appears new.
8. §8.5.2 step 2.4/2.5: "If useNativeTypes is true [2.4.1–2.4.3]. Otherwise, if processing mode
   is not json-ld-1.0, and value is a JSON literal ..." Read literally, with useNativeTypes true
   steps 2.5–2.8 never run, so a language-tagged string loses its language, a JSON literal is
   not parsed, any other datatype is dropped, and when 2.4.3 does not apply the "converted
   value" is the RDF literal itself rather than a JSON value. fromRdf test #t0028 expects the
   language, datatypes and parsed JSON to be kept. Choice: steps 2.5–2.8 apply whenever no
   sub-step of 2.4 applied (`fromRdf_t0028` confirms the test expectation). Errata #555 (closed)
   covers values such as `INF` that cannot become JSON numbers, not this structural gap;
   possibly new.
9. §4.3.2 step 3.16.1 builds the key from the step-2 variable *default language*, which is
   `@none` when there is no default language (key `@none_ltr`), while §6.2.2 step 4.1.1 builds
   it from "the active context's default language" (giving `_ltr`). The two never meet; the
   term is still found through the `@none` entry of step 3.16.3. Choice: both literal. New,
   harmless.
10. §8.4.2 step 5.7.8: "If there is no item equivalent to value ..., append a reference to value
    to the array." When an equivalent item exists, the usage maps of steps 5.7.9–5.7.11 still
    reference *value*, which is then in no array, so later rewrites of it would have no effect.
    Because the input graphs are sets (the model reads a triple list without repetitions,
    §8.4 step 5.7), two node objects are equivalent only for the same triple, so this cannot
    affect list conversion; it can only arise for distinct literals with equivalent values
    (for example `"1"` and `"01"` as xsd:integer with useNativeTypes), which are never
    rewritten. Choice: reference the existing equivalent item. New, harmless. (fromRdf test
    #t0022 "list from duplicate triples" passes only because the duplicate N-Quads line
    disappears when the input is read as a dataset; with the duplicate kept, step 5.7.10 would
    mark the list head as referenced twice and the list would not be converted.)
11. §8.4.2 step 6.1.6.2: "Add an entry to cl reference for @value with the value taken from the
    rdf:value entry in cl node" — that entry is an array of value objects, not a value.
    Choice: the `@value` of its first item (same for 6.1.6.3–4). Conversely §8.2.2 step
    13.3.2–4 uses "the value of @value in item" (a JSON string) as a triple object. Choice:
    an `xsd:string` literal. New (editorial).
12. §7.2.2 steps 4.1 and 5.3 write to *subject node*, which is null for a value or list object
    with no active subject (for example directly inside `@graph`). Choice: nothing is
    recorded. New (corner case; expansion normally removes such values).
13. §7.3 step 2.2.2: "merge each element from values into the values for property" does not
    say whether duplicates are kept. Choice: add unless an equivalent element is present. New
    (editorial).
14. §9.1 compact() step 9.3: "If context was not null, add an @context entry to compacted output
    and set its value to the provided context." For compact test #t0001 (context
    `{"@context": {}}`) this gives `{"@context": {}}`, while the test expects `{}`; it is also
    unclear whether "provided context" means the argument or the value unwrapped in step 6.
    Choice: literal, unwrapped value (`compact_api_t0001_literal`). Possibly a spec/test
    mismatch; not in the errata list.
15. §1.4.1 "IRI compacting": "passing active context, var, value (if supplied), vocab, and
    result" — "result" should be "reverse". Choice: reverse. New (editorial).
16. §4.4.3 (non-normative) Examples 15 and 18 are internally inconsistent: Example 15's value
    has an `@type` yet the inputs use `@language` and "en"; Example 18 says "The value map will
    be set to {"@none": "t"}" and then that "no key in preferred values matches", although its
    preferred values contain `@none` (the actual value map is empty, and the algorithm returns
    null as the example concludes). The examples also omit the `@any` that §6.2 step 4.18
    always appends. The checks use the arguments as printed. New (editorial).
17. §4.3.2 step 3: "For each key term and value term definition in the active context" while
    §4.1 describes the term definitions as an array. Choice: a list of (term, definition)
    pairs. Already errata #630 (open).
