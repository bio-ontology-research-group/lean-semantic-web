# JSON-LD 1.1 Framing: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| JSON-LD 1.1 Framing (An Extension to the Application Programming Interface for the JSON-LD Syntax) | W3C Recommendation 16 July 2020 | https://www.w3.org/TR/json-ld11-framing/ | `semweb-audit-scratch/full/jsonld-framing/src/json-ld11-framing.html` (text dump `json-ld11-framing.txt`) |
| Editor's draft (compared only, not translated) | repository snapshot fetched 11 Dec 2026 | https://w3c.github.io/json-ld-framing/ | `src/ed-index.html` (text dump `src/ed.txt`) |
| Framing test manifest and test files | live, fetched 11 Dec 2026 | https://w3c.github.io/json-ld-framing/tests/frame-manifest.jsonld | `src/frame-manifest.jsonld`; test files in `src/repo/json-ld-framing-main/tests/frame/` |
| Errata page | live, fetched 11 Dec 2026 | https://w3c.github.io/json-ld-framing/errata/ | `src/repo/json-ld-framing-main/errata/index.html` |

The errata page fills its lists from GitHub issues by script; the saved page lists no errata
and none were transcribed. The editor's draft has the same text as the Recommendation in every
step quoted under Observations (checked by search), so none of the observations is fixed there.

Normative text used from other documents (JSON-LD 1.1 API §7.2 Node Map Generation, §7.3
Merge Node Maps, §7.4 Generate Blank Node Identifier; JSON-LD 1.1 §9.3 Frame Objects and §9.6
Value Patterns) was read from the copies saved by the expansion translation
(`semweb-audit-scratch/full/jsonld-expand/src/json-ld11-api.txt`, `json-ld11.txt`).

## Summary

- Inventory: 182 normative items (one row each below): 158 full, 8 simplified, 13 parameter,
  3 omitted (before the completion pass of December 2026: 178 items, 150 / 9 / 12 / 7). "full" for a step whose text had to be read one way rather than another means
  the step is translated completely under the reading recorded in Observations.
- Lean: 9 files, about 3,590 lines, namespace `Owl2Verify.SemWeb.Full.JsonLdFraming`
  (`Owl2Verify/SemWeb/Full/JsonLdFraming.lean` and
  `Owl2Verify/SemWeb/Full/JsonLdFraming/{Json,Grammar,NodeMap,Algorithm,Api,Examples,TestSuite,Completion}.lean`).
  The module imports none of the other JSON-LD modules (they were being edited concurrently); it
  reuses their design (ordered-entry maps, fuel, decimal numbers).
- 126 theorems (99 before the completion pass), no `example`s. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`. The
  end-to-end checks run in the kernel with `decide +kernel`.
- Validation: 25 checks on the 20 examples of §2 that give input, frame and output (all of
  them), and 50 test-suite cases (47 positive incl. 4 in json-ld-1.0 mode, 3 negative, 1
  1.0-compatibility divergence), plus 6 theorems showing that the literal reading of a step
  gives a different result and 3 stating the alternative readings recorded after review.
- The three most important limits:
  1. Expansion, compaction, context processing, inverse context creation and document loading
     are parameters. All checks therefore run on hand-written expanded input and frames and
     compare the framing result before compaction; §5.1 steps 1-13 and 19 are checked only for
     the post-processing pieces (steps 17, 18, 20, 21).
  2. Where the text cannot be executed as written (about twenty places, Observations O1-O24)
     the translation follows the reading that reproduces the examples and the test suite; seven
     of these choices are switchable (`Readings`) and the literal or alternative variant is shown
     to give a different result.
  3. Recursion uses fuel. For the Framing Algorithm the fuel is the number of (graph, node)
     pairs plus two, with an informal argument that this suffices; it is not proved, and an
     exhausted run returns an error, never a result.

## Coverage table

Lean names are in namespace `Owl2Verify.SemWeb.Full.JsonLdFraming`; file abbreviations:
J = `Json.lean`, G = `Grammar.lean`, N = `NodeMap.lean`, A = `Algorithm.lean`, P = `Api.lean`.

### §1.4 Terminology, §1.4.1 Algorithm terms, §1.5 Keywords

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.4 | array, boolean, JSON object (map), null, string; internal representation | J `JValue`, `JObj` | full | maps as ordered entry lists |
| 1.4 | number ("long or double") | J `JNum` | simplified | exact decimal; floating point not modelled (framing only copies numbers) |
| 1.4 | scalar | J `JValue.isScalar` | full | |
| 1.4 | IRI, IRI reference, relative IRI reference | `isIRI` argument of `validateFrame`, `framingF`, `frameResults` | parameter | [RFC3987]; tests use the fixture `Examples.testIsIRI` |
| 1.4 | blank node identifier ("begin with _:") | J `isBlankNodeId` | full | |
| 1.4 | default object ("a map that has a @default key") | G `isDefaultObject` | full | |
| 1.4 | frame, frame object | G `frameObjectOk` | simplified | the additions of §4.1.1 only; the base JSON-LD grammar is delegated (translated in JsonLdExpand `Grammar`) |
| 1.4 | node object | G `isNodeObject` (literal "or": `isNodeObjectLiteralOr`) | full | position facts (outside a context, top-most map) are arguments; "or" read as "and" (O26); checked by `nodeObject_cases`. Completion pass |
| 1.4 | node reference ("having only the @id key") | G `isNodeReference`, `nodeReferenceId?` | full | |
| 1.4 | value object | G `isValueObject` | full | |
| 1.4 | keyword | J `isKeyword` | full | JSON-LD 1.1 keywords, framing keywords, `@preserve` |
| 1.4 | processing mode | G `ProcessingMode` | full | |
| 1.4 | JSON-LD value, typed value, language-tagged string | G `isJsonLdValue`, `isTypedValue`, `isLanguageTaggedString` | full | on value objects; [RFC3987] and [BCP47] well-formedness are parameters; `jsonLdValue_cases`. Completion pass |
| 1.4 | literal, dataset, datatype IRI, default graph, graph name, named graph, node, object, property, RDF graph, resource, subject, triple, list, Linked Data, base IRI, blank node | - | omitted | RDF-level terms imported from RDF 1.1 Concepts and other documents; framing works on the JSON-LD internal representation and never uses them |
| 1.4.1 | active property | argument `activeProperty` of A `framingF` | full | |
| 1.4.1 | explicit inclusion flag | G `FramingState.explicit` | full | |
| 1.4.1 | framing state | G `FramingState` | full | plus `subjectStack` (O9) |
| 1.4.1 | input frame | argument of A `framingF` | full | |
| 1.4.1 | IRI compacting | P `Processors.compactIri` | parameter | JSON-LD 1.1 API IRI Compaction |
| 1.4.1 | JSON-LD input | P `JsonLdInput` | full | |
| 1.4.1 | map of flattened subjects | G `FramingState.subjectMap` | full | |
| 1.4.1 | object embed flag | G `FramingState.embed`, `Embed` | full | |
| 1.4.1 | omit default flag | G `FramingState.omitDefault` | full | |
| 1.4.1 | omit graph flag | G `JsonLdOptions.omitGraphFlag` | full | |
| 1.4.1 | require all flag | G `FramingState.requireAll` | full | |
| 1.5 | the framing keywords @default, @embed, @explicit, @null, @omitDefault, @requireAll | J `framingKeywords` | full | |
| 1.5 | @embed values @always, @once, @never; "Any other value ... invalid @embed value error" | G `embedOfValue`, `flagScalar` | full | booleans also accepted (O3) |
| 1.5 | @explicit, @omitDefault, @requireAll override the flags | G `boolFlag`; A `framingF` step 2, `addDefault` | full | non-boolean values read as false (O7) |
| 1.5 | @default (default value of an output property) | A `addDefault` | full | |
| 1.5 | @null ("a value of null should be returned, which would otherwise be removed when Compacting") | P `replaceNull` | full | |
| 1.5 | "All JSON-LD tokens and keywords are case-sensitive" | string equality throughout | full | |

### §3 Conformance

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 3 | a conforming processor performs Framing consistently with the algorithms | the module | full | |
| 3 | MUST NOT correct malformed IRIs or language tags | - | full | the translation never rewrites IRIs; language tags are only lower-cased for comparison (§4.3) |
| 3 | processing mode from @version; processing mode conflict error | P `Processors.processContext` | parameter | raised inside context processing |
| 3 | "steps also apply to keyword aliases" | P `Processors.expandsToGraph` | simplified | algorithms run on expanded data, which has no aliases; only step 13 sees unexpanded keys (handled by the parameter) |

### §4.1.1 Frame grammar

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.1.1 | framing keywords as node-object entries, preserved by expansion | G `flagEntriesOk` | full | preservation itself is expansion (parameter); the API's literal expansion steps drop top-level flags (O25, review NJLDF-39) |
| 4.1.1 | default object as value of non-keyword entries; @default MAY be @null or [@null] | G `patternElementOk`, `defaultObjectOk` | full | @null, [@null] and their expanded forms checked; "other values allowed in the grammar for values of entry keys expanding to IRIs" is the parameter `iriValueOk` (JSON-LD 1.1 §9); `defaultObject_cases`. Completion pass (was simplified) |
| 4.1.1 | "All other entries of a default object MUST be ignored" | A `addDefault` | full | `addDefault_ignores_other_entries`. Row added in the completion pass |
| 4.1.1 | "Processors MUST preserve this value when expanding" (@default values, @type default objects) | P `Processors.expand` | parameter | expansion with frameExpansion. Row added in the completion pass |
| 4.1.1 | @id/@type may be {}, IRI, [{}], array of IRIs; @type may be a default object with IRI | G `idValueOk`, `typeValueOk` | full | |
| 4.1.1 | JSON-LD 1.1 §9.6 value patterns (@value/@language/@direction/@type: {}, [{}], [], strings) | G `patternElementOk` | full | |
| 4.1.1 | merged node definitions vs default graph depending on top-level @graph | P `frameResults`, `frameApi` step 13 | full | |
| 4.1.1 | nodes that name a graph extend framing to that graph when the frame has @graph | A `framingF` step 5 | full | |

### §4.1.2 Framing Algorithm

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.1.2 | inputs: state, subjects, frame, parent, active property, optional ordered | A `framingF` | full | parent returned; embedded-node record threaded (O9) |
| 4.1.2 | adding to parent (array: append; map: append to active property array) | A `addToParent` | full | |
| 4.1.2 | "if parent is an array, active property MUST be null, and if it is a map, it MUST NOT be null" | A `parentActiveOk` | full | every invocation in `framingF` satisfies it (argued in the doc comment); `parentActiveOk_cases`. Row added in the completion pass |
| 4.1.2 | step 1 frame array reduced to its value; invalid frame error | G `validateFrame` | full | several elements: invalid frame (corrected after review NJLDF-5, O5); empty array: O6; `validateFrame_arrays` |
| 4.1.2 | step 1.1 frame MUST be a map | G `validateFrame` | full | |
| 4.1.2 | step 1.2 @id: [{}], IRI, or array of IRIs | G `validIdEntry` | full | blank node identifiers are not IRIs (#t0052) |
| 4.1.2 | step 1.3 @type: [{}], [default object], IRI, or array of IRIs | G `validTypeEntry` | full | #t0053 |
| 4.1.2 | step 2 flags embed, explicit, requireAll | A `framingF` | full | |
| 4.1.2 | step 3 matched subjects by Frame Matching | A `matchSubjects` | full | node looked up in the current graph (O8) |
| 4.1.2 | step 4 iterate matches, ordered by id if ordered | A `framingF` | full | |
| 4.1.2 | step 4.1 output = {@id: id} | A `framingF` | full | |
| 4.1.2 | step 4.2 not embedded and already embedded: skip | A `framingF` | full | record and reset: O9 |
| 4.1.2 | step 4.3 embedded and (@never or circular reference): add reference | A `framingF` | full | circular = (graph, id) on the subject stack (O1); `selfLoop_always_reference`, #tg003, #tg004 |
| 4.1.2 | step 4.4 embedded, @once, already embedded: add reference | A `framingF` | full | |
| 4.1.2 | step 5 node is a graph name | A `framingF` | full | |
| 4.1.2 | step 5.1 frame without @graph: recurse unless graph name is @merged, subframe {} | A `framingF` | full | |
| 4.1.2 | step 5.2 frame with @graph: first @graph entry or {}, recurse unless id is @merged/@default | A `framingF` | full | |
| 4.1.2 | step 5.3 (5.3.1-5.3.3) recurse with graph name id, embedded false, @graph | A `framingF` | full | 5.3.1/5.3.2 read as the copy (O15) |
| 4.1.2 | step 6 @included recursion | A `framingF` | full | sub-frame is the @included value (O16, switch `includedSubframe`) |
| 4.1.2 | step 7 iterate node properties, ordered if ordered | A `framingF` | full | |
| 4.1.2 | step 7.1 keywords copied | A `framingF` | full | |
| 4.1.2 | step 7.2 explicit and property not in frame: skip | A `framingF` | full | |
| 4.1.2 | step 7.3 each item of objects | A `framingF` | full | |
| 4.1.2 | step 7.3.1 list objects: new list map in output | A `framingF` | full | #t0055 |
| 4.1.2 | step 7.3.1.1 node reference in list: recurse with list frame or implicit frame | A `framingF`, `implicitFrame` | full | |
| 4.1.2 | step 7.3.1.2 other list items copied | A `framingF` | full | |
| 4.1.2 | step 7.3.2 node reference: recurse embedded with property frame or implicit frame | A `framingF`, `implicitFrame`, `firstFrameValue?` | full | |
| 4.1.2 | step 7.3.3 other values copied | A `framingF`, `keepValue` | full | filtered by §4.3 (O13, switch `filterValues`) |
| 4.1.2 | step 7.4 defaults for frame properties not in output | A `addDefault`, `defaultEligible` | full | done once after the loop (O17); @type with default object (O18) |
| 4.1.2 | step 7.4.1 first value MUST be a frame object | A `addDefault` | full | invalid frame otherwise |
| 4.1.2 | step 7.4.2 property frame = first value or new frame object; MUST be a map | A `addDefault` | full | |
| 4.1.2 | step 7.4.3 skip on @omitDefault / omit default flag | A `addDefault` | full | |
| 4.1.2 | step 7.4.4 {@preserve: @default value or "@null"} | A `addDefault` | full | @default of the property frame (O19) |
| 4.1.2 | step 7.5 @reverse in frame | A `framingF` | full | |
| 4.1.2 | step 7.5.1 @reverse map in output | A `framingF` | full | created if absent (O20) |
| 4.1.2 | step 7.5.2 nodes of the subject map referencing id through the reverse property | A `framingF` | full | |
| 4.1.2 | step 7.5.2.1 empty array for the reverse property | A `framingF` | full | if absent (O20) |
| 4.1.2 | step 7.5.2.2 recurse embedded, null active property, array parent | A `framingF` | full | |
| 4.1.2 | step 7.6 add output to parent | A `framingF` | full | |
| 4.1.2 | (implicit) termination of the recursion | A `framingFuel` | simplified | fuel; bound argued, not proved |

### §4.2 Frame Matching Algorithm

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.2 | [] match none | G `isMatchNone` | full | |
| 4.2 | [frame object] node pattern | G `isNodePattern` | full | |
| 4.2 | [IRI+] | G `frameIris` | full | |
| 4.2 | [value object] value pattern | G `isValuePatternMap` | full | |
| 4.2 | {} wildcard (after excluding framing keywords) | G `isWildcard`, `isEmptyFrameMap` | full | |
| 4.2 | inputs (state, subjects, frame, requireAll), returns matched subjects | A `matchSubjects`, `nodeMatchesF` | full | |
| 4.2 | "All properties, including @id and @type, but no other keywords" | A `matchingProperties` | full | |
| 4.2 | step 1 no properties: match | A `nodeMatchesF` | full | |
| 4.2 | step 2 requireAll all / any; default matches count only with a non-default match | A `combineMatches`, `PropMatch` | full | |
| 4.2 | step 2.1.1 @id includes an IRI in values | A `matchId` | full | |
| 4.2 | step 2.1.2 "@type ... is wildcard or match none" | A `matchId` | full | read as @id, match none excluded per the Note (O10); the step's reading is switch `idMatchNoneMatches` (`idMatchNone_readings`) |
| 4.2 | step 2.2.1 @type includes an IRI | A `matchType` | full | |
| 4.2 | step 2.2.2 values non-empty and wildcard | A `matchType` | full | |
| 4.2 | step 2.2.3 values empty and match none | A `matchType` | full | |
| 4.2 | step 2.2.4 default object | A `matchType` | full | |
| 4.2 | step 2.2.5 otherwise no match | A `matchType` | full | |
| 4.2 | step 2.3 @id/@type not matching: node does not match | A `combineMatches` (`abort`) | full | |
| 4.2 | step 2.4 property value MUST be empty or array with a valid frame | A `nodeMatchesF` | full | invalid frame otherwise |
| 4.2 | step 2.5 absent values and frame {@default ...} only | A `onlyDefault`, `PropMatch.defaultMatch` | full | |
| 4.2 | step 2.6 values and match none: abort | A `nodeMatchesF` | full | |
| 4.2 | (missing) absent values and match none: match | A `nodeMatchesF` | full | added (O11, switch `matchNoneOnAbsent`) |
| 4.2 | step 2.7 values and wildcard: match | A `nodeMatchesF` | full | |
| 4.2 | step 2.8 value pattern: Value matching | A `nodeMatchesF` | full | some pattern matches some value |
| 4.2 | step 2.9.1 value subjects from the map of flattened subjects | A `nodeMatchesF` | full | |
| 4.2 | step 2.9.2 recursive matching with the node pattern and the same requireAll | A `nodeMatchesF` | full | |
| 4.2 | step 2.9.3 matches if non-empty | A `nodeMatchesF` | full | |
| 4.2 | step 2.10 otherwise no match | A `nodeMatchesF` | full | |
| 4.2 | list patterns ({"@list": ...} in a frame) | A `nodeMatchesF` (switch `listPatterns`) | full | the text has no rule (O12); rule of the reference implementation, checked on #t0056, #t0057, #t0058, #t0067; `t0056_literal_reading`. Completion pass (was omitted) |
| 4.2 | (implicit) termination | A `matchFuel` | full | fuel = frame depth + 2; every recursive call goes one frame level down |

### §4.3 Value Pattern Matching Algorithm

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.3 | inputs pattern, value | A `valuePatternMatches` | full | |
| 4.3 | step 1 v1, t1, l1 (language lower-cased) | A `valuePatternMatches` | full | ASCII lower-casing (J `toLowerAscii`) |
| 4.3 | step 2 v2, t2, l2 (string @language lower-cased) | A `valuePatternMatches`, `lowerLangPattern` | full | |
| 4.3 | step 3 pattern wildcard | A `valuePatternMatches` | full | |
| 4.3 | step 3.1 v1 in v2, or v1 not null and v2 wildcard | A `valuePatternMatches` | full | |
| 4.3 | step 3.2 type clause | A `componentMatches` | full | two parses (O14, switch `valueReading`) |
| 4.3 | step 3.3 language clause | A `componentMatches` | full | same parse |
| 4.3 | @direction in value patterns (JSON-LD 1.1 §9.6) | A `valuePatternMatchesDir` (switch `directionInPatterns`) | full | default: §4.3 as written, direction ignored (O23); the §9.6 reading compares it like @language; `vpm_direction_readings`. Completion pass (was omitted) |

### §5 API

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5 | Promises, [Exposed=JsonLd], WebIDL interfaces `JsonLd`, `JsonLdProcessor` | P `frameApi` | simplified | a pure function; asynchrony not modelled |
| 5.1 | "implementations do not modify the input parameters" | P `frameApi` | full | pure functions |
| 5.1 | step 1 create Promise | - | omitted | asynchrony |
| 5.1 | step 2 input is a RemoteDocument | P `resolveInput` | full | |
| 5.1 | step 3 input is an IRI: LoadDocumentCallback with extractAllScripts | P `resolveInput`, `Processors.loadDocument` | parameter | |
| 5.1 | step 4 expand input (ordered false) | P `Processors.expand` | parameter | |
| 5.1 | step 5 frame is a RemoteDocument | P `resolveInput` | full | |
| 5.1 | step 6 frame is an IRI: dereference | P `resolveInput` | parameter | |
| 5.1 | step 7 expand frame with frameExpansion | P `Processors.expand` | parameter | |
| 5.1 | step 8 context = @context of frame or empty | P `frameApi` | full | |
| 5.1 | step 9 context base | P `frameApi` | full | |
| 5.1 | step 10 Context Processing | P `Processors.processContext` | parameter | |
| 5.1 | step 11 base IRI of the active context | P `frameApi`, `Processors.setBase` | parameter | "currently being processed document" read as the input document (O24) |
| 5.1 | step 12 Inverse Context Creation | P `Processors.inverseContext` | parameter | |
| 5.1 | step 13 top-level key expanding to @graph sets frameDefault | P `frameApi`, `Processors.expandsToGraph` | full | IRI expansion of the key is the parameter |
| 5.1 | step 14.1-14.5 flags from options | P `frameResults` | full | |
| 5.1 | step 14.6 graph name @default or "false" | P `frameResults` | full | read as @merged (O21) |
| 5.1 | step 14.7 graph map by Node Map Generation | P `frameResults`, N `nodeMapGeneration` | full | |
| 5.1 | step 14.7.1 @merged entry by Merge Node Maps | P `frameResults`, N `mergeNodeMaps` | full | |
| 5.1 | step 14.8 subject map | P `frameResults` | full | |
| 5.1 | step 14.9 (empty step) | - | omitted | the step has no text (O22) |
| 5.1 | step 15 results empty array | P `frameResults` | full | |
| 5.1 | step 16 invoke Framing | P `frameResults` | full | |
| 5.1 | step 17 prune blank node identifiers used once (not in 1.0 mode) | P `pruneBlankNodes`, `countOccurrences`, `pruneIds` | full | |
| 5.1 | step 18 replace @preserve maps by their first value | P `replacePreserve`, `firstValue` | full | |
| 5.1 | step 19 compact results | P `Processors.compact` | parameter | |
| 5.1 | step 19.1 empty array to empty map | P `frameApi` | full | |
| 5.1 | step 19.2 array to {compacted @graph: array} | P `frameApi` | full | IRI compacting is the parameter |
| 5.1 | step 19.3 add @context | P `frameApi` | full | |
| 5.1 | step 20 replace @null by null; arrays of only null become empty | P `replaceNull` | full | |
| 5.1 | step 21 omitGraph false: wrap in @graph | P `applyOmitGraph` | full | |
| 5.1 | step 22 resolve promise with JSON serialisation | P `frameApiJson`, J `JValue.serialize` | simplified | the [RFC8259] serialisation is full (`serialize_example`, `serialize_control`, `frameApiJson_wiring`); the Promise is not modelled (asynchrony). Completion pass (was omitted) |
| 5.1 | JsonLdRecord ("a map") | J `JValue.obj` | full | |
| 5.1 | JsonLdInput (record, sequence, IRI string, RemoteDocument) | P `JsonLdInput` | full | |
| 5.2 | JsonLdFramingError {code, message} | J `Err` | simplified | no message; also carries delegated API codes and `outOfFuel` |
| 5.2 | JsonLdFramingErrorCode "invalid frame", "invalid @embed value" | J `JsonLdFramingErrorCode` | full | |
| 5.3.1 | JsonLdContext | P `Processors` type parameter `Ctx` | parameter | defined in JSON-LD 1.1 API |
| 5.3.2 | JsonLdOptions embed = "@once" (JsonLdEmbed or boolean) | G `JsonLdOptions.embed`, `EmbedOption` | full | |
| 5.3.2 | explicit = false | G `JsonLdOptions.explicit` | full | |
| 5.3.2 | omitDefault = false | G `JsonLdOptions.omitDefault` | full | |
| 5.3.2 | omitGraph (default by processing mode) | G `JsonLdOptions.omitGraph`, `omitGraphFlag` | full | |
| 5.3.2 | requireAll = false | G `JsonLdOptions.requireAll` | full | |
| 5.3.2 | frameDefault = false | G `JsonLdOptions.frameDefault` | full | |
| 5.3.2 | ordered = false | G `JsonLdOptions.ordered` | full | |
| 5.3.2 | embed: true sets @once, false sets @never | G `EmbedOption.toEmbed` | full | |
| 5.3.2 | JsonLdEmbed enum | G `Embed` | full | |
| 5.3.2 | API options used by frame() (processingMode, base, compactArrays, compactToRelative, extractAllScripts) | G `JsonLdOptions` | simplified | only the options frame() reads; the others belong to the parameters |
| A | media type profile http://www.w3.org/ns/json-ld#framed | G `framedProfile` | full | a constant; the SHOULD on serving and requesting has no algorithmic content. Completion pass (was omitted) |

### Delegated algorithms transcribed locally (JSON-LD 1.1 API)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| API 7.4.2 | Generate Blank Node Identifier, steps 1-4 (counter `_:b<n>`) | N `generateBlankNodeIdentifier`, `IdentifierIssuer` | full | |
| API 7.2.2 | step 1 arrays | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 2 graph and subject node references | N `nodeMapGenerationF` | full | node map threaded as state |
| API 7.2.2 | step 3 relabel @type blank nodes | N `relabelTypes` | full | |
| API 7.2.2 | step 4 value objects | N `nodeMapGenerationF`, `addUnlessEquivalent` | full | |
| API 7.2.2 | step 5 list objects | N `nodeMapGenerationF`, `appendTo` | full | |
| API 7.2.2 | steps 6.1-6.6 node identifier, node entry, reverse and forward references | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.7 @type | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.8 @index, conflicting indexes | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.9 @reverse | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.10 @graph | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.11 @included | N `nodeMapGenerationF` | full | |
| API 7.2.2 | step 6.12 remaining properties, ordered | N `nodeMapGenerationF` | full | |
| API 7.3 | Merge Node Maps, steps 1-3 | N `mergeNodeMaps` | full | "merge" = append if no equivalent element |

## Validation

All checks compare the framing results of §5.1 step 18 (before compaction) with a
hand-transcribed expanded expected output, as JSON documents (map order and, outside `@list`,
array order ignored: J `JValue.sameDoc`), with `ordered := true`.

Examples of §2 (file `Examples.lean`; §3 has no examples). Every example that gives input,
frame and output is checked:

| Examples | Theorem | Note |
|---|---|---|
| 2, 3, 4, 5 | `example4` | |
| 6, 3, 7 | `example7` | |
| 8, 3, 9 | `example9` | |
| 10, 3, 11 | `example11`, `example11_literal_reading` | literal §4.2 matches nothing (O11) |
| 12, 13, 14 | `example14`, `example14_literal_reading` | literal step 7.3.3 keeps all values (O13) |
| 15, 3, 16 | `example16` | |
| 17, 3, 18 | `example18` | |
| 19, 3, 20 | `example20`, `example20'` | empty frame as `[]` and as `[{}]` (O6) |
| 21, 3, 22 | `example22` | |
| 23, 24, 25 | `example25_derived`, `example25_printed_differs` | printed output not derivable (O2) |
| 26, 3, 27 | `example27` | |
| 28, 3, 29 | `example29` | |
| 26, 30, 31 | `example31` | |
| 32, 30, 33 | `example33` | |
| 34, 3, 35 | `example35` | |
| 37, 36, 38 | `example38` | |
| 39, 36, 40 | `example40` | |
| 41 | `example41` | step 21 only |
| 42, 3, 43 | `example43` | |
| 44, 3, 45 | `example45` | |
| 46, 47, 48 | `example48` | |

Official test suite (files `TestSuite.lean` and, since the completion pass, `Completion.lean`),
50 cases: #t0001, #t0005, #t0009, #t0022, #t0046
(json-ld-1.0 mode); #t0011, #t0012, #t0013, #t0019, #t0023, #t0024, #t0025, #t0026, #t0027,
#t0028, #t0030, #t0031, #t0033, #t0035, #t0036, #t0040, #t0042, #t0045 (with
`t0045_lax_reading`), #tp046, #t0047, #t0048, #t0055, #t0063, #t0064, #tg003, #tin01 (with
`tin01_literal_reading`), #tra01, #tra02, #tra03; negative tests #t0052, #t0053 (invalid frame),
#t0054 (invalid @embed value); 1.0-compatibility #t0059 (`t0059_rec_text`: the Recommendation's
text rejects `@embed: @last`, the suite expects the 1.0 behaviour, O4). Added in the
completion pass (`Completion.lean`): list patterns #t0056 (with `t0056_literal_reading`),
#t0057, #t0058, #t0067 (O12); #t0034, #t0037, #t0041, #t0044 (match none, value patterns);
#t0060 (`@once`, ordered); #t0065, #t0066 (match on value, on value reference); #tg004
(indirect circular reference). Not sampled: `@json` (#t0069), protected contexts and other
cases whose interest lies in expansion or compaction.

Unit checks: post-processing steps 17, 18, 20, 21 (`prune_once_twice`, `preserve_replaced`,
`null_replaced`, `omitGraph_false_wraps`); Node Map Generation and Merge Node Maps
(`nodeMap_simple`, `nodeMap_conflictingIndexes`, `merge_types`); flags and grammar
(`embed_true_once`, `embed_sometimes_invalid`, `wildcard_with_flags`, `omitGraph_default_10`,
...); test-comparison sanity (`sameDoc_unordered`, `sameDoc_list_ordered`). Added in the
completion pass: step 22 serialisation (`serialize_example`, `serialize_control`), frame() steps
8–22 end to end with stand-in processors (`frameApiJson_wiring`), step 1 arrays
(`validateFrame_arrays`), §1.4 terms (`jsonLdValue_cases`, `nodeObject_cases`), §4.1.1 grammar
(`defaultObject_cases`, `frameObjectOk_example34`, `frameObjectOk_explicit_string`,
`addDefault_ignores_other_entries`), §4.1.2 parent rule (`parentActiveOk_cases`), reading
switches (`vpm_direction_readings`, `idMatchNone_readings`, `selfLoop_always_reference`).

Earlier audit: there is no earlier fragment module or report for JSON-LD framing, so no
headline finding was re-stated.

## Stated claims not proved

- §2.3.1 Note: "If the ordered flag is true, this will be the first node object encountered" for
  @once: checked on Example 31 only.
- Implicit: the Framing Algorithm terminates. Not proved; the fuel bound `framingFuel` (number of
  (graph, node) pairs plus two) is argued in its doc comment and is enough for every check.
- Conformance: "the end result is indistinguishable from the result that would be obtained by the
  specification's algorithms": not applicable (this is the specification's algorithm).

## Observations

- **O1** §4.1.2 step 4.3 / §1.4.1: the algorithm needs to know "if a circular reference would be
  created by an embed", but the framing state of §1.4.1 has no record of the nodes being
  embedded (Appendix F: "Remove the graph stack from framing state as being unnecessary"). Choice:
  a subject stack of (graph name, id) pairs is added to the state and copied with it. New.
  Review (2nd round): confirmed-normative, NJLDF-1. The stack is one reasonable reading; on a
  node that refers to itself with `@embed: @always` jsonld.js and Titanium give a reference at
  once (this reading, `selfLoop_always_reference`), PyLD and Ruby embed one more level. Related
  to json-ld-framing#30 and #97.
- **O2** Example 25 is not the output of Examples 23 and 24: it contains `"description": "A great
  book."`, which only the frame of Example 21 supplies, and a `@graph` wrapper around a single
  node although json-ld-1.1 omits it (§2.3.4). Choice: theorem `example25_derived` checks the
  derivable output, `example25_printed_differs` records the mismatch. New (editorial).
  Review (2nd round): confirmed-narrow (example), NJLDF-2. Unchanged in the editor's draft.
- **O3** §1.5: "Any other value for @embed is invalid" (only @always, @once, @never), but §5.3.2
  allows `true`/`false` for the embed option and test #t0011 uses `"@embed": true/false` in a
  frame. Choice: booleans accepted in frames as in the option. Known (json-ld-framing#36: the
  editor keeps booleans supported though not in the text).
  Review (2nd round): known, NJLDF-3. All four tested processors accept booleans.
- **O4** Test #t0059 (json-ld-1.0 mode) expects `"@embed": "@last"` to work; the Recommendation
  defines no @last (Appendix E: "Removed @first and @last values"), so the text makes it an
  invalid @embed value error. Choice: follow the text (`t0059_rec_text`). Known
  (json-ld-framing#110).
  Review (2nd round): known, NJLDF-4. Two processors accept `@last`, two reject it.
- **O5** §4.1.2 step 1: "If frame is an array, set frame to the value of the array" does not say
  what happens with several elements. Choice: the first element. New.
  Review (2nd round): confirmed-narrow, NJLDF-5. The evident reading is one element, otherwise an
  invalid frame (working-group position in json-ld-framing#38); no processor takes the first
  element. Corrected in the completion pass: `validateFrame` now raises invalid frame for an
  array with several elements (`validateFrame_arrays`).
- **O6** Example 19, the empty frame `{}`: JSON-LD 1.1 API expansion (§5.1.2 step 19, free
  floating map; top-level null becomes `[]`) turns it into an empty array, which step 1 cannot
  reduce to "the value of the array". Choice: `[]` is the empty frame (`example20`). New.
  Review (2nd round): confirmed-narrow, NJLDF-6. Processors frame every node for `{}`.
- **O7** JSON-LD 1.1 §9.3 says @explicit, @omitDefault and @requireAll are "boolean valued";
  neither document gives an error for other values. Choice: anything but `true` is false. New.
  Review (2nd round): confirmed-narrow, NJLDF-7. The choice matches no tested processor
  (jsonld.js, PyLD and Ruby treat `"true"` and `1` as true; Titanium rejects `1`); kept as a
  modelling choice for input the grammar forbids, and said so at `boolFlag`.
- **O8** §4.2 "filtering each node in subjects": subjects are ids, and the text does not say in
  which map the node of an id is looked up; inside a named graph (step 5.3) the subject map of
  the state is still the merged/default one. Choice: the node of the current graph name (step 3),
  the subject map for node patterns (step 2.9.1) and reverse search (step 7.5.2). New.
  Review (2nd round): confirmed-normative, NJLDF-8. Processors split (Titanium resolves in the
  named graph; jsonld.js and Ruby, like this translation, in the default/merged map; PyLD
  crashes).
- **O9** §4.1.2 steps 4.2 and 4.4 test "an existing embedded node in parent associated with graph
  name and id in state", but nothing records such nodes and nothing says when the record is
  reset. Choice: a record of (graph name, id) pairs shared by all invocations, filled when a node
  passes steps 4.2-4.4, reset for every match of the top-level invocation (needed by Example 20
  and #t0019). New.
  Review (2nd round): confirmed-narrow, NJLDF-9. All processors reset the record per top-level
  match.
- **O10** §4.2 step 2.1.2 (under "If property is @id"): "property matches if the @type property in
  frame is wildcard or match none". "@type" must be "@id"; and the Note says "@id": [] "would
  never match any node object". Choice: @id wildcard matches, match none does not. New.
  Review (2nd round): confirmed-normative, NJLDF-10. All processors repair "@type"; for
  `"@id": []` jsonld.js, PyLD and Ruby follow the step (every node matches) and Titanium rejects
  the frame; none follows the Note. The step's reading is now switch `idMatchNoneMatches`
  (`idMatchNone_readings`); the default stays with the Note.
- **O11** §4.2 steps 2.4-2.10 never let match none `[]` match a node that lacks the property,
  although §4.2 defines `[]` as matching "no values" and §2.1.3 / Examples 10-11, #t0023, #t0027
  rely on it. With the literal steps Example 10 frames nothing (`example11_literal_reading`).
  Choice: "property matches if values is empty and the value of property in frame is match none"
  added. New; rated a possible specification defect.
  Review (2nd round): confirmed-normative, NJLDF-11. Every processor repairs it the same way.
- **O12** §4.2 has no rule for list patterns (`{"@list": [...]}` as a frame value), which the test
  suite exercises (#t0056, #t0057, #t0067); such a frame is a "node pattern" whose value subjects
  are always empty. Choice: literal; those tests are not sampled. New.
  Review (2nd round): confirmed-narrow, NJLDF-12. Changed in the completion pass: switch
  `listPatterns` (default on) adds the reference implementation's rule (an item of a list in
  values matches the first element of the pattern's `@list`); #t0056, #t0057, #t0058, #t0067
  are checked, and `t0056_literal_reading` shows the literal text frames nothing.
- **O13** §4.1.2 step 7.3.3 "append a copy of item" copies every value, but §4.3 says it is "used
  as part of the Framing ... algorithms", and Example 14 and #t0045 leave non-matching values out.
  With the literal step, Example 14 fails (`example14_literal_reading`). Choice: values are
  filtered through §4.3 when the property frame has @value, @type or @language. New; rated a
  possible specification defect.
  Review (2nd round): confirmed-normative, NJLDF-13. Every processor filters.
- **O14** §4.3 step 3.2 "t1 is in t2, or t1 is not null and t2 is wildcard, or null, or t1 is null
  and t2 is null or match none" (same in 3.3) parses two ways: "(t2 is wildcard), or null ..." or
  "(t2 is wildcard or null)". #t0045 needs the first (a typed value does not match a pattern
  without @type); `t0045_lax_reading` shows the second fails it. Choice: first parse. New.
  Review (2nd round): confirmed-narrow, NJLDF-14.
- **O15** §4.1.2 steps 5.3.1-5.3.2 "Set the value of graph name in state to id. Set the value of
  embedded flag in state to false" change the caller's state, which would make the remaining steps
  6-7 run in the named graph. Choice: they describe the copy of step 5.3.3. New.
  Review (2nd round): confirmed-narrow, NJLDF-15.
- **O16** §4.1.2 step 6 passes "subjects, frame" for @included: the frame itself, not its
  @included value; with the literal reading #tin01 includes nothing (`tin01_literal_reading`).
  Choice: the @included value. New; rated a possible specification defect.
  Review (2nd round): confirmed-narrow, NJLDF-16. jsonld.js passes `frame['@included']`.
- **O17** §4.1.2 numbering puts the defaults (7.4), @reverse (7.5) and "add output to parent"
  (7.6) inside the loop of step 7 "For each property and objects in node", which would add the
  output once per property. Choice: performed once after the loop. New (editorial).
  Review (2nd round): confirmed-narrow (editorial), NJLDF-17.
- **O18** §4.1.2 step 7.4 "For each non-keyword property ... in frame (other than `@type)" is
  self-contradictory (@type is a keyword; stray backquote). §2.2 and #t0064 need defaults for
  @type. Choice: non-keyword properties plus @type when its frame value is a default object. New.
  Review (2nd round): confirmed-narrow (typo), NJLDF-18.
- **O19** §4.1.2 step 7.4.4 "the value of @default in frame" names the outer frame; the default
  lives in the property frame (Example 21). Choice: property frame. New.
  Review (2nd round): confirmed-narrow, NJLDF-19.
- **O20** §4.1.2 steps 7.5.1 and 7.5.2.1 "Create a @reverse property in output with a new map" and
  "Add reverse property to reverse dict with a new empty array" would, if repeated, discard earlier
  reverse results. Choice: create if absent. Consequence kept from 7.5.1: a frame with @reverse
  gives `"@reverse": {}` when nothing references the node (removed by compaction). New.
  Review (2nd round): confirmed-narrow, NJLDF-20. No processor outputs `"@reverse": {}` after
  compaction.
- **O21** §5.1 step 14.6 "Set the graph name in state to either @default if frameDefault is true,
  otherwise to false", but step 14.7.1 tests for @merged. Choice: @merged. Known (open pull
  request json-ld-framing#193, November 2026).
  Review (2nd round): known, NJLDF-21.
- **O22** §5.1 step 14.9 is an empty step ("9."). Nothing translated. Known (editorial,
  json-ld-framing#121; removed in the editor's draft).
  Review (2nd round): known, NJLDF-22.
- **O23** JSON-LD 1.1 §9.6 lets value patterns constrain @direction; §4.3 ignores @direction.
  Choice: follow §4.3. New.
  Review (2nd round): confirmed-normative, NJLDF-23. Processors follow §4.3 (Titanium crashes on
  `"@direction": []`). The §9.6 reading is now switch `directionInPatterns`
  (`vpm_direction_readings`); the default stays with §4.3.
- **O24** §5.1 steps 10 and 11 both "initialize" the active context; step 11's "the IRI of the
  currently being processed document" is read as the input document's URL. Choice: step 11 only
  sets the base IRI of the context of step 10 (`Processors.setBase`). New.
  Review (2nd round): confirmed-narrow, NJLDF-24. Every processor takes the input document; with
  `compactToRelative: false` jsonld.js outputs absolute IRIs, the other three do not.
- Also met: Example 35 prints `"creator": "Plato", ← This property is omitted` inside the output
  (the rendering intends it struck out); Example 41's caption mentions an `@omitGraph` keyword
  that the document never defines (omitGraph is only an API option); the expansion translation's
  framing keyword list (JsonLdExpand `framingKeywords`) omits @null, which §1.5 lists.
  Review (2nd round), per item: Example 35: refuted, NJLDF-25 (the line is a
  `<span class="comment">` annotation, the same convention as Example 11, not content of the
  example; no Lean theorem treats it as a defect, `example35` checks the output without
  `creator`). Example 41 caption: known, NJLDF-26 (json-ld-framing#116, fixed in the editor's
  draft). `@null` list: refuted, NJLDF-27 (`@null` occurs only as a value of `@default`, never as a
  key, so API §5.1.2 step 13.4.15 does not need it; the item is about the expansion module, and
  no theorem of this module claims it).
- **O25** (from review NJLDF-39) §4.1.1 "Framing adds framing keywords which may be used as entries
  of a node object, which MUST be preserved when expanding", but JSON-LD 1.1 API §5.1.2 step
  13.4.15 expands their values recursively with the current active property, which is null at the
  top level of a frame, and step 4.1 then drops the free-floating scalar ("If active property is
  null or @graph, drop the free-floating scalar by returning null"). Read as written,
  `"@explicit": true` at the top level of a frame never reaches framing. Choice: expanded frames
  are taken as given (the expand method is a parameter) with the flags preserved, as every
  tested processor does; said so at `flagScalar`. Found by the reviewer; rated by the review as
  confirmed-normative, no erratum or issue found.
  Review (2nd round): confirmed-normative, NJLDF-39.
- **O26** §1.4 "node object": "A map is a node object if it exists outside of the JSON-LD context
  and: it does not contain the @value, @list, or @set keywords, or it is not the top-most map in
  the JSON-LD document consisting of no other entries than @graph and @context." With "or", every
  map that is not top-most (a nested value object, say) would be a node object. Choice: "and", as
  in JSON-LD 1.1 §9.2 (`isNodeObject`; the literal reading is `isNodeObjectLiteralOr`,
  `nodeObject_cases`). Already in the earlier audit (NJLD-9, for the same sentence in the API and
  Syntax terminology); met here in the completion pass.

## Completion pass (December 2026)

Done under the completion brief, after the second-round review
(`audit/semweb/newdefects/jsonld-framing.md`, ids NJLDF-1 to NJLDF-27 and NJLDF-39 concern this
file). Counts: 178 rows (150 full, 9 simplified, 12 parameter, 7 omitted) became 182 rows (158
full, 8 simplified, 13 parameter, 3 omitted); theorems 99 → 126; 8 → 9 Lean files.

Corrections from the review:
- NJLDF-5 (O5): a frame array with several elements is now an invalid frame (`validateFrame`);
  the first version took the first element, a reading no processor follows.
- NJLDF-1 (O1): the coverage table and doc comments cited O9 for the circular-reference stack;
  corrected to O1. The reading is documented as one of two that processors follow.
- NJLDF-3, -4, -21, -22 (O3, O4, O21, O22): marked known, with the issue numbers, instead of new.
- NJLDF-7, -10, -23 (O7, O10, O23): the review showed which processors follow which reading;
  O10 and O23 now have a switch for the other reading (`idMatchNoneMatches`,
  `directionInPatterns`), O7 is documented at `boolFlag`. Defaults unchanged.
- NJLDF-25, -27 (refuted): marked in Observations; no Lean theorem claims either as a defect.
- NJLDF-39: new Observation O25; the row on preservation by expansion and `flagScalar` say so.
- Every observation carries its "Review (2nd round)" verdict and report id.

Rows moved to full: §1.4 node object (`isNodeObject`), §1.4 JSON-LD value / typed value /
language-tagged string (split from the RDF-term row), §4.1.1 default object contents
(`defaultObjectOk`), §4.2 list patterns (`listPatterns`, tests #t0056-#t0058, #t0067), §4.3
`@direction` (`directionInPatterns`), Appendix A media type profile (`framedProfile`). §5.1 step
22 moved from omitted to simplified (serialisation `JValue.serialize`, `frameApiJson`; the
Promise is not modelled).

Rows added (re-inventory): §4.1.1 "All other entries of a default object MUST be ignored" (full);
§4.1.1 "Processors MUST preserve this value when expanding" (parameter); §4.1.2 the
parent / active-property MUST (full, `parentActiveOk`); §1.4 RDF-level terms (omitted).

New checks: 12 further test-suite cases and 15 unit checks (listed under Validation). New
observations: O25 (from review NJLDF-39), O26 (node object "or", already in the earlier audit as
NJLD-9).

Still simplified or omitted, with the reason:
- §1.4 number (simplified): exact decimals; floating point is not modelled and framing only
  copies numbers.
- §1.4 frame / frame object (simplified): only the additions of §4.1.1; the base grammar is
  JSON-LD 1.1 §9 (another specification).
- §3 keyword aliases (simplified): the algorithms run on expanded data; aliases are handled by
  the expansion parameter.
- §4.1.2 termination (simplified): fuel; the bound is argued, not proved.
- §5 Promises and WebIDL (simplified), §5.1 step 1 (omitted), §5.1 step 22 Promise part
  (simplified): asynchrony is not modelled.
- §5.2 error message (simplified): free text, "outside the scope of this specification".
- §5.3.2 other API options (simplified): they belong to the delegated JSON-LD 1.1 API
  algorithms.
- §5.1 step 14.9 (omitted): the step has no text (O22).
- §1.4 RDF-level terms (omitted): imported from RDF 1.1 Concepts; not used by framing.
