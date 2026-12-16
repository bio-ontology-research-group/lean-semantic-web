# JSON-LD 1.1 (data model, grammar) and JSON-LD 1.1 Processing Algorithms (context processing, expansion): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| JSON-LD 1.1, A JSON-based Serialization for Linked Data | W3C Recommendation 16 July 2020 | https://www.w3.org/TR/json-ld11/ | `semweb-audit-scratch/full/jsonld-expand/src/json-ld11.html` (text dump `json-ld11.txt`) |
| JSON-LD 1.1 Processing Algorithms and API | W3C Recommendation 16 July 2020 | https://www.w3.org/TR/json-ld11-api/ | `semweb-audit-scratch/full/jsonld-expand/src/json-ld11-api.html` (text dump `json-ld11-api.txt`) |
| JSON-LD expansion test manifest | live (fetched 10 Dec 2026) | https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld | `src/expand-manifest.jsonld`, sample inputs/outputs in `src/tests/` |
| JSON-LD API repository snapshot (test files, editor's draft) | main branch, fetched 11 Dec 2026 | https://github.com/w3c/json-ld-api | `complete/tarball/json-ld-api-main/` (manifest identical to `src/expand-manifest.jsonld`) |
| RFC 8259 The JSON Data Interchange Format | December 2017 | https://www.rfc-editor.org/rfc/rfc8259.txt | `src/rfc8259.txt` |
| RFC 3987 Internationalized Resource Identifiers | January 2005 | https://www.rfc-editor.org/rfc/rfc3987.txt | `src/rfc3987.txt` |
| RFC 3986 URI Generic Syntax (§5 reference resolution) | January 2005 | https://www.rfc-editor.org/rfc/rfc3986.txt | `src/rfc3986.txt` |
| RFC 5646 (BCP 47) Tags for Identifying Languages | September 2009 | https://www.rfc-editor.org/rfc/rfc5646.txt | `src/rfc5646.txt` |
| IANA Uniform Resource Identifier (URI) Schemes registry | fetched 11 Dec 2026 | https://www.iana.org/assignments/uri-schemes/uri-schemes-1.csv | `src/uri-schemes-1.csv` |

(`complete/` is `semweb-audit-scratch/full/jsonld-expand/complete/`.)

Errata: both documents link an errata page on GitHub (https://w3c.github.io/json-ld-syntax/errata/,
https://w3c.github.io/json-ld-api/errata/); these pages list GitHub issues and were not
transcribed. The translation follows the Recommendation text as saved. Where the editor's draft
in the repository snapshot differs and the test suite follows the draft, this is recorded as an
observation (O27, O28).

Scope (from the task): Syntax §8 (data model) and §9 (grammar); API §1.4 terminology and macros,
§4.1 Context Processing, §4.2 Create Term Definition, §5.1 Expansion, §5.2 IRI Expansion, §5.3
Value Expansion, and the parts of §9 (API) that these use (expand() steps 1-9, options, remote
document, error codes), with the normative references they rely on (RFC 8259, RFC 3987, RFC
3986 §5.2, RFC 5646). Not in scope (another agent): §4.3 Inverse Context Creation, §4.4 Term
Selection, §6 Compaction, §7 Flattening, §8 RDF conversion, §9.5 HTML.

## Summary

- Inventory: 477 normative items (one row each below): 469 full, 4 simplified, 3 parameter,
  0 omitted, 1 informative (the growth over the first inventory comes mostly from one row per
  numbered algorithm step, one row per error code and the normative references).
- Lean: 25 files, about 9,280 lines (`Owl2Verify/SemWeb/Full/JsonLdExpand.lean` and
  `Owl2Verify/SemWeb/Full/JsonLdExpand/{Json,JsonText,Iri,Context,Expansion,Grammar,DataModel,Warnings,Tests,TestsMore,Suite,SuiteA..SuiteL,SuiteDivergent}.lean`;
  about 5,900 lines without the transcribed test data); 473 theorems (no `example`s), all
  compiled, no `sorry`/`axiom`/`native_decide`; `#print axioms` shows only `propext`,
  `Classical.choice`, `Quot.sound` or none. Kernel checks use `decide +kernel`.
- The three most important limits:
  1. Recursion uses fuel (depth bound); running out gives `Err.outOfFuel`, not a JSON-LD
     result. There is no termination proof without fuel.
  2. Six official expansion tests do not pass because the translation follows the 2020
     Recommendation text where the test suite expects other behaviour (O27-O29); all other 373
     applicable tests pass as kernel-checked theorems.
  3. Warnings (the SHOULDs) are not modelled, and the document loader is a parameter (the
     suite uses a loader over the transcribed test files).

## Coverage table

Lean names are in namespace `Owl2Verify.SemWeb.Full.JsonLdExpand` (files under
`Owl2Verify/SemWeb/Full/JsonLdExpand/`); "Ctx" = `Context.lean`, "Exp" = `Expansion.lean`,
"Gr" = `Grammar.lean`, "DM" = `DataModel.lean`, "J" = `Json.lean`, "JT" = `JsonText.lean`,
"I" = `Iri.lean`. Every numbered step of API §4.1.2, §4.2.2, §5.1.2, §5.2.2 and §5.3.2 has its
own row and its own comment (with the quoted step text) in the Lean source; no steps are
merged. "checked (x)" names a theorem or an official test; the whole of §4.1.2-§5.3.2 is
exercised by the 373 suite cases of `SuiteA`-`SuiteL`.

### API §1.4, §1.4.1, §1.4.2, §3 (terminology, macros, conformance)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| API 1.4 | JSON-LD internal representation (arrays, maps, strings, numbers, booleans, null) | J `JValue`, `JObj` | full | maps are ordered entry lists |
| API 1.4 | number ("long or double") | J `JNum` | simplified | exact decimal; IEEE 754 double rounding not modelled (expansion never computes with numbers, it only copies them) |
| API 1.4 | scalar | J `JValue.isScalar` | full | |
| API 1.4 | blank node identifier ("begin with _:") | J `isBlankNodeId` | full | |
| API 1.4 | IRI, IRI reference, relative IRI reference | J `Env.isIRI`, `Env.isIRIReference`; I `rfc3987IsIRI`, `rfc3987IsIRIReference`, `Env.standard` | full | RFC 3987 transcribed (rows below); `Env` keeps them as fields so other instances can be plugged in |
| API 1.4 | compact IRI (prefix:suffix) | J `splitPrefix?`, Gr `isCompactIRIForm` | full | |
| API 1.4 | keyword | J `syntaxKeywords`, `framingKeywords`, `isKeyword` | full | union of Syntax §1.7 and the framing keywords used by §5.1.2 (O12) |
| API 1.4 | value object, list object, graph object (expanded), node object | Exp `isValueObject`, `isListObject`, `isGraphObject`, `isNodeObjectExpanded` | full | node object: see Observations (O13) |
| API 1.4 | processing mode (json-ld-1.0 / json-ld-1.1) | J `ProcessingMode`, `Env.processingMode`, Exp `ExpandOptions.processingMode` | full | checked by the nine suite cases with option processingMode json-ld-1.0 (t0075, tc029, tep02, ter21, ter42, tes01, tpi01, tso01, ttn01) |
| API 1.4.1 | add value (steps 1, 2, 3.1, 3.2.1, 3.2.2) | J `addValue`, `addValueOne` | full | |
| API 1.4.1 | IRI expanding (macro, defaults docRel false, vocab true) | Ctx `iriExpand` | full | |
| API 1.4.1 | IRI compacting | - | informative | terminology entry that points to the Compaction algorithm (API §6), which is outside this translation; it states no requirement of expansion |
| API 1.4.2 | @preserve | J `framingKeywords` | full | |
| API 3 | "MUST NOT attempt to correct malformed IRIs or language tags; SHOULD issue validation warnings" | (no correction anywhere), `iriWarnings` | full | no correction anywhere; the condition for the warning is `iriWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed |
| API 3 | processing mode conflict when @version 1.1 in json-ld-1.0 mode | Ctx `processContextItems` step 5.5.2 | full | processing mode is an option only (O23); checked (tep02) |
| API 3 | "steps on keywords also apply to keyword aliases" | Exp `expandEntries` (keys IRI-expanded before keyword tests) | full | |

### API §4.1 data structures

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.1 | active context fields | Ctx `ContextCore`, `ActiveContext` | simplified | inverse context field omitted: it is used only by compaction and §4.1.2 step 1 only ever sets it to null |
| 4.1 | term definition fields (12) | Ctx `TermDef` | full | language/direction mappings may be explicitly null (`Option (Option String)`) |
| 4.1 | keyword alias (term mapping to keyword) | Ctx `TermDef.iri` = keyword | full | |
| 4.1 | initial active context | Ctx `ActiveContext.initial` | full | |

### API §4.1 Context Processing Algorithm (§4.1.2, one row per numbered step)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.1.2 | inputs and defaults | Ctx `processContext` | full | fuel added |
| 4.1.2 | step 1: Initialize result to the result of cloning active context, with ... | Ctx `processContext` | full |  |
| 4.1.2 | step 2: If local context is an object containing the member @propagate, its ... | Ctx `processContext` | full |  |
| 4.1.2 | step 3: If propagate is false, and result does not have a previous context, ... | Ctx `processContext` | full |  |
| 4.1.2 | step 4: If local context is not an array, set local context to an array ... | Ctx `processContext` | full |  |
| 4.1.2 | step 5: For each item context in local context: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.1: If context is null: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.1.1: If override protected is false and active context contains any ... | Ctx `processContextItems` | full | checked (tpr05, tpr17, tpr18, tpr20, tpr21); checks the input context, not result: O24 |
| 4.1.2 | step 5.1.2: Initialize result as a newly-initialized active context, setting both ... | Ctx `processContextItems` | full | "previous value of result": O4 (Review: refuted) |
| 4.1.2 | step 5.1.3: Continue with the next context. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2: If context is a string, | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.1: Initialize context to the result of resolving context against base ... | Ctx `processContextItems` | full | RFC 3986 resolution (Iri `rfc3986Resolve` in `Env.standard`) |
| 4.1.2 | step 5.2.2: If validate scoped context is false, and remote contexts already ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.3: If the number of entries in the remote contexts array exceeds a ... | Ctx `processContextItems` | full | checked (`err_contextOverflow`); persistence of the addition: O25, switch `Env.remoteContextsPerItem` |
| 4.1.2 | step 5.2.4: If context was previously dereferenced, then the processor MUST NOT ... | Ctx `processContextItems` | parameter | the loader `Env.loadDocument` is a pure function, so a second dereference returns the same document; caching is unobservable |
| 4.1.2 | step 5.2.5: Otherwise, set context document to the RemoteDocument obtained by ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.5.1: If context cannot be dereferenced, or the document from context ... | Ctx `processContextItems` | full | raw documents parsed with RFC 8259 (`toInternal`); checked (ter04) |
| 4.1.2 | step 5.2.5.2: If the document has no top-level map with an @context entry, an ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.5.3: Set loaded context to the value of that entry. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.6: Set result to the result of recursively calling this algorithm, ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.2.7: Continue with the next context. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.3: If context is not a map, an invalid local context error has been ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.4: Otherwise, context is a context definition. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.5: If context has an @version entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.5.1: If the associated value is not 1.1, an invalid @version value has ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.5.2: If processing mode is set to json-ld-1.0, a processing mode conflict ... | Ctx `processContextItems` | full | checked (tep02) |
| 4.1.2 | step 5.6: If context has an @import entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.1: If processing mode is json-ld-1.0, an invalid context entry error has ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.2: Otherwise, if the value of @import is not a string, an invalid ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.3: Initialize import to the result of resolving the value of @import ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.4: Dereference import using the LoadDocumentCallback, passing import for ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.5: If import cannot be dereferenced, or cannot be transformed into the ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.6: If the dereferenced document has no top-level map with an @context ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.7: If import context has a @import entry, an invalid context entry error ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.6.8: Set context to the result of merging context into import context, ... | Ctx `processContextItems` | full | merge order is a modelling choice |
| 4.1.2 | step 5.7: If context has an @base entry and remote contexts is empty, i.e., the ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.7.1: Initialize value to the value associated with the @base entry. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.7.2: If value is null, remove the base IRI of result. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.7.3: Otherwise, if value is an IRI, the base IRI of result is set to value. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.7.4: Otherwise, if value is a relative IRI reference and the base IRI of ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.7.5: Otherwise, an invalid base IRI error has been detected and processing ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.8: If context has an @vocab entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.8.1: Initialize value to the value associated with the @vocab entry. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.8.2: If value is null, remove any vocabulary mapping from result. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.8.3: Otherwise, if value is an IRI or blank node identifier, the ... | Ctx `processContextItems` | full | "If it is not an IRI": O30 |
| 4.1.2 | step 5.9: If context has an @language entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.9.1: Initialize value to the value associated with the @language entry. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.9.2: If value is null, remove any default language from result. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.9.3: Otherwise, if value is a string, the default language of result is ... | Ctx `processContextItems`, `languageWarnings` | full | the condition for the warning is `languageWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed |
| 4.1.2 | step 5.10: If context has an @direction entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.10.1: If processing mode is json-ld-1.0, an invalid context entry error has ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.10.2: Initialize value to the value associated with the @direction entry. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.10.3: If value is null, remove any base direction from result. | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.10.4: Otherwise, if value is a string, the base direction of result is set ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.11: If context has an @propagate entry: | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.11.1: If processing mode is json-ld-1.0, an invalid context entry error has ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.11.2: Otherwise, if the value of @propagate is not boolean true or false, ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.12: Create a map defined to keep track of whether or not a term has ... | Ctx `processContextItems` | full |  |
| 4.1.2 | step 5.13: For each key-value pair in context where key is not @base, ... | Ctx `processContextItems` | full | context-level non-boolean @protected: O6 |
| 4.1.2 | step 6: Return result. | Ctx `processContextItems` | full |  |

### API §4.2 Create Term Definition (§4.2.2, one row per numbered step)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.2.2 | inputs and defaults | Ctx `createTermDefinition` | full | fuel added; "validate scoped context" input is never read: O5 |
| 4.2.2 | step 1: If defined contains the entry term and the associated value is true ... | Ctx `createTermDefinition` | full | checked (ter10) |
| 4.2.2 | step 2: If term is the empty string (""), an invalid term definition error ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 3: Initialize value to a copy of the value associated with the entry ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 4: If term is @type, and processing mode is json-ld-1.0, a keyword ... | Ctx `createTermDefinition` | full | "only either or both" read as non-empty (O15) |
| 4.2.2 | step 5: Otherwise, since keywords cannot be overridden, term MUST NOT be a ... | Ctx `createTermDefinition`, `termKeywordFormWarnings` | full | the condition for the warning is `termKeywordFormWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed |
| 4.2.2 | step 6: Initialize previous definition to any existing term definition for ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 7: If value is null, convert it to a map consisting of a single entry ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 8: Otherwise, if value is a string, convert it to a map consisting of a ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 9: Otherwise, value MUST be a map, if not, an invalid term definition ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 10: Create a new term definition, definition, initializing prefix flag to ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 11: If value has an @protected entry, set the protected flag in ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12: If value contains the entry @type: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12.1: Initialize type to the value associated with the @type entry, which ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12.2: Set type to the result of IRI expanding type, using local context, ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12.3: If the expanded type is @json or @none, and processing mode is ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12.4: Otherwise, if the expanded type is neither @id, nor @json, nor @none, ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 12.5: Set the type mapping for definition to type. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13: If value contains the entry @reverse: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.1: If value contains @id or @nest, entries, an invalid reverse property ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.2: If the value associated with the @reverse entry is not a string, an ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.3: If the value associated with the @reverse entry is a string having ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.4: Otherwise, set the IRI mapping of definition to the result of IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.5: If value contains an @container entry, set the container mapping of ... | Ctx `createTermDefinition` | full | null @container leaves no container mapping |
| 4.2.2 | step 13.6: Set the reverse property flag of definition to true. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 13.7: Set the term definition of term in active context to definition and ... | Ctx `createTermDefinition` | full | "and return" skips step 20 (@index): O27 |
| 4.2.2 | step 14: If value contains the entry @id and its value does not equal term: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.1: If the @id entry of value is null, the term is not used for IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2: Otherwise: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.1: If the value associated with the @id entry is not a string, an ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.2: If the value associated with the @id entry is not a keyword, but has ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.3: Otherwise, set the IRI mapping of definition to the result of IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.4: If the term contains a colon (:) anywhere but as the first or last ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.4.1: Set the value associated with defined's term entry to true. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.4.2: If the result of IRI expanding term using local context, and defined, ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 14.2.5: If term contains neither a colon (:) nor a slash (/), simple term is ... | Ctx `createTermDefinition` | full | "IRI ending with a gen-delim" requires `isIRI` |
| 4.2.2 | step 15: Otherwise if the term contains a colon (:) anywhere after the first ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 15.1: If term is a compact IRI with a prefix that is an entry in local ... | Ctx `createTermDefinition` | full | dependency created with default inputs: O7 |
| 4.2.2 | step 15.2: If term's prefix has a term definition in active context, set the IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 15.3: Otherwise, term is an IRI or blank node identifier. Set the IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 16: Otherwise if the term contains a slash (/): | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 16.1: Term is a relative IRI reference. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 16.2: Set the IRI mapping of definition to the result of IRI expanding ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 17: Otherwise, if term is @type, set the IRI mapping of definition to ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 18: Otherwise, if active context has a vocabulary mapping, the IRI ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19: If value contains the entry @container: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19.1: Initialize container to the value associated with the @container ... | Ctx `validContainer` | full | "combination of @set and any of" read as @set plus one keyword (O18) |
| 4.2.2 | step 19.2: If the container value is @graph, @id, or @type, or is otherwise not ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19.3: Set the container mapping of definition to container coercing to an ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19.4: If the container mapping of definition includes @type: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19.4.1: If type mapping in definition is undefined, set it to @id. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 19.4.2: If type mapping in definition is neither @id nor @vocab, an invalid ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 20: If value contains the entry @index: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 20.1: If processing mode is json-ld-1.0 or container mapping does not ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 20.2: Initialize index to the value associated with the @index entry. If ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 20.3: Set the index mapping of definition to index | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 21: If value contains the entry @context: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 21.1: If processing mode is json-ld-1.0, an invalid term definition has ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 21.2: Initialize context to the value associated with the @context entry, ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 21.3: Invoke the Context Processing algorithm using the active context, ... | Ctx `createTermDefinition` | full | errors mapped to invalid scoped context; fuel exhaustion passes through |
| 4.2.2 | step 21.4: Set the local context of definition to context, and base URL to base ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 22: If value contains the entry @language and does not contain the entry ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 22.1: Initialize language to the value associated with the @language entry, ... | Ctx `createTermDefinition`, `languageWarnings` | full | the condition for the warning is `languageWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed |
| 4.2.2 | step 22.2: Set the language mapping of definition to language. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 23: If value contains the entry @direction and does not contain the entry ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 23.1: Initialize direction to the value associated with the @direction ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 23.2: Set the direction mapping of definition to direction. | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 24: If value contains the entry @nest: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 24.1: If processing mode is json-ld-1.0, an invalid term definition has ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 24.2: Initialize nest value in definition to the value associated with the ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 25: If value contains the entry @prefix: | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 25.1: If processing mode is json-ld-1.0, or if term contains a colon (:) or ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 25.2: Set the prefix flag to the value associated with the @prefix entry, ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 25.3: If the prefix flag of definition is set to true, and its IRI mapping ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 26: If value contains any entry other than @id, @reverse, @container, ... | Ctx `termDefinitionKeys` | full |  |
| 4.2.2 | step 27: If override protected is false and previous definition exists and is ... | Ctx `createTermDefinition` | full | checked (tpr01 ...) |
| 4.2.2 | step 27.1: If definition is not the same as previous definition (other than the ... | Ctx `TermDef.sameExceptProtected` | full |  |
| 4.2.2 | step 27.2: Set definition to previous definition to retain the value of ... | Ctx `createTermDefinition` | full |  |
| 4.2.2 | step 28: Set the term definition of term in active context to definition and ... | Ctx `createTermDefinition` | full |  |

### API §5.2 IRI Expansion (§5.2.2, one row per numbered step)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.2.2 | inputs and defaults | Ctx `expandIRI` | full | fuel added |
| 5.2.2 | step 1: If value is a keyword or null, return value as is. | Ctx `expandIRI` | full |  |
| 5.2.2 | step 2: If value has the form of a keyword (i.e., it matches the ABNF rule ... | Ctx `expandIRI`, `expandIriKeywordFormWarnings` | full | the condition for the warning is `expandIriKeywordFormWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed |
| 5.2.2 | step 3: If local context is not null, it contains an entry with a key that ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 4: If active context has a term definition for value, and the associated ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 5: If vocab is true and the active context has a term definition for ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6: If value contains a colon (:) anywhere after the first character, it ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6.1: Split value into a prefix and suffix at the first occurrence of a ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6.2: If prefix is underscore (_) or suffix begins with ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6.3: If local context is not null, it contains a prefix entry, and the ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6.4: If active context contains a term definition for prefix having a ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 6.5: If value has the form of an IRI, return value. | Ctx `expandIRI` | full |  |
| 5.2.2 | step 7: If vocab is true, and active context has a vocabulary mapping, return ... | Ctx `expandIRI` | full |  |
| 5.2.2 | step 8: Otherwise, if document relative is true set value to the result of ... | Ctx `expandIRI` | full | RFC 3986 §5.2 (Iri `rfc3986Resolve`); null base leaves value unchanged (O14) |
| 5.2.2 | step 9: Return value as is. | Ctx `expandIRI` | full |  |

### API §5.3 Value Expansion (§5.3.2, one row per numbered step)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.3.2 | inputs and defaults | Exp `valueExpansion` | full | fuel added |
| 5.3.2 | step 1: If the active property has a type mapping in active context that is ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 2: If active property has a type mapping in active context that is ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 3: Otherwise, initialize result to a map with an @value entry whose ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 4: If active property has a type mapping in active context, other than ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 5: Otherwise, if value is a string: | Exp `valueExpansion` | full |  |
| 5.3.2 | step 5.1: Initialize language to the language mapping for active property in ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 5.2: Initialize direction to the direction mapping for active property in ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 5.3: If language is not null, add @language to result with the value ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 5.4: If direction is not null, add @direction to result with the value ... | Exp `valueExpansion` | full |  |
| 5.3.2 | step 6: Return result. | Exp `valueExpansion` | full |  |

### API §5.1 Expansion Algorithm (§5.1.2, one row per numbered step)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.1.2 | inputs and defaults | Exp `expand` | full | fuel added |
| 5.1.2 | step 1: If element is null, return null. | Exp `expand` | full |  |
| 5.1.2 | step 2: If active property is @default, initialize the frameExpansion flag to ... | Exp `expand` | full |  |
| 5.1.2 | step 3: If active property has a term definition in active context with a ... | Exp `expand` | full |  |
| 5.1.2 | step 4: If element is a scalar, | Exp `expand` | full |  |
| 5.1.2 | step 4.1: If active property is null or @graph, drop the free-floating scalar ... | Exp `expand` | full |  |
| 5.1.2 | step 4.2: If property-scoped context is defined, set active context to the ... | Exp `expand` | full |  |
| 5.1.2 | step 4.3: Return the result of the Value Expansion algorithm, passing the ... | Exp `expand` | full |  |
| 5.1.2 | step 5: If element is an array, | Exp `expand` | full |  |
| 5.1.2 | step 5.1: Initialize an empty array, result. | Exp `expand` | full |  |
| 5.1.2 | step 5.2: For each item in element: | Exp `expand` | full |  |
| 5.1.2 | step 5.2.1: Initialize expanded item to the result of using this algorithm ... | Exp `expand` | full |  |
| 5.1.2 | step 5.2.2: If the container mapping of active property includes @list, and ... | Exp `expand` | full |  |
| 5.1.2 | step 5.2.3: If expanded item is an array, append each of its items to result. ... | Exp `expand` | full |  |
| 5.1.2 | step 5.3: Return result. | Exp `expand` | full |  |
| 5.1.2 | step 6: Otherwise element is a map. | Exp `expand` | full |  |
| 5.1.2 | step 7: If active context has a previous context, the active context is not ... | Exp `mapContext` | full |  |
| 5.1.2 | step 8: If property-scoped context is defined, set active context to the ... | Exp `mapContext` | full | base URL looked up after step 7: O26 |
| 5.1.2 | step 9: If element contains the entry @context, set active context to the ... | Exp `mapContext` | full |  |
| 5.1.2 | step 10: Initialize type-scoped context to active context. This is used for ... | Exp `mapContext` | full |  |
| 5.1.2 | step 11: For each key and value in element ordered lexicographically by key ... | Exp `mapContext` | full |  |
| 5.1.2 | step 11.1: Convert value into an array, if necessary. | Exp `mapContext` | full |  |
| 5.1.2 | step 11.2: For each term which is a value of value ordered lexicographically, if ... | Exp `mapContext` | full | "for value" read as "for term": O19 |
| 5.1.2 | step 12: Initialize two empty maps, result and nests. Initialize input type to ... | Exp `expand` | full |  |
| 5.1.2 | step 13: For each key and value in element, ordered lexicographically by key ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.1: If key is @context, continue to the next key. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.2: Initialize expanded property to the result of IRI expanding key. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.3: If expanded property is null or it neither contains a colon (:) nor ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4: If expanded property is a keyword: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.1: If active property equals @reverse, an invalid reverse property map ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.2: If result already has an expanded property entry, other than ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.3: If expanded property is @id: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.3.1: If value is not a string, an invalid @id value error has been ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.3.2: Otherwise, set expanded value to the result of IRI expanding value ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.4: If expanded property is @type: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.4.1: If value is neither a string nor an array of strings, an invalid type ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.4.2: If value is an empty map, set expanded value to value. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.4.3: Otherwise, if value is a default object, set expanded value to a new ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.4.4: Otherwise, set expanded value to the result of IRI expanding each of ... | Exp `expandEntries` | full | null expansions kept in the array (O17) |
| 5.1.2 | step 13.4.4.5: If result already has an entry for @type, prepend the value of @type ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.5: If expanded property is @graph, set expanded value to the result of ... | Exp `expandEntries` | full | null result read as empty array (O16) |
| 5.1.2 | step 13.4.6: If expanded property is @included: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.6.1: If processing mode is json-ld-1.0, continue with the next key from ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.6.2: Set expanded value to the result of using this algorithm recursively ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.6.3: If any element of expanded value is not a node object, an invalid ... | Exp `expandEntries` | full | free-floating values dropped before the check: O29 |
| 5.1.2 | step 13.4.6.4: If result already has an entry for @included, prepend the value of ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.7: If expanded property is @value: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.7.1: If input type is @json, set expanded value to value. If processing ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.7.2: Otherwise, if value is not a scalar or null, an invalid value object ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.7.3: Otherwise, set expanded value to value. When the frameExpansion flag ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.7.4: If expanded value is null, set the @value entry of result to null and ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.8: If expanded property is @language: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.8.1: If value is not a string, an invalid language-tagged string error has ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.8.2: Otherwise, set expanded value to value. If value is not well-formed ... | Exp `expandEntries`, `languageWarnings` | full | the condition for the warning is `languageWarnings` (`Warnings`); the API defines no channel for warnings, so it is a function from the value to the warnings issued, and the value is not changed; the MAY-normalisation of the value is not done (a permission) |
| 5.1.2 | step 13.4.9: If expanded property is @direction: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.9.1: If processing mode is json-ld-1.0, continue with the next key from ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.9.2: If value is neither "ltr" nor "rtl", an invalid base direction error ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.9.3: Otherwise, set expanded value to value. When the frameExpansion flag ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.10: If expanded property is @index: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.10.1: If value is not a string, an invalid @index value error has been ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.10.2: Otherwise, set expanded value to value. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.11: If expanded property is @list: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.11.1: If active property is null or @graph, continue with the next key from ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.11.2: Otherwise, initialize expanded value to the result of using this ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.12: If expanded property is @set, set expanded value to the result of ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13: If expanded property is @reverse: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.1: If value is not a map, an invalid @reverse value error has been ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.2: Otherwise initialize expanded value to the result of using this ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.3: If expanded value contains an @reverse entry, i.e., properties that ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.3.1: Use add value to add item to the property entry in result using true ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4: If expanded value contains an entry other than @reverse: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4.1: Set reverse map to the value of the @reverse entry in result, ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4.2: For each property and items in expanded value other than @reverse: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4.2.1: For each item in items: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4.2.1.1: If item is a value object or list object, an invalid reverse property ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.4.2.1.2: Use add value to add item to the property entry in reverse map using ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.13.5: Continue with the next key from element. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.14: If expanded property is @nest, add key to nests, initializing it to ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.15: When the frameExpansion flag is set, if expanded property is any ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.4.16: Unless expanded value is null, expanded property is @value, and input ... | Exp `expandEntries` | full | literal conjunction (O1, Review: refuted; checked t0122) |
| 5.1.2 | step 13.4.17: Continue with the next key from element. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.5: Initialize container mapping to key's container mapping in active ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.6: If key's term definition in active context has a type mapping of ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7: Otherwise, if container mapping includes @language and value is a map ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.1: Initialize expanded value to an empty array. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.2: Initialize direction to the default base direction from active ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.3: If key's term definition in active context has a direction mapping, ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4: For each key-value pair language-language value in value, ordered ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.1: If language value is not an array set language value to an array ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2: For each item in language value: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.1: If item is null, continue to the next entry in language value. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.2: item must be a string, otherwise an invalid language map value error ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.3: Initialize a new map v consisting of two key-value pairs: ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.4: If language is @none, or expands to @none, remove @language from v. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.5: If direction is not null, add an entry for @direction to v with ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.7.4.2.6: Append v to expanded value. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8: Otherwise, if container mapping includes @index, @type, or @id and ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.1: Initialize expanded value to an empty array. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.2: Initialize index key to the key's index mapping in active context, or ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3: For each key-value pair index-index value in value, ordered ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.1: If container mapping includes @id or @type, initialize map context to ... | Exp `indexMapContext` | full |  |
| 5.1.2 | step 13.8.3.2: If container mapping includes @type and index's term definition in ... | Exp `indexMapContext` | full |  |
| 5.1.2 | step 13.8.3.3: Otherwise, set map context to active context. | Exp `indexMapContext` | full | reading: O2 |
| 5.1.2 | step 13.8.3.4: Initialize expanded index to the result of IRI expanding index. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.5: If index value is not an array set index value to an array containing ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.6: Initialize index value to the result of using this algorithm ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7: For each item in index value: | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.1: If container mapping includes @graph, and item is not a graph object, ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2: If container mapping includes @index, index key is not @index, and ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2.1: Initialize re-expanded index to the result of calling the Value ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2.2: Initialize expanded index key to the result of IRI expanding index ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2.3: Initialize index property values to an array consisting of ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2.4: Add the key-value pair (expanded index key-index property values) to ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.2.5: If item is a value object, it MUST NOT contain any extra properties; ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.3: Otherwise, if container mapping includes @index, item does not have ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.4: Otherwise, if container mapping includes @id item does not have the ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.5: Otherwise, if container mapping includes @type and expanded index is ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.8.3.7.6: Append item to expanded value. | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.9: Otherwise, initialize expanded value to the result of using this ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.10: If expanded value is null, ignore key by continuing to the next key ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.11: If container mapping includes @list and expanded value is not already ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.12: If container mapping includes @graph, and includes neither @id nor ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.12.1: Convert ev into a graph object by creating a map containing the ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13: If the term definition associated to key indicates that it is a ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.1: If result has no @reverse entry, create one and initialize its value ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.2: Reference the value of the @reverse entry in result using the ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.3: If expanded value is not an array, set it to an array containing ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.4: For each item in expanded value | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.4.1: If item is a value object or list object, an invalid reverse property ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.4.2: If reverse map has no expanded property entry, create one and ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.13.4.3: Use add value to add item to the expanded property entry in reverse ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 13.14: Otherwise, key is not a reverse property use add value to add ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 14: For each key nesting-key in nests, ordered lexicographically if ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 14.1: Initialize nested values to the value of nesting-key in element, ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 14.2: For each nested value in nested values: | Exp `expandEntries` | full |  |
| 5.1.2 | step 14.2.1: If nested value is not a map, or any key within nested value expands ... | Exp `expandEntries` | full |  |
| 5.1.2 | step 14.2.2: Recursively repeat steps 13 and 14 using nested value for element. | Exp `expandEntries` | full | nests per level: O20; no property-scoped context for the nesting key: O28 |
| 5.1.2 | step 15: If result contains the entry @value: | Exp `expand` | full |  |
| 5.1.2 | step 15.1: The result must not contain any entries other than @direction, ... | Exp `expand` | full |  |
| 5.1.2 | step 15.2: If the result's @type entry is @json, then the @value entry may ... | Exp `expand` | full |  |
| 5.1.2 | step 15.3: Otherwise, if the value of result's @value entry is null, or an empty ... | Exp `expand` | full |  |
| 5.1.2 | step 15.4: Otherwise, if the value of result's @value entry is not a string and ... | Exp `expand` | full |  |
| 5.1.2 | step 15.5: Otherwise, if the result has an @type entry and its value is not an ... | Exp `expand` | full |  |
| 5.1.2 | step 16: Otherwise, if result contains the entry @type and its associated ... | Exp `expand` | full |  |
| 5.1.2 | step 17: Otherwise, if result contains the entry @set or @list: | Exp `expand` | full |  |
| 5.1.2 | step 17.1: The result must contain at most one other entry which must be @index. ... | Exp `expand` | full |  |
| 5.1.2 | step 17.2: If result contains the entry @set, then set result to the entry's ... | Exp `expand` | full |  |
| 5.1.2 | step 18: If result is a map that contains only the entry @language, return ... | Exp `expand` | full |  |
| 5.1.2 | step 19: If active property is null or @graph, drop free-floating values as ... | Exp `expand` | full |  |
| 5.1.2 | step 19.1: If result is a map which is empty, or contains only the entries ... | Exp `expand` | full | reading: O3 |
| 5.1.2 | step 19.2: Otherwise, if result is a map whose only entry is @id, set result to ... | Exp `expand` | full |  |
| 5.1.2 | step 20: Return result. | Exp `expand` | full |  |
| 5.1.2 | frame-expansion behaviour (intro paragraph and the "MAY" clauses of 13.4.3, 13.4.4, 13.4.7-9) | Exp `expand`, `expandEntries` | full | checked (`frameExpansion_cases`); no official expansion test sets frameExpansion |

### API §9 (the parts used by expansion)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 9.1 | expand() input: JsonLdRecord, sequence, USVString (IRI) or RemoteDocument | Exp `JsonLdInput` | full | |
| 9.1 | expand() step 1 (promise) | Exp `expandApi` | full | pure function; the promise is its result (`Except`) |
| 9.1 | expand() step 2 RemoteDocument input | Exp `expandApi` | full | checked (every suite case passes a RemoteDocument) |
| 9.1 | expand() step 3 IRI input dereferenced with the LoadDocumentCallback | Exp `expandApi` | full | checked (`err_loadingDocumentFailed`) |
| 9.1 | expand() step 4 transform document to the internal representation | Exp `expandApi`, Ctx `toInternal`, JT `parseJsonText` | full | raw documents (`JValue.str` payloads) parsed by RFC 8259; failure gives loading document failed |
| 9.1 | expand() steps 5-7 initial context, expandContext, contextUrl | Exp `expandInitialContext` | full | checked (t0077 expandContext; t0076, t0089-t0091, tm005 base option) |
| 9.1 | expand() step 8 and 8.1-8.3 | Exp `jsonLdExpand`, `finalizeOutput` | full | theorem `jsonLdExpand_isArray` |
| 9.1 | expand() step 9 resolve with the expanded output (serialised) | Exp `expandApiJson`, JT `serializeJson` | full | JSON text per RFC 8259 §2-§7; checked (`serialize_examples`, `roundtrip_example`) |
| 9.3 | JsonLdOptions (base, compactArrays, compactToRelative, documentLoader, expandContext, extractAllScripts, frameExpansion, ordered, processingMode, produceGeneralizedRdf, rdfDirection, useNativeTypes, useRdfType) with defaults | Exp `ExpandOptions` (`JsonLdOptions`), `Env.loadDocument` | full | all fields with their defaults; options not read by expansion are carried only |
| 9.4 | RemoteDocument (contentType, contextUrl, document, documentUrl, profile) | J `RemoteDocument` | full | |
| 9.4 | LoadDocumentCallback (dereferencing, HTTP, content negotiation, Link headers) | J `Env.loadDocument` | parameter | network access cannot be transcribed; the suite harness serves the test files (`SuiteCase.loader`) |
| 9.6.1 | JsonLdError (code, message) | J `Err` | full | message not modelled (contents "outside the scope of this specification") |
| 9.6.2 | JsonLdErrorCode, the 49 strings | J `JsonLdErrorCode`, `JsonLdErrorCode.name`, `JsonLdErrorCode.all` | full | `errorCodes_count`; per-code table below |

### API §9.6.2 error codes (where each is raised and what checks it)

| Error code (API §9.6.2) | Raised in | Status | Checked by |
|---|---|---|---|
| colliding keywords | Exp `expandEntries` | full | suite ter26; `err_collidingKeywords` |
| conflicting indexes | J `JsonLdErrorCode.conflictingIndexes` | full | `JsonLdErrorCode.conflictingIndexes` is defined; it is raised only by compaction (API §6), outside this translation |
| context overflow | Ctx `processContextItems` | full | `err_contextOverflow` |
| cyclic IRI mapping | Ctx `createTermDefinition` | full | suite ter10 |
| invalid @id value | Exp `expandEntries` | full | suite ter27; `err_invalidIdValue` |
| invalid @import value | Ctx `processContextItems` | full | suite tso02 |
| invalid @included value | Exp `expandEntries` | full | expected by tin07, tin08, tin09 but not raised under the Recommendation text (O29) |
| invalid @index value | Exp `expandEntries` | full | suite ter31 |
| invalid @nest value | Ctx `createTermDefinition`, Exp `expandEntries` | full | suite ten01, ten02, ten03, ten04, ten05 |
| invalid @prefix value | Ctx `createTermDefinition` | full | suite ter53 |
| invalid @propagate value | Ctx `processContextItems` | full | suite tc030 |
| invalid @protected value | Ctx `processContextItems`, Ctx `createTermDefinition` | full | `err_invalidProtectedValue` |
| invalid @reverse value | Exp `expandEntries` | full | suite ter33 |
| invalid @version value | Ctx `processContextItems` | full | suite tep03 |
| invalid base direction | Ctx `processContextItems`, Ctx `createTermDefinition`, Exp `expandEntries` | full | suite tdi08 |
| invalid base IRI | Ctx `processContextItems` | full | suite ter07 |
| invalid container mapping | Ctx `createTermDefinition` | full | suite tem01, ter21, tes01, tes02 |
| invalid context entry | Ctx `processContextItems` | full | suite tc029, tso01, tso03, tso12 |
| invalid context nullification | Ctx `processContextItems` | full | suite tpr05, tpr17, tpr18, tpr20, tpr21 |
| invalid default language | Ctx `processContextItems` | full | suite ter09 |
| invalid IRI mapping | Ctx `createTermDefinition` | full | suite ter15, ter18, ter20, ter43, ter44, ter48, ter50 |
| invalid JSON literal | J `JsonLdErrorCode.invalidJSONLiteral` | full | `JsonLdErrorCode.invalidJSONLiteral` is defined; it is raised only by RDF conversion (API §8), outside this translation |
| invalid keyword alias | Ctx `createTermDefinition` | full | suite ter19 |
| invalid language map value | Exp `expandEntries` | full | suite ter35 |
| invalid language mapping | Ctx `createTermDefinition` | full | suite ter22 |
| invalid language-tagged string | Exp `expandEntries` | full | suite ter30 |
| invalid language-tagged value | Exp `expand` | full | suite ter39 |
| invalid local context | Ctx `processContextItems` | full | suite ter06 |
| invalid remote context | Ctx `processContextItems` | full | suite ter05, tso13 |
| invalid reverse property map | Exp `expandEntries` | full | suite ter25 |
| invalid reverse property value | Exp `expandEntries` | full | suite ter34, ter36 |
| invalid reverse property | Ctx `createTermDefinition` | full | suite ten06, ter14, ter17 |
| invalid scoped context | Ctx `createTermDefinition` | full | suite tc032, tc033 |
| invalid script element | J `JsonLdErrorCode.invalidScriptElement` | full | `JsonLdErrorCode.invalidScriptElement` is defined; it is raised only by HTML script extraction (API §9.5), outside this translation |
| invalid set or list object | Exp `expand` | full | suite ter41; `err_invalidSetOrList` |
| invalid term definition | Ctx `createTermDefinition` | full | suite tec01, ter11, ter49, ter52, tpi01, tpi02, tpi03, tpi04, tpr33 |
| invalid type mapping | Ctx `createTermDefinition` | full | suite ter12, ter13, ter23, ter55, tm020, ttn01 |
| invalid type value | Exp `expandEntries` | full | suite ter28 |
| invalid typed value | Exp `expand` | full | suite t0123, ter40, ter54; `err_invalidTypedValue` |
| invalid value object value | Exp `expandEntries` | full | suite ter29, ter51 |
| invalid value object | Exp `expand`, Exp `expandEntries` | full | suite tdi09, ter37, ter38, tpi05; `err_invalidValueObject` |
| invalid vocab mapping | Ctx `processContextItems` | full | suite ter08 |
| IRI confused with prefix | J `JsonLdErrorCode.iriConfusedWithPrefix` | full | `JsonLdErrorCode.iriConfusedWithPrefix` is defined; it is raised only by IRI compacting (API §6), outside this translation |
| keyword redefinition | Ctx `createTermDefinition` | full | suite tec02, ter01, ter42, ter56 |
| loading document failed | Ctx `processContextItems`, Exp `expandApi` | full | `err_loadingDocumentFailed` |
| loading remote context failed | Ctx `processContextItems` | full | suite ter04 |
| multiple context link headers | - | parameter | raised by the LoadDocumentCallback (API §9.4.1, HTTP Link headers), a parameter |
| processing mode conflict | Ctx `processContextItems` | full | suite tep02 |
| protected term redefinition | Ctx `createTermDefinition` | full | suite tpr01, tpr03, tpr04, tpr08, tpr09, tpr11, tpr12, tpr26, tpr28, tpr31, tpr32, tpr42, tso07, tso10 |

### Normative references used by the algorithms (RFC 8259, RFC 3987, RFC 3986, RFC 5646)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| RFC 8259 §2 | JSON-text = ws value ws; whitespace; structural characters | JT `parseJsonText`, `isJsonText`, `skipWs`, `isJsonWs` | full | checked (`parse_literals`, `parse_rejects`) |
| RFC 8259 §3 | values: false, null, true, object, array, number, string (lower-case literals) | JT `parseValue` | full | |
| RFC 8259 §4 | objects; "names within an object SHOULD be unique" | JT `parseMembers` | full | duplicates kept in order (the SHOULD is checked by the grammar, Syntax §9 "keys MUST be unique") |
| RFC 8259 §5 | arrays | JT `parseElements` | full | |
| RFC 8259 §6 | numbers (minus, int without leading zeros, frac, exp) | JT `parseNumber`, `spanDigits`, `digitsVal` | full | exact decimal value (`JNum`) |
| RFC 8259 §7 | strings: escapes, \uXXXX, surrogate pairs, unescaped ranges | JT `parseStringBody`, `hex4`, `isUnescaped`, `charOfNat?` | full | lone surrogates rejected (Lean strings hold Unicode scalar values) |
| RFC 8259 §2-§7 | serialisation (expand() step 9) | JT `serializeValue`, `escapeChars`, `serializeNum`, `serializeJson` | full | checked (`serialize_examples`, `roundtrip_example`) |
| RFC 3987 §2.2 | IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ] | I `rfc3987IsIRI`, `iriDecompose` | full | checked (`rfc3987_examples`) |
| RFC 3987 §2.2 | ihier-part, iauthority, iuserinfo, ihost, port, ipath-* productions | I `isIauthority`, `isIregName`, path predicates | full | |
| RFC 3987 §2.2 | IP-literal, IPv6address, IPvFuture, IPv4address, dec-octet, h16, ls32 | I `isIPv6address`, `isIPvFuture`, `isIPv4address`, `isDecOctet`, `isH16` | full | |
| RFC 3987 §2.2 | character classes iunreserved, ucschar, iprivate, pct-encoded, sub-delims, isegment-nz-nc | I `isIunreserved`, `isUcschar`, `isIprivate`, `allPct`, `isIsegmentNzNc` | full | |
| RFC 3987 §2.2 | IRI-reference, irelative-ref, irelative-part | I `rfc3987IsIRIReference`, `rfc3987IsRelativeRef` | full | |
| RFC 3986 §5.2.1-5.2.4 | reference resolution: parse, transform references, merge, remove_dot_segments, recompose | I `rfc3986Resolve`, `mergePath`, `removeDotSegments`, `recomposeParts` | full | checked against all 23 normal and the abnormal examples of §5.4 (`rfc3986_normal_examples`, `rfc3986_abnormal_examples`); used by API §4.1.2 step 5.2.1, 5.6.3, 5.7.4 and §5.2.2 step 8 through `Env.standard` |
| RFC 5646 §2.1 | Language-Tag ABNF (langtag, privateuse, grandfathered irregular/regular) | I `bcp47WellFormed`, `isLangtag`, `grandfatheredTags` | full | "well-formed" in the sense of §2.2.9 (syntax only, no registry check); checked (`bcp47_examples`) |
| - | the standard parameter instance | I `Env.standard` | full | RFC 3987, RFC 3986, RFC 5646 checks and a given loader and remote-context limit |

### Syntax §8 Data Model

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 8 | dataset: one default graph, zero or more named graphs | DM `Dataset` | full | |
| 8 | default graph has no name, may be empty | DM `Dataset.defaultGraph` | full | |
| 8 | named graph = (IRI or blank node identifier, graph); SHOULD be IRI | DM `wfDataset` | full | SHOULD not part of predicate |
| 8 | graph = labelled directed graph | DM `Graph`, `Arc` | full | |
| 8 | arcs labelled with IRI or blank node identifier (SHOULD IRI) | DM `wfArc` | full | |
| 8 | node is IRI, blank node, literal (lists, native values) | DM `Node` | full | |
| 8 | node with outgoing edge MUST be IRI or blank node | DM `wfArc` | full | checked |
| 8 | no unconnected nodes | DM `Graph.nodes_connected` | full | by construction (graph = arcs) |
| 8 | IRI (RFC 3987); SHOULD dereference | DM `DMParams.isIRI`, `DMParams.standard` | full | RFC 3987 (I `rfc3987IsIRI`); checked (`standard_examples`) |
| 8 | blank node; identifiers begin with _: | DM `Node.blank`, `wfNode` | full | |
| 8 | JSON-LD value and the native datatypes (xsd:string/double/integer/boolean) | DM `JsonLdValue`, `nativeDatatype` | full | "too large to represent as integers" is the parameter `fitsInteger` (processor-dependent) |
| 8 | typed value | DM `JsonLdValue.typed` | full | |
| 8 | language-tagged string, non-empty well-formed tag, MAY lowercase | DM `wfValue`, `DMParams.standard` | full | BCP47 well-formedness by RFC 5646 (I `bcp47WellFormed`); checked (`standard_examples`); MAY-normalisation not done |
| 8 | base direction on strings / language-tagged strings | DM `JsonLdValue` | full | |
| 8 | list | DM `Node.list` | full | |
| 8 | data not representable is ignored | Exp (keys not expanding to IRIs are dropped, 13.3) | simplified | realised in expansion, no separate definition: §8 does not say what "cannot be represented" means outside the algorithms |
| 8 | JSON-LD internal representation | J `JValue` | full | |

### Syntax §9 JSON-LD Grammar

The grammar is checked by `wfDocument` on a JSON value and by `wfDocumentText` on JSON text.
It follows the active context exactly as the Expansion Algorithm does (O31).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 9 | MUST be valid JSON text [RFC8259] | Gr `wfDocumentText`, JT `parseJsonText` | full | checked (`grammar_more`) |
| 9 | document is a node object, a map of only @context/@graph, or an array of node objects | Gr `wfDocument`, `wfDocumentIn`, `WellFormedDocument` | full | checked; the @graph value of the top-level map is unconstrained in the text, we require node or graph objects (O11) |
| 9 | keys MUST be unique | J `JObj.uniqueKeys` (used throughout Gr) | full | |
| 9 | statements also apply to keyword aliases | Gr `GrammarEnv.keywordOf` | full | |
| 9 | context sensitivity of the grammar ("terms valid in the active context", "a term defined in the active context") | Gr `wfMapItem`, `GrammarParams`, `GrammarEnv.ofContext`, Exp `mapContext`, `indexMapContext` | full | active context tracked per map as in API §5.1.2 steps 3, 7-11, 13.8.3.1-3, 14.2.2 (O31); checked (`grammar_follows_context`) |
| 9.1 | term MUST NOT equal a keyword other than @type; MUST NOT be "" | Gr `isValidTerm` | full | checked |
| 9.1 | SHOULD NOT: URI schemes [IANA-URI-SCHEMES], colon, isegment-nz-nc, "@"1*ALPHA | Gr `isRecommendedTerm`, `ianaUriSchemes`, I `isIsegmentNzNc` | full | IANA registry snapshot (462 rows); checked (`terms_examples`, `grammar_more`) |
| 9.2 | node object definition (outside context, not top-level @graph/@context map, no @value/@list/@set, not graph object) | Gr `wfNodeObject`, `classifyMap` | full | |
| 9.2 | keys not IRIs/terms/keywords are ignored | Gr `wfNodeEntries` | full | no constraint |
| 9.2 | @context value | Gr `wfContextValue`, `wfContextItems` | full | array items read in sequence |
| 9.2 | @id value | Gr `wfNodeEntries` | full | |
| 9.2 | @graph value | Gr `wfNodeEntries` | full | vs §9.16: O11 |
| 9.2 | @type value (terms read in the type-scoped context) | Gr `wfNodeEntries` | full | |
| 9.2 | @reverse value | Gr `wfNodeEntries` | full | |
| 9.2 | @included value | Gr `wfNodeEntries` | full | |
| 9.2 | @index value | Gr `wfNodeEntries` | full | |
| 9.2 | @nest value | Gr `wfNodeEntries` | full | |
| 9.2 | property values (16 forms) | Gr `wfPropertyValue`, `wfPropertyItem` | full | values of terms with @language/@index containers MUST be language/index maps (§9.15.1; O22) |
| 9.3 | frame objects (default object, @id/@type wildcards, @embed, @explicit/@omitDefault/@requireAll, value patterns in properties) | Gr `wfNodeEntries`, `wfPropertyValue` (with `framing`) | full | checked (`grammar_frames`) |
| 9.4 | graph object definition, @context, @id, @index, @graph | Gr `wfGraphObject` | full | |
| 9.5 | value object keys, @type/@language/@direction exclusion | Gr `wfValueObject` | full | checked |
| 9.5 | @value, @type, @language, @direction, @index, @context values | Gr `wfValueObject` | full | BCP47 by RFC 5646 under `Env.standard` |
| 9.6 | value patterns | Gr `wfValueObject` (with `framing`) | full | checked (`grammar_frames`) |
| 9.7 | list object / set object keys | Gr `wfListOrSet` | full | |
| 9.7 | @list / @set values | Gr `wfListOrSet` | full | lists of lists rejected, as written: O21 |
| 9.8 | language maps | Gr `wfLanguageMap` | full | checked |
| 9.9 | index maps and graph index maps | Gr `wfIndexMap` | full | entries read in the map context (API §5.1.2 13.8.3) |
| 9.10 | property-based index maps | Gr `wfIndexMap` | full | "strings which expand to node objects": O32 |
| 9.11 | id maps (keys, values, @id equivalence, graph id maps) | Gr `wfIdMap`, `GrammarParams.idOf` | full | equivalence compared after IRI expansion: O32; checked (`grammar_more`) |
| 9.12 | type maps | Gr `wfTypeMap` | full | strings: O32 |
| 9.13 | included blocks | Gr `wfNodeEntries` | full | |
| 9.14 | property nesting (read in the context of the containing node) | Gr `wfNodeEntries` (@nest) | full | |
| 9.15 | context definition keys | Gr `wfContextDefinition` | full | @direction accepted: O9 |
| 9.15 | @base, @direction, @import, @language, @propagate, @protected, @type, @version, @vocab values | Gr `wfContextDefinition` | full | |
| 9.15 | imported context MUST NOT include @import | Gr `wfContextDefinition` (loads the context through `Env.loadDocument`) | full | |
| 9.15 | values of non-keyword keys | Gr `wfContextDefinition` | full | |
| 9.15.1 | allowed keys | Gr `wfExpandedTermDefinition`, `expandedTermDefinitionKeysListed` | simplified | the literal key list contradicts the rest of the section and the algorithm (O8); the predicate accepts the union, the literal list is kept as data |
| 9.15.1 | @type term restrictions | Gr `wfExpandedTermDefinition` | full | |
| 9.15.1 | MUST include @id without @vocab | Gr `wfExpandedTermDefinition` | full | @reverse counts: O33 |
| 9.15.1 | IRI-form terms expand to themselves | Gr `wfTermIRIForm` | full | |
| 9.15.1 | @id, @reverse, @type, @language, @index, @container, @context, @nest, @prefix, @propagate, @protected values | Gr `wfExpandedTermDefinition`, `containerValueOk` | full | @container null: O10 |
| 9.15.1 | terms MUST NOT be used circularly | Gr `noCircularTerms`, `termRefs`, `termReaches` | full | checked (`grammar_more`) |
| 9.16 | keyword positions (23 rows) | Gr `keywordPositions`, `keywordAllowedAt` | full | data; checked |
| 9.16 | @context MUST NOT be aliased | Gr `GrammarEnv.contextNotAliased`, `wfContextDefinition` | full | checked |
| 9.16 | aliases not used in local contexts / term definitions | Gr `wfContextDefinition` (literal key comparison) | full | |

## Validation

All checks are kernel-evaluated (`decide +kernel`); none is executed by `#eval` only. Unit
checks in `Tests.lean` use test fixtures (`testEnv`: a scheme-based IRI test, an RFC 3986 §5.2
resolver `toyResolve`, a one-document loader serving a stand-in for `http://schema.org/`) or
the standard instance `Env.standard` of `Iri.lean`. The official suite runs with
`Env.standard`.

**Official expansion test suite** (`Suite.lean` harness; cases in `SuiteA.lean`-`SuiteL.lean`
and `SuiteDivergent.lean`). Source: the expand manifest
(https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, 389 entries, identical to the
copy in the repository snapshot of 11 Dec 2026). Every input, expected-output and context file
was transcribed from the downloaded files into the internal representation by a generator
script in the scratch directory (`complete/gen_suite.py`), which reads the files as data and
never runs them; strings, member order and exact decimal numbers are kept. Each case runs
`expand()` (API §9.1, `expandApi`) with the test's options (base, expandContext,
processingMode) and a RemoteDocument whose `documentUrl` is the file's URL under
`https://w3c.github.io/json-ld-api/tests/`; context files are served by a loader over the
case's files. Outputs are compared by the JSON-LD object comparison of the test-suite README
(arrays unordered except @list, members unordered, @language case-insensitive; `jldEq`);
negative tests compare the error code string (`JsonLdErrorCode.name`).

| Group | Count | Result |
|---|---|---|
| expand tests run (all entries except the specVersion json-ld-1.0 ones and one duplicated id) | 379 | |
| passing, one theorem each (`Suite.t0001` ... `Suite.ttn02`) | 373 | 273 positive, 100 negative (error code) |
| not passing under the Recommendation text, one theorem each stating so (`t0131_differs`, `tc037_differs`, `tc038_differs`, `tin07_differs`, `tin08_differs`, `tin09_differs`) | 6 | O27, O28, O29 |
| excluded: option specVersion json-ld-1.0 (t0026, t0038, t0071, t0115, t0116, ter02, ter03, ter24, ter32) | 9 | these test a JSON-LD 1.0 processor ("list of lists", "recursive context inclusion" errors of 1.0), not a 1.1 processor |
| duplicated id in the manifest (#t0133 listed twice) | 1 | counted once |

This includes the cases the review cites: t0001, t0022, t0028, t0045, t0060, t0119, t0120 and
t0122 (O1: the literal reading keeps `"@id": null`). The JSON-LD 1.0 processing mode is
covered by the nine cases with option processingMode json-ld-1.0; protected terms (pr01-pr43),
scoped contexts (c001-c038), @import (so01-so13), @included (in01-in09), @json (js01-js23),
remote and relative contexts (0126-0128, c031, c034, e003, e052-e054, so05-so13, er04-er05)
are all covered.

Error codes: the table above names, for each of the 49 codes, the suite cases or theorems that
check it: 43 of the 44 codes the module raises are checked (all but "invalid @included value",
O29); "multiple context link headers" can only be raised by the loader parameter, and four codes
belong to compaction, RDF conversion or HTML.

**Unit checks** (`Tests.lean`, `TestsMore.lean`): IRI Expansion steps 2, 4-8 (`iriExpansion_cases`); prefix
flag and compact-IRI terms (`createTermDefinition_prefix`, `notPrefix_not_used`); remote
context loading (`remoteContext_loaded`); Value Expansion steps 1, 4, 5
(`valueExpansion_cases`); add value (`addValue_new`, `addValue_twice`, `addValue_empty`);
keyword form (`hasKeywordForm_*`); ten Create Term Definition errors
(`createTermDefinition_errors`) and six Context Processing errors (`contextProcessing_errors`);
`err_invalidTypedValue`, `err_collidingKeywords`, `err_invalidValueObject`,
`err_invalidIdValue`, `err_invalidSetOrList`, `err_contextOverflow`,
`err_invalidProtectedValue`, `err_loadingDocumentFailed`; frame expansion
(`frameExpansion_cases`); the hand-transcribed sample of the earlier pass (26 suite cases in
`Tests.lean`, kept).

**Normative references**: RFC 8259 parser and serialiser (`parse_literals`, `parse_rejects`,
`serialize_examples`, `roundtrip_example`); RFC 3986 §5.4 all normal and abnormal examples
(`rfc3986_normal_examples`, `rfc3986_abnormal_examples`); RFC 3987 (`rfc3987_examples`);
RFC 5646 including the examples of its Appendix A (`bcp47_examples`).

**Examples of JSON-LD 1.1 (Syntax)**: Example 123 -> Example 124 (`example_123_124`); Example
76 (`example_76`); Example 150 (`example_150`, with the reading switch of O25;
`example_150_literal`).

**Grammar**: Example 123, Example 150 and test input 0004 are well-formed (`grammar_wellFormed`,
`grammar_wellFormed_std_ex123`, `grammar_wellFormed_std_t0004`); six ill-formed documents are
rejected (`grammar_illFormed`); context tracking (`grammar_follows_context`); circular terms,
id-map equivalence, IANA scheme names, JSON text (`grammar_more`); frames (`grammar_frames`);
terms and the keyword table (`terms_examples`, `keyword_table_examples`).

**Data model**: native datatypes (`datatype_examples`), literal subjects rejected
(`literal_subject_rejected`), empty language tag rejected (`empty_tag_rejected`), standard
instance (`standard_examples`), no unconnected nodes (`Graph.nodes_connected`, proved for all
graphs).

**Structural facts proved for all inputs**: `expand_null` (step 1), `expandIRI_keyword` (step
1), `jsonLdExpand_isArray` / `finalizeOutput_isArray` (expand() always returns an array).

Not checked: the grammar against the test suite (the suite tests processors, not documents);
the 1.0-processor tests (excluded above); remote documents served over HTTP with Link headers.

## Stated claims not proved

- API §5.1.1: expansion "removes" all contexts and expresses all values "in arrays in expanded
  form" (only the top-level array property is proved: `jsonLdExpand_isArray`).
- API §4.1.1/§4.2.1: the `defined` map guarantees termination of term-definition recursion
  (the translation uses fuel instead; no termination proof without fuel).
- API §3: "the end result is indistinguishable from the result that would be obtained by the
  specification's algorithms" (conformance of other processors) - not applicable.
- Syntax §9.7: "the @set keyword ... represents just syntactic sugar which is optimized away"
  (shown on the suite cases only).
- Syntax §9.14: "Semantically, nesting is treated as if the properties and values were
  declared directly within the containing node object" (shown on the suite cases only).
- Syntax §9.13: "multiple included blocks will be coalesced into a single included block"
  (implemented in 13.4.6.4, not proved).

## Observations

Each entry: quote, the choice made in the translation, and whether the earlier audit has it.
There is no earlier fragment module or report for JSON-LD (the earlier audit's README lists
JSON-LD as "Not audited"), so every entry is new.

**Rated as possible specification defects** (the literal text gives behaviour that the
document's own example or the evident intent contradicts):

- **O7 (API §4.2.2 step 15.1; §5.2.2 steps 3 and 6.3): term dependencies are created with the
  default inputs, so they lose context-level `@protected`.** Step 15.1: "Use this algorithm
  recursively passing active context, local context, the prefix as term, and defined." The
  optional inputs then take their defaults: "protected which defaults to false", base URL
  null, remote contexts empty. When the loop of §4.1.2 step 5.13 later reaches the prefix,
  step 1 returns at once ("If defined contains the entry term and the associated value is
  true ..., return"). Consequence, proved in `dependency_loses_protected` and
  `dependency_redefinable`: with `{"@protected": true, "a": "b:x", "b": "http://e.org/"}` the
  term `a` is protected and `b` is not, so a later context may redefine `b` without a
  protected term redefinition error. (`a`'s IRI is fixed when `a` is defined; what changes is
  `b` itself and every compact IRI `b:...` written in the data. Wording corrected after the
  review.) The
  same default inputs give a dependency's scoped context a null base URL. Choice: literal.
  New.
- **O25 (API §4.1.2 steps 5.2.3, 5.2.6, 5.7): adding a remote context to "remote contexts"
  persists for the rest of the array, so a later `@base` in the same array is ignored.**
  Step 5.2.3: "otherwise, add context to remote contexts"; step 5.7: "If context has an @base
  entry and remote contexts is empty". Syntax Example 150 has
  `"@context": ["http://schema.org/", {"@base": "http://example.com/"}]` and its published
  expansion uses `http://example.com/` as base. Under the literal reading the `@base` is
  skipped and the document location is used instead (`example_150_literal`: the published
  result is not obtained); with the addition visible only to the recursive call of step 5.2.6
  the published result is obtained (`example_150`, switch `Env.remoteContextsPerItem`).
  Choice: literal by default, switch provided. New.

**Contradictions between the grammar (Syntax §9) and the algorithms**:

- **O8** Syntax §9.15.1: "An expanded term definition MUST be a map composed of zero or more
  keys from @id, @reverse, @type, @language, @container, @context, @prefix, @propagate, or
  @protected." The list omits @index, @nest and @direction, which the same section (and API
  §4.2.2 steps 20, 23, 24) give rules for, and it includes @propagate, which API §4.2.2 step 26
  rejects with invalid term definition (`propagate_in_term_definition`). Choice: the grammar
  predicate accepts the union. New.
- **O10** Syntax §9.15.1/§9.16: @container "MUST be either @list, @set, ... or be null"; API
  §4.2.2 step 19.1 has no null case and raises invalid container mapping
  (`container_null`). Choice: grammar as written, algorithm as written. New.
- **O11** Syntax §9.16 @graph: "its value MUST be a value object, node object, or an array of
  either value objects or node objects"; §9.2 and §9.4: "MUST be a node object or an array of
  zero or more node objects". Further, §9 says nothing about the @graph value of the
  top-level map of only @context/@graph, while Syntax Example 150 puts graph objects
  (`{"@id": "graphs/1", "@graph": ...}`, which by §9.4 are not node objects) there. Choice:
  §9.2/§9.4 inside node and graph objects; node or graph objects at the top level. New.
- **O21** Syntax §9.7: the values of @list are "string, number, true, false, null, node object,
  value object, or an array of zero or more of the above" (no list objects), while API
  §5.1.2 step 5.2.2 builds lists of lists in 1.1. Choice: grammar as written. New.
- **O22** Syntax §9.15.1: "If the value is @language, when the term is used outside of the
  @context, the associated value MUST be a language map"; API §5.1.2 step 13.7 applies only
  "if ... value is a map" and expands any other value normally. Choice in the first pass: the
  grammar predicate does not enforce the MUST for non-map values; now it does
  (`wfPropertyValue`), since the grammar constrains documents. New. Review: refuted, the
  grammar constrains documents and the algorithm need not check it.
- **O9** Syntax §9.15: "A context definition MUST be a map whose keys MUST be either terms,
  compact IRIs, IRIs, or one of the keywords @base, @import, @language, @propagate,
  @protected, @type, @version, or @vocab" omits @direction, which the next paragraphs
  constrain ("If the context definition has an @direction key ..."). Choice: accept
  @direction. New.
- **O13** API §1.4 "node object": "it does not contain the @value, @list, or @set keywords,
  or it is not the top-most map ..." ("or"); Syntax §9.2 has "and" and a third condition ("it
  is not a graph object"). Choice: Syntax §9.2 for the grammar; for expanded values (API
  §5.1.2 step 13.4.6.3) a map without @value/@list/@set. New.

**Ambiguities in the algorithms, with the reading chosen**:

- **O1** API §5.1.2 step 13.4.16: "Unless expanded value is null, expanded property is
  @value, and input type is not @json, set the expanded property entry of result to expanded
  value." Read as a conjunction the exception never applies to keywords other than @value,
  and a null @value has already been handled by 13.4.7.4, so an `@id` that expands to null
  (keyword-form value) would be stored as null. Choice in the first pass: "unless expanded
  value is null"; now the conjunction as written (`expandEntries`, step 13.4.16), which keeps
  `"@id": null`. New. Review: refuted, test t0122 expects `"@id": null`, the literal reading
  (theorem `Suite.t0122`).
- **O2** API §5.1.2 step 13.8.3.3: "Otherwise, set map context to active context." It
  follows 13.8.3.2, so literally it undoes 13.8.3.1 ("initialize map context to the previous
  context from active context if it exists") whenever 13.8.3.2 does not apply. Choice: the
  "Otherwise" of 13.8.3.1. New.
- **O3** API §5.1.2 step 19.1: "If result is a map which is empty, or contains only the
  entries @value or @list, set result to null." Choice: "contains an @value or an @list
  entry" (agrees with test #t0045). New.
- **O4** API §4.1.2 step 5.1.2: "if propagate is false, previous context in result to the
  previous value of result". Choice: the result before re-initialisation. New. Review:
  refuted, only one sensible reading, the one used.
- **O5** API §4.2.2: the input "validate scoped context" is never read (step 21.3 always
  passes false), and §4.1.2 step 5.13 does not pass it (so it is true). Choice: literal. New.
- **O6** API §4.1.2 step 5.13 passes "the value of the @protected entry from context, if any,
  for protected"; no step checks that this value is a boolean (Syntax §9.15 requires it).
  Choice: raise invalid @protected value. New.
- **O12** Keywords: Syntax §1.7/§9.16 list 23 keywords; API §1.4.2 adds @preserve; API §5.1.2
  step 13.4.15 treats @default, @embed, @explicit, @omitDefault, @requireAll as keywords; no
  single list. Choice: union (29 strings). New.
- **O14** API §5.2.2 step 8 ("resolving value against the base IRI from active context") and
  §4.1.2 step 5.6.3 (against base URL) do not say what happens when the base is null.
  Choice: value unchanged. New.
- **O15** API §4.2.2 step 4: "value MUST be a map with only either or both of the following
  entries" — the empty map is not addressed. Choice: rejected. New.
- **O16** API §5.1.2 step 13.4.5: "ensuring that expanded value is an array of one or more
  maps" — when the recursive result is null (e.g. a single free-floating node). Choice: empty
  array. New.
- **O17** API §5.1.2 step 13.4.4.4: IRI expanding a keyword-form @type value gives null; no
  rule says whether it is kept. Choice: kept as null in the array. New.
- **O18** API §4.2.2 step 19.1: "an array containing a combination of @set and any of
  @index, @graph, @id, @type, @language in any order". Choice: @set plus exactly one of them
  (combinations such as [@graph, @index, @set] come from the previous clause). New.
- **O19** API §5.1.2 step 11.2: "base URL from the term definition for value in active
  context" ("value" is the array; the definition was found in type-scoped context). Choice:
  the definition of the term in the current active context. New.
- **O20** API §5.1.2 step 14.2.2: "Recursively repeat steps 13 and 14 using nested value for
  element" — whether `nests` is shared. Choice: each repetition has its own `nests`. New.
- **O23** API §3: "the processing mode is set using the @version entry in a local context",
  but no step of §4.1.2 sets it (step 5.5 only checks). Choice: processing mode is an option.
  New.
- **O24** API §4.1.2 step 5.1.1: "If override protected is false and active context contains
  any protected term definitions" refers to the input context, not to `result`; a protected
  term defined by an earlier item of the same array does not block a later null
  (`nullification_same_array_literal`). Choice: literal. New (the JavaScript reference
  implementation checks the running result).

**Added in the completion pass (December 2026)**. O27-O29 are rated as possible specification
defects: the Recommendation text read literally does not give the result the official test
suite expects (theorems `*_differs` in `SuiteDivergent.lean`).

- **O26** API §5.1.2 step 8: "set active context to the result of the Context Processing
  algorithm, passing active context, property-scoped context as local context, base URL from
  the term definition for active property, in active context and true for override
  protected." The property-scoped context was taken in step 3 from the active context as it
  was then; step 7 may since have replaced the active context by its previous context, in
  which the active property may be undefined (then the base URL is null). Choice: literal, the
  term definition in the active context as it is at step 8 (`mapContext`). New.
- **O27 (possible defect; API §4.2.2 step 13.7)** "Set the term definition of term in active
  context to definition and the value associated with defined's entry term to true and
  return." The return skips step 20, so a reverse term never gets an index mapping, and
  `{"@reverse": "rdf:subject", "@container": "@index", "@index": "predicate"}` behaves as a
  plain index container. Test #t0131 ("Reverse term with property based indexed container")
  expects the property-based index; the translation gives `"@index": "rdf:type"` instead
  (`t0131_differs`). The editor's draft in the repository snapshot (11 Dec 2026) no longer has
  "and return". Choice: the Recommendation text. New (known in the sense that the draft has
  changed; no erratum found on the errata page).
- **O28 (possible defect; API §5.1.2 step 14.2.2)** "Recursively repeat steps 13 and 14 using
  nested value for element." The nesting key's own property-scoped context is not applied.
  Tests #tc037 ("property-scoped contexts which are alias of @nest") and #tc038 expect it to
  apply; the translation does not (`tc037_differs`, `tc038_differs`). The editor's draft reads
  "Recursively repeat steps 3, 8, 13, and 14 using nesting-key for active property, and nested
  value for element." Choice: the Recommendation text (O20 concerns the same step). New
  (changed in the draft).
- **O29 (possible defect; API §5.1.2 steps 13.4.6.2-3)** "Set expanded value to the result of
  using this algorithm recursively passing active context, null for active property, value
  for element ... If any element of expanded value is not a node object, an invalid @included
  value error". With null active property the recursive call drops free-floating values
  first (step 4.1 for strings, step 19 for value and list objects), so the check of 13.4.6.3
  never sees them. Tests #tin07, #tin08, #tin09 (`"@included"` with a string, a value object,
  a list object) expect invalid @included value; the translation returns `"@included": []`
  (`tin07_differs`, `tin08_differs`, `tin09_differs`). Under the reading of O3 the error code
  is unreachable. The editor's draft has the same text. Choice: the Recommendation text.
  New.
- **O30** API §4.1.2 step 5.8.3: "Otherwise, if value is an IRI or blank node identifier, the
  vocabulary mapping of result is set to the result of IRI expanding value using true for
  document relative. If it is not an IRI, or a blank node identifier, an invalid vocab mapping
  error". The condition names value, but in 1.1 value may also be a term, compact IRI or
  relative IRI reference (Syntax §9.15), which document-relative expansion turns into an IRI.
  Choice: expand every string and test the result ("it" = the result). New.
- **O31** Syntax §9: the grammar refers to "the active context" ("terms valid in the active
  context", "a term defined in the active context expanding into an IRI") but defines it only
  through the algorithms. Choice: the active context at each position is the one the
  Expansion Algorithm uses there (steps 3, 7-11, 13.8.3.1-3, 14.2.2, shared code
  `mapContext`, `indexMapContext`); a document whose contexts the Context Processing
  algorithm rejects is not well-formed. The grammar's own conditions on context definitions
  (§9.15, §9.15.1) are checked from the text as well. New.
- **O32** Syntax §9.10 and §9.12: values "MUST be node objects or strings which expand to node
  objects"; §9.11: "its value MUST be equivalent to the referencing key". Neither "expand to
  node objects" nor "equivalent" is defined. Choice: a string expands to a node object when
  the term's type mapping is @id or @vocab (Value Expansion steps 1-2); key and @id are
  equivalent when they IRI-expand (document relative) to the same IRI. New.
- **O33** Syntax §9.15.1: "If the term being defined is not an IRI or a compact IRI and the
  active context does not have an @vocab mapping, the expanded term definition MUST include
  the @id key." A reverse term "MUST NOT have @id" (same section) and takes its IRI from
  @reverse. Choice: an @reverse entry satisfies the requirement. New.

## Completion pass (December 2026)

**Corrections from the review** (audit/semweb/newdefects/jsonld.md, entries marked O..):
- O1 (NJLD-10, refuted): API §5.1.2 step 13.4.16 is now translated as written (the
  conjunction), which keeps `"@id": null`; test #t0122 passes (`Suite.t0122`). Observation
  marked "Review: refuted". No theorem claims O1 as a defect.
- O4 (NJLD-13, refuted) and O22 (NJLD-7, refuted): marked "Review: refuted". For O22 the
  grammar predicate now enforces the §9.15.1 MUST (a term with an @language or @index
  container takes a language or index map), since the grammar constrains documents.
- O7 (NJLD-1): the coverage wording "change what a's compact IRIs mean" corrected; Lean
  unchanged.
- No declaration was renamed or deleted. Signatures changed: `wfDocument` and the other
  grammar checks now take `GrammarParams` and active contexts instead of one `GrammarEnv`
  (the grammar was "one context for the whole document"); `mapContext` returns three
  contexts; `ExpandOptions` has all JsonLdOptions fields. The suite modules `SuiteA`-`SuiteF`
  of an intermediate state of this pass were regenerated as `SuiteA`-`SuiteL` (smaller files);
  none of them existed before this pass. The second half of `Tests.lean` (from the new
  error-code checks on: grammar, observation evidence, structural facts) moved unchanged, with
  the same names and namespace, to the new file `TestsMore.lean`, because one kernel run over
  the whole file ran out of memory on the shared machine.

**Rows moved** (old row -> new status):
- omitted -> full: expand() steps 1-4 (`expandApi`, `JsonLdInput`); expand() step 9
  (`expandApiJson`, RFC 8259 serialiser); Syntax §9 "MUST be valid JSON text"
  (`wfDocumentText`, RFC 8259 parser).
- parameter -> full: API 1.4 IRI / IRI reference (RFC 3987 transcribed); IRI Expansion step 8
  resolution (RFC 3986 §5.2 transcribed); Syntax §8 IRI and language-tagged string
  (`DMParams.standard` with RFC 3987 and RFC 5646).
- simplified -> full: frame-expansion behaviour (checked by `frameExpansion_cases`); §9.3
  JsonLdOptions (all fields); Syntax §9 context sensitivity (active context tracked per map);
  §9.1 SHOULD rules (IANA registry, isegment-nz-nc); §9.2 property values; §9.3 frame objects;
  §9.6 value patterns; §9.10 property-based index maps; §9.11 id maps; §9.15 imported context
  without @import; §9.15.1 circular terms.
- split: the merged step rows of API §4.1.2, §4.2.2, §5.1.2, §5.2.2 and §5.3.2 became one row
  per numbered step (312 step rows); the Lean comments were split the same way (every
  numbered step has its own quoted comment). Of the old simplified step rows, "5.9.1-3",
  "step 22" and "13.4.8" now leave only the step that carries the SHOULD-warning simplified
  (5.9.3, 22.1, 13.4.8.2); for the same reason 4.2.2 step 5 and 5.2.2 step 2, which were
  marked full with "warning not modelled", are now marked simplified.

**Rows added**: the per-step rows; API §4.1.2 step 5.2.5.1 parse of raw context documents;
§9.1 input types and steps 1-4, 9; §9.4 RemoteDocument fields; §9.6.1 JsonLdError; one row per
error code (49); RFC 8259, RFC 3987, RFC 3986 §5.2 and RFC 5646 productions (15 rows); grammar
rows for `wfDocumentText`, `wfContextItems`, `classifyMap`, `wfTermIRIForm`, `noCircularTerms`.
Re-inventory found no further normative item of the documents in scope without a row.

**Validation added**: 373 official expansion tests as kernel-checked theorems (`SuiteA`-
`SuiteL`, transcribed from the downloaded files by `complete/gen_suite.py`, never executed),
6 cases that the Recommendation text does not pass stated as theorems (`SuiteDivergent`), 4
new error-code and frame-expansion checks, grammar checks for context tracking, frames,
circular terms, id maps, IANA names and JSON text, RFC examples for the new reference parts.

**Still simplified** (each with its reason in the table): JSON numbers (exact decimals, no
IEEE 754 rounding); API §3 warnings and the five steps whose only extra content is a
SHOULD-warning (4.1.2 step 5.9.3, 4.2.2 steps 5 and 22.1, 5.2.2 step 2, 5.1.2 step 13.4.8.2):
the API has no channel for warnings; the inverse context field (compaction only); Syntax §8
"data not representable is ignored" (defined only through the algorithms); §9.15.1 key list
(self-contradictory, O8).

**Still parameter**: the LoadDocumentCallback (network access), with §4.1.2 step 5.2.4
(caching, unobservable for a pure loader); "multiple context link headers" (raised only by a
loader); the integer bound of Syntax §8 (processor-defined).

**Still omitted**: IRI compacting and the four error codes of compaction, RDF conversion and
HTML (other modules or out of scope).

**New observations**: O26-O33 (O27, O28, O29 rated as possible specification defects; O27 and
O28 are already changed in the editor's draft, O29 is not).
