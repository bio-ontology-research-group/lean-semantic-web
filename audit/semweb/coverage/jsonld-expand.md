# JSON-LD 1.1 (data model, grammar) and JSON-LD 1.1 Processing Algorithms (context processing, expansion): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| JSON-LD 1.1, A JSON-based Serialization for Linked Data | W3C Recommendation 16 July 2020 | https://www.w3.org/TR/json-ld11/ | `semweb-audit-scratch/full/jsonld-expand/src/json-ld11.html` (text dump `json-ld11.txt`) |
| JSON-LD 1.1 Processing Algorithms and API | W3C Recommendation 16 July 2020 | https://www.w3.org/TR/json-ld11-api/ | `semweb-audit-scratch/full/jsonld-expand/src/json-ld11-api.html` (text dump `json-ld11-api.txt`) |
| JSON-LD expansion test manifest | live (fetched 10 Dec 2026) | https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld | `src/expand-manifest.jsonld`, sample inputs/outputs in `src/tests/` |

Errata: both documents link an errata page on GitHub (https://w3c.github.io/json-ld-syntax/errata/,
https://w3c.github.io/json-ld-api/errata/); these pages list GitHub issues and were not
transcribed. The translation follows the Recommendation text as saved.

Scope (from the task): Syntax §8 (data model) and §9 (grammar); API §1.4 terminology and macros,
§4.1 Context Processing, §4.2 Create Term Definition, §5.1 Expansion, §5.2 IRI Expansion, §5.3
Value Expansion, and the parts of §9 (API) that these use (expand() steps 5-8, options, remote
document, error codes). Not in scope (another agent): §4.3 Inverse Context Creation, §4.4 Term
Selection, §6 Compaction, §7 Flattening, §8 RDF conversion, §9.5 HTML.

## Summary

- Inventory: 212 normative items (one row each below): 183 full, 19 simplified, 6 parameter,
  4 omitted.
- Lean: 7 files, about 4,100 lines (`Owl2Verify/SemWeb/Full/JsonLdExpand.lean` and
  `Owl2Verify/SemWeb/Full/JsonLdExpand/{Json,Context,Expansion,Grammar,DataModel,Tests}.lean`);
  75 theorems (no `example`s), all compiled, no `sorry`/`axiom`/`native_decide`. Kernel checks
  use `decide +kernel`; the whole test file checks in about 80 seconds.
- The three most important limits:
  1. Recursion uses fuel (depth bound); running out gives `Err.outOfFuel`, not a JSON-LD
     result. There is no termination proof without fuel.
  2. IRI syntax and resolution, the document loader and BCP47 are parameters; the checks use
     test fixtures (a scheme-based IRI test, an RFC 3986 §5.2 resolver, a one-document loader),
     so they say nothing about real IRI handling. Warnings (the SHOULDs) are not modelled.
  3. Only 26 of the 389 official expansion tests are checked, and the grammar predicate uses
     one context for the whole document (embedded and scoped contexts do not change it).
     Framing-specific behaviour of expansion is transcribed but unchecked.

## Coverage table

Lean names are in namespace `Owl2Verify.SemWeb.Full.JsonLdExpand` (files under
`Owl2Verify/SemWeb/Full/JsonLdExpand/`); "Ctx" = `Context.lean`, "Exp" = `Expansion.lean`,
"Gr" = `Grammar.lean`, "DM" = `DataModel.lean`, "J" = `Json.lean`.

### API §1.4, §1.4.1, §1.4.2, §3 (terminology, macros, conformance)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| API 1.4 | JSON-LD internal representation (arrays, maps, strings, numbers, booleans, null) | J `JValue`, `JObj` | full | maps are ordered entry lists |
| API 1.4 | number ("long or double") | J `JNum` | simplified | exact decimal; floating point not modelled |
| API 1.4 | scalar | J `JValue.isScalar` | full | |
| API 1.4 | blank node identifier ("begin with _:") | J `isBlankNodeId` | full | |
| API 1.4 | IRI, IRI reference, relative IRI reference | J `Env.isIRI`, `Env.isIRIReference` | parameter | RFC 3987 |
| API 1.4 | compact IRI (prefix:suffix) | J `splitPrefix?`, Gr `isCompactIRIForm` | full | |
| API 1.4 | keyword | J `syntaxKeywords`, `framingKeywords`, `isKeyword` | full | union of Syntax §1.7 and the framing keywords used by §5.1.2 (O12) |
| API 1.4 | value object, list object, graph object (expanded), node object | Exp `isValueObject`, `isListObject`, `isGraphObject`, `isNodeObjectExpanded` | full | node object: see Observations (O13) |
| API 1.4 | processing mode | J `ProcessingMode`, `Env.processingMode` | full | |
| API 1.4.1 | add value (steps 1, 2, 3.1, 3.2.1, 3.2.2) | J `addValue`, `addValueOne` | full | |
| API 1.4.1 | IRI expanding (macro, defaults docRel false, vocab true) | Ctx `iriExpand` | full | |
| API 1.4.1 | IRI compacting | - | omitted | compaction, out of scope |
| API 1.4.2 | @preserve | J `framingKeywords` | full | |
| API 3 | "MUST NOT attempt to correct malformed IRIs or language tags; SHOULD issue validation warnings" | (no correction anywhere) | simplified | warnings not modelled |
| API 3 | processing mode conflict when @version 1.1 in json-ld-1.0 mode | Ctx `processContextItems` step 5.5.2 | full | processing mode is an option only (O23) |
| API 3 | "steps on keywords also apply to keyword aliases" | Exp `expandEntries` (keys IRI-expanded before keyword tests) | full | |

### API §4.1 Context Processing Algorithm

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.1 | active context fields | Ctx `ContextCore`, `ActiveContext` | simplified | inverse context field omitted (compaction only; only ever set to null here) |
| 4.1 | term definition fields (12) | Ctx `TermDef` | full | language/direction mappings may be explicitly null (`Option (Option String)`) |
| 4.1 | keyword alias (term mapping to keyword) | Ctx `TermDef.iri` = keyword | full | |
| 4.1 | initial active context | Ctx `ActiveContext.initial` | full | |
| 4.1.2 | inputs and defaults | Ctx `processContext`, `processContextDefault` | full | fuel added |
| 4.1.2 | step 1 clone | Ctx `processContext` | full | |
| 4.1.2 | step 2 @propagate | Ctx `processContext` | full | |
| 4.1.2 | step 3 previous context | Ctx `processContext` | full | |
| 4.1.2 | step 4 coerce to array | Ctx `processContext` | full | |
| 4.1.2 | step 5.1.1 invalid context nullification | Ctx `processContextItems` | full | checked (`tpr05`); checks the input context, not result: O24 |
| 4.1.2 | step 5.1.2 new active context | Ctx `processContextItems` | full | "previous value of result" reading: O4 |
| 4.1.2 | step 5.1.3 continue | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.2.1 resolve against base URL / loading document failed | Ctx `processContextItems` | full | resolution is a parameter |
| 4.1.2 | step 5.2.2 skip already-included context when not validating | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.2.3 context overflow / add to remote contexts | Ctx `processContextItems` | full | limit is `Env.maxRemoteContexts` (parameter); persistence of the addition: O25, switch `Env.remoteContextsPerItem` |
| 4.1.2 | step 5.2.4 previously dereferenced: no further dereference | `Env.loadDocument` | parameter | pure callback, so caching is unobservable |
| 4.1.2 | step 5.2.5, 5.2.5.1-3 dereference, errors, loaded context | Ctx `processContextItems` | full | LoadDocumentCallback is a parameter; "cannot be transformed into the internal representation" folded into `none` |
| 4.1.2 | step 5.2.6 recursive call | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.2.7 continue | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.3 invalid local context | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.4 context definition | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.5.1-2 @version | Ctx `processContextItems` | full | numeric comparison with 1.1 |
| 4.1.2 | step 5.6.1-8 @import | Ctx `processContextItems`, `mergeContext` | full | merge order is a modelling choice |
| 4.1.2 | step 5.7.1-5 @base | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.8.1-3 @vocab | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.9.1-3 @language | Ctx `processContextItems` | simplified | BCP47 SHOULD-warning not modelled |
| 4.1.2 | step 5.10.1-4 @direction | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.11.1-2 @propagate | Ctx `processContextItems` | full | |
| 4.1.2 | step 5.12 defined | Ctx `Defined` | full | |
| 4.1.2 | step 5.13 create term definitions | Ctx `processContextItems` | full | context-level non-boolean @protected: O6 |
| 4.1.2 | step 6 return | Ctx `processContextItems` | full | |

### API §4.2 Create Term Definition

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 4.2.2 | inputs and defaults | Ctx `createTermDefinition` | full | "validate scoped context" input is never read: O5 |
| 4.2.2 | step 1 defined / cyclic IRI mapping | Ctx `createTermDefinition` | full | checked |
| 4.2.2 | step 2 empty term | Ctx `createTermDefinition` | full | checked |
| 4.2.2 | step 3 value | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 4 @type term | Ctx `createTermDefinition` | full | "only either or both" read as non-empty (O15) |
| 4.2.2 | step 5 keyword / keyword form | Ctx `createTermDefinition` | full | warning not modelled |
| 4.2.2 | step 6 previous definition | Ctx `createTermDefinition` | full | |
| 4.2.2 | steps 7-9 normalise value, simple term | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 10 new definition | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 11 @protected | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 12.1-5 @type | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 13.1-7 @reverse | Ctx `createTermDefinition` | full | null @container leaves no container mapping |
| 4.2.2 | step 14.1 @id null | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 14.2.1-3 @id string | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 14.2.4 IRI-like term must expand to itself | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 14.2.5 prefix flag | Ctx `createTermDefinition` | full | "IRI ending with a gen-delim" requires `isIRI` |
| 4.2.2 | step 15.1-3 compact-IRI term | Ctx `createTermDefinition` | full | prefix with null IRI mapping falls to 15.3; dependency created with default inputs: O7 |
| 4.2.2 | step 16 relative IRI term | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 17 @type | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 18 vocabulary mapping | Ctx `createTermDefinition` | full | checked |
| 4.2.2 | step 19.1 valid container values | Ctx `validContainer` | full | "combination of @set and any of" read as @set plus one keyword (O18) |
| 4.2.2 | step 19.2-4 container mapping, @type container | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 20.1-3 @index | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 21.1-4 scoped @context | Ctx `createTermDefinition` | full | errors mapped to invalid scoped context; fuel exhaustion passes through |
| 4.2.2 | step 22 @language | Ctx `createTermDefinition` | simplified | BCP47 warning not modelled |
| 4.2.2 | step 23 @direction | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 24 @nest | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 25 @prefix | Ctx `createTermDefinition` | full | |
| 4.2.2 | step 26 unknown entries | Ctx `termDefinitionKeys` | full | |
| 4.2.2 | step 27 protected redefinition | Ctx `TermDef.sameExceptProtected` | full | checked |
| 4.2.2 | step 28 store | Ctx `createTermDefinition` | full | |

### API §5.2 IRI Expansion

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.2.2 | inputs and defaults | Ctx `expandIRI`, `iriExpand` | full | |
| 5.2.2 | step 1 keyword or null | Ctx `expandIRI` | full | lemma `expandIRI_keyword` |
| 5.2.2 | step 2 keyword form gives null | Ctx `expandIRI` | full | warning not modelled |
| 5.2.2 | step 3 create dependency | Ctx `expandIRI` | full | |
| 5.2.2 | step 4 keyword alias | Ctx `expandIRI` | full | |
| 5.2.2 | step 5 vocab term | Ctx `expandIRI` | full | |
| 5.2.2 | step 6.1-5 colon handling | Ctx `expandIRI` | full | |
| 5.2.2 | step 7 vocabulary mapping | Ctx `expandIRI` | full | |
| 5.2.2 | step 8 document-relative resolution | Ctx `expandIRI` | parameter | resolution delegated (RFC 3986 §5.2); null base IRI leaves value unchanged (O14) |
| 5.2.2 | step 9 return | Ctx `expandIRI` | full | |

### API §5.3 Value Expansion

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.3.2 | step 1 @id coercion | Exp `valueExpansion` | full | checked |
| 5.3.2 | step 2 @vocab coercion | Exp `valueExpansion` | full | |
| 5.3.2 | step 3 @value | Exp `valueExpansion` | full | |
| 5.3.2 | step 4 @type | Exp `valueExpansion` | full | |
| 5.3.2 | step 5.1-5.4 language and direction | Exp `valueExpansion` | full | |
| 5.3.2 | step 6 return | Exp `valueExpansion` | full | |

### API §5.1 Expansion Algorithm

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 5.1.2 | inputs and defaults | Exp `expand` | full | fuel added |
| 5.1.2 | frame-expansion behaviour (intro paragraph) | Exp `expand`, `expandEntries` | simplified | the "MAY be" forms of 13.4.3, 13.4.4, 13.4.7-9 implemented as stated; not validated against the framing tests |
| 5.1.2 | step 1 null | Exp `expand` | full | lemma `expand_null` |
| 5.1.2 | step 2 @default | Exp `expand` | full | |
| 5.1.2 | step 3 property-scoped context | Exp `expand` | full | |
| 5.1.2 | step 4.1-3 scalar | Exp `expand` | full | |
| 5.1.2 | step 5.1-3 array | Exp `expand` | full | |
| 5.1.2 | step 6 map | Exp `expand` | full | |
| 5.1.2 | step 7 revert previous context | Exp `expand` | full | |
| 5.1.2 | step 8 apply property-scoped context | Exp `expand` | full | |
| 5.1.2 | step 9 embedded @context | Exp `expand` | full | |
| 5.1.2 | step 10 type-scoped context | Exp `expand` | full | |
| 5.1.2 | step 11.1-2 apply type-scoped contexts | Exp `expand` | full | base URL taken from the current active context: O19 |
| 5.1.2 | step 12 input type | Exp `expand` | full | |
| 5.1.2 | step 13.1-3 key loop, drop unmapped | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.1-2 reverse map / colliding keywords | Exp `expandEntries` | full | checked |
| 5.1.2 | step 13.4.3 @id | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.4.1-5 @type | Exp `expandEntries` | full | null expansions kept in the array (O17) |
| 5.1.2 | step 13.4.5 @graph | Exp `expandEntries` | full | null result read as empty array (O16) |
| 5.1.2 | step 13.4.6.1-4 @included | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.7.1-4 @value | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.8 @language | Exp `expandEntries` | simplified | BCP47 warning not modelled |
| 5.1.2 | step 13.4.9 @direction | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.10 @index | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.11 @list | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.12 @set | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.13.1-5 @reverse | Exp `expandEntries` | full | checked (t0037) |
| 5.1.2 | step 13.4.14 @nest | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.15 framing keywords | Exp `expandEntries` | full | |
| 5.1.2 | step 13.4.16 set entry | Exp `expandEntries` | full | reading: O1 |
| 5.1.2 | step 13.4.17 continue | Exp `expandEntries` | full | |
| 5.1.2 | step 13.5 container mapping | Exp `expandEntries` | full | |
| 5.1.2 | step 13.6 @json | Exp `expandEntries` | full | |
| 5.1.2 | step 13.7.1-4 language maps | Exp `expandEntries` | full | checked (t0030) |
| 5.1.2 | step 13.8.1-3 index/id/type maps | Exp `expandEntries` | full | 13.8.3.3 reading: O2 |
| 5.1.2 | step 13.8.3.7.1-6 index items | Exp `expandEntries` | full | |
| 5.1.2 | step 13.9 recursion | Exp `expandEntries` | full | |
| 5.1.2 | step 13.10 drop null | Exp `expandEntries` | full | |
| 5.1.2 | step 13.11 @list container | Exp `expandEntries` | full | checked (t0004, t0016) |
| 5.1.2 | step 13.12 @graph container | Exp `expandEntries` | full | |
| 5.1.2 | step 13.13.1-4 reverse property | Exp `expandEntries` | full | |
| 5.1.2 | step 13.14 add value | Exp `expandEntries` | full | |
| 5.1.2 | step 14.1-2 nested properties | Exp `expandEntries` | full | checked (tn001); nests per level: O20 |
| 5.1.2 | step 15.1-5 value object checks | Exp `expand` | full | checked |
| 5.1.2 | step 16 @type to array | Exp `expand` | full | |
| 5.1.2 | step 17.1-2 set/list objects | Exp `expand` | full | checked |
| 5.1.2 | step 18 only @language | Exp `expand` | full | checked (t0008) |
| 5.1.2 | step 19.1-2 free-floating values | Exp `expand` | full | reading: O3 |
| 5.1.2 | step 20 return | Exp `expand` | full | |

### API §9 (the parts used by expansion)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 9.1 | expand() steps 1-4 (promise, dereference IRI input, parse) | - | omitted | input taken in internal representation |
| 9.1 | expand() steps 5-7 initial context | Exp `expandInitialContext` | full | |
| 9.1 | expand() step 8 and 8.1-8.3 | Exp `jsonLdExpand`, `finalizeOutput` | full | theorem `jsonLdExpand_isArray` |
| 9.1 | expand() step 9 serialise | - | omitted | |
| 9.3 | JsonLdOptions used by expand (base, expandContext, ordered, frameExpansion, processingMode) | Exp `ExpandOptions`, J `Env.processingMode` | simplified | other options (documentLoader as `Env.loadDocument`; extractAllScripts, produceGeneralizedRdf, ... not used) |
| 9.4 | RemoteDocument, LoadDocumentCallback | J `RemoteDocument`, `Env.loadDocument` | parameter | |
| 9.6.1-2 | JsonLdError, 49 JsonLdErrorCode values | J `JsonLdErrorCode`, `Err` | full | messages not modelled |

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
| 8 | IRI (RFC 3987); SHOULD dereference | DM `DMParams.isIRI` | parameter | |
| 8 | blank node; identifiers begin with _: | DM `Node.blank`, `wfNode` | full | |
| 8 | JSON-LD value and the native datatypes (xsd:string/double/integer/boolean) | DM `JsonLdValue`, `nativeDatatype` | full | "too large to represent as integers" is the parameter `fitsInteger` |
| 8 | typed value | DM `JsonLdValue.typed` | full | |
| 8 | language-tagged string, non-empty well-formed tag, MAY lowercase | DM `wfValue` | parameter | BCP47 delegated; normalisation not modelled |
| 8 | base direction on strings / language-tagged strings | DM `JsonLdValue` | full | |
| 8 | list | DM `Node.list` | full | |
| 8 | data not representable is ignored | Exp (keys not expanding to IRIs are dropped, 13.3) | simplified | realised in expansion, no separate definition |
| 8 | JSON-LD internal representation | J `JValue` | full | |

### Syntax §9 JSON-LD Grammar

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 9 | MUST be valid JSON text | - | omitted | parsing out of scope; `JValue` is the internal representation |
| 9 | document is a node object, a map of only @context/@graph, or an array of node objects | Gr `wfDocument`, `WellFormedDocument` | full | checked; the @graph value of the top-level map is unconstrained in the text, we require node or graph objects (O11) |
| 9 | keys MUST be unique | J `JObj.uniqueKeys` (used throughout Gr) | full | |
| 9 | statements also apply to keyword aliases | Gr `GrammarEnv.keywordOf` | full | |
| 9 | context sensitivity of the grammar | Gr `GrammarEnv`, `GrammarEnv.ofContext` | simplified | one context for the whole document (embedded/scoped contexts not tracked) |
| 9.1 | term MUST NOT equal a keyword other than @type; MUST NOT be "" | Gr `isValidTerm` | full | checked |
| 9.1 | SHOULD NOT: URI schemes, colon, isegment-nz-nc, "@"1*ALPHA | Gr `isRecommendedTerm` | simplified | IANA scheme list and isegment-nz-nc not modelled |
| 9.2 | node object definition (outside context, not top-level @graph/@context map, no @value/@list/@set, not graph object) | Gr `wfNodeObject` | full | |
| 9.2 | keys not IRIs/terms/keywords are ignored | Gr `wfNodeObject` | full | no constraint |
| 9.2 | @context value | Gr `wfContextValue` | full | |
| 9.2 | @id value | Gr `wfNodeObject` | full | IRI-reference test is a parameter |
| 9.2 | @graph value | Gr `wfNodeObject` | full | vs §9.16: O11 |
| 9.2 | @type value | Gr `wfNodeObject` | full | |
| 9.2 | @reverse value | Gr `wfNodeObject` | full | |
| 9.2 | @included value | Gr `wfNodeObject` | full | |
| 9.2 | @index value | Gr `wfNodeObject` | full | |
| 9.2 | @nest value | Gr `wfNodeObject` | full | |
| 9.2 | property values (16 forms) | Gr `wfPropertyValue`, `wfPropertyItem` | simplified | a map value of a term with a @language/@index/@id/@type container must be that kind of map; the §9.15.1 MUST ("the associated value MUST be a language map") is not enforced for non-map values (O22) |
| 9.3 | frame objects (default object, @id/@type wildcards, @embed, @explicit/@omitDefault/@requireAll, value patterns) | Gr `wfNodeObject` (with `framing`) | simplified | value patterns in property values not checked; @default contents not checked |
| 9.4 | graph object definition, @context, @id, simple graph object, @graph | Gr `wfGraphObject` | full | |
| 9.5 | value object keys, @type/@language exclusion | Gr `wfValueObject` | full | checked |
| 9.5 | @value, @type, @language, @direction, @index values | Gr `wfValueObject` | full | BCP47 is a parameter |
| 9.6 | value patterns | Gr `wfValueObject` (with `framing`) | simplified | |
| 9.7 | list object / set object keys | Gr `wfListOrSet` | full | |
| 9.7 | @list / @set values | Gr `wfListOrSet` | full | lists of lists rejected, as written: O21 |
| 9.8 | language maps | Gr `wfLanguageMap` | full | checked |
| 9.9 | index maps (and graph index maps) | Gr `wfIndexMap` | full | |
| 9.10 | property-based index maps | Gr `wfIndexMap` | simplified | "strings which expand to node objects" approximated by IRI-like strings |
| 9.11 | id maps (keys, values, @id equivalence, graph id maps) | Gr `wfIdMap` | simplified | "equivalent to the referencing key" compared as strings |
| 9.12 | type maps | Gr `wfTypeMap` | full | |
| 9.13 | included blocks | Gr `wfNodeObject` | full | |
| 9.14 | property nesting | Gr `wfNodeObject` (@nest) | full | |
| 9.15 | context definition keys | Gr `wfContextDefinition` | full | @direction accepted: O9 |
| 9.15 | @base, @direction, @import, @language, @propagate, @protected, @type, @version, @vocab values | Gr `wfContextDefinition` | full | |
| 9.15 | imported context MUST NOT include @import | Ctx step 5.6.7 | simplified | enforced by the algorithm (needs loading), not by the grammar predicate |
| 9.15 | values of non-keyword keys | Gr `wfContextDefinition` | full | |
| 9.15.1 | allowed keys | Gr `wfExpandedTermDefinition` | simplified | key list contradicts the rest of the section and the algorithm: O8 |
| 9.15.1 | @type term restrictions | Gr `wfExpandedTermDefinition` | full | |
| 9.15.1 | MUST include @id without @vocab | Gr `wfExpandedTermDefinition` | full | |
| 9.15.1 | IRI-form terms expand to themselves | Gr `wfExpandedTermDefinition` | full | |
| 9.15.1 | @id, @reverse, @type, @language, @index, @container, @context, @nest, @prefix, @propagate, @protected values | Gr `wfExpandedTermDefinition`, `containerValueOk` | full | @container null: O10 |
| 9.15.1 | terms MUST NOT be used circularly | Ctx `createTermDefinition` step 1 (cyclic IRI mapping) | simplified | detected by the algorithm, not by the grammar predicate |
| 9.16 | keyword positions (23 rows) | Gr `keywordPositions`, `keywordAllowedAt` | full | data; checked |
| 9.16 | @context MUST NOT be aliased | Gr `GrammarEnv.contextNotAliased`, `wfContextDefinition` | full | checked |
| 9.16 | aliases not used in local contexts / term definitions | Gr `wfContextDefinition` (literal key comparison) | full | |

## Validation

All checks are kernel-evaluated (`decide`) in `Tests.lean` unless noted; the parameters are
instantiated by test fixtures (`testEnv`: scheme-based IRI test, an RFC 3986 §5.2 resolver
`toyResolve` with remove_dot_segments, a one-document loader serving a stand-in for
`http://schema.org/`).

Official expansion test suite (sample of 26 cases, transcribed by hand, each run through
the whole `expand()` pipeline with `ordered: true` and compared with the expected output up to
the order of map entries):

| Test | What it exercises | Theorem |
|---|---|---|
| #t0001, #t0003, #t0045, #t0019 | free-floating nodes and values, null and unmapped properties dropped (steps 13.3, 15.3, 19) | `t0001`, `t0003`, `t0045`, `t0019` |
| #t0002 | terms, @type, value objects, numbers | `t0002` |
| #t0004, #t0016 | @list/@set containers, empty arrays, context reset with null (§4.1.2 step 5.1) | `t0004`, `t0016` |
| #t0005, #t0006 | keyword aliases, keyword-form term ignored, `#me` resolved against the document URL | `t0005`, `t0006` |
| #t0007, #t0011 | type coercion, compact-IRI terms with out-of-order dependencies | `t0007`, `t0011` |
| #t0008 | value object with language; map with only @language dropped (step 18) | `t0008` |
| #t0022, #t0133 | default language; type mapping beats default language (Value Expansion step 4) | `t0022`, `t0133` |
| #t0030 | language maps (step 13.7) | `t0030` |
| #t0037 | @reverse (step 13.4.13) | `t0037` |
| #t0047 | free-floating sets and lists inside top-level @graph | `t0047` |
| #t0048, #t0056 | @id is document-relative (with `../`), @type: @vocab vs @id | `t0048`, `t0056` |
| #t0067, #t0068 | `prefix://` and `_:` are not compact IRIs (IRI Expansion step 6.2) | `t0067`, `t0068` |
| #t0120 | keyword-form @id values in term definitions ignored | `t0120` |
| #tc001, #tc004 | property-scoped contexts | `tc001`, `tc004` |
| #tn001 | @nest (step 14) | `tn001` |
| #tpr05 | invalid context nullification with protected terms (error test) | `tpr05` |

Further error cases stated from the algorithm text (same shape as the suite's negative
tests): invalid typed value, colliding keywords, invalid value object, invalid @id value,
invalid set or list object (`err_*`); ten Create Term Definition errors
(`createTermDefinition_errors`) and six Context Processing errors
(`contextProcessing_errors`).

Unit checks: IRI Expansion steps 2, 4-8 (`iriExpansion_cases`); prefix flag and compact-IRI
terms (`createTermDefinition_prefix`, `notPrefix_not_used`); remote context loading through
the callback (`remoteContext_loaded`); Value Expansion steps 1, 4, 5 (`valueExpansion_cases`);
add value (`addValue_new`, `addValue_twice`, `addValue_empty`); keyword form
(`hasKeywordForm_*`); RFC 3986 §5.4.1 examples for the test resolver
(`resolve_rfc3986_examples`).

Examples of JSON-LD 1.1 (Syntax): Example 123 -> Example 124 (`example_123_124`); Example 76
with the three statements listed after it (`example_76`); Example 150 (`example_150`, with
the reading switch of O25; `example_150_literal` shows the literal reading does not give the
published output).

Grammar: Example 123, Example 150 and test input 0004 are well-formed; six ill-formed
documents are rejected (`grammar_wellFormed`, `grammar_illFormed`); terms and the keyword
table (`terms_examples`, `keyword_table_examples`).

Data model: native datatypes (`datatype_examples`), literal subjects rejected
(`literal_subject_rejected`), empty language tag rejected (`empty_tag_rejected`), no
unconnected nodes (`Graph.nodes_connected`, proved for all graphs).

Structural facts proved for all inputs: `expand_null` (step 1), `expandIRI_keyword` (step
1), `jsonLdExpand_isArray` / `finalizeOutput_isArray` (expand() always returns an array).

Not checked: the remaining ~360 expansion tests, in particular remote-document tests,
@import, @included, @json, @type-scoped contexts with `@propagate`, protected-term tests
other than #tpr05, framing-related expansion, and the JSON-LD 1.0 processing mode.

## Stated claims not proved

- API §5.1.1: expansion "removes" all contexts and expresses all values "in arrays in expanded
  form" (only the top-level array property is proved: `jsonLdExpand_isArray`).
- API §4.1.1/§4.2.1: the `defined` map guarantees termination of term-definition recursion
  (the translation uses fuel instead; no termination proof without fuel).
- API §3: "the end result is indistinguishable from the result that would be obtained by the
  specification's algorithms" (conformance of other processors) - not applicable.
- Syntax §9.7: "the @set keyword ... represents just syntactic sugar which is optimized away"
  (shown on examples t0004, t0016 only).
- Syntax §9.14: "Semantically, nesting is treated as if the properties and values were
  declared directly within the containing node object" (shown on tn001 only).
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
  term `a` is protected and `b` is not, so a later context may redefine `b` (and thereby
  change what `a`'s compact IRIs mean) without a protected term redefinition error. The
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
  "if ... value is a map" and expands any other value normally. Choice: the grammar predicate
  does not enforce the MUST for non-map values. New.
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
  (keyword-form value) would be stored as null. Choice: "unless expanded value is null".
  New.
- **O2** API §5.1.2 step 13.8.3.3: "Otherwise, set map context to active context." It
  follows 13.8.3.2, so literally it undoes 13.8.3.1 ("initialize map context to the previous
  context from active context if it exists") whenever 13.8.3.2 does not apply. Choice: the
  "Otherwise" of 13.8.3.1. New.
- **O3** API §5.1.2 step 19.1: "If result is a map which is empty, or contains only the
  entries @value or @list, set result to null." Choice: "contains an @value or an @list
  entry" (agrees with test #t0045). New.
- **O4** API §4.1.2 step 5.1.2: "if propagate is false, previous context in result to the
  previous value of result". Choice: the result before re-initialisation. New.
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

