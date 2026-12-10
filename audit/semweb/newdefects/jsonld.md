# JSON-LD 1.1 (Syntax; Processing Algorithms and API): audit of translation observations

Coverage files: `audit/semweb/coverage/jsonld-expand.md` (observations O1–O25, Lean module
`JsonLdExpand`) and `audit/semweb/coverage/jsonld-rdf.md` (observations 1–17, Lean module
`JsonLdRdf`; written R1–R17 below). Inputs, runners and raw outputs:
`semweb_ext/newdefects/jsonld/` (see `COMMANDS.txt` there; one line per tool and case in
`results-summary.txt`). Spec texts: the saved Recommendations (16 July 2020) under
`$DATA/full/jsonld-expand/src/` and `$DATA/full/jsonld-rdf/src/`, checked against the current
editor's drafts, which are now JSON-LD 1.2 (https://w3c.github.io/json-ld-api/,
https://w3c.github.io/json-ld-syntax/, fetched 10 Dec 2026).

## Summary

42 observations (25 expansion side, 17 compaction/flattening/RDF side).

| Verdict | Count |
|---|---|
| CONFIRMED-NORMATIVE | 10 |
| CONFIRMED-NARROW | 19 |
| KNOWN | 10 |
| ALREADY AUDITED | 0 (the earlier audit did not cover JSON-LD) |
| REFUTED | 3 |

| Impact | Count |
|---|---|
| WRONG-OR-DIVERGENT-REAL | 2 |
| DIVERGENT-CONSTRUCTED | 10 |
| UNIFORM-REPAIR | 5 |
| FOLLOWS-TEXT | 2 |
| NO-EFFECT | 13 |
| NOT-TESTED | 6 |
| none (typo, or refuted with no Part B) | 4 |

Up to seven processors were run on each case: jsonld.js 9.0.0, PyLD 3.3.0, Ruby json-ld 3.3.2,
Titanium 1.7.0 and 2.0.0 (Java), the Rust json-ld crate 0.23.0, and rdflib 7.6.0 for RDF
conversion. The results that matter most:

1. **Protection is lost for terms that are created as dependencies (NJLD-1, O7).** When a
   protected context defines a prefix after the term that uses it, the algorithm, read as
   written, leaves the prefix unprotected, so a later context can redefine it. Titanium (1.7.0
   and 2.0.0), the Rust crate and, on two of the three paths, the Ruby gem do exactly this.
   jsonld.js and PyLD protect the prefix. The published Verifiable Credentials, DID, security
   and Open Badges contexts are not exposed in the key order in which they are published (0 of
   29 contexts). The same JSON objects with their keys in code-point order do expose them: the
   VC 1.1 context then has 15 unprotected prefix definitions (`sec`, `xsd`, `cred`). With that
   reordered context, Ruby, Titanium and Rust accept a document that redefines `sec` and `xsd`.
   jsonld.js and PyLD reject it. JSON objects are unordered, so whether a term is protected
   depends on member order. No report of this was found anywhere.
2. **Value conversion with `useNativeTypes` (NJLD-26, R8; known as erratum json-ld-api#670,
   fixed in the 1.2 draft) does real damage.** On the published DCAT vocabulary (1,350
   language-tagged strings), Titanium 1.7.0 loses all 1,350 language tags. A user reported it
   (titanium-json-ld#447, fixed in 2.0.0, released 1 Dec 2026). jsonld.js 9.0.0 still drops the
   datatype of a non-canonical integer such as `"01"^^xsd:integer`.
3. **Several unspecified corner cases make the processors disagree or crash.** A `@graph`
   whose only content is a free-floating value or node (NJLD-19) gives `"@graph": [null]` in
   Ruby and Titanium 1.7.0, and their toRdf and flatten then crash. Titanium 2.0.0 throws a
   NullPointerException. A keyword-like `@type` value (NJLD-20) crashes toRdf in jsonld.js and
   PyLD, and Ruby emits `rdf:type` to a fresh blank node. `"@container": null` (NJLD-4) is
   allowed by the grammar but rejected by PyLD and Titanium; jsonld.js, Ruby and Rust accept
   it. A remote context followed by `@base` in the same array (NJLD-2, known as
   json-ld-api#505) is still read literally by the Rust crate, which ignores the `@base`.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NJLD-1 | API §4.2.2 st. 15.1, §5.2.2 st. 3, 6.3 (O7) | dependency terms get default `protected` = false (and null base URL) | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 ED | DIVERGENT-CONSTRUCTED |
| NJLD-2 | API §4.1.2 st. 5.2.3, 5.7 (O25) | remote context in array suppresses a later `@base` | KNOWN | json-ld-api#505 (closed, text unchanged); titanium#63 | WRONG-OR-DIVERGENT-REAL |
| NJLD-3 | Syntax §9.15.1 vs API §4.2.2 st. 26 (O8) | grammar allows `@propagate` in a term definition, algorithm rejects it | CONFIRMED-NORMATIVE | json-ld-syntax#324 (closed, partial) | FOLLOWS-TEXT |
| NJLD-4 | Syntax §9.15.1/§9.16 vs API §4.2.2 st. 19.1 (O10) | grammar allows `"@container": null`, algorithm rejects it | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLD-5 | Syntax §9.16 vs §9.2/§9.4 (O11) | inconsistent grammar for `@graph` contents | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-6 | Syntax §9.7 vs §4.3.1 (O21) | grammar forbids lists of lists | KNOWN | json-ld-syntax#428 (open, ErratumRaised) | DIVERGENT-CONSTRUCTED |
| NJLD-7 | Syntax §9.15.1 vs API §5.1.2 st. 13.7 (O22) | language-map MUST not enforced by algorithm | REFUTED | — | NO-EFFECT |
| NJLD-8 | Syntax §9.15 (O9) | `@direction` missing from context-definition keys | KNOWN | json-ld-syntax PR #439, fixed in 1.2 ED | UNIFORM-REPAIR |
| NJLD-9 | API §1.4 / Syntax §3 vs §9.2 (O13) | "or" vs "and" in node object definition | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLD-10 | API §5.1.2 st. 13.4.16 (O1) | conjunction keeps `"@id": null` | REFUTED | expand test t0122 expects `"@id": null` | FOLLOWS-TEXT |
| NJLD-11 | API §5.1.2 st. 13.8.3.3 (O2) | misplaced "Otherwise" undoes the reversion to the previous context | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 ED | DIVERGENT-CONSTRUCTED |
| NJLD-12 | API §5.1.2 st. 19.1 (O3) | "contains only the entries @value or @list" | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLD-13 | API §4.1.2 st. 5.1.2 (O4) | "previous value of result" | REFUTED | — | — |
| NJLD-14 | API §4.2.2, §4.1.2 st. 5.13 (O5) | `validate scoped context` input unused | KNOWN | json-ld-api#451 (closed) | NO-EFFECT |
| NJLD-15 | API §4.1.2 st. 5.13 (O6) | context-level `@protected` never checked to be boolean | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLD-16 | Syntax §1.7/§9.16, API §1.4.2, §5.1.2 (O12) | no single keyword list | CONFIRMED-NARROW | related json-ld-api PR #731 (open) | NO-EFFECT |
| NJLD-17 | API §5.2.2 st. 8, §4.1.2 st. 5.6.3 (O14) | resolution against a null base not specified | KNOWN | json-ld-api#206 (closed, text unchanged); test t0060 | NO-EFFECT |
| NJLD-18 | API §4.2.2 st. 4 (O15) | is `"@type": {}` allowed? | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NJLD-19 | API §5.1.2 st. 13.4.5 (O16) | "array of one or more maps" when recursion returns null | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLD-20 | API §5.1.2 st. 13.4.4.4 (O17) | keyword-like `@type` value expands to null, no rule | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLD-21 | API §4.2.2 st. 19.1 (O18) | "combination of @set and any of ..." | CONFIRMED-NARROW | related json-ld-api#718 | NO-EFFECT |
| NJLD-22 | API §5.1.2 st. 11.2 (O19) | "term definition for value" | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLD-23 | API §5.1.2 st. 14.2.2 (O20) | whether `nests` is shared | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLD-24 | API §3 (O23) | `@version` "sets" processing mode, no step does | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-25 | API §4.1.2 st. 5.1.1 (O24) | `[protected ctx, null]` not an error when read literally | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NJLD-26 | API §8.5.2 st. 2.4 (R8) | `useNativeTypes` skips language/datatype/JSON steps | KNOWN | json-ld-api#670 (erratum, fixed in ED by PR #671); titanium#447 | WRONG-OR-DIVERGENT-REAL |
| NJLD-27 | API §8.1.2 st. 1.1 (R1) | `@default` is "not well-formed" | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLD-28 | API §9.1 compact() st. 9.3 (R14) | empty context gives `{"@context": {}}`, test t0001 expects `{}` | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLD-29 | API §6.1.2 st. 12.4 (R5) | no "continue" after `@preserve` | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-30 | API §6.1.2 st. 12.8.7.2.2 (R4) | "@index-value" | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-31 | API §6.3.2 st. 9–10 (R7) | `@value` steps applied to node objects | CONFIRMED-NARROW | related json-ld-api#653, #661 (open) | NO-EFFECT |
| NJLD-32 | API §7.2.2 st. 2 (R2) | missing node-map entry | KNOWN | json-ld-api#549 (open) | NOT-TESTED |
| NJLD-33 | API §7.2.2 st. 6.12 (R3) | "ordered by property" | KNOWN | json-ld-api#586 (open) | NOT-TESTED |
| NJLD-34 | API §6.2.2 st. 7.3 (R6) | and/or grouping in compact-IRI choice | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 ED | DIVERGENT-CONSTRUCTED |
| NJLD-35 | API §4.3.2 st. 3.16.1 vs §6.2.2 st. 4.1.1 (R9) | `@none_ltr` vs `_ltr` keys | KNOWN | json-ld-api#632 (closed) | NO-EFFECT |
| NJLD-36 | API §8.4.2 st. 5.7.8 (R10) | reference to a value that is not in the array | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-37 | API §8.4.2 st. 6.1.6.2, §8.2.2 st. 13.3 (R11) | "value" vs array of value objects | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLD-38 | API §7.2.2 st. 4.1, 5.3 (R12) | subject node null | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLD-39 | API §7.3 st. 2.2.2 (R13) | "merge" does not say whether duplicates are kept | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLD-40 | API §1.4.1 "IRI compacting" (R15) | "result" should be "reverse" | CONFIRMED-NARROW (typo) | none found | — |
| NJLD-41 | API §4.4.3 Examples 15, 18 (R16) | informative examples inconsistent | CONFIRMED-NARROW (examples) | none found | — |
| NJLD-42 | API §4.3.2 st. 3 (R17) | term definitions as map vs array | KNOWN | json-ld-api#630 (open) | — |

One-line items (typos and plain editorial slips, no Part B):
- NJLD-40 (R15): CONFIRMED-NARROW. "passing active context, var, value (if supplied), vocab, and
  result" (API §1.4.1) should end in "reverse". Not reported before as far as found.
- NJLD-41 (R16): CONFIRMED-NARROW. The informative Examples 15 and 18 of §4.4.3 do not match their
  own arguments. Not reported before as far as found.
- NJLD-42 (R17): KNOWN as json-ld-api#630 (open, ErratumRaised).
- NJLD-32 (R2): KNOWN as json-ld-api#549 (open). The repair (create the entry) is obvious; not tested.
- NJLD-33 (R3): KNOWN as json-ld-api#586 (open). It affects only blank-node numbering, which
  differs between processors anyway; not tested.

## Details

### NJLD-1: a term created as a dependency loses `@protected` (and its base URL)
- Source observation: jsonld-expand.md, O7.
- Spec text: "If term is a compact IRI with a prefix that is an entry in local context a
  dependency has been found. Use this algorithm recursively passing active context, local
  context, the prefix as term, and defined." (API §4.2.2 step 15.1,
  https://www.w3.org/TR/json-ld11-api/#create-term-definition). The same holds for IRI
  Expansion steps 3 and 6.3 ("invoke the Create Term Definition algorithm, passing active
  context, local context, value as term, and defined"), which Create Term Definition calls for
  `@id` (14.2.3), `@type` (12.2) and `@reverse` (13.4). The optional inputs then take their
  defaults: "base URL defaulting to null, protected which defaults to false" (§4.2.2 preamble).
  Step 1 later returns at once for the already-defined prefix.
- Review: I tried to find another sentence that passes `protected` on, or that defines a
  term's protection from the whole context. There is none. §4.1.2 step 5.13 passes `@protected`
  only to the top-level calls. Syntax §4.1.11 says `"@protected": true` on a context protects
  "all term definitions" of that context, so the result of the literal text contradicts the
  normative intent. The outcome depends only on the order of members in a JSON object (the
  control case with the prefix first raises the expected error in every processor). The text is
  unchanged in the JSON-LD 1.2 editor's draft. The null base URL is a second consequence: a
  dependency's own scoped context given as a relative URL cannot be resolved. Verdict:
  CONFIRMED-NORMATIVE.
- Lean: `dependency_loses_protected` and `dependency_redefinable`
  (`JsonLdExpand/Tests.lean`) state exactly this (with `{"@protected": true, "a": "b:x", "b":
  ...}`, `a` is protected and `b` is not, and only `b` can be redefined). They follow from the
  transcribed default inputs, not from a modelling shortcut. The coverage note that redefining
  `b` "change[s] what a's compact IRIs mean" goes too far: `a`'s IRI is fixed when it is
  defined. What changes is `b` itself and any compact IRI `b:...` written in the data.
- Prior knowledge: none found. I searched the json-ld-api and json-ld-syntax issue lists (all
  605 issues and 630 PRs by title, plus full-text searches for "protected" with "dependency",
  "prefix" and "recursive"), the errata pages and the issue trackers of jsonld.js, PyLD,
  Titanium and the Ruby gem. Closest: json-ld-api#206 (closed), which asked whether step 5.13
  should pass `override protected`. No official test covers it (expand tests pr01–pr43,
  so07–so11).
- Minimal input: `cases/o7-dep-via-id`, `o7-dep-via-term`, `o7-dep-via-type` (dependency
  through `@id`, through a compact-IRI term, through `@type`), `o7-control-order` (prefix first),
  `o7-dep-termprotected` (prefix protected by its own entry), `o7-dep-scoped-base-dep` /
  `-ctrl` (base URL), `o7-vc1-asis` / `o7-vc1-sorted` (real VC 1.1 context).
- Implementations (expand; "error" = protected term redefinition, as intended):

| Tool | via `@id` | via compact-IRI term | via `@type` | VC 1.1 keys sorted | dependency's relative scoped context |
|---|---|---|---|---|---|
| jsonld.js 9.0.0 | error | error | error | error | resolved |
| PyLD 3.3.0 | error | error | error | error | resolved |
| Ruby json-ld 3.3.2 | accepted (redefined) | error | accepted | accepted | resolved |
| Titanium 1.7.0 | accepted | accepted | accepted | accepted | loading remote context failed |
| Titanium 2.0.0 | accepted | error | accepted | accepted | loading remote context failed |
| Rust json-ld 0.23.0 | accepted | accepted | accepted | accepted | remote document loading failed |

  In every processor, the control cases (prefix defined first, or protected by its own entry)
  raise the error, and the published VC 1.1 context in its original order raises it as well.
  jsonld.js records the context-level `@protected` in its `defined` map (lib/context.js line
  395), so dependencies inherit it. Ruby passes `protected:` only on the step-15.1 path
  (lib/json/ld/context.rb line 700).
- Field evidence: a static check (`runners/find_unprotected_deps.py`, results in
  `contexts-static-check.txt`) of 29 published contexts: W3C VC 1.1 and 2.0, DID 1.0, the
  security, data-integrity and suite contexts, status lists, citizenship, VDL, age, Open Badges
  3.0, CLR 2.0, traceability, ODRL, ActivityStreams and schema.org; URLs in
  `contexts-urls.txt`. In the order in which they are published, no protected context creates a
  term as a dependency: authors define prefixes first. With the members of each object in
  code-point order, three contexts have such terms: VC 1.1 has 15 (`sec`, `xsd`, `cred` inside
  the type-scoped contexts), citizenship v1 has 3, Open Badges 3.0 has 1. In `o7-vc1-sorted`, a
  second type-scoped context then silently redefines `sec` and `xsd` in Ruby, both Titanium
  releases and Rust. The data property `sec:nonce` expands to `http://evil.example/sec#nonce`,
  typed `http://evil.example/xsd#integer`. Titanium is used by Java VC libraries, so a context
  re-serialised with sorted keys (for example by a JSON library that sorts map keys, or by
  canonicalisation) would lose protection there. I did not find such a context in the wild and
  no user report.
- Impact: DIVERGENT-CONSTRUCTED. It affects anyone who relies on `@protected` (Verifiable
  Credentials, DIDs) with a processor that follows the text, if a protected context defines a
  prefix after its first use.

### NJLD-2: a remote context in a context array makes a later `@base` be ignored
- Source observation: jsonld-expand.md, O25.
- Spec text: "otherwise, add context to remote contexts" (API §4.1.2 step 5.2.3) and "If
  context has an @base entry and remote contexts is empty, i.e., the currently being processed
  context is not a remote context" (step 5.7). Syntax Example 150 (`["http://schema.org/",
  {"@base": "http://example.com/"}]`) and its published expansion use the `@base`.
- Review: the "i.e." clause states the intent (skip `@base` only inside a remote context). The
  test "remote contexts is empty" also fires for a local map that follows a remote context in
  the same array. The step is unchanged in the 1.2 draft. Verdict: KNOWN.
- Lean: `example_150_literal` (published result not obtained) and `example_150` (obtained with
  the per-item switch) show the two readings faithfully.
- Prior knowledge: json-ld-api#505 "Question about base and remote contexts" (closed, label
  ErratumRaised; the editor suggested removing `@base` from a retrieved context instead, and the
  text was not changed): https://github.com/w3c/json-ld-api/issues/505. It was raised after
  titanium-json-ld#63 "The @base attribute is only used if the remote contexts list is empty"
  (2020), with a FHIR RDF context: https://github.com/filip26/titanium-json-ld/issues/63.
- Minimal input: `cases/o25-remote-then-base` (the observation),
  `o25-remote-in-nested` (array inside a remote context), `o25-base-in-remote-map`.
- Implementations:

| Tool | remote, then local `@base` (should apply) | `@base` inside remote context (should be ignored) |
|---|---|---|
| jsonld.js 9.0.0 | applied | applied (wrong) |
| PyLD 3.3.0 | applied | applied (wrong) |
| Ruby json-ld 3.3.2 | applied | ignored |
| Titanium 1.7.0 / 2.0.0 | applied | ignored (applied in the nested-array variant) |
| Rust json-ld 0.23.0 | **ignored** (literal reading) | ignored |

- Field evidence: titanium#63 (user report, real FHIR context, fixed 2020); the Rust crate 0.23.0
  still follows the literal reading. Separately, jsonld.js and PyLD apply `@base` from a remote
  context against step 5.7: jsonld.js#142, open since 2016
  (https://github.com/digitalbazaar/jsonld.js/issues/142), and pyld#390, closed 30 Nov 2026 but
  not in the 3.3.0 release (https://github.com/digitalbazaar/pyld/issues/390).
- Impact: WRONG-OR-DIVERGENT-REAL (user report on real data; one current processor still
  diverges). It affects documents that combine a shared remote context with their own `@base`.

### NJLD-3: `@propagate` allowed in an expanded term definition by the grammar, rejected by the algorithm
- Source observation: jsonld-expand.md, O8.
- Spec text: "An expanded term definition MUST be a map composed of zero or more keys from @id,
  @reverse, @type, @language, @container, @context, @prefix, @propagate, or @protected. An
  expanded term definition SHOULD NOT contain any other keys." (Syntax §9.15.1). API §4.2.2
  step 26: "If value contains any entry other than @id, @reverse, @container, @context,
  @direction, @index, @language, @nest, @prefix, @protected, or @type, an invalid term
  definition error has been detected".
- Review: the missing `@index`, `@nest` and `@direction` are softened by the SHOULD NOT. The
  `@propagate` entry is a real conflict: a term definition that the normative grammar allows is
  a processing error. The list is unchanged in the 1.2 draft. json-ld-syntax#324 ("expanded term
  definition missing entry for @index", closed as partly updated) covers only the omission.
  Verdict: CONFIRMED-NORMATIVE.
- Lean: `propagate_in_term_definition` shows grammar-accepted and algorithm-rejected; faithful.
- Minimal input: `cases/o8-propagate-in-termdef`.
- Implementations: all six (jsonld.js, PyLD, Ruby, Titanium 1.7.0/2.0.0, Rust) raise invalid
  term definition.
- Field evidence: none found.
- Impact: FOLLOWS-TEXT (of the algorithm). The grammar sentence is the faulty one; no processor
  accepts the grammar-valid document.

### NJLD-4: `"@container": null`
- Source observation: jsonld-expand.md, O10.
- Spec text: Syntax §9.15.1: "its value MUST be either @list, @set, @language, @index, @id,
  @graph, @type, or be null or an array ..."; same in §9.16. API §4.2.2 step 19.1 lists no null
  and ends "Otherwise, an invalid container mapping has been detected".
- Review: only `@reverse` definitions have a null case (step 13.5). For ordinary terms, a
  grammar-valid document is an error. Both texts are unchanged in the 1.2 drafts. Verdict:
  CONFIRMED-NORMATIVE.
- Lean: `container_null` states both halves; faithful.
- Minimal input: `cases/o10-container-null`.
- Implementations: jsonld.js, Ruby and Rust accept null as "no container"; PyLD and Titanium
  1.7.0/2.0.0 raise invalid container mapping.
- Field evidence: none found. json-ld-api#718 (open) asks the same question about `"@container":
  []` (https://github.com/w3c/json-ld-api/issues/718).
- Impact: DIVERGENT-CONSTRUCTED. Contexts written by tools that emit null for "no value"
  (#718 suggests JSON serialisers do this) work in some processors and fail in others.

### NJLD-5: grammar for the contents of `@graph`
- Source observation: jsonld-expand.md, O11.
- Review: Syntax §9.16 allows value objects as the value of `@graph`, while §9.2/§9.4 require
  node objects; top-level graph objects (Example 150) are not node objects by §9.4. The
  inconsistency is real but lies in grammar text. Value objects in `@graph` are free-floating
  and dropped by the algorithm (API §5.1.2 step 19), so the grammar choice has no observable
  result. Verdict: CONFIRMED-NARROW.
- Implementations: see NJLD-19 (`cases/o16-graph-value-in-array`): all drop the value and keep
  the node.
- Impact: NO-EFFECT for the grammar point itself. The case where the whole `@graph` value is
  dropped is NJLD-19.

### NJLD-6: lists of lists in the grammar
- Source observation: jsonld-expand.md, O21.
- Review: Syntax §4.3.1: "In JSON-LD 1.1, lists of lists ... are fully supported"; §9.7 lists
  the allowed values of `@list` without list objects or arrays. Verdict: KNOWN.
- Prior knowledge: json-ld-syntax#428 "List of lists?" (open, ErratumRaised; discussed at the
  WG meeting of 24 June 2026): https://github.com/w3c/json-ld-syntax/issues/428.
- Minimal input: `cases/o21-list-of-lists` (`{"@list": [["a"], ["b"]]}` with no `@list`
  container, which the grammar does not cover) and `o21-list-of-arrays-toRdf`.
- Implementations: jsonld.js and PyLD build a list of two lists. Ruby, Titanium 1.7.0/2.0.0 and
  Rust flatten the inner arrays into one list `("a" "b")`; this is what API §5.1.2 step 5.2.2
  gives, because it nests arrays only under an `@list` container. rdflib writes the inner array
  as the string literal `"['b']"`. The official tests li01–li10 (all pass in the implementation
  report) use explicit `@list` objects or an `@list` container, not this form.
- Impact: DIVERGENT-CONSTRUCTED (3 different RDF graphs for one input). No real-data case found.

### NJLD-7: language-map MUST not enforced
- Source observation: jsonld-expand.md, O22. Review: the grammar constrains documents; the
  algorithm defines what a processor does with a non-conforming one. The two do not contradict
  each other: Syntax requirements on documents need not be checked by processors. Verdict:
  REFUTED. Implementations (`cases/o22-language-container-string`): all six expand the string
  normally, with the default language. Impact: NO-EFFECT.

### NJLD-8: `@direction` missing from the context-definition keys
- Source observation: jsonld-expand.md, O9. Verdict: KNOWN, fixed in the 1.2 draft by
  json-ld-syntax PR #439 "Fix @direction not listed under context definition's definition"
  (https://github.com/w3c/json-ld-syntax/pull/439). All six processors accept `@direction`
  (`cases/o9-context-direction`). Impact: UNIFORM-REPAIR.

### NJLD-9: node object definition, "or" vs "and"
- Source observation: jsonld-expand.md, O13. Review: API §1.4 and Syntax §3 (terminology) say
  "it does not contain the @value, @list, or @set keywords, or it is not the top-most map ...",
  while the normative Syntax §9.2 says "and" and adds "it is not a graph object". The "or" reading
  would make almost every map a node object; §9.2 is clearly the intended reading. Verdict:
  CONFIRMED-NARROW. No processing step depends on the terminology entry. Impact: NOT-TESTED
  (nothing observable to run).

### NJLD-10: step 13.4.16 "Unless expanded value is null, expanded property is @value, and input type is not @json"
- Source observation: jsonld-expand.md, O1.
- Review: the conjunction is the intended reading. The official expand test t0122
  (non-normative) expects `{"@id": null}` for an `@id` value of keyword form
  (https://w3c.github.io/json-ld-api/tests/expand/0122-out.jsonld). The translator's alternative
  ("unless expanded value is null") would drop it. Verdict: REFUTED.
- Implementations (`cases/o1-id-keyword-form`): jsonld.js, PyLD, Ruby and Titanium 1.7.0/2.0.0
  keep `"@id": null`, as written; the Rust crate drops it. The Lean model follows the
  translator's reading and so differs from five processors and t0122.
- Impact: FOLLOWS-TEXT.

### NJLD-11: step 13.8.3.3 "Otherwise, set map context to active context"
- Source observation: jsonld-expand.md, O2.
- Spec text: 13.8.3.1 "If container mapping includes @id or @type, initialize map context to
  the previous context from active context if it exists, otherwise, set map context to active
  context." 13.8.3.2 "If container mapping includes @type and index's term definition ... has a
  local context, update map context ...". 13.8.3.3 "Otherwise, set map context to active
  context."
- Review: as a separate step, 13.8.3.3 undoes 13.8.3.1 for every `@id` map and for `@type` maps
  without a scoped context, so values inside an id map keep the type-scoped terms of the
  enclosing node. That contradicts the purpose of 13.8.3.1 and Syntax §4.1.8 (type-scoped
  contexts do not apply to embedded node objects). The text is unchanged in the 1.2 draft.
  Verdict: CONFIRMED-NORMATIVE.
- Minimal input: `cases/o2-idmap-type-scoped`, `o2-typemap-type-scoped`.
- Implementations:

| Tool | property `p` inside an `@id` map under a type-scoped context | inside a `@type` map |
|---|---|---|
| jsonld.js, PyLD, Ruby | `http://scoped/p` (type-scoped term leaks in: literal reading) | `http://ex/p` (reverted) |
| Titanium 1.7.0 / 2.0.0, Rust | `http://ex/p` (reverted: intended reading) | `http://ex/p` |

  jsonld.js reverts to the previous context only for `@type` maps (lib/expand.js line 896).
- Field evidence: none found; no official test combines an id map with a type-scoped context.
- Impact: DIVERGENT-CONSTRUCTED (different IRIs, and so different triples).

### NJLD-12: step 19.1 "contains only the entries @value or @list"
- Source observation: jsonld-expand.md, O3. Review: read literally, a top-level `{"@value": "x",
  "@language": "en"}` is not dropped; the intent (drop free-floating values) is clear. Verdict:
  CONFIRMED-NARROW. Implementations (`cases/o3-toplevel-value-lang`, `-typed`): all six drop it.
  Impact: UNIFORM-REPAIR. Side result (`o3-toplevel-list-index`), where both readings agree:
  for a top-level `{"@list": [...], "@index": "i"}`, jsonld.js and PyLD return `[]`, while Ruby,
  Titanium and Rust return `[{"@index": "i"}]`.

### NJLD-13: "previous value of result"
- Source observation: jsonld-expand.md, O4. "previous value of result" can only mean the value
  of `result` before step 5.1.2 re-initialises it, which is what the translation uses. Verdict:
  REFUTED.

### NJLD-14: `validate scoped context` unused
- Source observation: jsonld-expand.md, O5. Verdict: KNOWN as json-ld-api#451 (closed; the
  editor explained the input is passed through and set to false only in step 21.3):
  https://github.com/w3c/json-ld-api/issues/451. Impact: NO-EFFECT (it only limits recursion).

### NJLD-15: context-level `@protected` is never checked to be a boolean
- Source observation: jsonld-expand.md, O6.
- Spec text: Syntax §9.15: "If the context definition has an @protected key, its value MUST be
  true or false." API §4.1.2 step 5.13 passes "the value of the @protected entry from context,
  if any, for protected"; only the term-level entry is checked (§4.2.2 step 11, invalid
  @protected value).
- Review: with `"@protected": "yes"`, the algorithm stores a non-boolean flag and leaves its
  truth to the processor's language. Verdict: CONFIRMED-NORMATIVE (the result of a later
  redefinition depends on the reading).
- Minimal input: `cases/o6-protected-not-boolean`, `o6-protected-string-then-redefine`.
- Implementations: no processor raises invalid @protected value for the context-level entry,
  except Rust, which rejects the context as malformed. Then a redefinition of the term is an
  error in PyLD and Ruby ("yes" protects) and silently allowed in jsonld.js and Titanium
  1.7.0/2.0.0 ("yes" does not protect).
- Field evidence: none found. Impact: DIVERGENT-CONSTRUCTED.

### NJLD-16: no single list of keywords
- Source observation: jsonld-expand.md, O12. Review: the lists differ (`@preserve` in API §1.4.2,
  framing keywords in §5.1.2 step 13.4.15), but every unknown `@`-form string is dropped by IRI
  Expansion step 2 anyway. Verdict: CONFIRMED-NARROW. Related open PR json-ld-api#731 "expand:
  certain keywords are dropped" (https://github.com/w3c/json-ld-api/pull/731). Impact:
  NO-EFFECT (not separately tested).

### NJLD-17: resolution against a null base IRI
- Source observation: jsonld-expand.md, O14. Verdict: KNOWN. json-ld-api#206 (closed) asked
  "What if it is null?" for IRI Expansion step 8
  (https://github.com/w3c/json-ld-api/issues/206); the text still does not say, but expand test
  t0060 expects relative IRIs to stay relative after `"@base": null`. All six processors keep
  them relative (`cases/o14-base-null`). Impact: NO-EFFECT.

### NJLD-18: `"@type": {}` in a context
- Source observation: jsonld-expand.md, O15. Spec text: "value MUST be a map with only either or
  both of the following entries" (API §4.2.2 step 4). Review: an empty map has "only" allowed
  entries vacuously but neither of them; a genuine ambiguity in a narrow corner. Verdict:
  CONFIRMED-NARROW. Implementations (`cases/o15-type-empty-map`): Ruby accepts; jsonld.js, PyLD
  and Titanium 1.7.0/2.0.0 raise keyword redefinition; Rust rejects the context as malformed.
  Impact: DIVERGENT-CONSTRUCTED.

### NJLD-19: `@graph` whose expansion is null
- Source observation: jsonld-expand.md, O16.
- Spec text: "set expanded value to the result of using this algorithm recursively passing ...
  @graph for active property ..., ensuring that expanded value is an array of one or more maps"
  (API §5.1.2 step 13.4.5).
- Review: if `@graph` holds a single free-floating value or a node with only `@id`, the
  recursive call returns null (step 19), and no array of one or more maps can be formed. The
  text gives no rule. Wrapping null gives `[null]`, which is not valid expanded JSON-LD. The
  step is unchanged in the 1.2 draft. Verdict: CONFIRMED-NORMATIVE (the condition cannot be
  met, and the readings give different and partly crashing results).
- Lean: the translation chooses the empty array; the choice is documented, not proved.
- Minimal input: `cases/o16-graph-value-object`, `o16-graph-free-floating-node`,
  `o16-graph-null-toRdf`, `o16-graph-null-flatten`; control `o16-graph-value-in-array`.
- Implementations:

| Tool | expand | toRdf / flatten of the same document |
|---|---|---|
| jsonld.js, PyLD | `@graph` dropped (node keeps its other properties) | triples of the node |
| Ruby 3.3.2 | `"@graph": [null]` | RuntimeError "Expected hash or array to create_node_map, got nil" |
| Titanium 1.7.0 | `"@graph": [null]` | IllegalStateException in NodeMapBuilder |
| Titanium 2.0.0 | NullPointerException | (not run) |
| Rust 0.23.0 | `"@graph": []` | (not run) |
| rdflib 7.6.0 | — | triples of the node |

- Field evidence: none found (searched the Ruby and Titanium trackers).
- Impact: DIVERGENT-CONSTRUCTED. A document such as `{"@id": "g", "@graph": {"@id": "n"}}` makes
  Ruby and Titanium abort RDF conversion.

### NJLD-20: keyword-like `@type` values
- Source observation: jsonld-expand.md, O17.
- Spec text: "set expanded value to the result of IRI expanding each of its values" (step
  13.4.4.4); IRI Expansion step 2 returns null for a value "of the form of a keyword". No rule
  says what happens to a null in `@type`; Syntax §9.16 requires IRIs there. Tests t0119–t0122
  cover terms, `@id` and `@reverse`, not `@type`. Verdict: CONFIRMED-NORMATIVE.
- Minimal input: `cases/o17-type-keyword-form` (`["@ignoreMe", "http://ex/T"]`),
  `o17-type-keyword-form-single`, `o17-type-keyword-form-toRdf`.
- Implementations:

| Tool | expand (array) | expand (single string) | toRdf |
|---|---|---|---|
| jsonld.js 9.0.0 | `[null, T]` | `[null]` | crash: TypeError "Cannot read properties of null" |
| PyLD 3.3.0 | `[null, T]` | error invalid type value | crash: AttributeError on None |
| Ruby 3.3.2 | `[null, T]` | `[null]` | `rdf:type T` and `rdf:type _:b0` (fresh blank node) |
| Titanium 1.7.0 | `[T]` (null dropped) | `@type` dropped | `rdf:type T` only |
| Titanium 2.0.0 | `[T]` | error "value object with disallowed entries" | (not run) |
| Rust 0.23.0 | error invalid `@type` value | error | (not run) |
| rdflib 7.6.0 | — | — | `rdf:type <http://example.org/@ignoreMe>` (resolved against the base) |

- Field evidence: none found. Impact: DIVERGENT-CONSTRUCTED (five different outcomes, two
  crashes).

### NJLD-21: container arrays "a combination of @set and any of ..."
- Source observation: jsonld-expand.md, O18. Review: "any of" can be read as one or several.
  Verdict: CONFIRMED-NARROW. All six processors reject `["@set", "@index", "@language"]` and
  `["@set", "@type", "@id"]` (`cases/o18-*`), as the translation does. Impact: NO-EFFECT.
  Related: json-ld-api#718 (empty container array, open).

### NJLD-22: step 11.2 "base URL from the term definition for value"
- Source observation: jsonld-expand.md, O19. Review: "value" (the array) is a slip for "term",
  and the base URL is looked up in `active context` while the local context comes from
  `type-scoped context`. A difference needs an earlier type's scoped context that redefines a
  later type term with a different base URL. Verdict: CONFIRMED-NARROW. Impact: NOT-TESTED (not
  constructed).

### NJLD-23: whether `nests` is shared in step 14.2.2
- Source observation: jsonld-expand.md, O20. Review: as far as I can see, both readings give the
  same result because nested keys are looked up in the nested value; the step is unclear, not
  wrong. Verdict: CONFIRMED-NARROW. The eight official nesting tests pass in every processor in
  the implementation report. Impact: NOT-TESTED (no distinguishing input found).

### NJLD-24: "the processing mode is set using the @version entry"
- Source observation: jsonld-expand.md, O23. Review: API §3 says this, but no step sets it; since
  the default mode is json-ld-1.1, `@version: 1.1` can only conflict with an explicit 1.0
  option. Verdict: CONFIRMED-NARROW. jsonld.js, PyLD, Ruby and Titanium 1.7.0 raise processing
  mode conflict (`cases/o23-version-mode-1.0`). Impact: NO-EFFECT.

### NJLD-25: `[protected context, null]` in one `@context` array
- Source observation: jsonld-expand.md, O24.
- Spec text: "If override protected is false and active context contains any protected term
  definitions, an invalid context nullification has been detected" (API §4.1.2 step 5.1.1).
  Syntax §4.1.11: protection prevents "clearing the context with "@context": null. Such
  attempts will raise an error".
- Review: `active context` is the input to the call, which does not yet contain the terms of the
  earlier array item, so read literally the null clears them without error. The Syntax text and
  every implementation say otherwise. Unchanged in the 1.2 draft. Verdict: CONFIRMED-NORMATIVE.
- Lean: `nullification_same_array_literal` expresses the literal reading faithfully.
- Implementations (`cases/o24-null-same-array`): all six raise invalid context nullification.
- Impact: UNIFORM-REPAIR.

### NJLD-26: RDF to Object with `useNativeTypes` skips the language, JSON and datatype steps
- Source observation: jsonld-rdf.md, R8.
- Review: confirmed in the Recommendation text (§8.5.2 step 2.4 is an if-branch, and steps
  2.5–2.8 are its "Otherwise"). Verdict: KNOWN. Erratum json-ld-api#670 (closed, Errata;
  https://github.com/w3c/json-ld-api/issues/670), fixed in the 1.2 draft by PR #671 with fromRdf
  test t0028. The issue notes that TRLD implements the text verbatim.
- Lean: `fromRdf_t0028` checks the repaired behaviour.
- Minimal input: `cases/r8-fromRdf-native-types`, `r8-fromRdf-native-nonnative-values`; real
  data `cases/r8-real-dcat` (https://www.w3.org/ns/dcat.ttl, 1,695 triples, 1,350
  language-tagged strings, as N-Triples).
- Implementations:

| Tool | `"hallo"@de` | JSON literal | `"01"^^xsd:integer` | DCAT: values with `@language` (of 1,350) |
|---|---|---|---|---|
| jsonld.js 9.0.0 | kept | parsed | `{"@value": "01"}` (datatype lost) | 1,350 |
| PyLD 3.3.0 | kept | parsed | 1 | 1,350 |
| Ruby 3.3.2 | kept | parsed | 1 | 1,350 |
| Titanium 1.7.0 | `"@type": rdf:langString`, language lost | kept as string | crash on `"abc"^^xsd:integer` | 0 |
| rdflib 7.6.0 (serializer, not a spec processor) | kept | string | typed integer | 1,350 |

- Field evidence: titanium-json-ld#447 "setUseNativeTypes(true) sets @type = rdf:langString on
  language-tagged literals" (reported Feb 2026, fixed Nov 2026, in 2.0.0):
  https://github.com/filip26/titanium-json-ld/issues/447.
- Impact: WRONG-OR-DIVERGENT-REAL. Anyone converting real RDF to JSON-LD with native types in
  Titanium 1.x loses every language tag; jsonld.js still loses datatypes of non-canonical
  numbers.

### NJLD-27: deserialisation step 1.1 and the `@default` graph
- Source observation: jsonld-rdf.md, R1. Review: §8.1.2 defines "well-formed" only for IRIs,
  blank node identifiers and literals, so `@default` is literally not well-formed. Step 1.2
  ("If graph name is @default ...") shows the intent. Verdict: CONFIRMED-NARROW. All five RDF
  processors emit the default-graph triples (`cases/r1-default-graph-toRdf`). Impact:
  UNIFORM-REPAIR.

### NJLD-28: compact() step 9.3 with an empty context
- Source observation: jsonld-rdf.md, R14.
- Review: step 9.3 adds `@context` whenever the context is not null, so `{}` gives
  `{"@context": {}}`; compact test t0001 expects `{}`. The result in RDF is the same; the JSON
  differs. Verdict: CONFIRMED-NARROW. Lean `compact_api_t0001_literal` shows the literal output.
- Implementations (`cases/r14-compact-empty-context`, `r14-compact-empty-map`): jsonld.js, PyLD,
  Ruby and Titanium 1.7.0 all omit `@context`. Impact: UNIFORM-REPAIR. Side result: Ruby's
  `JSON::LD::API.compact` does not unwrap a context map with an `@context` entry (compact() step
  6); it raised invalid term definition for every non-empty wrapped context
  (`out/ruby-json-ld-wrapped-context.txt`).

### NJLD-29: compaction step 12.4 `@preserve` without "continue"
- Source observation: jsonld-rdf.md, R5. Review: the slip is real. The JSON-LD 1.1 Framing
  algorithm, however, replaces every `@preserve` entry by its first value before it calls
  compaction, so step 12.4 is not reached from the API. Verdict: CONFIRMED-NARROW.
  Implementations (`cases/r5-preserve-frame`, framing with `@default`): no `@preserve` key leaks
  in jsonld.js, PyLD, Ruby or Titanium 1.7.0. Impact: NO-EFFECT. Side result, outside this
  audit's scope (Framing): with an array `@default`, jsonld.js, PyLD and Ruby keep only the first
  value, as the Framing text says ("replace ... with the first value"; its note claims the array
  "will be an array with a single value"), while Titanium keeps both.

### NJLD-30: "@index-value"
- Source observation: jsonld-rdf.md, R4. Review: the HTML source is `<code>@index</code>-<var>
  value</var>`, the spec's notation for a key-value pair, as in "(@index-index)". So it does not
  name a non-existent entry; the only slip is that `value` is unbound (it should be the value of
  `@index`). Verdict: CONFIRMED-NARROW (narrower than the observation). All four processors that
  were run (jsonld.js, PyLD, Ruby, Titanium 1.7.0) keep `"@index": "i"` on a compacted list object (`cases/r4-list-index-compact`).
  Impact: NO-EFFECT.

### NJLD-31: value compaction steps 9–10 applied to node objects
- Source observation: jsonld-rdf.md, R7. Review: for a node object, step 9 reads a missing
  `@value`. The caller (§6.1 step 7) uses the result only if it is a scalar, and null is not a
  scalar, so the result is discarded. Verdict: CONFIRMED-NARROW. Related open issues
  json-ld-api#653 and #661. Implementations (`cases/r7-node-value-compaction`): all compact
  normally. Impact: NO-EFFECT.

### NJLD-34: IRI compaction step 7.3, grouping of "and" and "or"
- Source observation: jsonld-rdf.md, R6.
- Spec text: "If either compact IRI is null, candidate is shorter or the same length but
  lexicographically less than compact IRI and candidate does not have a term definition in
  active context, or if that term definition has an IRI mapping that equals var and value is
  null, set compact IRI to candidate." Unchanged in the 1.2 draft.
- Review: when the last disjunct stands alone, a longer candidate that is itself a term mapping
  to `var` replaces a shorter one, so the result depends on the order of term definitions.
  Verdict: CONFIRMED-NORMATIVE.
- Minimal input: `cases/r6-compact-iri-e-first`, `r6-compact-iri-ex-first` (prefixes `e` and
  `ex` for the same namespace, plus a term `ex:p`; compacting an `@id`).
- Implementations: jsonld.js, PyLD and Ruby give `e:p` in both orders. Titanium 1.7.0 gives
  `ex:p` when `e` is defined first and `e:p` otherwise.
- Impact: DIVERGENT-CONSTRUCTED (the compacted JSON differs; the RDF is the same).

### NJLD-35: `@none_ltr` vs `_ltr`
- Source observation: jsonld-rdf.md, R9. Verdict: KNOWN; json-ld-api#632 (closed) reported the
  variable/property confusion in the same step 3.16.1. Implementations
  (`cases/r9-default-direction-empty-list`, empty lists under a default direction): all four
  choose the expected terms. Impact: NO-EFFECT.

### NJLD-36: step 5.7.8 reference to a value that is not appended
- Source observation: jsonld-rdf.md, R10. Review: I agree with the translator that the dangling
  reference cannot affect list conversion. Verdict: CONFIRMED-NARROW.
  Implementations (`cases/r10-fromRdf-duplicate-triples`): all five convert the list. Impact:
  NO-EFFECT. Side result (`r10-fromRdf-equivalent-native`, `"1"` and `"01"` as xsd:integer with
  native types): Ruby and Titanium output one value 1, PyLD outputs 1 twice, and jsonld.js outputs
  1 and an untyped `"01"`.

### NJLD-37: compound-literal "value taken from the rdf:value entry"
- Source observation: jsonld-rdf.md, R11. Editorial: the entry holds an array of value objects.
  Verdict: CONFIRMED-NARROW. Impact: NOT-TESTED (rdfDirection compound-literal mode, which few
  processors implement).

### NJLD-38: subject node null in node map generation
- Source observation: jsonld-rdf.md, R12. Review: conforming expansion removes free-floating
  values before node map generation, so the case cannot be reached through the API. (The null
  that Ruby and Titanium put into `@graph` in NJLD-19 does reach it and crashes them, but that is
  a different defect.) Verdict: CONFIRMED-NARROW. Impact: NO-EFFECT.

### NJLD-39: Merge Node Maps and duplicate values
- Source observation: jsonld-rdf.md, R13.
- Spec text: "Otherwise, merge each element from values into the values for property in merged
  node, initializing it to an empty array if necessary." (API §7.3 step 2.2.2).
- Review: "merge" is not defined. Node map generation elsewhere avoids equivalent duplicates, but
  this step does not say so. Verdict: CONFIRMED-NORMATIVE (both readings are implemented and give
  different output).
- Minimal input: `cases/r13-merge-duplicates-frame` (the same triple in the default graph and in
  a named graph; framing uses the merged node map).
- Implementations: jsonld.js and PyLD give `"p": "v"`; Ruby and Titanium 1.7.0 give `"p": ["v",
  "v"]`.
- Impact: DIVERGENT-CONSTRUCTED (framed output contains duplicate values in two processors).

## Tools and versions

| Tool | Version | Used for |
|---|---|---|
| jsonld.js | 9.0.0 (npm), Node 20.19.2 | all operations |
| PyLD | 3.3.0 (pip), Python 3.12.12 | all operations |
| Ruby json-ld gem | 3.3.2 with rdf 3.3.4, Ruby 3.3.8 | all operations |
| Titanium JSON-LD | 1.7.0 (Maven Central jars), OpenJDK 21.0.11 | all operations |
| Titanium JSON-LD | 2.0.0 (released 1 Dec 2026) | expansion only |
| Rust json-ld crate | 0.23.0, rustc 1.96 | expansion only |
| rdflib | 7.6.0 | JSON-LD to RDF and RDF to JSON-LD only |

Exact commands, runners and environment: `semweb_ext/newdefects/jsonld/COMMANDS.txt`. Every
document loader serves local files; no context was fetched from the network during the runs. The
published contexts for NJLD-1 were fetched once, on 10 Dec 2026. The JSON-LD implementation
report (https://w3c.github.io/json-ld-api/reports/) was used to check whether the official tests
touching these steps (t0045, t0060, t0120, li01–li10, compact t0001, toRdf c019, fromRdf t0022,
nesting tests) pass everywhere; they do, apart from one fromRdf t0022 failure in one column,
which I did not attribute.

## Not done

- The Rust crate and Titanium 2.0.0 were run only for expansion; compaction, flattening,
  framing and RDF cases used jsonld.js, PyLD, Ruby, Titanium 1.7.0 and rdflib.
- Not tested: NJLD-9 (terminology only), NJLD-22 and NJLD-23 (no distinguishing input
  constructed), NJLD-32 and NJLD-33 (known, blank-node numbering only), NJLD-37
  (compound-literal mode). Other processors listed in the implementation report (JSON-goLD,
  JSON-LD.ex, guile-jsonld, jsonld-cpp, Perl JSONLD, dotNetRDF) were not installed.
- For NJLD-1, I found no published context that is exposed in its published key order, and no
  deployment that re-serialises contexts with sorted keys. The real-world risk is shown only on
  a reordered copy of the VC 1.1 context.
- No Lean file was compiled; the cited theorems were read, not re-checked.
