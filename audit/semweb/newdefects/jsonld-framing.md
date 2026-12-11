# JSON-LD 1.1 Framing (and the extension of the JSON-LD expansion and RDF translations): audit of translation observations

Coverage files: `audit/semweb/coverage/jsonld-framing.md` (NEW, observations O1-O24 and the three
"Also met" items), `audit/semweb/coverage/jsonld-expand.md` (OLD, only O26-O33, added in the
completion pass) and `audit/semweb/coverage/jsonld-rdf.md` (OLD, only Observations 18 and 19 and
the new claim added to Observation 10). The earlier report for the old files is
`audit/semweb/newdefects/jsonld.md` (ids NJLD-n); none of its entries is repeated here.
Inputs, runners and raw outputs: `semweb_ext/newdefects/jsonld-framing/` (see `COMMANDS.txt`).
Spec texts: the saved Recommendations (Framing, API, Syntax, 16 July 2020) under
`$DATA/full/jsonld-framing/src/` and `$DATA/full/jsonld-expand/src/`, compared with the editor's
drafts saved on 11 Dec 2026 (`ed-index.html` for Framing; the json-ld-api repository snapshot for
the API). The editor's drafts are the live documents; where they differ, it is said below.

## Summary

39 rows: 24 framing observations, 3 framing "Also met" items, 8 expansion observations (O26-O33),
3 RDF items (Observation 18, 19, and the new claim in Observation 10), and 1 defect found by the
auditor while checking O7 (NJLDF-39).

| Verdict | Count |
|---|---|
| CONFIRMED-NORMATIVE | 9 |
| CONFIRMED-NARROW | 18 |
| KNOWN | 9 |
| ALREADY AUDITED | 0 |
| REFUTED | 3 |

| Impact | Count |
|---|---|
| WRONG-OR-DIVERGENT-REAL | 1 |
| DIVERGENT-CONSTRUCTED | 8 |
| UNIFORM-REPAIR | 20 |
| FOLLOWS-TEXT | 1 |
| NO-EFFECT | 2 |
| NOT-TESTED | 2 |
| n/a (editorial, example or refuted) | 5 |

Four processors were run on the whole official framing test suite (92 tests) and on 36
constructed framing cases: jsonld.js 9.0.0, PyLD 3.3.0, Ruby json-ld 3.3.2 and Titanium 1.7.0
(Titanium 2.0.0 on one expansion case). The results that matter most:

1. **The framing algorithm as written does not produce the framing the specification's own
   examples and tests show, and every processor repairs it the same way.** Match none (`[]`) never
   matches an absent property (NJLDF-11), values are never filtered by value patterns (NJLDF-13),
   list patterns have no rule (NJLDF-12), `@included` recurses with the wrong frame (NJLDF-16), and
   defaults are read from the wrong frame (NJLDF-19). All four processors pass the tests that rely
   on the repaired behaviour. A processor written from the text alone would fail them.
2. **Where the text is silent, the processors disagree.** On which node map a node pattern is
   resolved in inside a named graph (NJLDF-8), Titanium resolves in the named graph, jsonld.js and
   Ruby in the default graph, and PyLD crashes. On a node that refers to itself with
   `@embed: @always` (NJLDF-1), jsonld.js and Titanium stop at once, PyLD and Ruby embed one more
   level. With `"@id": []` (NJLDF-10), whose Note says it never matches, jsonld.js, PyLD and Ruby
   match every node and Titanium rejects the frame. `@embed: @last` (NJLDF-4, known) is accepted by
   two processors and rejected by two.
3. **Two of the new expansion observations split the processors on official tests.**
   jsonld.js 9.0.0 still follows the Recommendation text for property-scoped contexts on `@nest`
   aliases and fails tests tc037 and tc038 (NJLDF-30, known as json-ld-api#380, fixed only in the
   draft). Titanium (1.7.0 and 2.0.0) follows the text of API §5.1.2 step 8 literally: when a
   non-propagated type-scoped context has been reverted, a relative remote context in a
   property-scoped context cannot be loaded. The other three load it (NJLDF-28, new).

Side results that are not specification defects are listed at the end of Details: jsonld.js, PyLD
and Titanium do not apply §4.2 step 2.9 (a node pattern with `@type` matches any node value).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NJLDF-1 | Framing §4.1.2 st. 4.3, §1.4.1 (O1) | "circular reference" needs a record the framing state does not have | CONFIRMED-NORMATIVE | related json-ld-framing#30 (closed), #97 | DIVERGENT-CONSTRUCTED |
| NJLDF-2 | Framing §2.2 Example 25 (O2) | printed output not derivable from Examples 23 and 24 | CONFIRMED-NARROW (example) | none found; unchanged in ED | n/a |
| NJLDF-3 | Framing §1.5 vs test t0011 (O3) | `@embed: true/false` invalid by text, used by tests | KNOWN | json-ld-framing#36 (closed) | UNIFORM-REPAIR |
| NJLDF-4 | Framing §1.5, App. E vs test t0059 (O4) | `@embed: @last` invalid by text, expected by a 1.0-mode test | KNOWN | json-ld-framing#110 (closed) | DIVERGENT-CONSTRUCTED |
| NJLDF-5 | Framing §4.1.2 st. 1 (O5) | "the value of the array" with several elements | CONFIRMED-NARROW | related json-ld-framing#38 (open) | UNIFORM-REPAIR |
| NJLDF-6 | Framing §4.1.2 st. 1, API §9.1 expand() (O6) | empty frame `{}` expands to `[]` | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-7 | Framing §4.1.2 st. 2, Syntax §9.3 (O7) | non-boolean `@explicit` etc. not handled | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NJLDF-8 | Framing §4.2, st. 2.9.1 (O8) | which node map is used inside a named graph | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLDF-9 | Framing §4.1.2 st. 4.2, 4.4 (O9) | "existing embedded node in parent": no record, no reset rule | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-10 | Framing §4.2 st. 2.1.2 and Note (O10) | "@type" for "@id"; `"@id": []` matches by step, never by Note | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NJLDF-11 | Framing §4.2 st. 2.4-2.10 (O11) | match none never matches an absent property | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NJLDF-12 | Framing §4.2 (O12) | no rule for list patterns | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-13 | Framing §4.1.2 st. 7.3.3, §4.3 (O13) | values are never filtered by value patterns | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NJLDF-14 | Framing §4.3 st. 3.2-3.3 (O14) | "or null" parses two ways | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-15 | Framing §4.1.2 st. 5.3.1-5.3.2 (O15) | state changed before the copy is made | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-16 | Framing §4.1.2 st. 6 (O16) | `@included` recursion passes the frame, not its `@included` value | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-17 | Framing §4.1.2 st. 7.4-7.6 (O17) | numbering puts defaults and "add to parent" inside the property loop | CONFIRMED-NARROW (editorial) | none found | UNIFORM-REPAIR |
| NJLDF-18 | Framing §4.1.2 st. 7.4 (O18) | "(other than `@type)" contradicts "non-keyword" | CONFIRMED-NARROW (typo) | none found | UNIFORM-REPAIR |
| NJLDF-19 | Framing §4.1.2 st. 7.4.4 (O19) | "@default in frame" should be the property frame | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-20 | Framing §4.1.2 st. 7.5.1, 7.5.2.1 (O20) | reverse maps re-created for each property/subject | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NJLDF-21 | Framing §5.1 st. 14.6 (O21) | graph name `false` but step 14.7.1 tests `@merged` | KNOWN | json-ld-framing PR #193 (open, Nov 2026) | UNIFORM-REPAIR |
| NJLDF-22 | Framing §5.1 st. 14.9 (O22) | empty step | KNOWN | json-ld-framing#121 (closed); removed in ED | n/a |
| NJLDF-23 | Framing §4.3 vs Syntax §9.6 (O23) | value patterns may constrain `@direction`, matching ignores it | CONFIRMED-NORMATIVE | none found | FOLLOWS-TEXT |
| NJLDF-24 | Framing §5.1 st. 10-11 (O24) | two initialisations of the active context; base IRI | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NJLDF-25 | Framing §2.3.2 Example 35 (Also met) | "← This property is omitted" inside the JSON | REFUTED | — | n/a |
| NJLDF-26 | Framing Example 41 caption (Also met) | caption names an undefined `@omitGraph` keyword | KNOWN | json-ld-framing#116 (closed); fixed in ED | n/a |
| NJLDF-27 | Framing §1.5 vs API §5.1.2 st. 13.4.15 (Also met) | expansion's framing keywords omit `@null` | REFUTED | — | n/a |
| NJLDF-28 | API §5.1.2 st. 8 (expand O26) | base URL taken from the reverted active context | CONFIRMED-NORMATIVE | related json-ld-api#428 (closed), #573 (open) | DIVERGENT-CONSTRUCTED |
| NJLDF-29 | API §4.2.2 st. 13.7 (expand O27) | "and return" skips index mapping for reverse terms | KNOWN | json-ld-api#565 (closed, ErratumRaised); fixed in ED | UNIFORM-REPAIR |
| NJLDF-30 | API §5.1.2 st. 14.2.2 (expand O28) | `@nest` alias's property-scoped context not applied | KNOWN | json-ld-api#380 (open); fixed in ED | WRONG-OR-DIVERGENT-REAL |
| NJLDF-31 | API §5.1.2 st. 13.4.6.2-3 (expand O29) | free-floating values dropped before the `@included` check | KNOWN | json-ld-api#479 (closed; the fix kept the problem) | UNIFORM-REPAIR |
| NJLDF-32 | API §4.1.2 st. 5.8.3 (expand O30) | relative, term and compact-IRI `@vocab` values rejected by the text | CONFIRMED-NORMATIVE | related json-ld-api#567 (closed) | UNIFORM-REPAIR |
| NJLDF-33 | Syntax §9 (expand O31) | grammar uses "active context" without defining it | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLDF-34 | Syntax §9.10-9.12 (expand O32) | "expand to node objects", "equivalent" undefined | CONFIRMED-NARROW | none found | NOT-TESTED |
| NJLDF-35 | Syntax §9.15.1 (expand O33) | reverse term without `@vocab` must and must not have `@id` | CONFIRMED-NARROW | none found | NO-EFFECT |
| NJLDF-36 | API §9.1 toRdf() st. 6 (rdf Obs. 18) | `rdfDirection` not passed to deserialisation | CONFIRMED-NARROW | none found; unchanged in ED | UNIFORM-REPAIR |
| NJLDF-37 | API §6.1.2 st. 12.8.9.6.1 (rdf Obs. 19) | compacting an already compact index key fails test t0112 | KNOWN | json-ld-api#674 (open, ErratumRaised) | DIVERGENT-CONSTRUCTED |
| NJLDF-38 | API §8.4.2 st. 5.7.10 (rdf Obs. 10, new claim) | duplicate N-Quads lines would break list conversion | REFUTED | cf. NJLD-36 | NO-EFFECT |
| NJLDF-39 | API §5.1.2 st. 4.1 with 13.4.15 vs Framing §4.1.1 (auditor) | top-level framing flags are dropped by frame expansion as written | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |

One-line items (typos, editorial slips, examples; no Part B):
- NJLDF-2 (O2): CONFIRMED-NARROW. Example 25 contains `"description": "A great book."`, which only
  the frame of Example 21 supplies, and a `@graph` wrapper around one node. The json-ld-1.1
  default (`omitGraph` true) omits that wrapper. Unchanged in the editor's draft. Not reported as
  far as found.
- NJLDF-22 (O22): KNOWN as json-ld-framing#121 (closed, editor agreed). The empty step "9." is
  gone from the editor's draft (`ed-index.html`, §5.1 step 14). The Recommendation has
  no erratum for it.
- NJLDF-25 (Example 35): REFUTED. In the Recommendation's HTML the whole line is inside
  `<span class="comment">`. That is the same annotation convention as "← This property is added" in
  Example 11, so it is not content of the example.
- NJLDF-26 (Example 41 caption): KNOWN as json-ld-framing#116 (closed). The editor's draft records
  the caption change to `omitGraph`.
- NJLDF-27 (`@null`): REFUTED as a specification defect. `@null` occurs only as a value (of
  `@default`), never as a key. API §5.1.2 step 13.4.15 lists the framing keywords that occur as
  keys, so it does not need `@null`. The item concerns the expansion translation's list.

## Details

### NJLDF-1: circular-reference detection has no state to work on
- Source observation: jsonld-framing.md, O1.
- Spec text: "Otherwise, if the embedded flag in state is true and either embed is @never or if a
  circular reference would be created by an embed, add output to parent ..." (Framing §4.1.2
  step 4.3, https://www.w3.org/TR/json-ld11-framing/#framing-algorithm). §1.4.1 defines the framing
  state with no stack of embedded subjects. Appendix F records "Remove the graph stack from framing
  state as being unnecessary" (json-ld-framing#97).
- Review: the condition is normative and no input of the algorithm says which nodes are "being
  embedded". In particular it does not say whether the top-level match counts. Two readings give
  different output (below). Verdict: CONFIRMED-NORMATIVE. The translator's subject stack is one
  reasonable reading.
- Lean: no theorem claims the defect; the stack is a modelling addition (`FramingState.subjectStack`).
- Prior knowledge: json-ld-framing#30 "Recursion catch fails at top level" (2018, closed as not
  reproducible) reports exactly this pattern on real data: PyLD and the Ruby distiller embed a
  self-referring node once more, while the playground (jsonld.js) does not
  (https://github.com/w3c/json-ld-framing/issues/30). The editor's draft is unchanged.
- Minimal input: `cases/o1-self-always` (node `a` with `p` → `a`, frame `@embed: @always`);
  controls `o1-cycle-always`, `o1-self-once`.
- Implementations (`cases/out/summary.txt`):

| Tool | Self-loop with `@always` |
|---|---|
| jsonld.js 9.0.0 | `p` is a node reference to `a` |
| Titanium 1.7.0 | `p` is a node reference to `a` |
| PyLD 3.3.0 | `a` embedded once more, then a reference |
| Ruby json-ld 3.3.2 | `a` embedded once more, then a reference |

  Under the default `@once`, and for a two-node cycle, all four agree.
- Field evidence: json-ld-framing#30 (above), which concerns the 1.0-era default embed. No report
  found for `@always`.
- Impact: DIVERGENT-CONSTRUCTED. Anyone framing self-referring data (`owl:sameAs` to itself, for
  example) with `@always` gets different trees from different processors.

### NJLDF-3: booleans as `@embed` values in frames
- Source observation: jsonld-framing.md, O3.
- Spec text: "@embed ... Any other value for @embed is invalid and indicates that an invalid @embed
  value error has been detected" (Framing §1.5). Syntax §9.3: "MAY include an entry with the key
  @embed with any value from @always, @once, and @never" (fixed to agree with Framing via
  json-ld-syntax#358).
- Review: the text agrees with itself; the official tests t0011 and teo01 ("@embed true/false")
  use booleans in frames. In json-ld-framing#36 (2018) the editor wrote that booleans are not in
  the specification but that his processor (and probably jsonld.js) "will support them
  indefinitely" (https://github.com/w3c/json-ld-framing/issues/36). Verdict: KNOWN, a deliberate
  gap between text and test suite.
- Implementations: t0008, t0011, t0012 and teo01 pass in all four (`suite/comparison.tsv`).
- Impact: UNIFORM-REPAIR. Every processor accepts booleans, contrary to the literal error rule.

### NJLDF-4: `@embed: @last`
- Source observation: jsonld-framing.md, O4.
- Spec text: §1.5 as above; Appendix E "Removed @first and @last values".
- Review: test t0059 (processingMode json-ld-1.0) expects `@last` to work. json-ld-framing#110
  raised this in 2020. The editor answered that `@last` is supported in 1.0 mode for compatibility
  and that an editorial update could say so (https://github.com/w3c/json-ld-framing/issues/110). No
  such update was made. Verdict: KNOWN.
- Minimal input: official t0059; `cases/o4-last-11`, `cases/o4-first-11` (default 1.1 mode).
- Implementations:

| Tool | t0059 (1.0 mode, `@last`) | `@last` / `@first` in 1.1 mode |
|---|---|---|
| jsonld.js 9.0.0 | accepted (passes) | accepted, output as `@once` |
| PyLD 3.3.0 | accepted (passes) | invalid @embed value |
| Ruby json-ld 3.3.2 | accepted (passes) | accepted, output as `@once` |
| Titanium 1.7.0 | invalid @embed value (fails) | invalid @embed value |

- Impact: DIVERGENT-CONSTRUCTED. Frames written for 1.0-era processors (where `@last` was the
  default) give results or errors depending on the processor.

### NJLDF-5: frame array with several elements
- Source observation: jsonld-framing.md, O5.
- Spec text: "If frame is an array, set frame to the value of the array, which MUST be a valid
  frame." (§4.1.2 step 1).
- Review: "the value of the array" presupposes one element. The working group's position in
  json-ld-framing#38 (open, deferred) is that "a frame document must have only one frame object"
  (https://github.com/w3c/json-ld-framing/issues/38). Verdict: CONFIRMED-NARROW (ambiguity with an
  evident reading: one element, otherwise an invalid frame). The translator's choice (first element)
  agrees with no processor.
- Minimal input: `cases/o5-two-frames`.
- Implementations: jsonld.js gives "a JSON-LD frame must be a single object". Titanium gives
  LOADING_DOCUMENT_FAILED ("Frame is not JSON object"). PyLD crashes with AttributeError and Ruby
  with NoMethodError, neither of them a JSON-LD error code.
- Impact: UNIFORM-REPAIR. All four refuse the frame; none uses the code "invalid frame".

### NJLDF-6: the empty frame
- Source observation: jsonld-framing.md, O6.
- Spec text: API §5.1.2 step 19.1 "If result is a map which is empty ... set result to null"; API
  §9.1 expand() step 8.2 "If expanded output is null, set expanded output to an empty array";
  Framing §4.1.2 step 1.
- Review: correct; an empty frame (Framing Example 19) reaches step 1 as `[]`. Verdict:
  CONFIRMED-NARROW (Example 19/20 make the intent clear).
- Minimal input: `cases/o6-empty-map`, `o6-context-only`, `o6-empty-array`.
- Implementations: all four frame every node for `{}` and for a frame with only `@context`. All
  four reject a literal `[]` frame (jsonld.js syntax error, Titanium loading error, PyLD and Ruby
  crash). The processors therefore do not expand `{}` to `[]`.
- Impact: UNIFORM-REPAIR.

### NJLDF-7: non-boolean framing flags
- Source observation: jsonld-framing.md, O7.
- Spec text: Syntax §9.3 "entries with the boolean valued keys @explicit, @omitDefault, or
  @requireAll"; Framing §4.1.2 step 2 reads the values. No error code exists for other values.
- Review: the input breaks a document MUST, and the algorithm leaves the outcome open. Verdict:
  CONFIRMED-NARROW.
- Minimal input: `cases/o7-explicit-string` (`"@explicit": "true"`), `o7-explicit-number` (`1`),
  `o7-explicit-true` (control).
- Implementations: with the string `"true"`, all four behave as for `true`. With `1`, jsonld.js,
  PyLD and Ruby behave as for `true`, and Titanium raises invalid frame. The translator's reading
  (anything but `true` is false) matches no processor.
- Impact: DIVERGENT-CONSTRUCTED.

### NJLDF-8: which node map is used inside a named graph
- Source observation: jsonld-framing.md, O8.
- Spec text: "Let value subjects be the list of subjects from the map of flattened subjects
  matching the node object values from values" (§4.2 step 2.9.1). The subject map of the state
  stays the default/merged one when step 5.3.3 recurses into a named graph.
- Review: read literally, node patterns inside a named graph are resolved against the default
  graph's nodes even though the matched node comes from the named graph. Nothing says which map is
  meant. Verdict: CONFIRMED-NORMATIVE (two readings, different results, processors split).
- Minimal input: `cases/o8-id-pattern-named-only`. Node `x` exists only in graph `g`, `s p x` in
  `g`, and the frame is `{"@graph": {"@id": g, "@graph": {"p": {"@id": x}}}}`.
- Implementations:

| Tool | Result |
|---|---|
| jsonld.js 9.0.0 | `g` with no `@graph` (x looked up in the default graph: no match) |
| Ruby json-ld 3.3.2 | same as jsonld.js |
| Titanium 1.7.0 | `g` with `s` and `x` embedded (x looked up in `g`) |
| PyLD 3.3.0 | crash: KeyError on x |

  The translator's reading (subject map) gives the jsonld.js/Ruby result. Cases
  `o8-node-pattern-*` with `@type` patterns cannot separate the readings, because three processors
  do not do recursive node matching at all (see Side results).
- Impact: DIVERGENT-CONSTRUCTED. It affects frames that select inside named graphs by referenced
  nodes, for example credentials with embedded proof graphs.

### NJLDF-9: record of embedded nodes
- Source observation: jsonld-framing.md, O9.
- Review: §4.1.2 steps 4.2 and 4.4 test "an existing embedded node in parent associated with graph
  name and id", but nothing records or resets it. Test t0019 ("Resources can be re-embedded again in
  each top-level frame match") fixes the intended reset. Verdict: CONFIRMED-NARROW.
- Minimal input: `cases/o9-two-parents-once`, `o9-one-parent-twice-once`.
- Implementations: all four embed the shared node under each top-level match and embed it once
  within one node (then a reference). jsonld.js documents the reset in its code ("clear the unique
  embedded subjects map when the property is null", `lib/frame.js`).
- Impact: UNIFORM-REPAIR.

### NJLDF-10: `@id` matching, step 2.1.2
- Source observation: jsonld-framing.md, O10.
- Spec text: "1. If property is @id: 1. property matches if the @id property in frame includes any
  IRI in values. 2. Otherwise, property matches if the @type property in frame is wildcard or match
  none." Note: "the "@id": [] pattern would never match any node object." Step 1.2 allows "an array
  where all values are valid IRIs" (so `[]`), and Syntax §9.3 lists "an empty array (match none)"
  for `@id`.
- Review: there are two defects. (a) "@type" must be "@id". Read as written, a node with another
  `@id` matches whenever the frame's `@type` is a wildcard. (b) Read as "@id", the step makes
  `"@id": []` match every node, which contradicts the Note. Verdict: CONFIRMED-NORMATIVE.
- Lean: no theorem; the choice is in `matchId`.
- Minimal input: `cases/o10-id-match-none`, `o10-id-other-type-wildcard` (with and without
  `@requireAll`).
- Implementations: (a) all four repair the typo; with `@id` a and `@type` `{}` only `a` is framed.
  (b) `{"@id": []}`: jsonld.js, PyLD and Ruby frame every node, the step's reading. Titanium
  raises invalid frame ("Frame @id value is not valid [@id = []]"). None follows the Note, which
  the translator chose.
- Impact: DIVERGENT-CONSTRUCTED.

### NJLDF-11: match none on an absent property
- Source observation: jsonld-framing.md, O11.
- Spec text: "[] (match none): An empty array matches no values" (§4.2, normative); steps 2.4-2.10
  have no case that matches an absent property against `[]`.
- Review: confirmed by reading the steps on Framing Example 10: with `requireAll` false every
  property fails, so nothing is framed. The normative definition says otherwise. Verdict:
  CONFIRMED-NORMATIVE.
- Lean: `example11_literal_reading` states that the literal steps frame nothing for Example 10.
  This is faithful.
- Implementations: tests t0023 ("No match on []") and t0027 pass in all four. In
  `cases/o11-absent-match-none` all four frame exactly the nodes without `creator`.
- Impact: UNIFORM-REPAIR.

### NJLDF-12: list patterns
- Source observation: jsonld-framing.md, O12.
- Review: §4.2 has no rule for `{"@list": [...]}` in a frame. Read literally it is a node pattern
  with no value subjects. Tests t0056, t0057 and t0067 (added in 2018, commit 090e6821 of
  w3c/json-ld-framing) expect matching inside lists. Only the informative test suite contradicts
  the text. Verdict: CONFIRMED-NARROW.
- Implementations: t0056, t0057, t0067 pass in all four. jsonld.js has an explicit list branch in
  `_filterSubject`.
- Impact: UNIFORM-REPAIR.

### NJLDF-13: values are not filtered by value patterns
- Source observation: jsonld-framing.md, O13.
- Spec text: step 7.3.3 "Otherwise, append a copy of item to active property in output"; §4.3
  "The Value Pattern Matching Algorithm is used as part of the Framing and Frame Matching
  algorithms."
- Review: the Framing Algorithm never calls §4.3, so the normative sentence of §4.3 is false of the
  steps. Example 14 and test t0045 ("excludes non-matched values in value pattern") need
  filtering. Verdict: CONFIRMED-NORMATIVE.
- Lean: `example14_literal_reading` is faithful.
- Implementations: t0045 passes in jsonld.js, PyLD and Titanium. Ruby fails it only because it
  keeps the language tag `R` where the expected output has `r` (the filtering itself agrees). In
  `cases/o13-filter-values` all four keep only the matching value.
- Impact: UNIFORM-REPAIR.

### NJLDF-14: "or null" in §4.3
- Source observation: jsonld-framing.md, O14.
- Review: the sentence parses two ways. t0045 fixes the intended parse (a typed value does not match
  a pattern without `@type`). Verdict: CONFIRMED-NARROW.
- Lean: `t0045_lax_reading` is faithful.
- Implementations: `cases/o14-typed-vs-untyped-pattern`: all four keep only the untyped value.
- Impact: UNIFORM-REPAIR.

### NJLDF-15 to NJLDF-20: slips in the Framing Algorithm steps
Source observations O15-O20 of jsonld-framing.md. Each is a slip whose intended reading is clear
from the same step or from the examples. Verdict CONFIRMED-NARROW for each; none found reported;
the editor's draft has the same text in each place (checked by search in `ed-index.html`).
- NJLDF-15 (O15): steps 5.3.1-5.3.2 change the caller's state, while 5.3.3 already says "using a
  copy of state with the value of graph name set to id". Named-graph tests tg001-tg010 pass in all
  four. jsonld.js passes `{...state, graph: id, embedded: false}`. UNIFORM-REPAIR.
- NJLDF-16 (O16): step 6 passes "subjects, frame" for `@included`. `tin01_literal_reading` shows
  the literal step fails tin01. tin01-tin03 pass in all four, and jsonld.js passes
  `frame['@included']`. UNIFORM-REPAIR.
- NJLDF-17 (O17): steps 7.4-7.6 are numbered inside the loop "For each property and objects in
  node". All tests pass in all four; output is added once. UNIFORM-REPAIR (editorial).
- NJLDF-18 (O18): "For each non-keyword property ... (other than `@type)" has a stray backquote and
  is self-contradictory. t0064 ("Using @default in @type") and `cases/o18-type-default` give the
  default type in all four. UNIFORM-REPAIR (typo).
- NJLDF-19 (O19): step 7.4.4 "the value of @default in frame" names the enclosing frame, while
  Example 21 puts `@default` in the property frame. Tests t0009, t0061, t0063 pass in all four.
  UNIFORM-REPAIR.
- NJLDF-20 (O20): read literally, steps 7.5.1 and 7.5.2.1 re-create the reverse map and array. In
  `cases/o20-two-reverse` all four keep both reverse properties and both subjects. With nothing to
  reverse (`o20-reverse-none`) none outputs `"@reverse": {}` after compaction. UNIFORM-REPAIR.

### NJLDF-21: graph name `false` vs `@merged`
- Source observation: jsonld-framing.md, O21.
- Spec text: "Set the graph name in state to either @default if frameDefault is true, otherwise to
  false." (§5.1 step 14.6), then "If graph name in state is @merged ..." (14.7.1).
- Review: KNOWN. Pull request json-ld-framing#193 (opened 11 Nov 2026, still open) proposes "When
  frameDefault is false, initialize the graph name to @merged"
  (https://github.com/w3c/json-ld-framing/pull/193). Read literally, step 14.8 then takes the
  subject map from a non-existent `false` entry.
- Implementations: every test without a top-level `@graph` frames the merged graph in all four.
  jsonld.js sets `state.graph = '@merged'`.
- Impact: UNIFORM-REPAIR.

### NJLDF-23: `@direction` in value patterns
- Source observation: jsonld-framing.md, O23.
- Spec text: Syntax §9.6 "The values of @value, @language, @direction and @type MAY additionally be
  an empty map (wildcard), ... an empty array (match none), an array of strings."
  (https://www.w3.org/TR/json-ld11/#value-patterns). Framing §4.3 compares only `@value`, `@type`
  and `@language`.
- Review: two normative documents disagree. A frame author following the Syntax grammar gets no
  filtering by direction. Verdict: CONFIRMED-NORMATIVE.
- Minimal input: `cases/o23-direction-pattern` (`"@direction": "rtl"`) and
  `o23-direction-match-none` (`"@direction": []`); the values are rtl, ltr and no direction.
- Implementations: with `"rtl"`, all four output all three values, ignoring the direction. With
  `[]`, jsonld.js, PyLD and Ruby output all three, and Titanium 1.7.0 crashes with a
  ClassCastException.
- Impact: FOLLOWS-TEXT (the processors follow Framing §4.3, not Syntax §9.6). Titanium's crash is
  a processor bug on an input the grammar allows.

### NJLDF-24: base IRI of the context used for compaction
- Source observation: jsonld-framing.md, O24.
- Spec text: step 10 processes the frame's context with "context base" (the frame's documentUrl or
  the base option). Step 11: "Initialize an active context using context; the base IRI is set to the
  base option from options, if set; otherwise, if the compactToRelative option is true, to the IRI
  of the currently being processed document, if available; otherwise to null."
- Review: two initialisations, and "currently being processed document" is unclear (input or
  frame). Verdict: CONFIRMED-NARROW. The input document is the evident meaning, and every
  processor takes it.
- Minimal input: `cases/o24-dirs-*`. The input is in `o24/data/`, the frame in `o24/frames/`, both
  are loaded by URL, and there is no base option.
- Implementations: by default, all four compact `@id` relative to the input document (`"a"`, not
  `"../data/a"`). With `compactToRelative: false`, jsonld.js outputs absolute IRIs (step 11:
  base null), while PyLD, Ruby and Titanium still output `"a"`.
- Impact: DIVERGENT-CONSTRUCTED. The divergence is on the `compactToRelative` branch of step 11.

### NJLDF-28: base URL for a property-scoped context after a reverted type-scoped context
- Source observation: jsonld-expand.md, O26.
- Spec text: "set active context to the result of the Context Processing algorithm, passing active
  context, property-scoped context as local context, base URL from the term definition for active
  property, in active context and true for override protected" (API §5.1.2 step 8,
  https://www.w3.org/TR/json-ld11-api/#algorithm-3). Step 7 may already have reverted the active
  context to its previous context, in which the active property may be undefined.
- Review: confirmed. Step 3 takes the scoped context from the old active context, and step 8 takes
  the base URL from the new one. If the term is undefined there, the base URL is null, and a
  relative remote context in the scoped context cannot be resolved (API §4.1.2 step 5.2.1). The
  editor's draft (repository snapshot) has the same wording. Verdict: CONFIRMED-NORMATIVE.
- Prior knowledge: related but not the same issue: json-ld-api#428 (closed; "nothing is specified
  for the case where such term definition does not exist") and #573 (open; invalid base URL in
  context processing, which notes that implementations diverge).
- Minimal input: `expand-cases/o26-scoped-base-after-revert`. Type `T` has a scoped context with
  `"@propagate": false` that defines `p` with `"@context": "sub/ctx2.jsonld"`. The control
  `o26-control-no-revert` has `"@propagate": true`.
- Implementations:

| Tool | Reverted case | Control |
|---|---|---|
| jsonld.js 9.0.0 | loads sub/ctx2.jsonld, `q` → other.org | same |
| PyLD 3.3.0 | same | same |
| Ruby json-ld 3.3.2 | same | same |
| Titanium 1.7.0 | LOADING_REMOTE_CONTEXT_FAILED "Context URI is not absolute [sub/ctx2.jsonld]" | loads |
| Titanium 2.0.0 | JsonLdException "Context URI is not absolute" | loads |

- Impact: DIVERGENT-CONSTRUCTED. Titanium behaves as the literal text predicts; the others keep
  the term's own base URL.

### NJLDF-29: reverse term definitions return too early
- Source observation: jsonld-expand.md, O27.
- Review: KNOWN as json-ld-api#565 (ErratumRaised, closed July 2023), which gives the same example
  as test t0131 (https://github.com/w3c/json-ld-api/issues/565). The editor's draft no longer has
  "and return".
- Implementations: t0131 passes in all four (`expand-cases/expand-results.txt`).
- Impact: UNIFORM-REPAIR.

### NJLDF-30: property-scoped contexts on `@nest` aliases
- Source observation: jsonld-expand.md, O28.
- Review: KNOWN as json-ld-api#380 (open; labels spec:editorial, wr:spec-updated-partial,
  defer-future-version; https://github.com/w3c/json-ld-api/issues/380). The reporter's case is a
  Bibframe mapping (test tc038 "Bibframe example"). The editor's draft adds "steps 3, 8, ... using
  nesting-key for active property". The Recommendation is unchanged.
- Implementations: tc037 and tc038 pass in PyLD 3.3.0, Ruby 3.3.2 and Titanium 1.7.0. **jsonld.js
  9.0.0 fails both** and expands `property` to `http://example.org/property` instead of
  `.../nest/property`, as the Recommendation text says.
- Field evidence: the issue is a user report from a real data mapping (Bibframe), and the most
  widely used processor still behaves as reported.
- Impact: WRONG-OR-DIVERGENT-REAL. A context using scoped contexts on `@nest` aliases produces
  different RDF in jsonld.js (and the JSON-LD playground) than in the other processors.

### NJLDF-31: `@included` and free-floating values
- Source observation: jsonld-expand.md, O29.
- Review: confirmed. With null active property, API §5.1.2 step 4.1 drops a string and step 19.1
  drops a value or list object before step 13.4.6.3 can raise invalid @included value. KNOWN:
  json-ld-api#479 (2020) reported exactly this for test in07, proposing to pass `@included` as
  active property. The editor thought passing `null` would "have the same effect", and the text
  was changed to null, which keeps the drop (https://github.com/w3c/json-ld-api/issues/479). The
  editor's draft is unchanged.
- Implementations: tin07, tin08 and tin09 raise invalid @included value in all four.
- Impact: UNIFORM-REPAIR.

### NJLDF-32: relative, term and compact-IRI values of `@vocab`
- Source observation: jsonld-expand.md, O30.
- Spec text: "Otherwise, if value is an IRI or blank node identifier, the vocabulary mapping of
  result is set to the result of IRI expanding value using true for document relative. If it is
  not an IRI, or a blank node identifier, an invalid vocab mapping error" (API §4.1.2 step 5.8.3).
  "IRI" is the absolute form (Syntax §1.4). The editor's draft makes it sharper: "if value is
  neither an IRI nor a blank node identifier, an invalid vocab mapping error".
- Review: read literally, `"@vocab": ""`, `"/relative"`, `"./rel2#"`, a term (`"ex"`) and a
  compact IRI (`"ex:ns/"`) all raise an error. Syntax §4.1.2 and §9.15 allow them, and tests t0092,
  t0110, t0111, t0112, t0124 and t0125 expect them to work. In json-ld-api#567 the editor confirmed
  that "it" refers to value (https://github.com/w3c/json-ld-api/issues/567), so the literal reading
  is the official one. Verdict: CONFIRMED-NORMATIVE (normative step contradicts the Syntax
  specification and the tests).
- Implementations: the six tests pass in all four.
- Impact: UNIFORM-REPAIR.

### NJLDF-33, NJLDF-34: undefined grammar notions
- Source observations: jsonld-expand.md, O31 and O32.
- Review: Syntax §9 uses "terms valid in the active context" and "a term defined in the active
  context" (§9.2), "strings which expand to node objects" (§9.10, §9.12) and "MUST be equivalent to
  the referencing key" (§9.11) without definitions. In each case the algorithms show the intended
  reading. Verdict: CONFIRMED-NARROW for both.
- Impact: NOT-TESTED. No widely used JSON-LD document validator checks the Syntax §9 grammar;
  processors check only what the algorithms check.

### NJLDF-35: reverse terms without `@vocab`
- Source observation: jsonld-expand.md, O33.
- Spec text: "If the term being defined is not an IRI or a compact IRI and the active context does
  not have an @vocab mapping, the expanded term definition MUST include the @id key." and "If an
  expanded term definition has an @reverse entry, it MUST NOT have @id ..." (Syntax §9.15.1).
- Review: the two MUSTs cannot both hold for a reverse term without `@vocab`. The Syntax
  specification's own Example 114 (`"children": {"@reverse": ...}`, no `@vocab`) breaks the first.
  The intended reading (`@reverse` supplies the IRI) is clear. Verdict: CONFIRMED-NARROW.
- Minimal input: `expand-cases/o33-syntax-example-114`.
- Implementations: all four expand Example 114 to the reverse property.
- Impact: NO-EFFECT (only a grammar checker could be affected).

### NJLDF-36: toRdf() does not pass `rdfDirection`
- Source observation: jsonld-rdf.md, Observation 18.
- Spec text: "Invoke the Deserialize JSON-LD to RDF Algorithm passing node map, dataset, and the
  produceGeneralizedRdf flag from options." (API §9.1 toRdf() step 6). §8.1 says the algorithm
  takes rdfDirection as an optional input.
- Review: confirmed. The editor's draft (snapshot line 6030) has the same wording. The option's
  description makes the intent plain. Verdict: CONFIRMED-NARROW (omission).
- Implementations (`rdf-cases/tdi09`-`tdi12`; these tests are marked non-normative):
  i18n-datatype is applied by jsonld.js, PyLD and Ruby. jsonld.js rejects compound-literal
  ("Unsupported rdfDirection value"); PyLD, Ruby and Titanium apply it. Titanium's i18n-datatype
  output as printed by the runner (`"no language"@`) was not examined further. rdflib 7.6.0
  ignores direction (no option given).
- Impact: UNIFORM-REPAIR. Every processor that supports a mode applies it when the option is
  given.

### NJLDF-37: compaction of an already compact index key
- Source observation: jsonld-rdf.md, Observation 19.
- Review: KNOWN as json-ld-api#674 (ErratumRaised, open; https://github.com/w3c/json-ld-api/issues/674).
  A comment there notes that "implementations passing compaction test 0112 appear to have
  implemented these details differently".
- Implementations: compact t0112 passes in PyLD, Ruby and Titanium. **jsonld.js 9.0.0 raises IRI
  confused with prefix**, which is the literal text. On t0113 jsonld.js also differs (it outputs an
  `@none` index); the other three pass.
- Impact: DIVERGENT-CONSTRUCTED.

### NJLDF-38: duplicate triples and list conversion (new claim in Observation 10)
- Source observation: jsonld-rdf.md, Observation 10 (the sentence added in the completion pass,
  "with the duplicate kept, step 5.7.10 would mark the list head as referenced twice").
- Review: the input of RDF to Object (API §8.4) is an RDF dataset, and an RDF graph is a set of
  triples (RDF 1.1 Concepts §3). A duplicate N-Quads line does not give a second triple, so the
  "duplicate kept" case is not an input of the algorithm. Verdict: REFUTED as a specification
  defect.
- Implementations: the earlier audit's `r10-fromRdf-duplicate-triples` (NJLD-36) converts the list
  in all five processors tested there.
- Impact: NO-EFFECT.

### NJLDF-39: top-level framing flags dropped by frame expansion (auditor's finding)
- Source observation: none. Found while checking O7: jsonld-framing.md's coverage row "framing
  keywords as node-object entries, preserved by expansion" delegates preservation to expansion.
- Spec text: Framing §4.1.1: "Framing adds framing keywords which may be used as entries of a node
  object, which MUST be preserved when expanding." API §5.1.2 step 13.4.15: "When the
  frameExpansion flag is set, if expanded property is any other framing keyword (@default, @embed,
  @explicit, @omitDefault, or @requireAll), set expanded value to the result of performing the
  Expansion Algorithm recursively, passing active context, active property, value for element ...".
  For a top-level frame the active property is null, and step 4.1 says: "If element is a scalar, If
  active property is null or @graph, drop the free-floating scalar by returning null."
- Review: read as written, `"@explicit": true`, `"@embed": "@never"` and so on at the top level of
  a frame expand to null and are dropped (13.4.16), so framing never sees them. Nested flags (active
  property a term) become value objects through Value Expansion. The JSON-LD 1.1 API translation
  follows the text here (`JsonLdExpand/Expansion.lean`, step 13.4.15 passes `activeProperty`). The
  framing translation does not depend on it because it takes expanded frames by hand. Verdict:
  CONFIRMED-NORMATIVE (the API's literal steps break a MUST of the Framing specification).
  Confidence: the reading is direct; no erratum or issue was found.
- Minimal input: `side-frame-expansion/` (expanding a frame with top-level and nested
  `@explicit`).
- Implementations: jsonld.js and PyLD keep `"@explicit": [true]` at both levels. Ruby (`framing:
  true`) keeps `[{"@value": true}]` at both levels, and with the option name `frameExpansion` it
  drops all flags (that name is not its option). In the framing suite, tests with top-level flags
  (t0005, t0026, tra01-tra03) pass in all four.
- Impact: UNIFORM-REPAIR. No processor drops the flags; they differ only in the representation of
  expanded flags, which is not observable through frame().

### Side results (not specification defects)
- §4.2 step 2.9 is not implemented by three processors. `cases/o8-node-pattern-default-B`: `s p
  x`, `x` is an `A`, frame `{"p": {"@type": "B"}}`. The text says `s` does not match; Ruby
  frames nothing. jsonld.js, PyLD and Titanium frame `s` with `"p": null`, because a node pattern
  that is not a bare node reference is treated as a wildcard (jsonld.js `_filterSubject`:
  `matchThis = nodeValues.length > 0`). The same holds with `@requireAll`. This is a processor
  bug, not a specification defect. A related older report is jsonld.js#300 (value patterns, fixed).
- Titanium 1.7.0 fails t0069 (`@json` in a frame, invalid frame; known as json-ld-framing#142,
  open). Ruby fails t0045 only by keeping the language tag's case. PyLD and Ruby crash with
  non-JSON-LD exceptions on frame arrays (NJLDF-5, NJLDF-6), and PyLD with KeyError on NJLDF-8.
- Suite totals (`suite/comparison.tsv`, Titanium error codes normalised): jsonld.js, PyLD and Ruby
  pass all 91 tests in scope (t0010 is specVersion json-ld-1.0 only), except Ruby t0045. Titanium
  1.7.0 fails t0059 and t0069.

## Tools and versions

| Tool | Version | Used for |
|---|---|---|
| jsonld.js | 9.0.0 (npm), Node 20.19.2 | framing suite, framing cases, expansion, compaction, toRdf |
| PyLD | 3.3.0, Python 3.12.12 | same |
| Ruby json-ld gem | 3.3.2, Ruby 3.3.8 | same |
| Titanium JSON-LD | 1.7.0, OpenJDK 21.0.11 | same |
| Titanium JSON-LD | 2.0.0 | NJLDF-28 only |
| rdflib | 7.6.0 | NJLDF-36 toRdf only |

All installs are the earlier audit's, under `$DATA/newdefects/jsonld/` (unchanged). New runners
in `semweb_ext/newdefects/jsonld-framing/runners/`: `suite_jsonldjs.js`, `suite_pyld.py`,
`suite_ruby.rb`, `SuiteTitanium.java`, `runall.sh`, `compare.py`, `show.py`. The expansion and RDF
cases reuse `semweb_ext/newdefects/jsonld/runners/runall.sh`. Commands: `COMMANDS.txt`. Raw
outputs: `suite/*.json`, `cases/out/*.json` (one-line view `cases/out/summary.txt`),
`expand-cases/*/out/`, `rdf-cases/*/out/`, `side-frame-expansion/*.txt`. Every document loader
served local files.

Issue trackers searched (read-only, GitHub API): w3c/json-ld-framing (all 194 issues and pull
requests listed by title, about 15 read), w3c/json-ld-api, w3c/json-ld-syntax,
digitalbazaar/jsonld.js, digitalbazaar/pyld, filip26/titanium-json-ld. The framing errata page
fills its list from GitHub by script, so the issue labels (ErratumRaised, Errata) were used
instead.

## Not done

- No Lean file was compiled; the cited theorems (`example11_literal_reading`,
  `example14_literal_reading`, `tin01_literal_reading`, `t0045_lax_reading`, `t0059_rec_text`,
  `example25_printed_differs`) were read, not re-checked.
- NJLDF-33 and NJLDF-34 were not tested (no grammar validator exists). NJLDF-8 has one clean
  distinguishing case only; a case separating "current graph" from "merged map" in Titanium was not
  built.
- Other processors (JSON-goLD, json-ld.net, the Rust json-ld crate for framing, jsonld-cpp) were
  not installed; the Rust crate has no framing.
- Titanium's i18n-datatype output in NJLDF-36 looks like a runner printing problem and was not
  traced.
- No published frame or data set was found that hits NJLDF-1, NJLDF-8, NJLDF-10 or NJLDF-28;
  only GitHub issues were searched, not deployed frames (for example credential presentation
  frames).
