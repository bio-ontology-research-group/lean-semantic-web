# SPARQL 1.1 (Query algebra, expressions, Update, Entailment, Federated), SHACL, ShEx 2.1: audit of the observations added by the December 2026 extension

Scope: the observations that the extension (commit `ebb49b9` against `4147eed`) added to, or
materially rewrote in, the OLD coverage files `sparql-algebra.md`, `sparql-expressions.md`,
`sparql-update.md`, `sparql-entailment.md`, `shacl.md`, `shex.md`. Observations carrying a
"Review:" note from the earlier reports (`sparql-query.md`, `sparql-update-entailment.md`,
`shacl.md`, `shex.md`) were skipped, except Entailment O10 and O12, which gained a new checked
claim (rows XQS-11, XQS-12). The Completion pass sections and the new table rows name no further
possible defect without an observation number (the SHACL "disagreement on two" shapes graphs are
O22 and O16; O16 is NSH-16).

Inputs, commands and raw outputs: `semweb_ext/newdefects/ext-query-shapes/` (`COMMANDS.md`).

## Summary

39 observations: 3 CONFIRMED-NORMATIVE, 27 CONFIRMED-NARROW, 3 KNOWN, 5 ALREADY AUDITED,
1 REFUTED.
Impact: 0 WRONG-OR-DIVERGENT-REAL, 9 DIVERGENT-CONSTRUCTED, 11 UNIFORM-REPAIR, 0 FOLLOWS-TEXT,
4 NO-EFFECT, 2 NOT-TESTED, 13 n/a.

What matters most:

- **ShExC bracketed triple expressions (XQS-24, ShEx obs. 38).** The grammar gives no
  destination for a cardinality written after `( ... )`. On `{ (ex:p . {2})? }`, shex.js keeps
  both cardinalities: a node with 0 or exactly 2 `ex:p` values passes. PyShEx, rudof and shex-s
  overwrite the inner `{2}` with `?`, so 0 or 1 values pass. Constructed input, opposite
  validation results.
- **The ShExC grammar against practice.** The printed productions for value-set exclusions
  ([49]-[51]) reject the document's own examples (KNOWN, shexSpec/spec#42 is open). The mapping
  of `[@~]`, of DECIMAL, of `a` and of the REGEXP illustration also contradicts the shexTest suite
  and all four parsers. These parsers agree with each other and repair the text the same way.
  They split, however, on the terminal slips: the block comment `/* a **/` (three follow the text
  and reject it, rudof accepts it) and a local name ending in "." (rudof follows the text, three
  reject). They also split on a declaration that is a bare reference, `ex:S @ex:T`: under 2.1
  ShExJ, PyShExC loses `ex:S`.
- **SPARQL.** `INSERTDATA` / `DELETEWHERE` with no white space (XQS-4): Jena, RDF4J and Oxigraph
  accept them, rdflib and Comunica reject them. Comparing an xsd:dateTime that has no timezone
  with one that has (XQS-5, KNOWN w3c/sparql-query#116) gives three different behaviours across
  the five engines, and RDF4J aborts the whole query. The claim that comments may not stand
  between `INSERT` and `DATA` is refuted: 19.4 makes comments white space, and all five engines
  accept them.
- **SHACL.** On "abc"^^xsd:integer as the value of sh:minCount, all four SHACL-SHACL runs side
  with Appendix C (they reject it), against the appendix's own rule that the shapes graph is the
  one in error. All five validators treat language tags that differ only in case as the same tag
  for sh:uniqueLang. The SHACL 1.2 draft settles O21 (plain-string messages) in the opposite
  direction from the translator's choice.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| XQS-1 | SPARQL Federated 3.1 | SERVICE also matches "If E is any other form", so it is joined twice when read literally; SilentOp set once before the loop | CONFIRMED-NARROW (editorial) | none in w3c/sparql-federated-query; unchanged in 1.2 ED | NOT-TESTED (no endpoint) |
| XQS-2 | SPARQL Federated 3.2.1 | printed algebra of the first SERVICE example omits the `{ ?s :p1 ?v1 }` group | CONFIRMED-NARROW (example) | unchanged in 1.2 ED | n/a |
| XQS-3 | SPARQL Query 18.5.1 ListEval note | "solutions containing error values are removed at projection time": drop the solution or only the binding | CONFIRMED-NARROW | 1.2 ED rewords the note, still "solutions ... are removed" | UNIFORM-REPAIR (5 of 5 keep the solution, key unbound) |
| XQS-4 | SPARQL Query 19.8 grammar note | "any amount of white space" between INSERT and DATA: zero allowed or not | CONFIRMED-NORMATIVE (minor) | unchanged in 1.2 ED | DIVERGENT-CONSTRUCTED (Jena, RDF4J, Oxigraph accept `INSERTDATA`; rdflib, Comunica reject) |
| XQS-5 | SPARQL Query 17.3 / F&O | implicit timezone for comparing xsd:dateTime with and without timezone is not fixed | KNOWN | w3c/sparql-query#116 (open), #86 | DIVERGENT-CONSTRUCTED (5 engines, 3 behaviours; RDF4J aborts the query) |
| XQS-6 | SPARQL Query 19.4 / 19.8 | comments between the words of INSERT DATA not allowed | REFUTED (19.4 "Comments are treated as white space") | | NO-EFFECT (5 of 5 accept) |
| XQS-7 | SPARQL Update 3.1.3 Example 10 | DELETE pattern uses `dc:type`, data uses `a`; printed result does not follow | CONFIRMED-NARROW (example) | fixed in the SPARQL 1.2 Update ED (pattern now `a`); not in errata | n/a |
| XQS-8 | SPARQL Update grammar note | whether `[]`, `[...]`, collections count as "blank node syntax" in DELETE | ALREADY AUDITED (NSQ-46) | | n/a |
| XQS-9 | Entailment 8.4.2.2 | variable-name query uses `rif:` = example.org, data uses the RIF namespace: answer empty | CONFIRMED-NARROW (informative example) | none | n/a |
| XQS-10 | Entailment 7.4 vs App. B | `?x rdfs:subClassOf ?y` is illegal without `owl:Class` typing triples (CP 4) | CONFIRMED-NARROW (informative shorthand) | none | NOT-TESTED |
| XQS-11 | Entailment 6.4.5 (O10, new claim) | with `owl:ontology` the graph has no ontology header, so O(G) is undefined | ALREADY AUDITED (NSUE-20); new claim checked against OWL 2 Mapping 3.1.2 | | n/a |
| XQS-12 | Entailment 10 (O12, new claim) | path table has 8 rows, not 6 | ALREADY AUDITED (NSUE-22); new claim confirmed | | n/a (5 of 5 engines return the 8 rows) |
| XQS-13 | SHACL 4.4.5 (O20) | sh:uniqueLang: are "en-GB" and "EN-gb" the same tag | CONFIRMED-NARROW | wording unchanged in SHACL 1.2 ED | UNIFORM-REPAIR (5 of 5 treat them as the same tag) |
| XQS-14 | SHACL 2.1.5 etc. (O21) | do two plain-string sh:message values break "same language tag" | CONFIRMED-NARROW | settled in the SHACL 1.2 Core ED: "nor multiple values with datatype xsd:string" | n/a (a SHOULD) |
| XQS-15 | SHACL App. C vs App. B (O22) | SHACL-SHACL rejects "abc"^^xsd:integer that the syntax rules admit; Appendix C declares itself in error | CONFIRMED-NARROW | related NSH-18; none found | UNIFORM-REPAIR (4 of 4 SHACL-SHACL runs reject) |
| XQS-16 | ShEx 6 Terminals (obs. 30) | no tokenization rule for overlapping terminals | CONFIRMED-NARROW | none | NO-EFFECT |
| XQS-17 | ShEx 6 (obs. 31) | keyword case not stated | CONFIRMED-NARROW | shexTest uses lower case (`minlength`), `capitol-A` negative test | NO-EFFECT |
| XQS-18 | ShEx 6 [98] (obs. 32) | block-comment terminal never closes on `**/` | CONFIRMED-NARROW (terminal slip) | unchanged in ED | DIVERGENT-CONSTRUCTED (shex.js, PyShExC, shex-s reject; rudof accepts) |
| XQS-19 | ShEx 6 [77] (obs. 33) | PN_LOCAL may end in "."; returns clause cites RFC 7159 | CONFIRMED-NARROW | PN_LOCAL fixed in ED; RFC 7159 citation kept | DIVERGENT-CONSTRUCTED (rudof reads `ex:a.` as IRI `a.`; the others reject) |
| XQS-20 | ShEx 6 [72] (obs. 34) | `$-\[` in the escape class is a range when read literally | CONFIRMED-NARROW | shexTest negative syntax `/\1/` supports the list reading | UNIFORM-REPAIR (4 of 4 reject `\S`) |
| XQS-21 | ShEx 6 [67] (obs. 35) | CODE returns clause unescapes only numeric escapes, not `\%`, `\\` | CONFIRMED-NARROW | shexSpec/spec#27 (open, wording of [67]); shexTest 1dotCodeWithEscapes1 | UNIFORM-REPAIR |
| XQS-22 | ShEx 6 [9] (obs. 36) | `ex:S @ex:T` is grammatical but 2.1 ShExJ cannot carry its label | CONFIRMED-NORMATIVE | resolved in 2.2 ED by ShapeDecl (changelog) | DIVERGENT-CONSTRUCTED (PyShEx loses ex:S) |
| XQS-23 | ShEx 6 [18]-[20] (obs. 37) | ShapeAnd order for `shapeOrRef nc` not stated | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED (shex.js rejects; PyShExC [nc, ref]; rudof [ref, nc]) |
| XQS-24 | ShEx 6 [44] (obs. 38) | no mapping for cardinality, annotations, semActs, `$label` of `( ... )` | CONFIRMED-NORMATIVE | unchanged in ED | DIVERGENT-CONSTRUCTED (opposite validation results) |
| XQS-25 | ShEx 6 [49]-[52] (obs. 39) | printed exclusion grammar rejects the document's examples | KNOWN | shexSpec/spec#42 (open), #35 (closed, introduced the printed [50]); ED restructured | UNIFORM-REPAIR |
| XQS-26 | ShEx 6 [20t] (obs. 40) | DECIMAL returns xsd:double | CONFIRMED-NARROW (typo) | unchanged in ED; shexTest 1val1DECIMAL expects xsd:decimal | UNIFORM-REPAIR |
| XQS-27 | ShEx 6 [46] (obs. 41) | mapping of `+`, `?`, `{m,n}` to min/max not stated | CONFIRMED-NARROW | none | NO-EFFECT |
| XQS-28 | ShEx 6 [50], [53], [54] (obs. 42) | stems are STRING, grammar accepts any literal | CONFIRMED-NARROW | none | UNIFORM-REPAIR (4 of 4 keep the lexical form) |
| XQS-29 | ShEx 6 [55] (obs. 43) | `@~` mapped to LanguageStemRange with no exclusions | CONFIRMED-NARROW | unchanged in ED; shexTest v2.1.0 expects LanguageStem | UNIFORM-REPAIR (4 of 4 give LanguageStem) |
| XQS-30 | ShEx 6 [19] (obs. 44) | shapeAtomNoRef unused | KNOWN | shexSpec/spec#30 (open since 2019) | n/a |
| XQS-31 | ShEx 5.6 Import example 1 (obs. 45) | ShExC lacks IMPORT; `foaf:name ;` lacks value expression | CONFIRMED-NARROW (example) | none | n/a |
| XQS-32 | ShEx 5.6 Import examples 2, 4 (obs. 46) | `IMPORT <s2> <s3>`, missing braces, trailing comma, `%@<..>%`, "semAct", "start directive" | CONFIRMED-NARROW (examples) | IMPORT line: shexSpec/spec#41 (closed) | n/a |
| XQS-33 | ShEx 5.10.7 (obs. 47) | ShExJ has `min` and `max` twice | CONFIRMED-NARROW (example) | none | n/a |
| XQS-34 | ShEx 5.5.2 fragments (obs. 48) | "TripleExpression", "shapeExprs" | ALREADY AUDITED (NSHEX-19) | | n/a |
| XQS-35 | ShEx 6 [1] (obs. 49) | two `start` declarations | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED (shex.js error; PyShExC, rudof keep the last) |
| XQS-36 | ShEx App. A ObjectLiteral (obs. 50) | `type` member collides with the type tag | ALREADY AUDITED (NSHEX-19) | also shexSpec/spec#54 (closed, note in ED) | n/a |
| XQS-37 | ShEx App. B (obs. 51) | `BASE <...shex#>` + `<Schema>` resolves to `.../ns/Schema` | CONFIRMED-NARROW (informative) | shexTest doc/ShExR.shex later changed to `BASE <.../shex>` + `<#Schema>` | DIVERGENT-CONSTRUCTED (PyShExC `shex#Schema`; shex.js, rudof `ns/Schema`) |
| XQS-38 | ShEx 6 [69] (obs. 52) | RDF_TYPE returns the rdf namespace IRI | CONFIRMED-NARROW (typo) | unchanged in ED | UNIFORM-REPAIR |
| XQS-39 | ShEx 6 [72] (obs. 53) | REGEXP illustration keeps a UCHAR the rule unescapes | CONFIRMED-NARROW (illustration) | unchanged in ED | UNIFORM-REPAIR |

## Details

### XQS-1: SERVICE in the GroupGraphPattern algorithm
- Source observation: sparql-algebra.md, Observation 32.
- Spec text: "If E is any other form Let A := Transform(E) G := Join(G, A) End / If E is of the form SERVICE [SILENT] IRI {P} Let G := Join(G, Service(IRI, Transform(P), SilentOp))" and, before the loop, "Let SilentOp := boolean, indicating SERVICE error behavior." (Federated Query 3.1, https://www.w3.org/TR/sparql11-federated-query/#defn_evalService; saved `complete/src/fedq.txt` lines 174-207).
- Review: the SERVICE clause was appended after "any other form". A careful reader takes "other" to mean "none of the forms listed", so the double join is not a reading anyone would implement. SilentOp is plainly the SILENT flag of the element. CONFIRMED-NARROW (editorial). Unchanged in the SPARQL 1.2 Federated Query ED (fetched 2026-12-11).
- Lean: `trSeq` handles SERVICE once (modelling choice); no theorem claims a defect.
- Prior knowledge: w3c/sparql-federated-query has three issues, none on this.
- Implementations: not run. A difference would need a remote endpoint that returns duplicate solutions.
- Impact: NOT-TESTED.

### XQS-2: Federated Query example omits a group
- Source observation: sparql-algebra.md, Observation 33.
- Spec text: "... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } }" printed as "Join( Service( <srvc>, BGP( ?s :p2 ?v2 ), false ), BGP( ?s :p3 ?v2 ) )" (3.2.1). Confirmed in the saved text and unchanged in the 1.2 ED. An informative example. CONFIRMED-NARROW; no Part B.

### XQS-3: ListEval note on errors
- Source observation: sparql-algebra.md, Observation 34.
- Spec text: "Note that, although the result of a ListEval can be an error, and errors may be used to group, solutions containing error values are removed at projection time." (18.5.1; saved `src/sec18.txt` line 1254). The 1.2 ED has "... solutions containing error values are removed at the end of evaluating the group and any aggregation functions."
- Review: a solution mapping cannot hold an error (18.1.8), and Extend with an error leaves the variable unbound (18.5). "Removed" can therefore mean the solution or only the binding. An informative note. CONFIRMED-NARROW.
- Minimal input: `sparql/a34_group_by_error_key.rq` (`GROUP BY (?x + 1 AS ?k)` over 1, "a", 2).
- Implementations (`sparql-out/out_*.txt`): Jena 6.3.0, RDF4J 5.3.2, rdflib 7.6.0, Oxigraph 0.5.14 and Comunica 5.5.1 all return 3 rows, one of them with ?k unbound and count 1. The solution is kept.
- Impact: UNIFORM-REPAIR, if "solutions are removed" is taken literally; practice matches the translator's choice.

### XQS-4: zero white space in INSERT DATA
- Source observation: sparql-expressions.md, Observation 20.
- Spec text: "The tokens INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of white space between the words. The single space version is used in the grammar for clarity." (19.8 notes; saved `query.txt` line 5000; the same sentence is in the 1.2 Query ED).
- Review: "any amount" includes zero in ordinary usage, and `INSERTDATA` cannot lex as anything else, so reading it as "one or more" is not forced. Both readings are conformant and they give different results (accept or reject). CONFIRMED-NORMATIVE, low impact.
- Lean: the tokenizer requires one or more WS characters (the translator's choice).
- Minimal input: `sparql/e20_insertdata_nospace.ru`, `e20_deletewhere_nospace.ru`, control `e20_insertdata_ws_ctrl.ru`.
- Implementations:

| Tool | Version | `INSERTDATA {...}` | `DELETEWHERE {...}` | control |
|---|---|---|---|---|
| Jena ARQ | 6.3.0 | accepted | accepted | ok |
| RDF4J | 5.3.2 | accepted | accepted | ok |
| Oxigraph | 0.5.14 | accepted | accepted | ok |
| rdflib | 7.6.0 | ParseException | ParseException | ok |
| Comunica | 5.5.1 | parse error | parse error | ok |

- Field evidence: none found (the w3c/sparql-query tracker dump has no entry).
- Impact: DIVERGENT-CONSTRUCTED. Affects only update strings written without a space; portability between engines.

### XQS-5: implicit timezone in xsd:dateTime comparison
- Source observation: sparql-expressions.md, Observation 21.
- Spec text: "A = B | xsd:dateTime | xsd:dateTime | op:dateTime-equal(A, B)" (17.3). F&O defines these operators with an implementation-dependent implicit timezone, while the XSD order is partial.
- Review: the gap is real and normative, and it has been reported: https://github.com/w3c/sparql-query/issues/116 "Implicit timezone in comparison and sorting" (open), from #86. KNOWN, not fixed.
- Lean: `dtCompareImplicit` takes the implicit timezone as an argument; this expresses the gap faithfully.
- Minimal input: `sparql/e21_datetime_implicit_tz.rq` (no-timezone 00:00 against 00:00Z, 05:00Z, 2 days later, and 19:00Z of the day before), `e21_datetime_orderby.rq`.
- Implementations:

| Tool | `=` same clock | `<` 5 h later | `<` 2 days later | `>` 5 h earlier | ORDER BY |
|---|---|---|---|---|---|
| Jena 6.3.0 | error | error | true | error | no-tz in the middle |
| RDF4J 5.3.2 | the whole query fails ("Indeterminate result for date/time comparison") | | | | no-tz in the middle |
| Oxigraph 0.5.14 | false | error | true | error | no-tz in the middle |
| rdflib 7.6.0 | false | true | true | false | no-tz first |
| Comunica 5.5.1 | false | true | true | true | no-tz in the middle |

- Field evidence: the issue thread above.
- Impact: DIVERGENT-CONSTRUCTED. Affects data that mixes timestamps with and without a timezone; FILTERs give different answers per engine.

### XQS-6: comments between the words of INSERT DATA
- Source observation: sparql-expressions.md, Observation 22.
- Spec text: "Comments are treated as white space." (19.4) together with the note quoted in XQS-4.
- Review: 19.4 makes a comment white space, and the note allows white space between the words. The translator's restriction (comments only between tokens) is not in the text. REFUTED.
- Minimal input: `sparql/e22_insertdata_comment.ru`, `e22_deletewhere_comment.ru`. All five engines accept both (`sparql-out/`).
- Impact: NO-EFFECT. The translator's model is stricter than both the text and practice.

### XQS-7: Update Example 10
- Source observation: sparql-update.md, OBS-11.
- Spec text: "WHERE { ?book dc:date ?date ; dc:type dcmitype:PhysicalObject ." while the data before has "<http://example/book1> a dcmitype:PhysicalObject ." (3.1.3, https://www.w3.org/TR/sparql11-update/; live text checked 2026-12-11, identical).
- Review: confirmed. Not in the errata. The SPARQL 1.2 Update ED (https://w3c.github.io/sparql-update/spec/) now writes `a dcmitype:PhysicalObject` in the pattern, so it is fixed there. CONFIRMED-NARROW (informative example).

### XQS-8: blank node syntax in DELETE
- Source observation: sparql-update.md, OBS-12. The same question as sparql-expressions Observation 15, audited as NSQ-46 (CONFIRMED-NARROW, NO-EFFECT). ALREADY AUDITED.

### XQS-9: RIF-in-RDF query prefix
- Source observation: sparql-entailment.md, O19.
- Spec text: "PREFIX rif: <http://www.example.org/> SELECT DISTINCT ?N WHERE { GRAPH <r1> { [ rif:varname ?N ] } }" after the encoding "@prefix : <http://www.w3.org/2007/rif#> ... :varname" (8.4.2.2, informative; saved text lines 1470-1523).
- Review: confirmed. Read literally, the answer is empty. `<r1>` is also relative while the graph is named `<http://example.org/r1>`. CONFIRMED-NARROW (informative example); no Part B.

### XQS-10: higher-order query shorthand
- Source observation: sparql-entailment.md, O20.
- Spec text: 7.4 (informative) "one can use the BGP ?x rdfs:subClassOf ?y to query for pairs of sub and superclasses". Appendix B: "Variables that are not declared as being of some type occur either only in individual positions or only in ..." (saved text lines 1769-1770).
- Review: under the normative CP 4 the bare BGP cannot be parsed, so the typing triples are needed. An informative shorthand with a clear intent. CONFIRMED-NARROW.
- Implementations: not run. No OWL Direct Semantics SPARQL engine was installed for this group, and the earlier audit's OWL tools do not parse BGPs with variables.
- Impact: NOT-TESTED.

### XQS-11 and XQS-12: new claims on Entailment O10 and O12
- O10 (NSUE-20, typo `owl:ontology`): the new claim is that the graph then has no ontology header, so O(G) is undefined. OWL 2 Mapping 3.1.2: "It MUST be possible to match exactly one such pattern to G in exactly one way" (saved `owl2-mapping-to-rdf.txt` line 779). The claim is correct for the normative canonical parsing process. No new defect.
- O12 (NSUE-22): the new claim is "`ex10_zeroOrMore` has 8 rows". Minimal input `sparql/ent_o12_zero_or_more.{ttl,rq}`. Jena, RDF4J, rdflib, Oxigraph and Comunica all return the same 8 rows, including (ex:p2, ex:p2) and (ex:p3, ex:p3); the printed table has 6. Confirmed.

### XQS-13: sh:uniqueLang and the case of language tags
- Source observation: shacl.md, O20.
- Spec text: "for each non-empty language tag that is used by at least two value nodes, there is a validation result" (4.4.5, https://www.w3.org/TR/shacl/#UniqueLangConstraintComponent). The wording is unchanged in the SHACL 1.2 Core ED.
- Review: RDF 1.1 Concepts compares the tags of literals character by character for term equality, but also says "The value space of language tags is always in lower case". Both readings have support. CONFIRMED-NARROW.
- Minimal input: `shacl/o20-uniquelang-{shapes,data}.ttl` (ex:a has "colour"@en-GB and "color"@EN-gb; control ex:b has two @en values).
- Implementations (`shacl/o20-out.txt`): pySHACL 0.40.2, Jena SHACL 6.3.0, TopBraid SHACL 1.5.0, Corese 4.6.2 and rdf-validate-shacl 0.7.0 all report ex:a and ex:b. All treat the two tags as the same.
- Impact: UNIFORM-REPAIR. Practice is case-insensitive, unlike the translator's character-by-character choice.

### XQS-14: plain-string messages and "same language tag"
- Source observation: shacl.md, O21.
- Spec text: "A shape should not have more than one value for sh:message with the same language tag." (2.1.5).
- Review: the question is real for 1.1. The SHACL 1.2 Core ED (https://w3c.github.io/data-shapes/shacl12-core/, fetched 2026-12-11) now reads "A subject should neither have more than one value for sh:message with the same language tag, nor multiple values with datatype xsd:string". That is the opposite of the translator's choice ("only non-empty tags count"). CONFIRMED-NARROW, resolved in the 1.2 draft.
- Impact: n/a (a SHOULD; no validator checks it).

### XQS-15: Appendix C stricter than Appendix B on ill-typed integers
- Source observation: shacl.md, O22.
- Spec text: Appendix C: "If differences are found between the constraints expressed here and elsewhere in this specification, that indicates an error in the following shapes graph". The syntax rules say "literals with datatype xsd:integer". SHACL-SHACL uses `sh:datatype xsd:integer`, which by 4.1.2 rejects ill-typed literals.
- Review: confirmed. By the appendix's own precedence rule, the stricter (and more sensible) check is the one "in error". This is the other side of NSH-18. CONFIRMED-NARROW.
- Minimal input: `shacl/o22-illtyped-int-shapes.ttl` (only `sh:minCount "abc"^^xsd:integer`), control `o22-control-shapes.ttl`, run as data against the Appendix C shapes graph.
- Implementations (`shacl/o22-shsh-out.txt`): pySHACL 0.40.2, Jena SHACL 6.3.0, TopBraid 1.5.0 and rdf-validate-shacl 0.7.0 all report a sh:DatatypeConstraintComponent violation for the ill-typed literal and conform on the control.
- Impact: UNIFORM-REPAIR. Practice treats the ill-typed value as ill-formed, against the literal precedence rule.

### XQS-16 to XQS-39: ShExC grammar and ShEx examples

Common facts:
- Spec: ShEx 2.1, section 6 and the appendices (https://shex.io/shex-semantics/; the live page fetched 2026-12-11 is byte-identical to the saved `src/shex-semantics.html`).
- Editor's draft: shexSpec/spec at d93cf41 (the 2.2 ED).
- Suite: shexTest at the v2.1.0 tag (downloaded) and at main fb80b65.
- Probes: `shexc/*.shex`. Raw parses: `shexc/raw/` (shex.js 1.0.0-alpha.33, PyShExC 0.10.3.post1, rudof 0.3.45, shex-s 0.2.33, which shows acceptance only). Validation: `shexc-validate/`.
- Lean read: `p9_ref_decl`, `p18_atoms`, `p44_nested_wrap`, `p49_printed_rejects_example3`, `p55_at_tilde`, `t98`. Each states the claimed behaviour of the translator's parser faithfully. The others were not inspected.

**XQS-16 (obs. 30).** Terminals overlap (`{` CODE / REPEAT_RANGE / shape, `@` ATPNAME / LANGTAG, `.5`) and section 6 gives no rule for choosing between them. SPARQL 19.8, from which most productions come, states longest match. CONFIRMED-NARROW. Probe `30-number-dot.shex` (`[ .5 ]`): shex.js, PyShExC and rudof give the literal ".5"^^xsd:decimal, and shex-s accepts. NO-EFFECT.

**XQS-17 (obs. 31).** Keyword case is not stated. shexTest writes `minlength` in lower case (for example `schemas/1val1vExprRefAND3.shex`) and has the negative test `capitol-A` for `A`. Probe `31-lowercase-keywords.shex`: all four accept lower-case `prefix`, `iri`, `minlength`. CONFIRMED-NARROW; NO-EFFECT.

**XQS-18 (obs. 32).** Spec: `[98] "/*" ([^*] | '*' ([^/] | '\\/'))* "*/"`. Under this rule `/* a **/` never closes: the first `*` must pair with the second, and no `*/` follows. A slip, since C-style comments are clearly intended; unchanged in the ED. CONFIRMED-NARROW. Probe `32-comment-double-star.shex`: shex.js (parse error), PyShExC and shex-s ("extraneous input '/* a **/'") follow the printed terminal; rudof accepts. DIVERGENT-CONSTRUCTED. Banner comments such as `/*****/` are therefore not portable.

**XQS-19 (obs. 33).** Spec: `[77] PN_LOCAL ::= (PN_CHARS_U | ":" | [0-9] | PLX) (PN_CHARS | "." | ":" | PLX)*`, which allows a final ".", unlike Turtle. The ED has the Turtle form `((PN_CHARS | "." | ":" | PLX)* (PN_CHARS | ":" | PLX))?`. The "[rfc7159]" citation in the PNAME_LN returns clause is kept in the ED. CONFIRMED-NARROW. Probe `33-pnlocal-trailing-dot.shex` (`[ex:a.]`): rudof follows the printed 2.1 terminal (value `ex:a.`); shex.js, PyShExC and shex-s reject the schema. DIVERGENT-CONSTRUCTED.

**XQS-20 (obs. 34).** Spec: `'\\' [nrt\\|.?*+(){}$-\[\]^/]`. In the XML EBNF notation the document names, `$-\[` is a range and would admit `\A`..`\Z` and `\0`..`\9`. The shexTest negative syntax test `1literalPattern_with_ECHAR_escape_1` (`/\1/`, present in v2.1.0) shows the list reading is intended. CONFIRMED-NARROW. Probes `34-regex-backslash-S.shex`, `34-regex-backslash-d.shex`: all four reject `/^\S+$/` (the list reading). They also reject `/^\d+$/`, which no reading allows. UNIFORM-REPAIR. Aside, not a claim of the observation: ShExC patterns cannot use `\d`, `\s`, `\w` or their capitals at all.

**XQS-21 (obs. 35).** Spec: [67] allows `"\\" [%\\]`, but the returns clause says only that "the numeric escape sequences [are] unescaped, to form the unicode string of the IRI" (also wrong: CODE is not an IRI). shexSpec/spec#27 (open, 2018) reports the returns clause as unclear. shexTest `1dotCodeWithEscapes1` expects `\%` → `%` and `\\` → `\`. CONFIRMED-NARROW. Probe `35-code-escapes.shex`: shex.js and PyShExC give `" x%y\\z "` (JSON); shex-s accepts; rudof stops at the unregistered semantic action. UNIFORM-REPAIR.

**XQS-22 (obs. 36).**
- Spec: "[9] shapeExprDecl ::= shapeExprLabel (shapeExpression | "EXTERNAL") ... otherwise shapeExprDecl returns shapeExpression". 2.1 ShExJ puts the label in the `id` of the shape expression, and a shapeExprRef is a bare string with no `id`.
- Review: `ex:S @ex:T` is grammatical, yet no conformant 2.1 ShExJ result keeps the label. The 2.2 ED fixes this with ShapeDecl ("otherwise shapeExprDecl returns a ShapeDecl object whose shapeExpr is a shapeExpression"; changelog "Removed IDs from shapeExprs and created a ShapeDecl"). No issue found. CONFIRMED-NORMATIVE.
- Probe `36-bare-ref-decl.shex`: shex.js and rudof give `{"type":"ShapeDecl","id":"ex:S","shapeExpr":"ex:T"}`. PyShExC (2.1 ShExJ) puts the bare string "ex:T" into `shapes`, so ex:S is lost.
- Validation `shexc-validate/36-bare-ref-decl` (ex:n has ex:p): shex.js, rudof and shex-s pass. PyShEx 0.9.0 and PyShEx head fail with "Shape: http://ex.example/#S not found in Schema".
- Impact: DIVERGENT-CONSTRUCTED.

**XQS-23 (obs. 37).** Spec: "the result is a ShapeAnd object with shapeExprs containing the list of nc and a shapeOrRef", for both orders. ShapeAnd is commutative for validation, so the ambiguity alone is minor. CONFIRMED-NARROW. Probe `37-ref-then-nc.shex` (`ex:S @ex:T IRI`, derivable by [18] `shapeOrRef nonLitNodeConstraint?`): shex.js rejects it (parse error), a shex.js deviation from [18]. PyShExC gives [nc, ref] and rudof gives [ref, nc]; shex-s accepts. The control `IRI @ex:T` is uniform. DIVERGENT-CONSTRUCTED (structural, plus one parser rejects).

**XQS-24 (obs. 38).**
- Spec: "[44] bracketedTripleExpr ::= '(' tripleExpression ')' cardinality? annotation* semanticActions". No returns clause follows, and [43] `('$' tripleExprLabel)?` on it has none either.
- Review: the mapping of a normative production is missing. The suite (`open3Eachdotclosecard23Annot3Code2`) shows the intent when the inner expression has no cardinality (merge into the EachOf). Nothing covers an inner expression that already has one. CONFIRMED-NORMATIVE.
- Lean: `p44_nested_wrap` wraps in a one-element EachOf (min 2), the same as shex.js, and records that the result violates the `{2,}` arity.
- Probes `38-bracket-*.shex`:
  - `(ex:p .)?`, `$ex:L (ex:p . ; ex:q .)` and `((ex:p . ; ex:q .){2})?` parse uniformly. The last one loses `{2}` in all three JSON parsers.
  - `(ex:p . {2})?`: shex.js gives EachOf[TC{2,2}]{0,1}; PyShExC and rudof give TC{0,1}, dropping `{2}`.
- Validation (`shexc-validate/38-card-on-card`):

| Tool | ex:n2 (2 values) | ex:n1 (1 value) | ex:n0 (none) |
|---|---|---|---|
| shex.js 1.0.0-alpha.33 | pass | fail | pass |
| PyShEx 0.9.0 / head | fail | pass | pass |
| rudof 0.3.45 | fail | pass | pass |
| shex-s 0.2.33 | fail ("# of values for ex:p=2 doesn't match ?") | pass | pass |

- Field evidence: none found (shexSpec/spec, shexSpec/grammar and shex.js trackers listed).
- Impact: DIVERGENT-CONSTRUCTED. The intended meaning ("zero or two") is what shex.js gives; the other three silently change the constraint.

**XQS-25 (obs. 39).**
- Spec: "[49] valueSetValue ::= iriRange | literalRange | languageRange | exclusion+", "[50] exclusion ::= '.' '-' (iri | literal | LANGTAG) '~'?", "[51] iriRange ::= iri ('~' exclusion*)?", with prose about iriExclusion.
- Review: confirmed. `[ . - <a>~ - <b>~ ]` (Values Constraint example 3) and `<mailto:sales->~ - <...>~` (example 2) are not derivable. Reported as https://github.com/shexSpec/spec/issues/42 (open, Aug 2021). The printed [50] came from the "fix" of https://github.com/shexSpec/spec/issues/35 (closed 2020). The 2.2 ED restructures [49]-[56] (changelog: "Fixed typos in JSG for {Iri,Literal,Language}StemRange and associated ShExC grammar"), but its prose still speaks of "~" matching with no exclusion. KNOWN, partly fixed in the ED.
- Probes `39-*.shex`: all four parsers accept both example forms with identical ShExJ. They also accept the printed form `[ . - <a> . - <b> ]`, as two separate wildcard ranges. shexTest uses the example form (`1val1dotMinusiri3.shex`).
- Impact: UNIFORM-REPAIR.

**XQS-26 (obs. 40).** Spec: "[20t] <DECIMAL> ... returns: literal ... a datatype of xsd:double" (unchanged in the ED). shexTest v2.1.0 `1val1DECIMAL.json` expects xsd:decimal. Probe `40-decimal.shex`: all give xsd:decimal. CONFIRMED-NARROW (typo); UNIFORM-REPAIR.

**XQS-27 (obs. 41).** Only "In ShExJ, "*" is represented as -1" is stated. Probe `41-card-opt.shex`: all give `?` → min 0 max 1 and `{2,*}` → 2, -1. (The translator emits only `min: 0` for `?`; with the default max 1 this is equivalent.) CONFIRMED-NARROW; NO-EFFECT.

**XQS-28 (obs. 42).** ShExJ stems are STRING, but [53]/[54]/[50] admit any literal. Probes `42-*.shex` (`["ab"^^ex:dt~]`, `[1~]`): all four accept and produce LiteralStem with the lexical form, discarding the datatype. The translator rejects these. CONFIRMED-NARROW; UNIFORM-REPAIR.

**XQS-29 (obs. 43).**
- Spec: "If '@' '~' matched with no languageExclusion, languageRange returns a LanguageStemRange object with an empty stem: LanguageStemRange { stem: "" }". This has no `exclusions`, which Appendix A requires (`exclusions:[... +]`); unchanged in the ED.
- shexTest v2.1.0 `1val1emptylanguageStem.json` expects `{"type":"LanguageStem","stem":""}`.
- Probe `43-at-tilde.shex`: all four give LanguageStem. With exclusions (`43-at-tilde-excl.shex`), all give LanguageStemRange as stated.
- CONFIRMED-NARROW; UNIFORM-REPAIR. The Lean `p55_at_tilde` follows the text, so the model differs from practice here.

**XQS-30 (obs. 44).** Reported as https://github.com/shexSpec/spec/issues/30 (open since 2019). KNOWN; n/a.

**XQS-31 to XQS-33 (obs. 45-47).** Checked in the saved text (lines 1095-1300, 2790-2800): Import example 1's ShExC lacks IMPORT and `foaf:name ;` has no value. Example 2 has `IMPORT <s2> <s3>`, unclosed braces and a trailing comma. Example 4 has `%@<...>%` and "semAct"; the "start directive" sentence is at line 1304. 5.10.7 has `min`/`max` twice. The IMPORT line was reported as https://github.com/shexSpec/spec/issues/41 (closed). CONFIRMED-NARROW (examples); n/a.

**XQS-34, XQS-36 (obs. 48, 50).** Both are listed in Observation 19 and audited as NSHEX-19. Obs. 50 was also raised as https://github.com/shexSpec/spec/issues/54 (closed; a note was added to the ED). ALREADY AUDITED.

**XQS-35 (obs. 49).** [1] admits `start` as a statement any number of times, while Schema has one `start`; nothing says what two mean. CONFIRMED-NARROW. Probe `49-two-starts.shex`: shex.js "Parse error: start already defined"; PyShExC and rudof keep the last (`"start": "ex:T"`); shex-s accepts. DIVERGENT-CONSTRUCTED.

**XQS-37 (obs. 51).**
- Spec: Appendix B (informative) "BASE <http://www.w3.org/ns/shex#> start=@<Schema>". Under RFC 3986 this resolves to `http://www.w3.org/ns/Schema`.
- shexTest v2.1.0 `doc/ShExR.json` nevertheless lists `http://www.w3.org/ns/shex#Schema`. The current shexTest `doc/ShExR.shex` was changed to `BASE <http://www.w3.org/ns/shex>` and `<#Schema>`, which silently fixes it.
- CONFIRMED-NARROW.
- Probe `51-base-hash.shex`: PyShExC gives `http://www.w3.org/ns/shex#Schema` (concatenation); shex.js and rudof give `http://www.w3.org/ns/Schema`. DIVERGENT-CONSTRUCTED.

**XQS-38 (obs. 52).** Spec: "[69] <RDF_TYPE> ::= "a" returns: IRI The iri http://www.w3.org/1999/02/22-rdf-syntax-ns# is returned." (unchanged in the ED). Probe `52-rdf-type.shex`: all give `...#type`. CONFIRMED-NARROW (typo); UNIFORM-REPAIR.

**XQS-39 (obs. 53).** Spec: [72] "unescaping ... the numeric escape sequences matched by UCHAR ... e.g. ^\/\t\\\U0001D4B8$ would become ^/\t\\\U0001D4B8$" (unchanged in the ED). String Facets example 3's ShExJ has the character itself. Probe `53-regex-uchar.shex`: shex.js, PyShExC and rudof give `^/\t\\` followed by U+1D4B8. CONFIRMED-NARROW (illustration); UNIFORM-REPAIR.

## Tools and versions

- shex.js: @shexjs/cli 1.0.0-alpha.33 (`shex-to-json`, `shex-validate`), node v20.19.2.
- PyShExC 0.10.3.post1, PyShEx 0.9.0 (PyPI) and PyShEx git 1a28604, rdflib 7.6.0, Python 3.12.
- rudof 0.3.45, Linux binary.
- shex-s: es.weso shexs_3 0.2.33, OpenJDK 21.0.11, `-Xmx1g`.
- shexTest v2.1.0 (tag tarball) and fb80b65; shexSpec/spec d93cf41.
- Apache Jena ARQ 6.3.0, Eclipse RDF4J 5.3.2 (MemoryStore), rdflib 7.6.0, pyoxigraph 0.5.14, Comunica @comunica/query-sparql-rdfjs-lite 5.5.1 on node v22.24.0. These are the runners of the earlier sparql-query audit.
- pySHACL 0.40.2, Jena SHACL 6.3.0, TopBraid SHACL 1.5.0, Corese 4.6.2, rdf-validate-shacl 0.7.0. These were installed by the earlier SHACL audit.
- Trackers listed with `gh issue list` (read-only): w3c/sparql-federated-query, w3c/sparql-update, w3c/sparql-entailment, w3c/data-shapes, shexSpec/spec, shexSpec/grammar, shexSpec/shex.js. The earlier dump of w3c/sparql-query was searched for "timezone" and "white space".
- Exact commands: `semweb_ext/newdefects/ext-query-shapes/COMMANDS.md`.

## Not done

- RDF4J SHACL and Jena ShEx were not run. No installed RDF4J SHACL driver or Jena ShEx entry point exists in the earlier audits' directories, and building one was out of budget. shex-s could not print ShExJ (its `schema --method json` prints only labels), so it shows only acceptance or rejection.
- XQS-1: SERVICE needs a live endpoint with duplicate solutions; not set up.
- XQS-10: no OWL Direct Semantics SPARQL engine was available.
- XQS-16: only one tokenization overlap (`.5`) was probed.
- Issue trackers of PyShEx, rudof and shex-s were not searched for XQS-18, XQS-19, XQS-24 and XQS-35. Mailing-list archives (public-shex, public-rdf-dawg-comments, public-data-shapes-wg) were not searched beyond the threads linked from the issues cited.
- The SPARQL 1.2 Entailment ED was not compared for XQS-9 and XQS-10.
- No Lean file was compiled. For the SPARQL and SHACL items, only the names cited in the coverage files were taken at their word.
