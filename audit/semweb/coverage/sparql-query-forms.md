# SPARQL 1.1 Query Language, sections 1-14 and 19: Lean translation coverage

## Documents

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013,
  https://www.w3.org/TR/sparql11-query/ (fetched to the scratch area as `sparql11-query.html`).
- Errata for SPARQL 1.1 (https://www.w3.org/2013/sparql-errata), consulted for query-3, query-4,
  query-15, query-17, query-18, query-21 and editorial-query-4.
- Used through parameters or as background only: RFC 3986 section 5.2 (implemented: reference
  resolution, validated against the section 5.4 examples), RFC 3987 (parameter), XPath F&O
  `fn:matches` (parameter), SPARQL 1.1 Federated Query (parameter), Turtle (only the subset
  needed to read the example data).
- W3C SPARQL 1.1 test suite, github.com/w3c/rdf-tests, `sparql/sparql11/syntax-update-1/`
  (all 54 tests and the manifest) and `sparql/sparql11/syntax-query/syntax-BINDscope1-8.rq`
  (completion pass; local copy of the earlier audit, copied to the scratch area
  `full/sparql-query-forms/complete/tests/`).

Scope: sections 1 to 14 and the parts of section 19 that `sparql-expressions.md` lists as
omitted or simplified (19.1-19.4, 19.5, 19.6, 19.7, 19.8 notes and tokenization). Sections
15-18 are translated by the sibling modules SparqlAlgebra and SparqlExpressions; this module
does not import them and defines locally, in simpler form, the part of section 18 (translation
and evaluation) and section 17 (operators and functions) that the worked examples need.

## Summary

- Items: 112 (full 95, simplified 6, parameter 9, omitted 2). Before the completion pass:
  107 (full 83, simplified 11, parameter 8, omitted 5).
- Lean: 16 files, 7,771 lines (`Owl2Verify/SemWeb/Full/SparqlQueryForms.lean` and
  `Owl2Verify/SemWeb/Full/SparqlQueryForms/*.lean`); before: 13 files, 6,305 lines.
- Checks: 331 `example`s and 5 theorems (19.8 note 4), every one proved by `decide +kernel`
  (kernel evaluation of the executable parser, evaluator and grammar analysis); before: 247
  examples, no theorems.
- Every worked example of sections 2 to 14 that has data, query and printed result is run from
  the printed strings and matches the printed table, with three exceptions recorded under
  Observations (2.2 printed subsets, 8.3.3 MINUS prefix, 9.4 trailing dot), each of which is
  checked as it stands.
- Most important limits:
  1. The evaluator is a local, executable reading of section 18 sufficient for the examples,
     not the sibling SparqlAlgebra module; it is fuel-bounded (translation and evaluation fuel
     1000, arbitrary-length path fuel 64) and no theorem relates it to the declarative
     definitions. Only the functions and operators used by the examples are implemented
     (section 17 is simplified).
  2. External specifications are parameters: REGEX (a toy instance with literal patterns, '^'
     and flag "i" is used in the examples), RFC 3987 IRI syntax, retrieval of graphs for FROM /
     FROM NAMED, the protocol dataset, SERVICE and DESCRIBE.
  3. Update requests are parsed (UpdateUnit, with the 19.6 and note 8-10 restrictions), but
     only their syntax: what update operations do is SPARQL 1.1 Update, another document.
     The LL(1) check of 19.8 note 4 is kernel-checked against fixpoint tables; that this
     implies the claim for the true FIRST/FOLLOW sets is an argument, not a Lean proof.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2.1 | Namespace prefixes assumed by examples | `conventionPrefixes` | full | rdf, rdfs, xsd, fn, sfn |
| 1.2.2 | Data shown in Turtle | `readData`, `pDataStatements` | simplified | Turtle subset: @prefix, triples, `;` `,`, `a`, literals, `_:` labels, `[]`; no @base, no collections in data; stays simplified: Turtle is another specification; this is only the example data reader |
| 1.2.3 | Result tables; unbound cells | `ResultTable`, `rowMu`, `ResultTable.mus` | full | |
| 1.2.4 | IRI, literal, blank node, RDF term, simple literal | `IRI`, `Literal`, `Literal.WF`, `Term`, `Term.isSimple` | full | IRIs as character lists; absoluteness via `isAbsoluteIRI` |
| 2.1-2.6 | Simple query examples | `ExamplesSimple` | full | all printed results reproduced |
| 2.4 | Blank node labels in results are arbitrary; distinct per solution | `musEqUpTo`, `permB` | full | results compared up to blank node renaming |
| 2.6 | CONSTRUCT result graph | `runQuery` (construct), `Graph.isoBy` | full | compared up to isomorphism |
| 3.1 | REGEX restricts strings; "i" flag; only string literals; str() | `Params.regex`, `toyRegex`, `callBuiltin` | parameter | XPath regular expressions delegated; toy instance for examples |
| 3.2 | Numeric comparison filter | `evalE`, `numOf`, `Q` | full | exact rationals for integer/decimal |
| 3.3 | Other term constraints (pointer to 17) | - | omitted | defined in section 17 (SparqlExpressions); no normative content of its own here |
| 4.1.1 | IRI syntax; excluded characters `<>"{}|^\`\\` and space | `notIRIChars`, `isSparqlIRIChars`, `recIRIREF` | full | |
| 4.1.1.1 | Prefixed names; empty prefix/local part; leading digits; `\` escapes in local names | `recPNAME_LN`, `pnameParts`, `unescapeLocal`, `Prologue.expandIri` | full | |
| 4.1.1.1 | Undeclared prefix is an error | `Prologue.expandIri` | full | |
| 4.1.1.2 | Relative IRIs resolved by RFC 3986 5.2 basic algorithm | `resolveRef`, `removeDotSegments`, `mergePaths` | full | validated on RFC 3986 5.4 examples (26) |
| 4.1.1.2 | Base IRI: BASE, encapsulating entity, retrieval URI, default | `determineBase`, `parseQueryWith`, `parseUpdateWith` | parameter | the three external sources are arguments (completion pass: was "simplified"; nothing else is simplified); no normalisation beyond 5.2, as the text requires |
| 4.1.1.2 | Successive BASE declarations resolve against the previous base | `Prologue.addBase` | full | |
| 4.1.2 | Literal syntax: quotes, long strings, @lang, ^^datatype | `recShortString`, `recLongString`, `pRDFLiteralRest` | full | |
| 4.1.2 | Numeric and boolean abbreviations (integer, decimal, double, true/false) | `numLiteral`, `TermS.expand` | full | lexical form kept as written |
| 4.1.3 | Variables `?x` and `$x` identical | `recVAR1`, `recVAR2`, `pVar` | full | |
| 4.1.4 | Blank nodes `_:label`, `[]`, `[ p o ]` | `queryBNodes`, `expandNode` | full | labels ".l…", allocated ".b…" |
| 4.1.4 | Same label not in two BGPs | `bnodeLabelsOK` | full | follows the Recommendation text, not erratum query-17 |
| 4.1.4 | `[ :p "v" ] :q "w"` and other expansions | `expandNode`, `expandPL` | full | checked against the printed expansions up to renaming |
| 4.2 | Triple patterns; three forms of the same query | `ExamplesSyntax` | full | same algebra |
| 4.2.1 | Predicate-object lists `;` | `expandPL`, `pPropertyListTail` | full | |
| 4.2.2 | Object lists `,` | `expandObjs`, `pObjectList` | full | |
| 4.2.3 | Collections, nested collections, `()` = rdf:nil | `expandColl` | full | allocation order matches printed b0..b4 |
| 4.2.4 | `a` = rdf:type, case-sensitive | `recKeyword`, `PathS.a` | full | |
| 5 | Query pattern = outer GroupGraphPattern ([17] WhereClause, WHERE optional) | `pQuery`, `pGroupGraphPattern` | full | |
| 5.1 | BGP: triples with optional filters; other patterns end it | `groupBGPs`, `mergeTriples` | full | |
| 5.1.1 | Blank node labels scoped to a BGP; one BGP per label | `bnodeLabelsOK` | full | |
| 5.1.2 | Extension to entailment regimes | - | omitted | simple entailment only; regimes are another document |
| 5.2 | Group graph patterns; same solutions with two groups | `trGGP`, `trEls` | full | |
| 5.2.1 | `{}` matches with one empty solution | `Alg.Z`, `evalA` | full | |
| 5.2.2 | Filter scope is the whole group | `trGGP` (filter collection) | full | three forms give the same algebra |
| 5.2.3 | Group structure examples | `groupBGPs` | full | |
| 6 | OPTIONAL: extend or leave unchanged | `Alg.leftJoin`, `evalA` | full | |
| 6.1 | `{ OPTIONAL {p} }` = `{ {} OPTIONAL {p} }`; left-associativity | `trEls` | full | checked on algebra |
| 6.2 | FILTER inside OPTIONAL | `trEls` (LeftJoin condition) | full | |
| 6.3 | Multiple OPTIONALs | `trEls` | full | |
| 7 | UNION: all alternatives | `trUnion`, `opUnion` | full | three examples |
| 8.1 | FILTER EXISTS / NOT EXISTS, no new bindings | `Expr.exists`, `substA`, `evalE` | full | substitution semantics of 18.6 (known issue SPARQLQUERY-6) |
| 8.2 | MINUS | `opMinus` | full | |
| 8.3 | NOT EXISTS vs MINUS differences (3 examples) | `ExamplesPatterns` | full | see Observations for 8.3.3 |
| 9.1 | Path syntax forms, NPS forms, `!iri` short for `!(iri)` | `PathS`, `pPath*`, `pNPSItems` | full | |
| 9.1 | Precedence and left-to-right grouping | `pPath`, `pPathSequence`, `pPathEltOrInverse` | full | |
| 9.1 | Order in NPS not significant | `trPath` | full | |
| 9.2 | Example paths (alternatives, sequences, inverse, `+`, `*`, NPS, collections) | `trPP`, `evalPath` | full | equivalences checked on test data (the document gives none) |
| 9.3 | Paths may produce duplicates; hidden intermediate variables | `trPP`, `freshVar` | full | printed results reproduced |
| 9.4 | Arbitrary length paths: no duplicates, cycles terminate | `alp`, `evalPath`, `PathA.weight` | full | fuel computed from the data: ALP |nodes(G)|+2, path recursion `weight p + 1` (completion pass; was a constant 64); sufficiency argued in the doc comments, not proved |
| 10 | Error in assignment leaves variable unbound | `evalA` (`extend`) | full | |
| 10.1 | BIND ends the BGP; result; equivalent query | `trEls`, `mergeTriples` | full | same algebra |
| 10.1 | BIND variable not used before in group | `bindOK_10_1`, `bindOK_18_2_1`, `bindOK_19_8` | full | three formulations differ (Observations) |
| 10.2 | VALUES joined with the pattern | `Alg.table`, `trElem` | full | |
| 10.2.1 | VALUES syntax, UNDEF, single-variable form | `pDataBlock`, `pDataRows` | full | |
| 10.2.2 | VALUES in pattern and trailing VALUES | `trSel` | full | |
| 11 | Aggregates COUNT, SUM, MIN, MAX, AVG, GROUP_CONCAT, SAMPLE | `applySetFn`, `setSum` … | simplified | only the value types used in examples (numbers, strings, IRIs); MIN/MAX use the local order; stays simplified: the value types follow the section 17 fragment (no xsd:float/double arithmetic in core Lean without a floating-point model) |
| 11 | Aggregates must be aliased | grammar (`pSelectItems`) | full | |
| 11 | AS variable of aggregate not used in other aggregate projection or WHERE | `aggAliasOK` | full | |
| 11.1 | GROUP BY / HAVING example | `trSel`, `groupBy` | full | 21 |
| 11.2 | Implicit single group | `trSel` | full | over empty input: known issue SPARQLQUERY-8, errata query-21 not applied |
| 11.2 | `GROUP BY (e AS v)` ≡ `{ … BIND(e AS v) } GROUP BY v` | `trSel` | full | implemented by this equivalence |
| 11.3 | HAVING | `trSel` | full | test data |
| 11.4 | Projection restrictions | `aggProjectionOK` | full | the three printed cases |
| 11.4 | SAMPLE for non-grouped variables | `setSample` | full | |
| 11.5 | Errors inside aggregates | `evalA` (`groupAgg`), `extend` | full | printed row reproduced |
| 12 | Subqueries evaluated first; only projected variables visible | `GGP.sub`, `scopeGGP`, `trGGP` | full | |
| 13 | Dataset: default graph and named graphs; active graph | `Dataset`, `Dataset.WF`, `evalA` | full | |
| 13.1 | Example datasets; RDF merge with blank nodes apart | `Graph.mergeAll`, `Graph.isoBy` | full | Example 2 mismatch in Observations |
| 13.2 | FROM / FROM NAMED replace the service dataset | `queryDataset`, `Params.serviceDataset` | full | |
| 13.2 | Graphs obtained from the resources the IRIs identify | `Params.retrieve` | parameter | failure to obtain a graph is an error (unspecified) |
| 13.2 | Protocol dataset overrides the query | `Params.protocolDataset` | parameter | |
| 13.2 | Service may refuse a dataset description | `Params.accepts` | parameter | |
| 13.2 | Default graph = merge of FROM graphs; empty when only FROM NAMED | `datasetOfDescription` | full | |
| 13.2.2 | Same IRI in two FROM NAMED gives one named graph | `datasetOfDescription` | full | |
| 13.2.3 | No assumption on retrieval count / blank node identity | `Params.retrieve` | simplified | retrieval is a function, so it is deterministic per IRI; stays simplified: modelling "no assumptions" needs a nondeterministic retrieval, which the evaluator does not have |
| 13.3 | GRAPH IRI / GRAPH ?var | `evalA` (`graph`) | full | 4 examples |
| 14 | SERVICE syntax | `pGraphPatternNotTriples`, `Elem.service` | full | |
| 14 | SERVICE evaluation | `Params.service` | parameter | defined by Federated Query; SILENT failure gives one empty solution |
| 16.4 | DESCRIBE result (used by the query form) | `Params.describe` | parameter | out of scope, needed to run all forms |
| 17 | Operators and functions used by examples | `callBuiltin`, `evalE`, `arith`, `termLt` | simplified | STR, LANG, DATATYPE, isX, STRLEN, UCASE/LCASE, CONTAINS etc., CONCAT, REGEX, BOUND, IF, COALESCE, IN; no numeric/date/hash functions; stays simplified: section 17 is SparqlExpressions (not importable here) and needs XPath F&O, floating point, dates and hash functions |
| 18.2 | Translation to algebra (as needed) | `trSel`, `trGGP`, `trEls`, `trPP`, `simpA` | simplified | local re-implementation; not related by proof to SparqlAlgebra; stays simplified: section 18 is translated in full by SparqlAlgebra, which this module may not import |
| 18.4-18.6 | Evaluation (as needed) | `evalA`, `evalBGP`, `evalPath`, `groupBy` | simplified | fuel-bounded; blank node path ends become hidden variables (Observations); stays simplified for the same reason as 18.2 |
| 19.1 | Request string; QueryUnit entry point | `parseQuery`, `tokenize` | full | Unicode string as `List Char` |
| 19.1 | Excluded character classes range over #x0-#x10FFFF | `recIRIREF` and other recognisers | full | |
| 19.2 | `\u`/`\U` codepoint escapes processed before parsing | `unescapeCodepoints` | full | surrogate code points rejected |
| 19.2 | Only escapes for characters legal at that point | `tokenize` | full | escapes are replaced before parsing (19.2), so the condition is that the text after replacement is accepted; checked with "?x\u0020y" (completion pass: was "simplified") |
| 19.3 | White space separates terminals, ignored between tokens, significant in strings | `skipWsComments`, `tokenizeChars` | full | |
| 19.4 | Comments `#` to end of line or file, outside IRIs and strings | `skipWsComments` | full | |
| 19.5 | IRIREF and expanded prefixed names conform to RFC 3987 | `iriRefsOK` | parameter | IRI syntax delegated (`isIRIRef`); only IRIREF tokens checked |
| 19.5 | BASE IRIs absolute; PREFIX not re-declared | `baseAbsoluteOK`, `prefixNotRedeclaredOK` | full | the parser itself accepts both (last declaration wins) |
| 19.6 | Labels scoped to the request; same label in two BGPs not allowed | `bnodeLabelsOK` | full | Update restrictions omitted below |
| 19.6 | No blank nodes in DELETE WHERE, DELETE DATA, a DeleteClause | `deleteNoBNodesOK` | full | W3C tests syntax-update-bad-10, -11, -12 |
| 19.6 | Same label not in two WHERE clauses / two INSERT DATA of one update request; allowed in different QuadPattern clauses | `updateLabelsOK`, `ggpLabels`, `quadsLabels` | full | W3C tests syntax-update-53 (positive), -54 (negative); Observation 16 |
| 19.7 | String escapes `\t \n \r \b \f \" \' \\` | `echarValue`, `unescapeString` | full | |
| 19.8 | Grammar productions of QueryUnit | `Parser` (`pQuery` … `pPrimary`) | full | recursive descent with fuel 2000 (modelling note); productions follow [1]-[173] (completion pass: was "simplified" because UpdateUnit was missing) |
| 19.8 | Update productions [3], [29]-[52] | `Update` (`pUpdate`, `pUpdate1`, `pQuads`, `pTriplesTemplateOpt`, `pGraphRefAll`, `pGraphOrDefault`, `pUsings`), `UpdateRequest`, `Update1` | full | added in the completion pass; all 54 W3C update syntax tests |
| 19.1 | "A SPARQL Update String start at the UpdateUnit production" | `parseUpdateWith`, `parseUpdate` | full | added in the completion pass |
| 19.8 note 1 | Keywords case-insensitive except `a` | `kwPrefix`, `recKeyword` | full | |
| 19.8 note 2 | Escape sequences case-sensitive | `echarValue` | full | |
| 19.8 note 3 | Longest match | `longest`, `candidates` | full | |
| 19.8 note 4 | Grammar is LL(1) | `LL1.grammar`, `LL1.checkAll`, `LL1.grammar_LL1`, `LL1.grammarErrata_LL1` | full | grammar [1]-[138] as EBNF data; no conflict, as printed and with errata-query-3; checked against fixpoint tables (see Stated claims) |
| 19.8 note 5 | Two entry points | `parseQuery`, `parseUpdate` | full | completion pass: UpdateUnit added |
| 19.8 note 6 | `?x -1` is subtraction (signed numbers in additive expressions) | `pAddTail` | full | |
| 19.8 note 7 | INSERT DATA, DELETE DATA, DELETE WHERE with any white space | `recTwoWord` | full | corrected in the completion pass: comments count as white space (19.4; W3C tests syntax-update-26, -36); Observation 15 |
| 19.8 note 8 | QuadData (INSERT DATA, DELETE DATA) without variables | `quadDataNoVarsOK` | full | W3C tests syntax-update-bad-03, -04; Observation 17 |
| 19.8 note 9 | No blank node syntax in DELETE WHERE, DeleteClause, DELETE DATA | `deleteNoBNodesOK` | full | same rule as 19.6 |
| 19.8 note 10 | Blank node label rules are in 19.6 | `updateLabelsOK`, `bnodeLabelsOK` | full | pointer; the rules are the 19.6 rows |
| 19.8 note 11 | VALUES arity | `valuesArityOK` | full | |
| 19.8 note 12 | AS variables not already in scope | `selectAsOK`, `trSel` (error) | full | |
| 19.8 note 13 | BIND variable not in immediately preceding TriplesBlock | `bindOK_19_8` | full | |
| 19.8 note 14 | Aggregates only in SELECT, HAVING, ORDER BY | `aggPlacementOK` | full | |
| 19.8 note 15 | DISTINCT only for custom aggregates | `distinctCallOK` | parameter | which IRIs are custom aggregates is a parameter |

## Validation

- Sections 2 and 3 (`ExamplesSimple`, 20 checks): every example (2.1, 2.2, 2.3 with 2.3.1-2.3.3,
  2.4 with both relabellings, 2.5 both forms, 2.6 CONSTRUCT up to isomorphism, 3.1 both regex
  queries plus the "only string literals"/str() remarks, 3.2).
- Section 4 and section 19 (`ExamplesSyntax`, 110 checks): 4.1.1.2 three IRI forms, prefixed
  names with escapes and leading digits, 26 RFC 3986 5.4 resolution examples, base selection,
  every literal of 4.1.2, `$abc`/`?abc`, every expansion printed in 4.1.4 and 4.2.1-4.2.4
  (compared up to blank node renaming), the three equivalent queries of 4.2; the 19.2
  escape examples and the illegal `?x y`, the 19.3 token example, comments, 19.5
  `<abc#def>`/`<abc##def>`, BASE/PREFIX rules, 19.6 label scope, the 19.7 examples, and the
  19.8 notes 1, 2, 3, 5, 6, 7, 11, 12, 14, 15.
- Sections 5 to 10 (`ExamplesPatterns`, 71 checks): all examples with data (6.1, 6.2, 6.3, the
  three queries of 7, 8.1.1, 8.1.2, 8.2, both queries of each of 8.3.1-8.3.3, the three of
  9.3, 10.1 both forms, the three of 10.2.2); stated equivalences without data checked on the
  algebra (5.2.2, 6.1, 10.1, 10.2.1, 9.2 alternatives) or on small test data written in the
  file and marked as such (5.2, 9.2 sequences/inverse/collections, 9.4).
- Sections 11 to 14 (`ExamplesDatasets`, 46 checks): 11.1, 11.5, 12 (outer, inner and joined
  parts), 13.2.1, 13.3.1-13.3.4 as printed; 11.2, 11.3 and 11.4 on test data; the 11.4
  legality statements; 13.1 dataset relationships; 13.2 dataset construction rules with a
  `retrieve` instance; 14 with a `service` instance.
- W3C test suite (completion pass; `ExamplesTests`, 78 checks), transcribed by hand from
  github.com/w3c/rdf-tests `sparql/sparql11/`, expected outcome = test type in the manifest:
  all 54 tests of `syntax-update-1` (41 positive, 13 negative) against `parseUpdateChecked`,
  with the reason of each restriction-based rejection checked separately (`chk3`); the
  parsed structure of syntax-update-25, -32, -37, -38; ADD/MOVE/COPY and the two-WHERE-clause
  rule of 19.6 on queries written from the text (no W3C test); `syntax-BINDscope1` to `8`
  (5 positive, 3 negative) against the three BIND readings and `Query.wf`.
- 19.8 note 4 (completion pass; `LL1`): `grammar_LL1` and `grammarErrata_LL1` (no LL(1)
  conflict), `infoTable_fixpoint`, `followTable_fixpoint`, `grammarErrata_fixpoints`; the
  checker itself on three small non-LL(1) grammars; the role of the note-7 token
  'DELETE WHERE' (splitting it into two terminals would make [30] Update1 a conflict).
- All checks use `decide +kernel`; `#print axioms` of sample checks and of the main
  functions reports no axioms beyond propext, Classical.choice, Quot.sound (completion pass:
  the five LL1 theorems, `parseUpdateChecked`, `UpdateRequest.wf` and sample update and
  BINDscope checks depend on propext only).

## Stated claims not proved

- 19.8 note 4: "The SPARQL grammar is LL(1) when the rules with uppercased names are used as
  terminals." Completion pass: checked, see `LL1`. What is kernel-checked: the transcribed
  grammar has no LL(1) conflict with respect to tables that are fixpoints of the
  nullable/FIRST and FOLLOW equations. What is argued, not proved in Lean: the true sets are
  the least fixpoints and so contained in these tables, and the LL(1) conditions survive
  shrinking the sets (kernel evaluation of the iteration from the empty tables runs out of
  memory; compiled evaluation shows the tables are exactly the least fixpoints). The
  parser's own determinism (`Parser`, `Update`) is not related to `LL1` by a proof.
- 9.4: "Connectivity matching is defined so that matching cycles does not lead to undefined
  or infinite results." The ALP evaluation now takes its fuel from the data (|nodes(G)|+2
  levels; path recursion `PathA.weight p + 1`); the argument that this fuel is never
  exhausted is in the doc comments of `alp` and `PathA.weight`, not a Lean proof.
- 5.2 "would yield the same solutions", 5.2.2 "all have the same solutions", 6.1 "is
  equivalent to", 9.2 "is the same as", 10.1 "Equivalent query", 11.2 "This is equivalent
  to": checked only on the given or test data / on the translated algebra of the example,
  not as general theorems.
- 4.1.4 / 19.6: blank node label scope rules are checks on queries; no theorem that renaming
  labels within a BGP preserves results.

## Observations

1. 2.2: the two printed "subsets of the data" that provide the matches use `foaf:box`, which
   occurs neither in the data nor in the query (`foaf:mbox`). Checked: the printed subsets
   are not subgraphs of the data. Editorial; not in the earlier audit.
    Review (2nd round): confirmed-narrow (typo), NSPF-1; fixed in the SPARQL 1.2 draft.
2. 8.3.3: the MINUS query is printed with `PREFIX : <http://example/>` while the data uses
   `http://example.com/`. As printed, the MINUS pattern matches nothing and the result is
   the whole left side, `?x :p ?n` with the data's IRIs; the printed table equals that. With
   the data's prefix the result is the same two rows. Both checked. Editorial; the printed
   result does not depend on it.
    Review (2nd round): confirmed-narrow (typo), NSPF-2; printed result unaffected.
3. 9.4: the first query writes `PREFIX rdfs: <…> .` with a trailing '.', which the grammar
   ([6] PrefixDecl) does not allow; checked that it is a syntax error, and the query without
   the dot is evaluated. Editorial.
    Review (2nd round): confirmed-narrow (typo), NSPF-3; all five engines tested reject the printed query.
4. 12: the example query declares `PREFIX :` twice, contrary to 19.5 "A prefix declared with
   the PREFIX keyword may not be re-declared in the same query." Checked with
   `prefixNotRedeclaredOK`. The parser accepts it (latest wins) so the printed result is
   reproduced. Editorial/consistency.
    Review (2nd round): confirmed-narrow, NSPF-4; RDF4J rejects the example, four engines accept it; the rule itself is questioned in w3c/sparql-query#220.
5. 13.1 Example 2: "the named graphs contain the same triples as before" and the default
   graph is "an RDF merge of the named graphs", but its alice graph has
   `<mailto:alice@work.example>` while Example 1 and Example 2's own default graph have
   `<mailto:alice@work.example.org>`. Checked: the default graph is isomorphic to the merge
   of Example 1's named graphs but not of Example 2's. Editorial.
    Review (2nd round): confirmed-narrow (typo), NSPF-5.
6. 10.1, 18.2.1 and 19.8 note 13 state the BIND restriction three ways: "must not have been
   used in the group graph pattern up to the point of use" (10.1), "not in-scope from the
   preceeding elements" (18.2.1), "not already in-use within the immediately preceding
   TriplesBlock" (19.8 note 13). They differ: a variable used only in an earlier FILTER
   violates 10.1 only; a variable bound by an earlier, non-adjacent TriplesBlock violates
   10.1 and 18.2.1 but not note 13. Checked on two queries. Choice: `Query.wf` uses 10.1.
   Related to, but not the same as, earlier finding SPARQLQUERY-1 (BIND inside EXISTS).
    Review (2nd round): confirmed-narrow, NSPF-6; the W3C syntax tests BINDscope7 and 8 are negative, so the note-13 reading is too weak and the tests follow 18.2.1, as do all five engines. Completion pass: syntax-BINDscope1-8 checked (`ExamplesTests`): 18.2.1 and the 10.1 reading of `Query.wf` agree with all eight tests, note 13 accepts the negative tests 7 and 8. `Query.wf` keeps the 10.1 reading (its doc says so); it differs from the tests only on a variable used solely in an earlier FILTER, MINUS or NOT EXISTS, which no test covers.
7. 4.1.2 vs 19.8 note 1: keywords, including `true`/`false`, are case-insensitive, and
   4.1.2 gives a boolean token the lexical value of the token, so `TRUE` denotes
   `"TRUE"^^xsd:boolean`, which is not a valid xsd:boolean lexical form (only `true`,
   `false`, `1`, `0`). Choice: keep the token text (checked). Possible spec defect (minor);
   not in the earlier audit.
    Review (2nd round): known, NSPF-7 (rdf-tests PR #333, oxigraph#1720); Oxigraph 0.5.14 rejects `TRUE`, four engines give "true".
8. 19.2: codepoint escapes are replaced before parsing, everywhere, including inside
   strings. The request text `"\\u0041"` (backslash, backslash, u0041) therefore becomes
   `"\A"`, an illegal string escape, and no request string can denote a literal containing
   the six characters `\u0041`. Choice: follow 19.2 literally (checked). Possible spec defect
   (expressiveness); not in the earlier audit.
    Review (2nd round): already audited, NSPF-8 (NSQ-49).
9. 18.4 / 9.x: when a path end is a blank node of the query (`[] :p+ ?x`, or bnodes from
   `[ … ]` next to a path), the path evaluation definitions only cover terms and variables.
   Choice: blank node path ends are replaced by hidden variables (as in BGP matching).
    Review (2nd round): already audited, NSPF-9 (NSQ-10).
10. 11.5: the text says the error is "removing the bindings from the solution" while the
    printed :y row still binds ?g; the printed table matches 18.2.4.1 / Extend (only ?avg and
    ?c unbound), which is what is implemented.
    Review (2nd round): refuted, NSPF-10 (the bindings removed are those of the aggregates; the printed table and 18.2.4.1 settle it). No Lean declaration claims a defect here: the 11.5 check only reproduces the printed table.
11. 13.2: what happens when a graph for FROM / FROM NAMED cannot be obtained is not specified.
    Choice: the query fails. (Also 13.2.3: "no assumptions can be made about blank node
    identity" — the `retrieve` parameter is a function, a simplification.)
    Review (2nd round): confirmed-narrow, NSPF-11; engines err, return nothing, or ignore FROM.
12. 5.1.1 / 19.6 with errata query-17 (bnode label reuse across property paths): the check
    follows the Recommendation text. Known (errata).
    Review (2nd round): known, NSPF-12 (errata-query-17); all five engines accept the reuse.
13. Known earlier findings re-encountered, not re-stated as new: NPS and dom(μ)
    (SPARQLQUERY-4), EXISTS substitution and MINUS (SPARQLQUERY-6), implicit grouping over
    empty input (SPARQLQUERY-8, errata query-21), simplification order (SPARQLQUERY-9).
    Review (2nd round): already audited, NSPF-13.
14. 10.2.2: "This is a different query but, in the example situation, has the same results":
    with 18.2.4.1 the trailing VALUES is joined before projection, so in this example even
    the algebra expressions coincide (checked). Not a defect.
    Review (2nd round): refuted, NSPF-14 (agreed: not a defect; the translation never claimed one).
15. 19.8 note 7 with 19.4: "The tokens INSERT DATA, DELETE DATA, DELETE WHERE allow any amount
    of white space between the words" and "Comments are treated as white space". The W3C
    positive tests syntax-update-26 and -36 put comments between the words. Choice: a
    comment counts as white space inside these tokens (`recTwoWord`). The first version of
    the translation accepted only white space characters; corrected in the completion pass.
    Not a defect (the two sentences together settle it). New.
16. 19.6: "Different uses of the same blank node label in a request string refer to the same
    blank node", yet the only label restrictions for updates are "two WHERE clauses" and "two
    INSERT DATA operations", and "the same blank node label can occur in different
    QuadPattern clauses". A label used in a WHERE clause (where it acts as a variable, 4.1.4)
    and again in an INSERT DATA operation or an INSERT template of the same request is
    allowed, but it cannot "refer to the same blank node" in both; nor does 19.6 forbid the
    same label in two basic graph patterns of one WHERE clause, which it forbids in a query.
    Choice: check exactly the two listed cases (`updateLabelsOK`). Possible minor
    specification defect (wording of the scope sentence); new.
17. 19.8 note 8: "The rule QuadData, used in INSERT DATA and DELETE DATA, must not allow
    variables in the quad patterns", but [49] QuadData ::= '{' Quads '}' is the same
    right-hand side as [48] QuadPattern and does allow variables: the restriction is outside
    the EBNF, like notes 9 and 11-15. Choice: a separate check (`quadDataNoVarsOK`) whose
    violation is a syntax error, as the W3C tests syntax-update-bad-03 and -04 expect.
    Editorial; new.
18. 19.8 [97] Integer ::= INTEGER is used by no other rule ([26] LimitClause and [27]
    OffsetClause use INTEGER directly); found while transcribing the grammar for note 4
    (`LL1.grammar`, nonterminal 96 has an empty FOLLOW set). Editorial, harmless; new.

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/sparql-forms.md`, NSPF-1 to NSPF-14):

- Every observation 1-14 carries its review result. Two were refuted (NSPF-10, NSPF-14); no
  Lean declaration claims either as a defect (the 11.5 and 10.2.2 checks only reproduce the
  printed results), so no Lean change was needed.
- NSPF-6: the review found the observation faithful and the 10.1 reading of `Query.wf` a
  supported reading; it was kept, and the W3C tests syntax-BINDscope1-8 were added
  (`ExamplesTests`), showing that 10.1 and 18.2.1 agree with the tests and note 13 does not.
- No other entry of the review report says the translation or this file is wrong.

Defect found in the translation and corrected (not from the review): `recTwoWord` did not
treat comments as white space inside INSERT DATA / DELETE DATA / DELETE WHERE (Observation
15).

Rows moved to full:

- 9.4 arbitrary length paths: the constant path fuel 64 is replaced by fuel computed from the
  path (`PathA.weight`); ALP already used |nodes(G)|+2; both are argued sufficient.
- 19.2 "only escape sequences for characters that would be legal": read as acceptance of the
  replaced text, which is what processing before parsing means.
- 19.8 grammar, 19.8 note 5, 19.6 update blank node rules, 19.8 notes 8, 9 and 10: the
  UpdateUnit entry point ([3], [29]-[52]) is now parsed (`Update.lean`) and the restrictions
  are checks; all 54 W3C update syntax tests pass.
- 19.8 note 4 (LL(1)): the grammar [1]-[138] is transcribed as EBNF data (`LL1.lean`,
  generated mechanically from the saved Recommendation text, one comment per rule with the
  printed rule) and checked: no conflict, both as printed and with errata-query-3. The
  limits of the check are under "Stated claims not proved".

Rows moved to parameter: 4.1.1.2 base IRI determination (the external base sources were
already arguments; nothing in it was simplified).

Rows added: 19.1 Update string entry point; 19.8 update productions [3], [29]-[52]; 19.6
split into the DELETE blank node rule and the label rule; notes 8, 9 and 10 split into
three rows.

Re-inventory: sections 1 to 14 and 19 were walked again heading by heading; apart from the
update parts of section 19 no normative item lacked a row.

Still simplified or omitted, with reasons:

- 1.2.2 example data in Turtle (simplified): Turtle is another specification; the reader
  is only a harness for the examples.
- 11 aggregates (simplified): value types limited by the section 17 fragment (no
  floating-point arithmetic for xsd:float/double).
- 13.2.3 retrieval (simplified): "no assumptions" would need a nondeterministic retrieval.
- 17 operators and functions, 18.2 translation, 18.4-18.6 evaluation (simplified): these
  sections are translated in full by the sibling modules SparqlExpressions and
  SparqlAlgebra, which this module may not import.
- 3.3 (omitted): a pointer to section 17 with no content of its own.
- 5.1.2 entailment regimes (omitted): defined by another document.

New files: `Update.lean`, `ExamplesTests.lean`, `LL1.lean` (all under
`Owl2Verify/SemWeb/Full/SparqlQueryForms/`). Changed: `Lexer.lean` (`recTwoWord`,
`skipWsComments` moved before it), `Run.lean` (`PathA.weight`, path fuel), the top module
file (imports, part list). No declaration was renamed or removed.
