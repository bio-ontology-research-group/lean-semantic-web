# SPARQL 1.2 (new and changed parts relative to SPARQL 1.1): Lean translation coverage

## Documents

All seven documents are W3C Working Drafts (not Recommendations); all were fetched on 11 December 2026 and the
saved copies were translated. No errata pages were checked (drafts have none).

| Document | Version | URL | Saved file |
|---|---|---|---|
| SPARQL 1.2 Query Language (main document) | W3C Working Draft, 11 December 2026 | https://www.w3.org/TR/sparql12-query/ | `$DATA/semweb-audit-scratch/full/sparql12/src/sparql12-query.html` (text `sparql12-query.txt`) |
| SPARQL 1.2 Update | W3C Working Draft, 25 November 2026 | https://www.w3.org/TR/sparql12-update/ | `.../src/sparql12-update.html` (`.txt`) |
| SPARQL 1.2 Query Results JSON Format | W3C Working Draft, 10 December 2026 | https://www.w3.org/TR/sparql12-results-json/ | `.../src/sparql12-results-json.html` (`.txt`) |
| SPARQL 1.2 Query Results XML Format | W3C Working Draft, 10 December 2026 | https://www.w3.org/TR/sparql12-results-xml/ | `.../src/sparql12-results-xml.html` (`.txt`) |
| SPARQL 1.2 Query Results CSV and TSV Formats | W3C Working Draft, 19 November 2026 | https://www.w3.org/TR/sparql12-results-csv-tsv/ | `.../src/sparql12-results-csv-tsv.html` (`.txt`) |
| SPARQL 1.2 Entailment Regimes | W3C Working Draft, 9 April 2026 | https://www.w3.org/TR/sparql12-entailment/ | `.../src/sparql12-entailment.html` (`.txt`) |
| SPARQL 1.2 Protocol | W3C Working Draft, 20 November 2026 | https://www.w3.org/TR/sparql12-protocol/ | `.../src/sparql12-protocol.html` (`.txt`) |
| Comparison: SPARQL 1.1 Query, Update, Results JSON, Results CSV/TSV, Entailment, Protocol (Recommendations, 21 March 2013) and SPARQL Query Results XML Format (Second Edition) | 2013 | https://www.w3.org/TR/sparql11-query/ etc. | `.../src/sparql11-*.html`, `.../src/rdf-sparql-XMLres.html` |

Scope: what is new or changed in SPARQL 1.2. The SPARQL 1.1 material these changes depend on (solution
mappings, compatibility, Join/LeftJoin/Minus/Union, property path evaluation, aggregates, solution modifiers)
is restated only as far as the new definitions need it. RDF 1.2 terms (triple terms, directional
language-tagged strings) are restated; the small definitions `Literal.eqv`/`lowerList` (ASCII lower-casing),
the shape of `Literal` and the RDF 1.2 triple condition `isRdfTriple` are copied from
`Owl2Verify/SemWeb/Full/Rdf12/Concepts.lean` (not imported), and the RDF vocabulary list of Entailment section 2
from RDF 1.2 Semantics section 8. Nothing was copied from `SparqlAlgebra*`, `SparqlExpressions*`,
`SparqlQueryForms*`.

Lean files (namespace `Owl2Verify.SemWeb.Full.Sparql12`): `Owl2Verify/SemWeb/Full/Sparql12.lean` (imports the
parts) and `Owl2Verify/SemWeb/Full/Sparql12/{Terms, Syntax, Expr, Algebra, Translate, Results, Update,
Entailment, Protocol, Examples}.lean`.

## Diff list: SPARQL 1.2 Query against SPARQL 1.1 Query, section by section

Produced by comparing the two saved texts section by section (sentence diff script
`$DATA/semweb-audit-scratch/full/sparql12/work/sdiff.py`). "New" = section absent in 1.1; "changed" = normative
text changed; editorial changes (references, examples renamed from "RDF-star", typo fixes) are not listed.

| 1.2 section | 1.1 section | Change |
|---|---|---|
| 1.1, 1.2.4 | 1.1, 1.2.4 | changed: outline; terminology adds triple term, reifier, base direction |
| 2.3.1 Matching Literals with Language Tags | 2.3.1 | changed: language tags with base direction (`"..."@en--ltr`), case of tags |
| 4.1.2 Syntax for Literals | 4.1.2 | changed: LANG_DIR form `@tag--dir` |
| 4.1.4 Syntax for Blank Nodes | 4.1.4 | changed: blank nodes inside reified triples and annotations |
| 4.3 Nested Triple Patterns | none | new: triple terms `<<( s p o )>>` and triple patterns in subject/object of patterns |
| 4.3.1 Shorthand to Match Reifying Triples | none | new: `<< s p o ~ r >>` expanding to `r rdf:reifies <<( s p o )>>` |
| 4.3.2 Annotation Syntax | none | new: `{| ... |}`, `~ r`, one fresh blank node per annotation block |
| 4.4 Version Announcement, 4.4.1 Version Labels | none | new: VERSION directive, labels "1.2", "1.2-basic", "1.1" |
| 10.2.1 VALUES (inline data) | 10.2.1 | changed: duplicate variables, triple terms in data blocks |
| 15.1 ORDER BY | 15.1 | changed: triple terms ordered after literals, compared component-wise; base direction |
| 16.2 SELECT / DISTINCT | 16.2 | changed: note on duplicate elimination of triple terms |
| 17.2 Expression Evaluation (was "Filter Evaluation") | 17.2 | changed: renamed; new 17.2.2 Evaluation errors |
| 17.2.3 Effective Boolean Value | 17.2.2 | changed: EBV returns RDF terms; invalid lexical forms now an error |
| 17.3 Operator Mapping | 17.3 | changed: simple-literal rows removed; IRI/IRI, blank/blank, triple-term/triple-term rows added; `!` uses logical-not |
| 17.4.1.7 logical-not | none | new |
| 17.4.2.1 sameTerm, 17.4.2.2 sameValue | 17.4.1.7 RDFterm-equal, 17.4.1.8 sameTerm | changed: RDFterm-equal replaced by sameValue (steps 1-9, triple terms, NaN) |
| 17.4.2.9 LANGDIR, 17.4.2.10 hasLANG, 17.4.2.11 hasLANGDIR, 17.4.2.17 STRLANGDIR | none | new |
| 17.4.2.7-8, 12, 15-16 (STR, LANG, DATATYPE, STRDT, STRLANG) | 17.4.2.x | changed: directional literals, `xsd:string` arguments instead of simple literals |
| 17.4.3 Functions on Strings | 17.4.3, 17.4.3.1.x | changed: string-literal subsections merged into the section introduction; argument compatibility adds rdf:dirLangString |
| 17.4.6 Functions on Triple Terms (TRIPLE, SUBJECT, PREDICATE, OBJECT, isTRIPLE) | none | new |
| 17.4.7 Hash Functions | 17.4.6 | renumbered |
| 18.1.1 RDF Dataset ... 18.1.8 | 18.1.1 RDF Terms ... 18.1.8 | changed: "RDF Terms" and "Simple Literal" definitions removed; triple patterns may nest; graph names may be blank nodes; free-of-blank-nodes definitions |
| 18.2 Algebraic Syntax | none | new: grammar of algebraic query expressions incl. ContextSolution |
| 18.3 Translation to the Algebraic Syntax | 18.2 | changed: 18.3.2.2 blank nodes replaced by fresh variables (set BV); 18.3.2.7 groups start with ContextSolution; recursive Seq for paths; VS' = VS \ BV for SELECT * |
| 18.4 Basic Graph Patterns | 18.3 | changed: no RDF instance mapping sigma; multiplicity of a BGP solution is 1 |
| 18.5 Property Path Patterns | 18.4 | changed: endpoints may be triple terms (Editor's note: table incomplete) |
| 18.6 SPARQL Algebra | 18.5 | changed: Filter, Diff, LeftJoin, Extend, Project multiplicity, Slice (1-based subseq), Aggregation with Dedup and distinct argument, set functions rewritten |
| 18.6.2 Evaluation Semantics | 18.5 | changed: eval(D(G), AQE, mu_ctx); EXISTS defined via mu_ctx instead of substitute; Graph over IRI or blank-node names; nodes(G) uses asserted triples |
| 18.6.3 Extending SPARQL Basic Graph Matching | 18.6 | changed: conditions stated for BGPs free of blank nodes, no renamed BGPi |
| 19.1 SPARQL String, 19.2 Escape Sequences | 19.1, 19.2 | changed: escapes processed during parsing, surrogate code points excluded, table of where escapes apply |
| 19.7 Grammar | 19.8 | changed/new productions [4] VersionDecl, [7]-[8], [58]-[59], [69]-[71], [86], [93], [109]-[124] reified triples / annotations / triple terms, [136]-[139], [141] builtins, [149] RDFLiteral, [165] LANG_DIR |
| 20.1 Conformance, 21 Internet Media Type | 20, 21 | changed: `version` media-type parameter |
| Appendix A Changes | none | new (informative list of changes) |

Secondary documents (only the changed parts were translated): Update: graph store holds RDF 1.2 graphs; 3.1.1-3.1.3
triple-term examples 6-8; 3.1.4/4.3.4 LOAD of datasets with dataset-merge and the INTO-GRAPH error. Results JSON:
1.1/3.1.3 version announcement, 3.2.2 `its:dir` and `"type": "triple"`. Results XML: 1.1/2.1 version attribute,
its namespace, `its:dir`, `<triple>`. CSV/TSV: 3.2/4.2 directional literals and recursive triple terms. Entailment:
1.1.3 RDF-TT and triple pattern set; RDF 1.2 vocabulary. Protocol: 2.1 version announcement, `version`
parameter (2.2, 2.3), HTTP QUERY method.

## Summary

* 148 inventory rows: 113 full, 14 simplified, 19 parameter, 1 omitted (concrete-syntax productions: no parser), 1 informative. The
  secondary documents (Update, results formats, Entailment, Protocol) are covered in their changed parts, and the built-in
  functions of Query 17.4 that were unchanged from SPARQL 1.1 are translated in `Functions` with the XPath, hash and IRI
  standards as arguments.
* 4,308 lines of Lean (Terms 473, Syntax 500, Expr 495, Algebra 582, Translate 333, Functions 368, GraphMgmt 226, Results 354, Update 174, Entailment 174, Protocol 127, Examples 464, top file 38); the checks are `example`s and theorems, all proved; no `sorry`, `axiom` or `native_decide`.
* Three most important limits: (1) XSD datatypes, numeric arithmetic and comparison, Unicode case mapping,
  regular expressions, hashing and date functions are parameters or omitted, so expression checks use a toy
  XSD instance; (2) there is no concrete-syntax parser: queries are given as abstract syntax (after
  tokenising), so the grammar changes are covered only through the abstract forms, positional checks and the
  escape/LANG_DIR token functions; (3) evaluation and translation are fuel-bounded and aggregation is folded
  into one operator, and the secondary documents (Update, results formats, Entailment, Protocol) are covered
  only in their changed parts, with entailment relations, document retrieval and HTTP as parameters.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Q 4.1.2, RDF 1.2 | literals with language tag and base direction | `BaseDir`, `Literal`, `Literal.dirLangStr`, `Literal.eqv` | full | tags compared case-insensitively only in `eqv` |
| Q 4.3, RDF 1.2 | triple terms as RDF terms | `Term.tt`, `Term.wfObj`, `isRdfTriple` | full | |
| Q 18.1.1 | RDF dataset, graph names IRI or blank node | `Dataset`, `Dataset.wf`, `graphNames`, `graphOf?` | full | |
| Q 18.1.2 | query variables | `Var` | full | |
| Q 18.1.3 | triple patterns with nested triple patterns | `PNode`, `TriplePattern`, `TriplePattern.wf` | full | |
| Q 18.1.3 | free of blank nodes (triple pattern) | `TriplePattern.freeOfBnodes`, `deepFree` | full | literal reading (top level), Obs. 3 |
| Q 18.1.4 | basic graph pattern, free of blank nodes | `BGP`, `BGP.freeOfBnodes` | full | |
| Q 18.1.5 | property path patterns | `PPE`, `PathPattern`, `PNode.isPathEndpoint` | full | |
| Q 18.1.6 | solution mapping, mu0, Omega0 | `Mu`, `mu0`, `Omega0`, `Mu.canon` | full | sorted association lists |
| Q 18.1.6 | compatible, merge, Proj | `compatible`, `merge`, `Mu.restrict` | full | |
| Q 18.4.1 | BGP solution (definition) | `IsBgpSolution` | full | |
| Q 18.4.1 | BGP matching as computation | `evalBGP`, `TriplePattern.matchT` | full | |
| Q 18.4.1 | multiplicity 1 | `evalBGP_mult_le_one` | full | proved |
| Q 18.4.2 | treatment of blank nodes: scoping graph, one for all solutions | `scopingGraph`, `ScopingRenaming`, `evalBGPScoped`, `scoping_example` | full | the scoping graph is the active graph with blank nodes uniformly renamed to new ones (label replacement `f` as argument, with the condition that it is injective and avoids the labels of DS); BGP evaluation over it |
| Q 4.3, 4.3.1 | reified triple syntax and expansion | `SNode.reified`, `exNode`, `expand` | full | spec examples checked |
| Q 4.3.2 | annotation syntax, fresh blank node per block, `~` reifier | `Ann`, `exPL`, `exBlock`, `freshBnode` | full | all 4.3.2 examples checked |
| Q 4.3 | triple term `<<( )>>` in patterns and expressions | `SNode.tripleTerm`, `SNode.isExprTripleTerm` | full | |
| Q 19.7 [109]-[124] | grammar restrictions (reifier position, annotation after path) | `SNode.isReifiedTripleEnd`, `annotationAllowed`, `VerbPathForm` | simplified | positional checks only, no parser |
| Q 10.2.1, [70]-[71] | triple terms in VALUES data, duplicate variables | `valuesOk`, `isTripleTermData` | full | |
| Q 4.4 | VERSION directive in prologue | `VersionDecl`, `PrologueItem` | full | |
| Q 4.4.1 | version labels and their syntax | `VersionLabel`, `ofString?`, `Features`, `ConformsTo` | parameter | whether triple functions count: parameter, Obs. 9 |
| Q 4.4.1 | labels form a chain 1.1 ⊂ 1.2-basic ⊂ 1.2 | `conforms_chain` | full | proved |
| Q 4.4 | unknown label handling | `UnknownLabelPolicy` | parameter | "SHOULD" left to implementation |
| Q 19.1 | SPARQL string = Unicode scalar values | `isScalarValue`, `char_isScalar` | full | proved for Lean `Char` |
| Q 19.2 | numeric escapes, surrogates excluded | `hexNum`, `numericEscape` | full | |
| Q 19.2 | string escapes, reserved-character escapes | `stringEscape`, `reservedChars` | full | |
| Q 19.2 | table of contexts where escapes apply | `EscCtx`, `numericAllowed`, `stringAllowed`, `reservedAllowed` | full | all 8 rows checked |
| Q 19.2 | escape processing during parsing | `processEscapes` | full | |
| Q 19.7 [165] | LANG_DIR token | `langDirSubtags`, `langDir` | full | |
| Q 19.7 [149] | RDFLiteral with LANG_DIR | `literalOfLangDir` | full | Obs. 8 |
| Q 19.7 [4],[7],[8],[58],[59],[69],[86],[93],[136]-[139] | other changed productions | none | omitted | no concrete-syntax parser; effects captured by the abstract forms above |
| Q 19.7 [141] | new built-in call names | `Fn` | full | as abstract function names |
| Q 18.2 | algebraic syntax incl. ContextSolution | `Expr`, `Alg`, `Alg.wf` | full | |
| Q 18.3.1 | variable scope (in-scope variables) | `GP.inScope` | full | |
| Q 18.3.1 | BIND scope rule | `bindsOk` | full | Obs. 21 |
| Q 18.3.2.1 | expand syntax forms | `expand` | full | |
| Q 18.3.2.2 | replace blank nodes by fresh variables, set BV | `bnodeVar`, `Term.replB`, `BGP.replB`, `GP.replB`, `BGP.BV`, `GP.BV` | full | |
| Q 18.3.2.2 | result is free of blank nodes | `replB_deepFree`, `deepFree_free` | full | proved |
| Q 18.3.2.3 | collect FILTER elements | `translate` (group case) | full | |
| Q 18.3.2.4 | translate property path expressions (table) | `SPath`, `SPath.tr` | full | |
| Q 18.3.2.5 | translate property path patterns (recursive Seq) | `trPathPattern`, `pathVar` | full | text examples checked |
| Q 18.3.2.6 | translate basic graph patterns (collect adjacent) | `collect`, `atomsToAlg` | full | |
| Q 18.3.2.7 | translate graph patterns, G := ContextSolution | `translate`, `trUnion`, `trElts` | full | fuel-bounded |
| Q 18.3.2.7 | inline data (VALUES) | `inlineData` | full | |
| Q 18.3.2.7 | sub-select | `GP.subSelect` | simplified | sub-query given already translated |
| Q 18.3.2.8 | filters of group | `translate`, `conj` | full | |
| Q 18.3.2.9 | simplification step | `simplify`, `translateWhere` | full | ContextSolution not removed, Obs. 2 |
| Q 18.3.3 | examples of mapped graph patterns | `Examples` | full | checked against the algorithm; Obs. 2 |
| Q 18.3.4.1 | grouping and aggregation translation | `Alg.aggJoin` | simplified | Group/Aggregation/AggregateJoin folded into one operator (Issue 230) |
| Q 18.3.4.2 | HAVING | `Alg.filter` | simplified | via Filter; not a separate step |
| Q 18.3.4.3 | final VALUES clause | `inlineData` | simplified | as join |
| Q 18.3.4.4 | SELECT expressions, VS' = VS \ BV | `SelItem`, `selectExprs` | full | |
| Q 18.3.5.1-18.3.5.6 | solution modifiers | `modifiers`, `translateSelect` | full | |
| Q 18.5 | property path evaluation, ALP | `alpRec`, `ppeval`, `evalPath`, `nodes` | full | fuel-bounded |
| Q 18.5 | triple-term endpoints | `endpoint`, `ptOf` | simplified | pattern endpoints with variables undefined in text, Obs. 6 |
| Q 18.6 | Join, Union, Minus | `joinMs`, `unionMs`, `minusMs` | full | |
| Q 18.6 | Filter (EBV is "true"^^xsd:boolean) | `evalA` filter case, `filterAccepts` | full | Obs. 4 |
| Q 18.6 | Diff and LeftJoin | `evalA` leftJoin case | full | |
| Q 18.6 | Extend (undefined if var in dom) | `extendMu` | full | undefined = no solution; Obs. 21 |
| Q 18.6 | OrderBy | `evalA` orderBy case, `cmpBefore`, `insertBy` | full | Obs. 25 |
| Q 18.6 | Project and its multiplicity formula | `projectSq`, `projectMultAsWritten`, `projectMultIntended` | full | Obs. 5 |
| Q 18.6 | Distinct, Reduced | `distinctSq`, `Choice.reduced` | parameter | Reduced is implementation choice |
| Q 18.6 | Slice, subseq (1-based) | `subseq`, `slice`, `slice_eq_drop_take` | full | proved |
| Q 18.6 | ToList, ToMultiSet | `Alg.toList`, `Choice.toList` | parameter | order of ToList is a parameter |
| Q 18.6.1 | Group, Aggregation (with Dedup and distinct), AggregateJoin | `evalA` aggJoin case | simplified | Obs. 24 |
| Q 18.6.1.1 | set functions, Flatten | `SetFn`, `flatten`, `applySetFn` | full | |
| Q 18.6.1.2 | Count | `countFn` | full | |
| Q 18.6.1.3 | Sum | `sumList` | parameter | numeric addition `Arith.add` |
| Q 18.6.1.4 | Avg | `avgFn` | parameter | `Arith.divide` |
| Q 18.6.1.5-6 | Min, Max | `minFn`, `maxFn` | full | Obs. 11 |
| Q 18.6.1.7 | GroupConcat | `gcList` | full | |
| Q 18.6.1.8 | Sample | `sampleFn` | parameter | `Choice.sample` |
| Q 18.6.2 | eval(D(G), AQE, mu_ctx), ContextSolution | `evalA`, `evalQuery` | full | fuel-bounded |
| Q 18.6.2 | eval of multisets and sequences | `Alg.ms`, `Alg.sq` | simplified | not defined in text (Issue 225), identity; Obs. 7 |
| Q 18.6.2 | Graph over IRI or blank-node names | `evalA` graph case | full | example checked |
| Q 18.6.2 | ContextSolution at top level is neutral | `joinMs_mu0`, `eval_ctx_join` | full | proved |
| Q 18.6.3 | regime conditions 1-3 | `Regime`, `Regime.Conditions` | parameter | entailment relation a parameter |
| Q 18.6.3.1 | simple entailment meets conditions 2 and 3 | `simple_condition2`, `simple_condition3` | full | proved (condition 1 trivial, not stated) |
| Q 17.2.2 | evaluation errors | `Option` results throughout | full | |
| Q 17.2.3 | EBV | `EBV`, `ebvBool`, `EBV11` | full | Obs. 4, 26 |
| Q 17.3 | XSD operators used by the mapping | `XsdOps` | parameter | numeric/dateTime comparison delegated |
| Q 17.3 | operator mapping, new rows | `opEq`, `opNeq`, `opLt` | full | Obs. 20 |
| Q 17.4.1.1-3 | bound, IF, COALESCE | `evalE` | full | unchanged in substance |
| Q 17.4.1.4-5 | EXISTS / NOT EXISTS via mu_ctx | `evalE` exists cases | full | |
| Q 17.4.1.6-7 | logical-or, logical-and, logical-not | `logicalOr`, `logicalAnd`, `logicalNot`, `truth_table` | full | proved |
| Q 17.4.1.9-10 | IN, NOT IN | `evalE` | full | |
| Q 17.4.2.1 | sameTerm | `sameTerm`, `Term.same` | full | |
| Q 17.4.2.2 | sameValue (steps 1-9) | `sameValue` | full | table rows checked with toy XSD |
| Q 17.4.2.3-6 | isIRI, isBLANK, isLITERAL, isNUMERIC | `fIsIRI`, `fIsBlank`, `fIsLiteral`, `fIsNumeric` | full | |
| Q 17.4.2.7 | STR | `fStr` | full | |
| Q 17.4.2.8 | LANG | `fLang` | full | table checked |
| Q 17.4.2.9 | LANGDIR | `fLangDir` | full | table checked |
| Q 17.4.2.10 | hasLANG | `fHasLang` | full | table checked |
| Q 17.4.2.11 | hasLANGDIR | `fHasLangDir` | full | table checked |
| Q 17.4.2.12 | DATATYPE | `fDatatype` | full | |
| Q 17.4.2.13-14, 17.4.2.18-19 | IRI, BNODE, UUID, STRUUID | `fIri`, `BnodeCall`, `BnodeCallsOk`, `UuidCallsOk`, `isUuidText`, `fStrUuid`, `iri_examples`, `bnode_example`, `uuid_examples` | parameter | IRI resolution against the base IRI (RFC 3986/3987) is the argument `FnOps.resolve`; BNODE freshness and UUID distinctness and non-nil are predicates on the sequence of calls; the functions are standalone definitions, not cases of `applyFn` |
| Q 17.4.2.15 | STRDT | `fStrdt` | full | Obs. 10 |
| Q 17.4.2.16 | STRLANG | `fStrlang`, `Literal.langWf` | full | table checked |
| Q 17.4.2.17 | STRLANGDIR | `fStrlangdir` | full | 7-row table checked |
| Q 17.4.3 | string literal kinds, argument compatibility | `StrKind`, `strKind`, `argCompatible` | full | 9-row table checked; Obs. 1 |
| Q 17.4.3.1-2 | STRLEN, SUBSTR | `fStrlen`, `fSubstr` | simplified | SUBSTR takes natural-number start and length; the rounding of fn:substring for non-integer numeric arguments is not modelled |
| Q 17.4.3.3-4 | UCASE, LCASE | `fCaseWith`, `fUcase`, `fLcase`, `fUcase_eq`, `case_parameter` | parameter | Unicode case mapping (fn:upper-case, fn:lower-case) is the argument; `fUcase` and `fLcase` are the ASCII instances |
| Q 17.4.3.5-9 | STRSTARTS, STRENDS, CONTAINS, STRBEFORE, STRAFTER | `fContains`, `fStrbefore`, `fStrafter`, `splitFirst` | full | STRBEFORE/STRAFTER tables checked |
| Q 17.4.3.10 | CONCAT | `fConcat` | full | table checked |
| Q 17.4.3.11 | langMATCHES | `fLangMatches`, `basicFilter`, `langmatches_examples` | full | RFC 4647 basic filtering, empty arguments, `*`; the three-title example checked |
| Q 17.4.3.12-13 | REGEX, REPLACE | `fRegex`, `fReplace`, `FnOps.matches_`, `FnOps.replace_`, `regex_replace_examples` | parameter | fn:matches and fn:replace (XPath regular expressions) are arguments; REPLACE keeps the kind of its first argument (Obs. 31) |
| Q 17.4.3.14 | ENCODE_FOR_URI | `fEncodeForUri`, `encodeForUri`, `utf8Bytes`, `encode_for_uri_examples` | full | percent-encoding of the UTF-8 bytes except the unreserved characters; the four examples checked |
| Q 17.4.4.1-4 | ABS, ROUND, CEIL, FLOOR | `fNumeric`, `FnOps.numFn` | parameter | the XPath functions fn:abs, fn:round, fn:ceiling, fn:floor are the argument; non-numeric arguments are errors |
| Q 17.4.4.5 | RAND | `RandOk` | simplified | range [0,1) and datatype xsd:double only; "approximately equal probability" (SHOULD) is not defined by the text |
| Q 17.4.5.1 | NOW | `NowOk` | full | all calls of one execution return the same xsd:dateTime |
| Q 17.4.5.2-8 | YEAR, MONTH, DAY, HOURS, MINUTES, SECONDS, TIMEZONE | `fDt`, `DtField`, `FnOps.dtFn`, `FnOps.hasTimezone`, `tz_examples` | parameter | the XPath component functions are the argument; TIMEZONE without timezone is an error |
| Q 17.4.5.9 | TZ | `fTz`, `tzOfLex`, `tz_examples` | full | timezone part of the lexical form; empty if none |
| Q 17.4.7 | MD5, SHA1, SHA256, SHA384, SHA512 | `fHash`, `HashAlg`, `FnOps.hash`, `HashLowerHex`, `hash_examples` | parameter | the hash algorithms are the argument; the SHOULD on lower-case hex digits is the predicate `HashLowerHex` |
| Q 17.4.6.1-5 | TRIPLE, SUBJECT, PREDICATE, OBJECT, isTRIPLE | `fTriple`, `fSubject`, `fPredicate`, `fObject`, `fIsTriple`, `triple_components` | full | proved |
| Q 17.5, 17.6 | XPath constructors, extensible value testing | `ExtFns`, `Expr.ext` | parameter | |
| Q 15.1 | ORDER BY order incl. triple terms | `kindRank`, `orderLt`, `cpLt` | full | text ordering checked |
| Q 2.3.1 | matching literals with base direction | `Term.same`, `evalBGP` | full | |
| Q 20.1, 21 | conformance and media type `version` parameter | `Protocol` (`queryDocVersion`) | simplified | Obs. 12, 13, 27 |
| Q Appendix A | changes list | none | informative | informative |
| U 4.1 | graph store | `GraphStore` | full | |
| U 4.2.1-2 | Dataset-UNION, Dataset-DIFF | `dsUnion`, `dsDiff` | full | |
| U 4.2.3 | Dataset(QuadPattern, mu, DS, GS), valid RDF 1.2 triples, sk | `QuadT`, `skTerm`, `datasetOf` | full | |
| U 4.2.4 | Dataset(QuadPattern, P, DS, GS) with eval' | `datasetOfP` | simplified | eval' uses mu0, Obs. 16 |
| U 3.1.1-3.1.2, 4.3.1-2 | INSERT DATA, DELETE DATA with triple terms (Example 6) | `opInsertData`, `opDeleteData` | full | Example 6 checked; Obs. 28 |
| U 3.1.3, 4.3.3 | DELETE/INSERT (Example 8) | `opDeleteInsert` | full | Example 8 expansion checked |
| U 3.1.4, 4.3.4 | LOAD of a dataset, dataset-merge, INTO GRAPH error | `Retrieve`, `datasetMerge`, `opLoad` | parameter | retrieval and parsing a parameter |
| U 3.2, 4.3.5, 4.4 | CLEAR, CREATE, DROP, COPY, MOVE, ADD | `opClear`, `opCleardef`, `opClearnamed`, `opClearall`, `opCreate`, `opDrop`, `opDropdef`, `opDropnamed`, `opDropall`, `doCreate`, `doDrop`, `doClear`, `opCopy`, `opMove`, `opAdd`, `doCopyLike`, `clear_drop_variants`, `create_cases`, `drop_failure`, `copy_move_add` | full | formal definitions of 4.3.5 and 4.4 and the shortcuts and SILENT/failure rules of 3.2 (store that records empty graphs is an argument) |
| U 19 grammar, media type | update grammar changes, `version` parameter | none | omitted: not reached | |
| J 1.1, 3.1.3 | version announcement in head | `selectJson` | full | Obs. 14 |
| J 3.2.2 | encoding of RDF terms incl. its:dir and triple | `Json`, `termJson`, `jsonTerm` | full | examples checked; Obs. 29 |
| J 3.2.1, 4 | bindings, boolean results | `selectJson`, `askJson` | full | |
| J 5, media type | examples; media type registration | Results examples | simplified | Obs. 14 |
| X 1.1, 2.1 | version attribute, its namespace | `selectXml`, `itsNS` | full | Obs. 15 |
| X 2.3.1 | literal with its:dir, `<triple>` | `Xml`, `termXml` | full | examples checked |
| X schema | RELAX NG / XSD schemas | none | omitted: not reached | |
| C 3.1 | CSV header and rows | `csvTable` | full | |
| C 3.2 | CSV term serialisation incl. triple terms, recursive quoting | `csvTerm`, `quoteCsv`, `csvField` | full | 3.3/3.4 rows checked |
| C 4.1 | TSV header and rows | `tsvTable` | full | |
| C 4.2 | TSV term serialisation incl. `@tag--dir`, triple terms | `tsvTerm`, `tsvEscape`, `isAbbrevNumber`, `isTurtleInteger`, `isTurtleDecimal`, `isTurtleDouble`, `tsv_numbers` | full | integers, decimals and doubles in the Turtle abbreviated form when the lexical form matches the Turtle production; Obs. 23 |
| E 1.1.3 | RDF-TT, RDF-T | `inRDFT` | full | |
| E 1.1.3 | triple pattern set | `isEntTriplePattern` | full | Obs. 17 |
| E 1.1.3 | pattern instance mapping P = mu(sigma(x)) | `PNode.applyP`, `TriplePattern.applyP` | full | |
| E 1.3 | conditions on regimes (repeated from 1.1) | `Regime.Conditions` (Query 18.6.3 form) | simplified | Obs. 30 |
| E 2 | rdfV-Minus (RDF 1.2 vocabulary) | `rdfVMinus` | full | |
| E 2 | possible solution, (C1), (C2) | `PossibleSolution`, `RdfSolution` | parameter | RDF entailment and Skolemization parameters; Obs. 18 |
| E 3-7 | RDFS, D, OWL 2 RDF-Based/Direct, RIF regimes | none | omitted: not reached | |
| P 2.1 | version announcement (parameter wins) | `protocolVersion`, `version_rules_conflict` | full | Obs. 12, 19 |
| P 2.1 | reject unsupported version with 4XX | `shouldReject` | parameter | supported set a parameter; Obs. 13 |
| P 2.1 | announcement discouraged without 1.2 features | `announcementDiscouraged` | full | |
| P 2.2 | query operation parameters (version 0 or 1), HTTP QUERY | `HttpMethod`, `QueryVia`, `Request`, `queryWf` | full | |
| P 2.3 | update operation parameters | `updateWf` | full | |
| P 2.4-4 | responses, status codes, security | none | omitted: not reached | |

## Validation

* Every file compiles with zero errors (Lean 4 core, no Mathlib), in the order Terms, Syntax, Expr, Algebra,
  Translate, Results, Update, Entailment, Protocol, Examples, then `Owl2Verify/SemWeb/Full/Sparql12.lean`. No
  `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by` or `extern`; all
  recursive functions are structural (fuel parameters where the text's recursion is not structural), so the
  checks run by `decide` / `decide +kernel`.
* `#print axioms` on all 22 theorems (scratch file `$DATA/semweb-audit-scratch/full/sparql12/work/ax.lean`)
  shows only `propext`, `Classical.choice`, `Quot.sound`.
* Examples checked against expected values taken from the text (not from the code):
  * 4.3.1 and 4.3.2: all expansion examples (reifier as blank node, as variable, nested reified triples,
    annotation blocks with fresh blank nodes, two blocks, `~ :stmt1 ~ :stmt2`, `~` with blocks);
    the 4.3.1 query evaluated end to end (person = :alice, authority = :bob), also under `SELECT *` (the
    replacement variable is not projected).
  * 18.3.2.2 replacement inside a triple term; 18.4.1 multiplicity 2 for `?s :p _:x` over two matching
    triples (the count of blank-node instance mappings of SPARQL 1.1).
  * 18.3.2.4/18.3.2.5: `?s :p/:q ?o`, `?s :p* ?o`, `:list rdf:rest*/rdf:first ?member`, negated property sets.
  * 18.3.3: OPTIONAL example (and equality of evaluation with the printed form at the top level).
  * 17.2.3 EBV table rows; 17.4.2.2 sameValue rows (NaN, `<<( :s :p 123 )>>` vs `<<( :s :p 123.0 )>>`);
    17.3 "iiii" vs "iv" error; LANG, LANGDIR, hasLANG, hasLANGDIR, STRLANG, STRLANGDIR (7 rows), argument
    compatibility (9 rows), STRBEFORE (10 rows), STRAFTER (10 rows), CONCAT (8 rows plus directional),
    UCASE/LCASE with direction, STRLEN; TRIPLE/SUBJECT/isTRIPLE.
  * 15.1 ordering list; Slice; Graph over blank-node names; 18.6.1 Group/Count example, GroupConcat
    "a.b.c", Sum = 6.
  * 19.2: all 8 rows of the escape table, surrogate rejection; LANG_DIR examples.
  * Results: CSV 3.3 and 3.4 rows (including the Carol row with doubled quotes), TSV 4.3/4.4 rows, JSON 5.2
    triple-term binding (encode and decode, including the explicit xsd:string datatype), JSON head version,
    XML 2.3.1 triple and `its:dir` literal.
  * Update Example 6 (deleting the reifying triple keeps `:bob :age 23`, and the converse), Example 8
    (short form expands to the long form), invalid instantiations dropped, LOAD INTO GRAPH error.
  * Protocol 2.2.1 request; version rules agree with one announcement, disagree with two
    (`version_rules_conflict`).
* Earlier audit findings on the 1.2 draft (`audit/semweb/sparql-query.md`, SPARQLQUERY-1 and SPARQLQUERY-7)
  re-derived on this independent model (`existsBind` examples; `innerMinus` examples).
* Toy XSD (`toyX`), arithmetic (`toyA`) and choice instances in `Examples.lean` are used only for checks.

## Stated claims not proved

* 18.3.2.9 / 18.3.3: that the simplified expressions printed in 18.3.3 are what the algorithm produces (false
  as written, Obs. 2; equivalence proved only for the top level, `eval_ctx_join`).
* 18.6.3.1: condition 1 for simple entailment (needs a definition of E-equivalence; trivial with SG = AG).
* 4.4.1: "data valid under 1.1 is valid under 1.2-basic and 1.2" is proved only for the feature record
  (`conforms_chain`), not for a grammar.
* 18.5: termination and correctness of ALP for all graphs (fuel-bounded; fuel at least the number of nodes
  suffices, not proved).
* Update 4.2.4: "The definition of eval'() guarantees that co-referent blank nodes in DS are not lost".
* Entailment 2: the claims about which solutions the RDF regime returns in the examples (not reached).
* Results: that every RDF 1.2 term round-trips through JSON/XML/CSV/TSV (JSON checked on examples only; CSV
  is lossy by design).

## Observations

1. Language tag case in term equality and argument compatibility. Quote (17.4.3): "The arguments are literals
with datatype rdf:langString and have the same language tag"; RDF 1.2 treats tags case-insensitively. Section 17.4.3,
18.1.6. Choice: tags compared as written (exact); `Literal.eqv` gives the case-insensitive comparison.
Rating: none.

2. Examples of 18.3.3 versus the algorithm of 18.3.2.7. Quote (18.3.2.7): "Let G := ContextSolution"; 18.3.3
prints "LeftJoin(BGP(?s :p1 ?v1), BGP(?s :p2 ?v2), true)" and uses "Join(Z, ...)". Section 18.3.2.7, 18.3.2.9,
18.3.3. Choice: the algorithm as written (ContextSolution stays); proved equivalent at mu_ctx = mu0
(`eval_ctx_join`). Rating: narrow (examples).

3. "Free of blank nodes" inspects only the top level. Quote (18.1.3): "A triple pattern (s, p, o) is said to
be free of blank nodes if neither s nor o is a blank node." A nested pattern `<<( _:b :p :o )>>` is "free"
under this wording. Choice: literal (`freeOfBnodes`) and deep (`deepFree`) versions; replacement 18.3.2.2
gives the deep one (`replB_deepFree`). Rating: narrow (ambiguity).

4. EBV of a boolean literal with lexical form "1". Quote (17.2.3): "If the argument is a literal with a
datatype IRI of xsd:boolean, and it has a valid lexical form, the EBV function returns that argument."; the
table lists `EBV("1"^^xsd:boolean)` as true; 18.6 Filter keeps mu if the EBV "is "true"^^xsd:boolean".
Section 17.2.3, 18.6. Choice: literal (`EBV` returns the argument; `filterAccepts` compares with
"true"^^xsd:boolean, so FILTER("1"^^xsd:boolean) rejects; `ebvBool` gives the boolean reading). Rating:
possible defect in normative text.

5. Project multiplicity formula. Quote (18.6): "multiplicity( μ | Project(Ψ, PV) ) = sum( multiplicity( μ' |
Ψ ) | μ' in Ψ such that μ' = Proj(μ, PV) )". The condition has μ and μ' swapped: it should be Proj(μ', PV)
= μ; as written the sum is 0 for any μ' with variables outside PV (`projectMultAsWritten` = 0 where Project
gives 1). Section 18.6. Choice: the operator `Project(Ψ, PV) = [ Proj(μ, PV) | μ in Ψ ]` is used; both
formulas are given. Rating: possible defect in normative text (new in 1.2).

6. Property path endpoints that are triple patterns with variables. Quote (18.5, Editor's note): "The table
above needs to be extended with an entry for the case of x being a triple pattern". Choice: ground
triple-pattern endpoints denote the triple term; with variables, no solutions. Rating: none (acknowledged).

7. eval of multisets and sequences in the algebraic syntax (Issue 225 in the text). Choice: identity.
Rating: none (acknowledged).

8. LANG_DIR token versus base direction values. Quote ([165]): "LANG_DIR ::= '@' [a-zA-Z]+ ('-'
[a-zA-Z0-9]+)* ('--' [a-zA-Z]+)?"; 2.3.1 and RDF 1.2: base direction "ltr" or "rtl". Choice: the token
accepts any letters; `literalOfLangDir` yields no literal for other directions (e.g. `--LTR`). Rating: narrow.

9. 1.2-basic and the triple-term functions. Quote (4.4.1): "1.2-basic ... without triple terms and without
triple patterns that have a triple pattern in their subject or object position". Whether `TRIPLE(...)` and
`isTRIPLE` count is not said. Choice: parameter `fnsAreTripleTerms`. Rating: narrow (ambiguity).

10. STRDT with rdf:langString / rdf:dirLangString. Quote (17.4.2.15 note): "STRDT should not be called with
datatypeIRI argument rdf:langString or rdf:dirLangString". Choice: no error; result is an ill-formed literal
term. Rating: narrow.

11. Min/Max with errors. Quote (18.6.1.5): "Min(S) = Flatten(S) ordered as per the ORDER BY ASC clause, the
first element". Errors are not removed by Flatten and sort first, so Min of a group with an error is the
error. Choice: literal. Rating: narrow.

12. Version parameter versus VERSION directive. Quote (Query 4.4): "The SPARQL 1.2 Protocol also provides a
version announcement using the version parameter of the Media Type. This is considered if there is no
VERSION directive."; (Protocol 2.1): "When the version is indicated both in syntax and a parameter, they
SHOULD be the same. If they differ, parsers MUST use the version from the parameter". Choice: both rules
formalised; `version_rules_conflict` shows they select different versions for the same request. Rating:
possible defect in normative text (contradiction between two documents).

13. Which version strings. Quote (Protocol 2.1): "Values for the version string are discussed in RDF 1.2
Concepts and Abstract Data Model."; Query 21 media type: acceptable values "are defined in Version Labels"
(SPARQL labels 4.4.1, whose meaning differs from the RDF labels). Choice: supported labels a parameter.
Rating: narrow.

14. JSON results: version media-type parameter not registered. Quote (JSON 1.1): "The version Media Type
parameter MAY be set to 1.2"; media type registration: "Optional parameters: None". Also no "version" is
defined for boolean results. Choice: `version` in the head only. Rating: possible defect in normative text
(registration inconsistent with 1.1); the same holds for XML (registration lists only "charset").

15. XML results: version child element versus attribute. Quote (XML 1.1 note): "either the version Media
Type parameter or the version child element early in the document"; (2.1): "The optional version attribute
MAY be used on the sparql element". Choice: attribute. Rating: narrow (informative note contradicts 2.1).

16. Update eval' with two arguments. Quote (Update 4.2.4): "Dataset ( QuadPattern, P, DS, GS ) =
Dataset-UNION ( { Dataset ( QuadPattern, μ, DS, GS ) | μ in eval'( DS ( DG ), P ) } )" and "eval'() is
defined exactly like the evaluation function eval() in the SPARQL 1.2 Query Language"; Query eval now takes
mu_ctx. Choice: mu0. Rating: narrow.

17. Entailment triple pattern set. Quote (Entailment 1.1.3): "A triple pattern is a member of the set: (I ∪
RDF-B ∪ V) x (I ∪ V) x (RDF-T ∪ V)". This excludes the nested triple patterns of Query 18.1.3 (e.g. `?r
rdf:reifies <<( ?s ?p ?o )>>`, produced by every 4.3.1 expansion) and literal subjects, and still allows blank
nodes, which Query 18.3.2.2 removes. Choice: formalised as written (`isEntTriplePattern`), with the 4.3.1
pattern shown to be excluded. Rating: possible defect in normative text (inconsistent with the Query
document it extends).

18. "occurs in SG" for terms inside triple terms. Quote (Entailment 2, (C2)): "For each variable x in
V(BGP), μ(x) occurs in SG or in rdfV-Minus." Whether a term occurring only inside a triple term "occurs in
SG" is not said. Choice: yes (`Term.occursIn`). Rating: narrow (ambiguity).

19. Several VERSION directives. Grammar [4] allows any number in the prologue; 4.4 does not say which
counts. Choice: first. Rating: narrow.

20. "=" on triple terms versus sameValue. 17.3 table row for two triple terms combines component results
with logical-and (false wins over an error); 17.4.2.2 sameValue returns an error if any component comparison
is an error. For `<<( :s :p "i"^^my:roman )>> = <<( :t :p "ii"^^my:roman )>>` the first gives false, the
second an error (checked). Choice: both as written. Rating: narrow.

21. BIND inside EXISTS of a variable bound outside. Quote (18.6): "Extend(μ', var, expr, D, G) is undefined
if var in dom(μ')"; with mu_ctx, `?s :p ?x FILTER EXISTS { BIND(1 AS ?x) }` evaluates Extend with ?x bound.
Choice: undefined = no solution (the row is filtered out). Rating: none (already recorded as SPARQLQUERY-1,
re-derived here).

22. ContextSolution in both operands of MINUS inside EXISTS. Re-derived: `?0 :p ?1 FILTER NOT EXISTS { ?2 :p
:o MINUS { ?3 :p :o } }` returns the row although the inner pattern alone has a solution. Rating: none
(known: SPARQLQUERY-7, w3c/sparql-query#441).

23. TSV: "triple term forms" for "triple quoted forms". Quote (CSV/TSV 4): "except that the triple term
forms for the lexical part of literals MUST NOT be used. These forms would allow raw newlines and tabs";
SPARQL 1.1 says "the triple quoted forms". Choice: long-string forms are never produced. Rating: possible
defect in normative text (likely a search-and-replace error; as written it forbids nothing meaningful,
since triple terms have no lexical part).

24. Aggregation's distinct argument. Quote (18.3.4.1): "Ai := Aggregation(args, R, distinct, scalarvals,
Grp)"; 18.6.2: "eval( D(G), Aggregation(exprlist, func, scalarvals, Grp), μctx ) = Aggregation( exprlist,
func, scalarvals, eval(D(G), Grp, μctx) )" drops the distinct argument. Choice: distinct handled by
Dedup before the set function. Rating: narrow.

25. OrderBy without D and G. Quote (18.6): "OrderBy(Ψ, condition)": comparators may contain EXISTS, which
needs D, G and mu_ctx. Choice: evaluated with the current D, G. Rating: narrow.

26. EBV of invalid lexical forms. 1.1 (17.2.2): "The EBV of any literal whose type is xsd:boolean or numeric
is false if the lexical form is not valid for that datatype (e.g. "abc"^^xsd:integer)."; 1.2 (17.2.3): "If the argument is a literal with an invalid lexical form for the
datatype IRI, then raise an error." Not listed in Appendix A changes. Choice: 1.2 (`EBV`); 1.1 kept as
`EBV11` (checked: `"abc"^^xsd:integer` false versus error). Rating: narrow (undocumented behaviour change).

27. Stale references. Query 20.1: "See section 22. Internet Media Type" (it is section 21); 18.4.2 and 20.1
reference SPARQL 1.1 result formats. Rating: narrow (editorial).

28. DELETE DATA with `<< s p o >>` without reifier. 4.3.1 expands it with a fresh blank node, but DELETE DATA
forbids blank nodes. Choice: not modelled beyond the expansion. Rating: narrow (ambiguity).

29. JSON table and xsd:string. The 3.2.2 table shows triple components as strings `"S"` while the text says
they are "encoded using the same format, recursively"; example 5.2 writes an xsd:string literal with an
explicit datatype that the table writes without. Choice: recursive objects; decoder accepts both. Rating:
narrow (example/table).

30. Entailment 1.3 repeats the SPARQL 1.1 conditions. Quote (Entailment 1.3): "where {BGP1 .... BGPn} is a set
of basic graph patterns all equivalent to BGP, none of which share any blank nodes with any other or with SG"
and "For any basic graph pattern BGP and pattern instance mapping P, P(BGP) is well-formed for E", whereas
Query 18.6.3 (which 1.3 says it repeats "for clarity") now states the conditions for BGPs free of blank
nodes, with solution mappings and without renamed copies. Choice: Query 18.6.3 form (`Regime.Conditions`).
Rating: narrow.
31. SPARQL 1.2 Query 17.4.3.13 REPLACE: the signature gives the result as "string literal" and the text says it "corresponds to the XPath fn:replace function", which returns xsd:string; it does not say whether a language tag or base direction of the first argument is kept (as for SUBSTR, UCASE, STRBEFORE) or dropped (as for ENCODE_FOR_URI). Choice: the kind of the first argument is kept (`fReplace`, `regex_replace_examples`). Rating: narrow.
