# SPARQL 1.1 Query Language, Section 18 "Definition of SPARQL": Lean translation coverage

## Documents

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-query/ , Section 18 (18.1 to 18.7.1). Saved: `semweb-audit-scratch/full/sparql-algebra/src/sparql11-query.html`; text extract of Section 18: `src/sec18.txt`.
- Errata in SPARQL 1.1, https://www.w3.org/2013/sparql-errata (saved `src/errata.html`, text `src/errata.txt`); query errata used: errata-query-1, -2, -7, -7a, -8, -9, -10, -11, -12, -13, -14, -18, -19, -21, -22, -23.
- Test-suite sample: w3c/rdf-tests `sparql/sparql11/aggregates` (manifest, agg-empty-group-count-1/-2, agg-avg-03) and `sparql/sparql11/negation` (part-minuend), saved under `src/tests/`. Completion pass: `property-path` (pp11, pp14, path-2-2 on data-diamond and data-diamond-loop), `exists` (exists01), `grouping` (group01), `subquery` (sq11), with their manifests, saved under `complete/src/tests/`.
- Section 4 of the same Recommendation ("SPARQL Syntax", the abbreviations 18.2.2.1 refers to): text extract `complete/src/query.txt`.
- SPARQL 1.1 Federated Query, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-federated-query/ , sections 3.1 and 3.2 (translation and evaluation of SERVICE). Saved: `complete/src/sparql11-federated-query.html`, text `complete/src/fedq.txt`.
- Review report: `audit/semweb/newdefects/sparql-query.md` (NSQ-1 to NSQ-31 are Observations 1 to 31 below).
- Lean: `Owl2Verify/SemWeb/Full/SparqlAlgebra.lean` (imports all parts) and `Owl2Verify/SemWeb/Full/SparqlAlgebra/{Basic,Algebra,Eval,Syntax,Abbrev,Translate,Entailment,SimpleEntailment,Examples,Completion}.lean`. Earlier fragment module `Owl2Verify/SemWeb/SparqlQuery.lean` (report `audit/semweb/sparql-query.md`): read, not imported, not edited.

## Summary

- Inventory: 163 rows: 150 full, 1 simplified, 9 parameter, 1 omitted, 2 informative (the omitted row is condition 4 of 18.7, a "should" about preventing trivial infinite solution multisets, which the finite multiset model cannot state).
- Lean: 4,098 lines in 11 files; 42 theorems and 144 examples (`rfl`, `decide`, `decide +kernel`, short proofs). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. The theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`).
- Limits, in plain words: (1) Expression evaluation (section 17 operators, effective boolean value, numeric addition and division, CONCAT, the ORDER BY ordering of 15.1) is a parameter; the examples use a small stand-in instance (integers, booleans, simple literals), not the real section 17. (2) The places where Section 18 allows several answers (ToList order, ORDER BY ties, REDUCED, SAMPLE, GROUP_CONCAT order) are fixed by one oracle that makes the same choice for equal inputs; the general agreement of the fast BGP matcher with the definition, the ALP fuel bound and the sortedness of the default ORDER BY are checked on examples or argued, not proved. (3) The input is the token-level syntax tree after parsing (the section 19 grammar is not part of Section 18); relative IRI resolution (RFC 3986), SERVICE invocation over the network and the query forms of section 16 are outside the model, and evaluation is fuel-bounded (every stated result shows the fuel did not run out).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 18 | Outcome defined by steps: string → abstract syntax → algebra → evaluation on a dataset | `Query`, `translate`, `evalAbstract` | full | parsing (section 19) is not part of Section 18; input is the abstract syntax tree |
| 18.1.1 | IRIs (set I) | `IRI`, `termIriOk`, `graphIriOk` | parameter | The IRI syntax (RFC 3987, delegated) is the explicit argument `isIri` of `termIriOk` / `graphIriOk`; `IRI` itself is a string. |
| 18.1.1 | RDF literals (RDF-L) | `Literal`, `Literal.WF` | full | RDF 1.0 literals: lexical form, optional datatype or language tag |
| 18.1.1 | Blank nodes (RDF-B) | `Term.bnode` | full | identified by numbers so fresh ones can be made |
| 18.1.1 | RDF-T = I ∪ RDF-L ∪ RDF-B | `Term` | full |  |
| 18.1.2 | Simple literal | `Literal.isSimple`, `Term.isSimpleLiteral` | full |  |
| 18.1.3 | RDF dataset { G, (<u1>, G1), ... } | `Dataset` | full | graphs are lists of triples read as sets |
| 18.1.3 | Each <ui> is distinct | `Dataset.WF` | full |  |
| 18.1.3 | Default graph, named graphs | `Dataset.dflt`, `Dataset.named`, `Dataset.get?` | full |  |
| 18.1.3 | Active graph | `ActiveDataset`, graph argument `G` of `eval` | full |  |
| 18.1.3 | RDF dataset merge (four clauses) | `Dataset.merge`, `Graph.merge` | full | graph merge picks one representative up to isomorphism (second graph's blank nodes renamed) |
| 18.1.4 | Query variables V, infinite, disjoint from RDF-T | `Var` | full | named, fresh (18.2.2.4), agg_i (18.2.4.1), path temporaries (18.4) |
| 18.1.5 | Triple pattern (RDF-T ∪ V) x (I ∪ V) x (RDF-T ∪ V) | `TriplePattern`, `TriplePattern.WF` | full | literal subjects allowed |
| 18.1.5 | Literal subjects fail to match any RDF graph | example in `Examples` (`evalBGP Gb [(L 1, ...)] = []`) | full | holds for graphs of well-formed triples (`Triple.WF`) |
| 18.1.6 | Basic graph pattern = set of triple patterns; empty BGP | `BGP`, `BGP.empty`, `Alg.Z` | full |  |
| 18.1.7 | Property path: sequence of triples, object of ti = subject of ti+1 | `IsPropertyPath` | full |  |
| 18.1.7 | Start and end of a path; path in G | `pathStart`, `pathEnd`, `IsPathIn` | full |  |
| 18.1.7 | "A property path does not span multiple graphs in a dataset" | `evalPath` (takes the active graph only) | full | checked: `Dsp` example in `Completion` (added in the completion pass) |
| 18.1.7 | Property path expression | `PathExpr` (algebra), `PathS` (syntax) | full |  |
| 18.1.7 | Property path pattern (RDF-T ∪ V) x PP x (RDF-T ∪ V) | `PathPattern`, `Alg.path` | full |  |
| 18.1.8 | Solution mapping μ : V → RDF-T (partial), dom(μ) | `Mu`, `Mu.app`, `Mu.dom`, `Canon` | full | canonical sorted association lists |
| 18.1.8 | Solution sequence | `SolSeq` | full |  |
| 18.1.8 | expr(μ), may be an error | `ExprVal`, `evalE`, parameter `ExprSem.apply` | parameter | section 17 operators/functions are a parameter |
| 18.1.9 | Solution sequence modifiers (Order By, Projection, Distinct, Reduced, Offset, Limit) | `SolutionModifier`, `Alg.orderBy/project/distinct/reduced/slice` | full |  |
| 18.1.10 | Abstract query (E, DS, QF) | `AbstractQuery` | full | QF carried; query form results (section 16) not modelled |
| 18.1.10 | Query level; query as tree of query levels | `SubQ`, `GGP.subSelect` | full |  |
| 18.2 | Abstract syntax tree components (patterns, modifiers, query forms, other) | `GGP`, `Elem`, `SelItem`, `GroupCond`, `OrderCond`, `SubQ`, `Query`, `QueryForm` | full | SERVICE kept as a syntax form |
| 18.2 | Algebra symbols (BGP, Join, LeftJoin, Filter, Union, Graph, Extend, Minus, Group, Aggregation, AggregateJoin, ToList, OrderBy, Project, Distinct, Reduced, Slice, ToMultiSet, path symbols) | `Alg`, `PathExpr` | full | plus `Alg.table` (inline data) and `Alg.service` |
| 18.2.1 | In-scope definition (13 table rows: BGP, path, group, GRAPH, UNION, OPTIONAL, SERVICE, BIND, SELECT v, SELECT AS, GROUP BY AS, SELECT *, VALUES) | `scopeGGP`, `scopeEls`, `scopeElem`, `scopeAlts`, `scopeSubQ`, `scopeItems`, `groupScope` | full | FILTER and MINUS contribute nothing |
| 18.2.1 | (expr AS v): v not in scope at that point | `scopeOKItems` | full |  |
| 18.2.1 | BIND: v not in scope from preceding elements | `scopeOKEls` | full | EXISTS patterns inside expressions are not visited (as the text) |
| 18.2.1 | SELECT: v not in scope in pattern nor earlier select expression | `scopeOKSubQ`, `scopeOKItems` | full |  |
| 18.2.2 | Translation summary order; translate(graph pattern) | `trGGP`, `trSeq` | full |  |
| 18.2.2 | Simplification timing: after all transformations (preferred) or during | `translate` with `during` flag | full | both readings; examples show they differ |
| 18.2.2.1 / 4.1.1 | Expand syntax forms of section 4: IRI references `<...>` | `IriS.ref`, `expandIri` | full | completion pass; the earlier `expandPropertyList` (`;`, `,`, `a`) is kept |
| 4.1.1.1 | Prefixed names: "concatenating the IRI associated with the prefix and the local part", empty prefix or local part, backslash escapes | `IriS.pname`, `Prologue.prefixes`, `unescapeLocal`, `expandIri` | full | an undeclared prefix is an error |
| 4.1.1.2 | Relative IRIs "combined with base IRIs as per [RFC3986] using only the basic algorithm in section 5.2"; BASE | `Prologue.base`, `Prologue.resolve` | parameter | RFC 3986 section 5.2 is another specification; the checks use a stand-in valid for their references only (`toyResolve`) |
| 4.1.2 | Literal syntax: string, language tag, datatype (IRI or prefixed name); INTEGER, DECIMAL, DOUBLE, true/false as typed literals with the token as lexical form | `LitS`, `expandLit` | full | the quoting and escape forms of the string token are parsing (section 19) |
| 4.1.3 | Query variables: "$abc and ?abc identify the same variable" | `Var.named` (no sigil) | full | by representation |
| 4.1.4 | Blank node labels `_:abc` (same label, same blank node) | `NodeS.bnodeLabel`, `labelBNode` | full |  |
| 4.1.4 | `[]` and `[ :p :v ]`: "allocate a unique blank node label"; used as subject or object | `NodeS.anon`, `NodeS.bnodePL`, `freshBNode`, `expandNode` | full | allocated and labelled blank nodes come from one counter, so they never clash |
| 4.2.1 | Predicate-object lists (`;`) | `POS`, `expandPOs`, `TriplesS` | full |  |
| 4.2.2 | Object lists (`,`), combined with `;` | `expandObjs` | full | an object's own triples follow the triple that uses it (order of the 4.1.4 example) |
| 4.2.3 | RDF collections `( ... )` with allocated blank nodes; `()` = rdf:nil; nested collections | `NodeS.coll`, `expandCells` | full | reproduces the blank node allocation and triple order of both 4.2.3 examples exactly |
| 4.2.4 | Keyword `a` = rdf:type | `VerbS.a`, `expandVerb` | full |  |
| 18.2.2.2 | Collect FILTERs into FS; translate EXISTS / NOT EXISTS | `trFilters`, `trE` | full | EXISTS translated in every expression (see Observations) |
| 18.2.2.3 | Path expression translation table (11 rows incl. 3 NPS forms) | `trPath` | full |  |
| 18.2.2.4 | Path pattern translation (link, inv(iri), seq, Path) with fresh ?V, preference order | `trPP`, `freshVar` | full | seq row as corrected by errata-query-18 |
| 18.2.2.5 | Adjacent triple patterns form BGP(triples) | `groupAdj`, `trTriples`, `trSeq` (pending) | full | triples blocks separated only by FILTER are adjacent after filter collection |
| 18.2.2.6 | GroupOrUnionGraphPattern (A := Union(A, Translate(G))) | `trAlts` | full |  |
| 18.2.2.6 | GraphGraphPattern (IRI and Var) | `trSeq` (`.graph`) | full |  |
| 18.2.2.6 | GroupGraphPattern: OPTIONAL with Filter(F, A2) test | `trSeq` (`.optional`) | full |  |
| 18.2.2.6 | GroupGraphPattern: MINUS | `trSeq` (`.minus`) | full |  |
| 18.2.2.6 | GroupGraphPattern: BIND → Extend | `trSeq` (`.bind`) | full |  |
| 18.2.2.6 | GroupGraphPattern: any other form → Join(G, Translate(E)); lexical order (errata-query-2) | `trSeq` | full |  |
| 18.2.2.6 | InlineData → multiset 'data', UNDEF omitted | `dataOf`, `Alg.table` | full |  |
| 18.2.2.6 | SubSelect → ToMultiset(Translate(SubSelect)) | `trGGP` (`.subSelect`), `trSubQ` | full |  |
| 18.2.2.7 | Filters of group: Filter(conjunction of FS, G) | `conj`, `trGGP` | full | conjunction is left-nested `&&` (parameter symbol `andFn`) |
| 18.2.2.8 | Simplification join(Z, A) → A, join(A, Z) → A | `simpA`, `isZ` | full | applied everywhere, bottom-up |
| 18.2.3 | 13 examples of mapped graph patterns | `gp1`–`gp13` examples | full | validation; see Observations for printed discrepancies |
| 18.2.4 | Order: Grouping, Aggregates, HAVING, VALUES, Select expressions | `finishLevel` | full |  |
| 18.2.4.1 | Step GROUP BY: Group(exprlist, P) or Group((1), P) | `finishLevel` | full | GROUP BY (expr AS v): only expr used (see Observations) |
| 18.2.4.1 | Step Aggregates: Sample(V) replacement, Ai := Aggregation(...), aggi, E, AggregateJoin | `sampleVars`, `repAgg`, `allocAgg`, `finishLevel` | full | "unaggregated variable" and "variable appearing outside of an aggregate" interpreted (errata-query-14) |
| 18.2.4.1 | Example SUM/COUNT GROUP BY ?a | example `qAgg` | full | validation |
| 18.2.4.2 | HAVING → Filter(E, P) for each | `finishLevel` | full |  |
| 18.2.4.3 | Trailing VALUES → Join(P, ToMultiSet(data)) | `finishLevel` | full |  |
| 18.2.4.4 | SELECT expressions: VS, PV, E, syntax error, Extend | `finishLevel` | full | VS ("all variables visible in the pattern ... Not visible: only in filter, exists/not exists, masked by a subselect, non-projected GROUP variables, only in the right hand side of MINUS") is the 18.2.1 in-scope set, which excludes exactly these, or the GROUP BY variables when grouping (was simplified; the "not visible" list was re-read in the completion pass) |
| 18.2.5 | Order of modifiers; ToList | `finishLevel` | full |  |
| 18.2.5.1 | ORDER BY → OrderBy(M, comparators) | `finishLevel`, `Alg.orderBy` | full |  |
| 18.2.5.2 | Projection → Project(M, PV) | `finishLevel` | full | "all named variables that are in-scope in the query if SELECT * used": PV := VS, which holds only variables of the syntax |
| 18.2.5.3 | DISTINCT | `finishLevel` | full |  |
| 18.2.5.4 | REDUCED | `finishLevel` | full |  |
| 18.2.5.5 | OFFSET/LIMIT → Slice(M, start, length), defaults | `finishLevel`, `opSlice` | full | default length = rest of sequence (`none`) |
| 18.2.5.6 | Final algebra expression M | `translate` | full |  |
| 18.3 | Multiset, card[Ω](μ) | `Multiset`, `card`, `MsEq`, `msEqB` | full | lists up to permutation |
| 18.3 | μ0, Ω0 (join identity), μ(x), Ω(x) | `mu0`, `Omega0`, `muSingle`, `omegaSingle` | full |  |
| 18.3 | Compatible mappings | `Compatible` (Prop), `compatible` (Bool) | full | agreement of the two not proved |
| 18.3 | merge(μ1, μ2) = μ1 ∪ μ2 | `merge` | full |  |
| 18.3.1 | Pattern instance mapping P(x) = μ(σ(x)) | `applyP`, `instTP` | full |  |
| 18.3.1 | BGP matching: μ solution iff P(BGP) ⊆ G, μ restriction to vars | `IsBGPSolution`, `InstSubgraph`, `evalBGP`, `evalBGPDef` | full | declarative and two executable versions; agreement checked on examples only |
| 18.3.1 | card = number of distinct instance mappings σ | `BGPCard`, `evalBGP` | full | σ counted on the blank nodes of the BGP (see Observations) |
| 18.3.1 | Empty BGP gives Ω0 | `evalBGP_empty` | full |  |
| 18.3.2 | Scoping graph: graph-equivalent to AG, no shared blank nodes with DS or BGP; same for all solutions | `IsScopingGraph`, `Dataset.shiftB`, `shiftB_isScoping`, `evalAbstractScoped` | full |  |
| 18.3.2 | Subgraph-match criterion, redundancy remarks | - | informative | informative |
| 18.4 | eval(Path(X, PP, Y)), Var(x1..xn), x:term / x:var / x:path, active graph implicit | `evalPath`, `TV.vars` | full |  |
| 18.4 | Predicate property path (BGP {X iri Y}; 4 special cases) | `evalPath` (`.link`) | full | the 4 cases follow from the BGP rule; each is checked in `Completion` |
| 18.4 | Inverse property path | `evalPath` (`.inv`) | full |  |
| 18.4 | Sequence property path (Join, fresh V, Project to Var(X,Y)) | `evalPath` (`.seq`) | full |  |
| 18.4 | Alternative property path (Union) | `evalPath` (`.alt`) | full |  |
| 18.4 | Node set nodes(G) | `nodes` | full |  |
| 18.4 | ZeroOrOnePath (4 cases) | `evalPath` (`.zeroOrOne`) | full | set-valued (`dedup`) |
| 18.4 | Function ALP (both forms), V a set (errata-query-1) | `alp`, `alpGo` | full | fuel = number of nodes + 2 (sufficiency argued, not proved) |
| 18.4 | ZeroOrMorePath (4 cases) | `evalPath` (`.zeroOrMore`) | full | inv(path) unfolded by the inverse definition |
| 18.4 | OneOrMorePath (4 cases) | `evalPath` (`.oneOrMore`) | full |  |
| 18.4 | NegatedPropertySet, μ'(μ, x) | `NPSLiteral`, `muPrime`, `evalPath` (`.nps`) | simplified | literal Prop kept; the executable version restricts dom(μ) to Var(x, y) (the literal text has no bound: earlier finding SPARQLQUERY-4) |
| 18.5 | Filter | `opFilter`, `ebvTrue` | full | EBV is a parameter (`ExprSem.ebv`) |
| 18.5 | Join (with cardinality) | `opJoin` | full |  |
| 18.5 | Diff | `opDiff`, `opDiffErrata12` | full | literal and errata-query-12 versions |
| 18.5 | LeftJoin = Filter(Join) ∪ Diff; cardinality | `opLeftJoin`, `leftJoin_card` | full |  |
| 18.5 | LeftJoin "written in full" | `opLeftJoinWrittenInFull` | full | as printed (errata-query-7) |
| 18.5 | Union (with cardinality) | `opUnion`, `union_card` | full |  |
| 18.5 | Minus (with disjoint-domain clause) and its rationale | `opMinus`, `minus_unit_right`, `minus_without_disjoint_clause` | full |  |
| 18.5 | Extend (three clauses), Extend on multisets | `extendOne`, `opExtend`, `extend_undefined` | full | "undefined" is `Err.extendUndefined` |
| 18.5 | ToList (any order) | `opToList`, `Choice.perm` | full | order chosen by an oracle; constraint in `Choice.Admissible` |
| 18.5 | OrderBy | `opOrderBy`, `keyLt`, `Choice.sortBy`, `SortedBy` | full | ordering of 15.1 is a parameter (`orderLt`) |
| 18.5 | Project, order preservation | `opProject`, `project_length` | full |  |
| 18.5 | Distinct (card 1), order preservation | `opDistinct`, `distinct_card`, `distinct_sublist` | full | keeps first occurrences; the result is a subsequence of the input (proved) |
| 18.5 | Reduced (card between 1 and card[Ψ]) | `opReduced`, `Choice.reduce`, `Choice.Admissible` | full |  |
| 18.5 | "The order of Reduced(Ψ) must preserve any ordering given by OrderBy" | `Choice.Admissible.reduce_order`, `default_reduce_order` | full | read as: a subsequence of the input; added in the completion pass |
| 18.5 | Slice | `opSlice`, `slice_get` | full |  |
| 18.5 | ToMultiSet / ToMultiset | `opToMultiSet` | full |  |
| 18.5 | Exists: true iff pattern evaluates to non-empty sequence | `evalE` (`.existsE`) | full |  |
| 18.5.1 | Group | `opGroup` | full | groups kept as multisets |
| 18.5.1 | ListEval (retains errors; unbound → error) | `listEval` | full | "ListEval((unbound), μ) = (error)" checked in `Completion` |
| 18.5.1 | Note: "errors may be used to group, solutions containing error values are removed at projection time" | `opGroup` (error keys), `opAggregateJoin`, `extendOne` | full | a mapping cannot hold an error value: an error leaves the variable unbound and the solution is kept (Observations 34) |
| 18.5.1 | Aggregation (M(Ω), F(Ω), DISTINCT, COUNT(*) special case) | `opAggregation` | full |  |
| 18.5.1 | scalarvals (e.g. separator) | `opAggregation`, `setGroupConcat` | full |  |
| 18.5.1 | Aggregation example (ex:agg) | example (`Ωagg`) | full | validation, `ex:agg` renders its input |
| 18.5.1 | AggregateJoin | `opAggregateJoin` | full | temporary variable names passed explicitly |
| 18.5.1 | Flatten | `flatten` | full |  |
| 18.5.1.1 | Set functions, local extensions | `SetFn`, `applySetFn`, `ExprSem.extAgg` | parameter | extensions only |
| 18.5.1.2 | Count | `setCount` | full |  |
| 18.5.1.3 | Sum (op:numeric-add, recursion, empty = 0) | `setSum`, `sumSeq`, `addOpt` | full | op:numeric-add is a parameter |
| 18.5.1.3 | Type promotion "as per the op:numeric-add function, applied transitively" (1, 2.0e0, 3.0 sum to 6.0 float) | `ExprSem.numericAdd` | parameter | XPath numeric promotion; the stand-in instance has integers only |
| 18.5.1.4 | Avg | `setAvg` | full | division is a parameter |
| 18.5.1.5 | Min (ORDER BY ASC, S0; Min({}) = error) | `setMin` | full |  |
| 18.5.1.6 | Max (ORDER BY DESC, S0; Max({}) = error) | `setMax` | full |  |
| 18.5.1.7 | GroupConcat (separator default, three clauses) | `setGroupConcat`, `groupConcatSeq` | full | CONCAT is a parameter |
| 18.5.1.8 | Sample | `setSample`, `Choice.pick` | full |  |
| 18.6 | eval(D(G), ·) notation, D, D(G), D[i] | `eval`, `namedGraph` | full |  |
| 18.6 | Evaluation of BGP | `eval` (`.bgp`) | full |  |
| 18.6 | Evaluation of property path pattern | `eval` (`.path`) | full |  |
| 18.6 | Evaluation of Filter | `eval` (`.filter`) | full |  |
| 18.6 | Substitute | `substA`, `substE`, `substTV` | full | positions that admit only a variable give `none` (ill-formed) |
| 18.6 | Evaluation of Exists | `evalE` (`.existsE`) | full |  |
| 18.6 | Evaluation of Join | `eval` (`.join`) | full |  |
| 18.6 | Evaluation of LeftJoin | `eval` (`.leftJoin`) | full |  |
| 18.6 | Evaluation of Union | `eval` (`.union`) | full |  |
| 18.6 | Evaluation of Graph (IRI named, IRI not named, var) | `eval` (`.graph`) | full |  |
| 18.6 | Evaluation of Group | `eval` (`.group`) | full |  |
| 18.6 | Evaluation of Aggregation | `eval` (`.aggregation`) | full | argument is the Group node (errata-query-11) |
| 18.6 | Evaluation of AggregateJoin (errors ignored) | `eval` (`.aggregateJoin`) | full |  |
| 18.6 | Evaluation of Extend | `eval` (`.extend`) | full |  |
| 18.6 | Evaluation of ToList, Distinct, Reduced, Project, OrderBy, ToMultiSet, Slice | `eval` | full |  |
| 18.6 | (no rule given) Evaluation of Minus | `eval` (`.minus`) | full | rule supplied: Minus(eval(D(G), P1), eval(D(G), P2)), as the SPARQL 1.2 draft adds (w3c/sparql-query#357); Observations 22 |
| 18.6 | (no rule given) Evaluation of the inline-data multiset | `eval` (`.table`) | full | rule supplied: the data evaluates to itself; Observations 22 |
| Fed. Query 3.2 | Evaluation of a Service Pattern: "eval(D(G), Service(IRI,P,SilentOp)) = Invocation( iri, P, SilentOp )"; Ω0 on failure when SilentOp is true, otherwise error | `eval` (`.service`), `Err.serviceFailed` | full | SERVICE ?var has no official semantics (Federated Query 4 is informative): evaluation fails; checked in `Completion` |
| Fed. Query 3.1 | Translation: "If E is of the form SERVICE [SILENT] IRI {P}: Let G := Join(G, Service(IRI, Transform(P), SilentOp))" | `trSeq` (`.service`) | full | both 3.2.1 examples checked (Observations 32, 33) |
| 18.7 | BGP equivalence (bijection on blank nodes) | `BGPEquiv`, `TriplePattern.renameB` | full |  |
| 18.7 | Entailment regime: well-formed graphs, entailment relation | `EntailmentRegime` | parameter |  |
| 18.7 | Inconsistent graphs; effect not covered | `EntailmentRegime.Consistent` | parameter |  |
| 18.7 | Solutions uniquely determined up to RDF graph equivalence; Eval-E | `EntailmentRegime.Unique`, `EntailmentRegime.EvalE` | full |  |
| 18.7 | Condition 1 (scoping graph E-equivalent to AG) | `EntailmentRegime.Cond1` | full |  |
| 18.7 | Condition 2 (μ(BGP) well-formed) | `EntailmentRegime.Cond2`, `instBGP` | full |  |
| 18.7 | Condition 3 (SG E-entails SG ∪ μ1(BGP1) ∪ ...) | `EntailmentRegime.Cond3` | full |  |
| 18.7 | Condition 4 (should prevent trivial infinite solution multisets) | - | omitted | recommendation without formal content |
| 18.7.1 | Note (b): simplified condition 3 without blank node bindings | `EntailmentRegime.Cond3NoBNodes` | full |  |
| 18.7.1 | Notes (a), (c), (d), (e) | - | informative | informative |
| 18.7.1 | Simple entailment satisfies condition 3 (the proof sketch) | `SimplyEntails`, `simplyEntailsB`, `simpleScoping`, `Sol3`, `sumSigma`, `simple_cond3` | full | proved from the sketch's own starting point (an instance mapping σi with Pi(BGPi) ⊆ SG for each μi); simple entailment via the interpolation lemma. Was simplified (checked on one example) |
| — | SERVICE Invocation: "executing query SELECT * WHERE Q against the service endpoint ... according to the SPARQL protocol" (Federated Query 3.2) | `Ctx.service` | parameter | remote execution and the SPARQL protocol |
| — | Section 17 operators, EBV, op:numeric-add/divide, CONCAT, 15.1 ordering | `ExprSem` | parameter | small concrete instance `semEx` in `Examples` |
| — | Nondeterminism (ToList, OrderBy ties, Reduced, Sample, GroupConcat order) | `Choice`, `Choice.Admissible`, `defaultChoice` | full | one functional oracle: equal inputs get equal choices |
| errata-query-16 | Suggested "SHOULD": SAMPLE returns a defined value in preference to an error | `SamplePrefersDefined`, `default_sample_not_preferring` | full | the default oracle does not follow it; a polymorphic oracle cannot inspect errors, so no `Choice` of this model follows it for every input |

## Validation

All checks are in `Owl2Verify/SemWeb/Full/SparqlAlgebra/Examples.lean` and (completion pass) `Completion.lean`, proved by `rfl`, `decide`, `decide +kernel` or short proofs, with the small expression instance `semEx` (integers, booleans, simple literals) and the default choices. Expected values are taken from the specification text or the test-suite result files.

- 18.2.3, all 13 worked examples of mapped graph patterns, before and (where printed) after simplification: `gp1`–`gp13`, plus both forms of errata-query-9 (`gp11`, `gp11b`) and a check that the printed `gp11` form is not produced.
- 18.2.2.1 expansion of `;` and `a`; 18.2.2.3 table rows (NPS forms, `*` over a sequence); 18.2.2.4 examples "?s :p/:q ?o", "?s :p* ?o", ":list rdf:rest*/rdf:first ?member" (`gpP1`–`gpP3`) and the inv(iri) row (`gpP4`).
- 18.3.1: multiplicity = number of blank-node instance mappings (`card ... = 2`); `evalBGP` agrees with the literal enumeration `evalBGPDef` on three patterns (`msEqB`); empty BGP gives Ω0 (`evalBGP_empty`); literal subjects match nothing.
- 18.3.2: `shiftB_isScoping` (renaming by an offset gives a scoping graph); the scoped evaluation is used in the blank-node EXISTS example.
- 18.4: the rdf:rest*/rdf:first query end to end; OneOrMorePath on a cycle (ALP terminates, distinct nodes); ZeroOrMorePath from a term outside the graph and with a constant object; ZeroOrOnePath var-var; sequence; NPS; inverse; `nps_literal_unbounded`.
- 18.5: `join_unit_left`, `join_unit_right` (Ω0 is the join identity), Join cardinality as sum of products, `leftJoin_card`, `union_card`, `minus_unit_right` and `minus_without_disjoint_clause` (the stated rationale of the Minus domain clause), Minus examples, `distinct_card`, `slice_get`, `project_length`, `extend_undefined`, ToMultiSet ∘ ToList; default choices: `default_perm_ok`, `default_sortBy_perm`, `default_reduce_card`, `default_pick_mem`.
- 18.5.1: the Group and Aggregation example with (?x ?y ?z) and `ex:agg` (exact printed values); Sum({1,2,3}) = 6, Sum({}) = 0, Avg({1,2,3}) = 2, Avg({}) = 0, Count removes errors, Min/Max, Min({}) = error, GroupConcat "a.b.c" and the default space separator, Sample with two admissible choices giving "a" and "c", Sample({}) = error.
- 18.2.4.1 example (SUM and COUNT with GROUP BY ?a): the translated algebra term matches A1, A2, AggregateJoin(A) and the Extend steps; evaluated on data; HAVING, bare GROUP BY variable, ORDER BY DESC with LIMIT, DISTINCT, and the 18.2.4.4 syntax error.
- 18.6: Graph(?g, P), Graph(IRI, P) for a named and an unnamed IRI; EXISTS through substitute.
- 18.1.3 dataset merge of named graphs.
- 18.7: condition 3 for simple entailment on one example (`simplyEntailsB`), and a non-entailment.
- Test suite (w3c/rdf-tests, sparql11): negation/part-minuend (expected result reproduced exactly); aggregates/agg-empty-group-count-1 (reproduced: no result); aggregates/agg-empty-group-count-2 and agg-avg-03 (the literal Section 18 gives no result where the tests expect one row: errata-query-21).
- Earlier fragment findings re-derived on the full model: SPARQLQUERY-1 (`qBindEx`: passes the scope checks, evaluation ill-formed), SPARQLQUERY-2 (`qValAs`: Extend undefined), SPARQLQUERY-4 (`nps_literal_unbounded`), SPARQLQUERY-5 (`qBn`: ?x bound to a blank node), SPARQLQUERY-8 (COUNT(*) on empty data: no row; on `{}` one row), SPARQLQUERY-9 (`qNest`: the two simplification readings differ), SPARQLQUERY-10 (LeftJoin written in full; BIND example). Also errata-query-12 (Diff with an error).
- Observations 10, 16, 17: `bnode_path_endpoint`, `group_by_as_unbound`, `agg_join_no_aggregates`.
- Completion pass (`Completion.lean`):
  - section 4 (18.2.2.1): the three ways to write the same IRI (4.1.1, 4.2), `ns:id\=123`, an undeclared prefix, every literal abbreviation of 4.1.2 (`1`, `1.3`, `1.300`, `1.0e6`, `true`, `false`, `'chat'@fr`, `"abc"^^appNS:appDataType`), `[ :p "v" ] :q "w"`, `[ :p "v" ] .`, `[] :p "v"`, `:x :q [ :p "v" ]`, the `[ foaf:name ?name ; foaf:mbox <mailto:alice@example.org> ]` example, the `;` and `,` example of 4.2.2, both collection examples of 4.2.3 with the exact blank nodes b0 to b4 and triple order, `()`, the `a` example of 4.2.4, blank node labels, a path with prefixed names;
  - Federated Query 3.2.1: both translation examples (with the first group the printed form omits); evaluation of SERVICE for a successful invocation, a failed SILENT one (Ω0, and the rest of the group unaffected), a failed non-silent one and SERVICE ?var (error);
  - 18.4: the four special cases of the predicate property path; 18.1.7: a path does not span two named graphs; 18.5.1: ListEval of an unbound variable;
  - 18.5: `distinct_sublist`, `default_reduce_order`; errata-query-16: `default_sample_not_preferring`;
  - 18.7.1: `simple_cond3` (condition 3 for simple entailment, `SimpleEntailment.lean`);
  - test suite (expected results from the .srx files): property-path pp11 (two rows ?x = in:c), pp14 (six rows in ORDER BY order), path-2-2 on data-diamond and on data-diamond-loop (three distinct nodes each, compared as multisets), exists01 (three rows), grouping group01 (s1, s2), subquery sq11 (six labels in order, with a `[ ... ]` blank node in the query and DISTINCT, ORDER BY, LIMIT in the subquery). All queries are written in section 4 syntax and expanded by `Abbrev`. All seven agree with the expected results.

## Stated claims not proved

- Canonical form of mappings: that `Mu.insert`, `merge`, `Mu.restrict` and `Mu.ofList` keep mappings sorted (`Canon`) is not proved; Lean equality of mappings is equality of partial functions only on canonical lists. All example results are canonical by construction. `Compatible` (Prop) and `compatible` (Bool) are not proved equivalent.
- 18.3.1: that `evalBGP` (backtracking) gives exactly the solutions and cardinalities of the definition (`IsBGPSolution`, `BGPCard`) is not proved; it is checked against the literal enumeration `evalBGPDef` on three examples.
- 18.4: that the fuel of ALP (number of nodes + 2) never runs out is argued (every visited term is in nodes(G) or the start term, and the recursion depth is bounded by the number of distinct visited terms), not proved.
- 18.5 OrderBy: that the default oracle (stable insertion sort) produces a sequence satisfying the ordering condition (`Choice.Admissible.sortBy_sorted`) is not proved (it needs the 15.1 ordering to be a strict weak order, which it is not in general). The other admissibility fields are proved for the default oracle (`default_perm_ok`, `default_sortBy_perm`, `default_reduce_card`, `default_pick_mem`).
- 18.2.2.8 "The empty graph pattern Z is the identity for join" is proved at the operator level (`join_unit_left`, `join_unit_right` for canonical mappings); that `simpA` preserves `eval` for whole algebra expressions is not proved.
- 18.5 LeftJoin "As these are distinct, the cardinality of LeftJoin is cardinality of these individual components" is proved only as the cardinality sum (`leftJoin_card`), not the disjointness of the parts.
- 18.7.1: condition 3 for simple entailment is proved (`simple_cond3`) from the sketch's starting point, an instance mapping σi with Pi(BGPi) ⊆ SG for each μi. Not formalised: the step from "μi in Eval-E(SG, BGP)" and "BGPi equivalent to BGP" to that σi (renaming the blank nodes of BGP), and the claims that conditions 1 and 2 hold for simple entailment ("which satisfies the first condition"; every graph is well-formed), which the text treats as immediate.
- Federated Query 3.2 is transcribed as stated; nothing there is a claim to prove.
- 18.3.1: "Any pattern instance mapping defines a unique solution mapping and a unique RDF instance mapping" is true by construction of `applyP` (a pair (σ, μ)); not stated as a theorem.

## Observations

Each entry: quote, choice made, relation to the errata and to the earlier audit (`audit/semweb/sparql-query.md`).

1. 18.2.2.4 "X seq(P, Q) Y | X P ?V . ?V Q P". The printed row puts the path P in an object position; cannot be transcribed. Choice: "?V Q Y" (`trPP`). Known: errata-query-18. Review (NSQ-1): KNOWN, errata-query-18; typo.
2. 18.2.3 BIND example "{ ?s :p ?v . {} BIND (2*?v AS ?v2) }" printed as "Join( BGP(?s :p ?v), ?v2, 2*?v) , Extend({}, ?v2, 2*?v) )" (ill-formed). Choice: follow the algorithm; it gives the errata form (checked, `gp11`). Known: errata-query-9; earlier audit SPARQLQUERY-10. Review (NSQ-2): already audited (SPARQLQUERY-10, errata-query-9).
3. 18.5 LeftJoin "written in full", third clause "∃ μ2 in Ω2 ... is false". Disagrees with Filter ∪ Diff (example). Choice: the definition is `opLeftJoin`; the expansion is kept as `opLeftJoinWrittenInFull`. Known: errata-query-7, -7a; earlier SPARQLQUERY-10. Review (NSQ-3): already audited (SPARQLQUERY-10, errata-query-7/7a).
4. 18.5 Diff "expr(merge(μ, μ')) has an effective boolean value of false". With an error-valued expression the mapping is in neither part of LeftJoin (example). Choice: literal `opDiff`, clarified `opDiffErrata12`; evaluation uses the literal one. Known: errata-query-12. Review (NSQ-4): KNOWN, errata-query-12; all five engines tested follow the errata reading.
5. 18.5 Filter(expr, Ω, D(G)) has a third argument the operator does not use. Choice: the dataset is carried by the expression evaluator. Known: errata-query-13. Review (NSQ-5): KNOWN, errata-query-13; editorial.
6. 18.4 ALP "Let V = empty multiset" while V is used as a set. Choice: set. Known: errata-query-1. Review (NSQ-6): KNOWN, errata-query-1; editorial.
7. 18.4 "Let eval(x:term, path) be the evaluation of 'path', starting at RDF term x, and returning a multiset of RDF terms reached by repeated matches of path". ALP uses it for one step and does the repetition itself. Choice: one application of the path. New (editorial wording). Review (NSQ-7): KNOWN, w3c/sparql-query#352 (open, still in the SPARQL 1.2 draft); no effect under the one-step reading used here.
8. 18.4 NPS "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G ... }" puts no bound on dom(μ). Choice: literal Prop `NPSLiteral` (with `nps_literal_unbounded`), executable version with dom(μ) = Var(x, y) as a set. Known: w3c/sparql-query#395; earlier SPARQLQUERY-4. Review (NSQ-8): already audited (SPARQLQUERY-4, w3c/sparql-query#395).
9. 18.4 ZeroOrMorePath var-var "{ { (vx, t), (vy, n) } | ... }" is not a mapping when vx and vy are the same variable and t ≠ n. Choice: keep only compatible pairs (`bindEnds`). Earlier audit: rejected as editorial. Review (NSQ-9): already audited (rejected candidate of the earlier audit).
10. 18.2.2.4 / 18.4: path endpoints "X and Y are RDF terms or variables"; a blank node is an RDF term, so `_:b :p* ?y` is evaluated with `x:term` = the query's blank node. ALP adds _:b itself (zero-length path), so ?y = _:b is an answer although _:b is a blank node of the query that (by 18.3.2) occurs in no graph; the one-step matches go through the BGP rule ("eval(Path(X, link(iri), Y)) = evaluation of basic graph pattern {X iri Y}"), where the same blank node acts as a variable, so ?y also takes every node with an incoming :p. Over { :a :p :b . :b :p :a } the answers are _:b, :b, :a, whereas `_:b :p ?y` (a triple pattern after 18.2.2.4) gives :b, :a. Choice: literal (theorem `bnode_path_endpoint`). Not in the errata (errata-query-17 is about label reuse only); not in the earlier audit; not checked against the issue tracker. Possible new defect (low impact; implementations treat the blank node as a variable throughout). Review (NSQ-10): KNOWN, not new: w3c/sparql-query#393, #394, #402; fixed in the SPARQL 1.2 draft by PR #417 (query blank nodes replaced by fresh variables). All five engines tested treat the blank node as a variable. The Lean theorem states the literal 1.1 result and no longer calls it a new defect.
11. 18.2.2.2 gives the EXISTS / NOT EXISTS translation only "For each form FILTER(expr)"; EXISTS may also occur in BIND, SELECT expressions, HAVING and ORDER BY, for which no step translates it. Choice: translate in every expression (`trE`). Not in the errata; not checked against the tracker. Review (NSQ-11): confirmed, narrow (intended reading clear; nothing in errata, trackers or the 1.2 draft); all five engines evaluate EXISTS in BIND.
12. 18.2.2.5 "any adjacent triple patterns are collected together": whether triples blocks separated by a FILTER are adjacent is not said. Choice: FILTERs are collected first (summary order), so such blocks are merged into one BGP. No effect on results. Review (NSQ-12): confirmed, narrow; no effect (all five engines treat such blocks as one BGP).
13. 18.2.3 printed unsimplified forms omit the outer Join(Z, ·) that the algorithm produces for a group containing a UNION (`gp3`), the union-of-three example has misplaced parentheses ("Union( Union( BGP(?s :p1 ?v1) , BGP(?s :p2 ?v2), BGP(?s :p3 ?v3))"), and the subquery example omits ToList ("ToMultiSet( Distinct(Project(BGP(?o ?p ?z), {?o})) )") although 18.2.5 inserts it (`gp13`). Choice: the algorithm. New, editorial. Review (NSQ-13): confirmed, narrow (examples only); partly reported in w3c/sparql-query#246 (open); the 1.2 draft corrects the Union nesting.
14. 18.2.4.1 "Global i := 1 # Initially 1 for each query processed" and "A := Ai, ..., Ai-1", while AggregateJoin names its results agg1 ... aggn by position ("{ agg1→val1, ..., aggn→valn | ... }"). If i is global across query levels, the variables replaced in the query (aggi) and the names AggregateJoin produces disagree at every level but the first; "A := Ai, ..., Ai-1" should read "A1, ..., Ai-1". Choice: i restarts at 1 for each query level and AggregateJoin carries the variable names explicitly. New, editorial. Review (NSQ-14): KNOWN, w3c/sparql-query#247 (open); editorial.
15. 18.2.4.1 "For each unaggregated variable V in X: Replace V with Sample(V)" and then "For each variable V appearing outside of an aggregate: Ai := Aggregation(V, Sample, {}, G); E := E append (V, aggi)". After the first replacement no variable of X is outside an aggregate. Choice: "unaggregated" = outside every aggregate; the second loop is read as the bare-variable SELECT items. Known: errata-query-14. Review (NSQ-15): KNOWN, errata-query-14 and w3c/sparql-query#165; engines disagree (most reject the query, rdflib samples).
16. 18.2.1 "GROUP BY (expr AS v): v is in-scope", but 18.2.4.1 only forms "Group(exprlist, P)": no step binds v. With the literal text, `SELECT ?v ... GROUP BY (?x AS ?v)` turns ?v into Sample(?v), which is unbound in every group, so ?v is never bound. Choice: literal (only expr is used, `trGroups`). Not in the errata; not in the earlier audit; not checked against the tracker. Possible new defect (it contradicts the scope table). Review (NSQ-16): confirmed, narrow: section 11.2 states the intended meaning ("equivalent to { ... BIND (?x + ?y AS ?z) } GROUP BY ?z"), so a careful reader has a clear intent, but the 18.2.4.1 algorithm (unchanged in the 1.2 draft) does not realise it. No erratum or issue. Jena, RDF4J, rdflib and Comunica bind ?v; Oxigraph 0.5.14 follows the literal text and rejects the query.
17. 18.2.4.1 + 18.5.1 AggregateJoin: when a grouped query has no aggregate and no bare SELECT variable (for example `SELECT (1 AS ?one) WHERE { ?a rdf:value ?val } GROUP BY ?a`), A is empty, so AggregateJoin() has no keys and the query has no solution at all, one per group being expected. Choice: literal (example `agg_join_no_aggregates`). Not in the errata; not in the earlier audit; not checked against the tracker. Possible new defect (low impact). Review (NSQ-17): confirmed against the normative text (low impact); no erratum or issue; unchanged in the 1.2 draft. Engines that evaluate such queries give one row per group; Oxigraph 0.5.14 rejects ASK/CONSTRUCT with GROUP BY.
18. 18.5.1 Group "{ μ' | μ' in Ω, ListEval(exprlist, μ) = ListEval(exprlist, μ') }" is a set-builder, but Count(*) needs "card[Ω]" of the group with multiplicities. Choice: groups are multisets. Related to errata-query-11 (set vs multiset in Aggregation). Review (NSQ-18): KNOWN, errata-query-11 and w3c/sparql-query#95; all five engines keep multiplicities.
19. 18.5.1 / 18.2.4.1: Group over no solutions gives no group, so implicit grouping gives no row (`COUNT(*)` and `AVG` on empty data). Test-suite cases agg-empty-group-count-2 and agg-avg-03 expect one row; the literal model gives none. Known: errata-query-21; earlier SPARQLQUERY-8. Review (NSQ-19): already audited (SPARQLQUERY-8, errata-query-21).
20. 18.5.1.5 Min "ordered as per the ORDER BY ASC clause. Min(S) = S0" on Flatten(M), which retains error values; errors sort first, so Min returns an error whenever one member errs, while Max ignores it. Choice: literal. Known: errata-query-6, -23. Review (NSQ-20): KNOWN, errata-query-6 and -23; engines disagree.
21. 18.3.1 "card[Ω](μ) = card[Ω](number of distinct RDF instance mappings, σ, ...)" (the left side is repeated inside) and σ is not restricted to the blank nodes of the BGP; with unrestricted σ the count is infinite. Choice: count σ restricted to the blank nodes of the BGP (`BGPCard`). New (editorial); not in the earlier audit. Review (NSQ-21): confirmed, narrow; the definition is replaced in the 1.2 draft (PR #417).
22. 18.6 lists no evaluation rule for Minus, for the inline-data multiset, or for SERVICE. Choice: Minus evaluates both sides and applies the operator; data evaluates to itself; SERVICE is a parameter. New (editorial omission); not in the earlier audit. Review (NSQ-22): Minus KNOWN (w3c/sparql-query#269, rule added by #357 in the 1.2 draft); SERVICE refuted: SPARQL 1.1 Federated Query 3.2 defines "eval(D(G), Service(IRI,P,SilentOp)) = Invocation( iri, P, SilentOp )", now transcribed (`eval`, `.service`); the inline-data multiset still has no rule in the 1.2 draft (#231 related).
23. 18.6 "eval(D(G), ToMultiSet(L)) = ToMultiSet(eval(D), M))": unbalanced and uses M for L. Choice: ToMultiSet(eval(D(G), L)). New (typographical). Also 18.6 Evaluation of Aggregation is stated with P instead of Group(exprlist, P): errata-query-11. Review (NSQ-23): KNOWN, w3c/sparql-query#213, fixed by #214; typo.
24. 18.6 substitute "replacing every occurrence of a variable v in pattern by μ(v)": some algebra positions only admit variables (Extend target, Project variables) and the inline data of VALUES has variables but no pattern occurrences. Choice: replacement in a variable-only position gives an ill-formed expression (`Err.illFormed`); inline data is left unchanged. Known: errata-query-8, -10; earlier SPARQLQUERY-1 (reproduced: `qBindEx`). Review (NSQ-24): already audited (SPARQLQUERY-1, errata-query-8/10).
25. 18.6 substitute puts blank nodes of the data into EXISTS patterns, where 18.3.1 treats them as existential. Choice: literal (reproduced: `qBn` gives ?x = _:1). Known: CG report Issue 3, w3c/sparql-query#74; earlier SPARQLQUERY-5. Review (NSQ-25): already audited (SPARQLQUERY-5).
26. 18.2.4.4 "variable must not appear in VS nor in PV" checks only the pattern, while 18.2.1 says "The variable v must not be in-scope at the point of the (expr AS v) form"; a trailing VALUES on the same variable passes the check and gives an undefined Extend. Choice: literal 18.2.4.4 check (reproduced: `qValAs`). Earlier SPARQLQUERY-2 (partly known, w3c/sparql-query#215). Review (NSQ-26): already audited (SPARQLQUERY-2, w3c/sparql-query#215).
27. 18.2.2 "the point at which the simplification step is applied leads to ambiguous transformation". Choice: both readings (`during` flag); they differ on the earlier witness (reproduced: `qNest`). Known (stated in the text); earlier SPARQLQUERY-9. Review (NSQ-27): already audited (SPARQLQUERY-9).
28. 18.5 Project/Distinct "must preserve any ordering given by OrderBy". Choice: both preserve list order. Known: errata-query-20 (unclear when ordering uses non-projected variables). Review (NSQ-28): KNOWN, errata-query-20.
29. 18.2.2.6 InlineData "omitting a binding if the BindingValue is the word UNDEF": the grammar term is DataBlockValue. Choice: UNDEF is `none`. Known: errata-query-19. Review (NSQ-29): KNOWN, errata-query-19; typo.
30. 18.2.5.5 "length defaults to (size(M)-start)" refers to the size of the evaluated sequence inside the translation. Choice: `none` = to the end. New (editorial). Review (NSQ-30): confirmed, narrow; editorial, no effect.
31. Nondeterminism (ToList order, OrderBy ties, Reduced, Sample, GroupConcat order) is modelled by one functional oracle, so equal inputs at different places get the same choice, which the text does not require. This narrows the set of allowed answers; it is a modelling limit, not a specification issue. Review: refuted, a modelling limit, not a claim about the specification.
32. SPARQL 1.1 Federated Query 3.1 extends the GroupGraphPattern algorithm with "If E is of the form SERVICE [SILENT] IRI {P}: Let G := Join(G, Service(IRI, Transform(P), SilentOp))" but keeps the clause "If E is any other form: Let A := Transform(E); G := Join(G, A)", which a SERVICE element also matches; read literally, SERVICE is joined twice. "Let SilentOp := boolean, indicating SERVICE error behavior" is set once before the loop, not per element. Choice: SERVICE is handled by its own clause only, with the SILENT flag of that element (`trSeq`). New, editorial (Federated Query, not Section 18); not in the earlier audit; not checked against the issue trackers. Review (2nd round): CONFIRMED-NARROW (editorial), XQS-1; unchanged in the SPARQL 1.2 Federated Query draft; not tested (needs a remote endpoint).
33. Federated Query 3.2.1 prints "... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } }" as "Join( Service( <srvc>, BGP( ?s :p2 ?v2 ), false ), BGP( ?s :p3 ?v2 ) )", leaving out the first group; the algorithm of 3.1 gives Join(Join(BGP(?s :p1 ?v1), Service(<srvc>, BGP(?s :p2 ?v2), false)), BGP(?s :p3 ?v2)) after simplification (checked, `gS`). Choice: the algorithm. New, editorial (printed example only). Review (2nd round): CONFIRMED-NARROW (informative example), XQS-2; unchanged in the 1.2 draft.
34. 18.5.1 ListEval note: "although the result of a ListEval can be an error, and errors may be used to group, solutions containing error values are removed at projection time." A solution mapping cannot contain an error value (18.1.8: μ : V → RDF-T); an aggregate error "is ignored" (18.6, AggregateJoin) and Extend with an error leaves the variable unbound (18.5). "Removed" could mean that the whole solution is dropped or only that no binding is made. Choice: no binding, the solution is kept (as Extend). New, low impact; not checked against the issue trackers. Review (2nd round): CONFIRMED-NARROW, XQS-3; the 1.2 draft rewords the note but still says "solutions ... are removed"; all five engines tested keep the solution with the key unbound, as this model does.

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/sparql-query.md`):
- The review found no mis-transcription in the Lean module. Every observation 1 to 31 now ends with the review verdict.
- Observation 10 is KNOWN (w3c/sparql-query#393, #402; fixed in the 1.2 draft by PR #417), not a possible new defect: the doc comments of `bnode_path_endpoint` and of its section in `Examples.lean` were reworded.
- Observation 16: the doc comment of `group_by_as_unbound` now says that section 11.2 states the intended meaning.
- Observation 22: the SERVICE part was refuted (Federated Query 3.2 defines it). Its evaluation rule (Invocation, Ω0 for a failed SILENT call, error otherwise) and translation rule (3.1) are now transcribed from that document, with checks; only the remote invocation stays a parameter.
- Observation 31 refuted (modelling limit); no Lean theorem claims it as a defect.

Rows moved from simplified to full:
- 18.2.2.1 "Expand syntax forms" (was `;`, `,`, `a` only): every abbreviation of section 4 is transcribed in the new file `Abbrev.lean` and the one row became eleven: ten full, plus relative IRI resolution (RFC 3986 section 5.2) as a parameter.
- 18.2.4.4 VS: the "Not visible" list of the text is exactly what the 18.2.1 in-scope definition excludes.
- 18.6 rules missing from the text: split into Minus and inline data (full, rules supplied as before) and SERVICE (full, from Federated Query 3.2).
- 18.7.1 simple entailment: condition 3 is proved (`simple_cond3`, new file `SimpleEntailment.lean`), following the text's proof sketch.

Rows added (re-inventory and review): 18.1.7 "A property path does not span multiple graphs"; 18.5 Reduced order preservation (new field `Choice.Admissible.reduce_order`); 18.5.1 the ListEval note on errors (Observations 34); 18.5.1.3 type promotion of Sum (parameter); Federated Query 3.1 translation and 3.2 evaluation of SERVICE; errata-query-16 (SAMPLE should prefer a defined value). Observations 32 to 34 are new.

Lean changes: new files `Abbrev.lean`, `SimpleEntailment.lean`, `Completion.lean` (12 theorems, 49 examples); field `reduce_order` added to `Choice.Admissible` in `Basic.lean`; doc comments updated in `Eval.lean`, `Translate.lean`, `Examples.lean`. No declaration was renamed or removed.

New checks: see Validation, "Completion pass" (section 4 examples, SERVICE, predicate-path cases, seven more test-suite cases).

Still simplified or omitted, and why:
- 18.1.1 IRIs (simplified): IRIs are strings; the RFC 3987 syntax is another specification.
- 18.4 NegatedPropertySet (simplified): the literal text puts no bound on dom(μ), so its solution set is infinite and cannot be computed; the literal reading is kept as the Prop `NPSLiteral`, the executable version restricts dom(μ) to Var(x, y) (Observation 8, w3c/sparql-query#395).
- 18.3.2 remarks, 18.7 condition 4, 18.7.1 notes (a), (c), (d), (e) (omitted): informative or a "should" without formal content.
- Parameters unchanged: section 17 expressions, op:numeric-add (now also its type promotion row), entailment regimes, SERVICE invocation, and the new RFC 3986 resolution.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-query-shapes.md`. Its items for this module are XQS-1, XQS-2, XQS-3 (Observations 32, 33, 34), all CONFIRMED-NARROW.

Corrections: none needed. The review found the Lean faithful (`trSeq` handles SERVICE once; the ListEval choice keeps the solution, as all five engines tested do); the verdicts are recorded at the end of Observations 32 to 34. No Lean file changed, no declaration renamed or removed.

Reviewer claims not followed: none.

Rows moved to full: none. Counts unchanged (163 items: 150 full, 2 simplified, 8 parameter, 3 omitted). The 2 simplified rows (IRIs as strings; the executable NegatedPropertySet) and 3 omitted rows remain for the reasons in the Completion pass: another specification (RFC 3987), an infinite solution set in the literal text, and informative remarks.
