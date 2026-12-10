# SPARQL 1.1 Query Language, Section 18 "Definition of SPARQL": Lean translation coverage

## Documents

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-query/ , Section 18 (18.1 to 18.7.1). Saved: `semweb-audit-scratch/full/sparql-algebra/src/sparql11-query.html`; text extract of Section 18: `src/sec18.txt`.
- Errata in SPARQL 1.1, https://www.w3.org/2013/sparql-errata (saved `src/errata.html`, text `src/errata.txt`); query errata used: errata-query-1, -2, -7, -7a, -8, -9, -10, -11, -12, -13, -14, -18, -19, -21, -22, -23.
- Test-suite sample: w3c/rdf-tests `sparql/sparql11/aggregates` (manifest, agg-empty-group-count-1/-2, agg-avg-03) and `sparql/sparql11/negation` (part-minuend), saved under `src/tests/`.
- Lean: `Owl2Verify/SemWeb/Full/SparqlAlgebra.lean` (imports all parts) and `Owl2Verify/SemWeb/Full/SparqlAlgebra/{Basic,Algebra,Eval,Syntax,Translate,Entailment,Examples}.lean`. Earlier fragment module `Owl2Verify/SemWeb/SparqlQuery.lean` (report `audit/semweb/sparql-query.md`): read, not imported, not edited.

## Summary

- Inventory: 145 items: 130 full, 6 simplified, 6 parameter, 3 omitted (omitted = informative remarks of 18.3.2 and 18.7.1 and condition 4 of 18.7, a "should" without formal content).
- Lean: 3,140 lines in 8 files; 29 theorems and 95 examples (`rfl`, `decide`, short proofs). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. The theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`).
- Limits, in plain words: (1) Expression evaluation (section 17 operators, effective boolean value, numeric addition and division, CONCAT, the ORDER BY ordering of 15.1) is a parameter; the examples use a small stand-in instance (integers, booleans, simple literals), not the real section 17. (2) The places where Section 18 allows several answers (ToList order, ORDER BY ties, REDUCED, SAMPLE, GROUP_CONCAT order) are fixed by one oracle that makes the same choice for equal inputs; the general agreement of the fast BGP matcher with the definition, the ALP fuel bound and the sortedness of the default ORDER BY are checked on examples or argued, not proved. (3) The input is the abstract syntax after parsing: the section 4 abbreviations are modelled only for `;`, `,` and `a`, query forms (section 16) are carried but not evaluated, SERVICE is a parameter, and evaluation is fuel-bounded (every stated result shows the fuel did not run out).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 18 | Outcome defined by steps: string → abstract syntax → algebra → evaluation on a dataset | `Query`, `translate`, `evalAbstract` | full | parsing (section 19) is not part of Section 18; input is the abstract syntax tree |
| 18.1.1 | IRIs (set I) | `IRI` | simplified | IRIs are strings; RFC 3987 syntax not checked |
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
| 18.2.2.1 | Expand syntax forms of section 4 | `expandPropertyList` | simplified | only `;`, `,` and `a`; prefixed names, relative IRIs, collections, `[ ]`, literal abbreviations not modelled (section 4 / 19) |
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
| 18.2.4.4 | SELECT expressions: VS, PV, E, syntax error, Extend | `finishLevel` | simplified | VS ("all variables visible in the pattern") computed as the 18.2.1 in-scope set, or the GROUP BY variables when grouping |
| 18.2.5 | Order of modifiers; ToList | `finishLevel` | full |  |
| 18.2.5.1 | ORDER BY → OrderBy(M, comparators) | `finishLevel`, `Alg.orderBy` | full |  |
| 18.2.5.2 | Projection → Project(M, PV) | `finishLevel` | full |  |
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
| 18.3.2 | Subgraph-match criterion, redundancy remarks | - | omitted | informative |
| 18.4 | eval(Path(X, PP, Y)), Var(x1..xn), x:term / x:var / x:path, active graph implicit | `evalPath`, `TV.vars` | full |  |
| 18.4 | Predicate property path (BGP {X iri Y}; 4 special cases) | `evalPath` (`.link`) | full | the 4 cases follow from the BGP rule |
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
| 18.5 | Distinct (card 1), order preservation | `opDistinct`, `distinct_card` | full | keeps first occurrences |
| 18.5 | Reduced (card between 1 and card[Ψ]) | `opReduced`, `Choice.reduce`, `Choice.Admissible` | full |  |
| 18.5 | Slice | `opSlice`, `slice_get` | full |  |
| 18.5 | ToMultiSet / ToMultiset | `opToMultiSet` | full |  |
| 18.5 | Exists: true iff pattern evaluates to non-empty sequence | `evalE` (`.existsE`) | full |  |
| 18.5.1 | Group | `opGroup` | full | groups kept as multisets |
| 18.5.1 | ListEval (retains errors; unbound → error) | `listEval` | full |  |
| 18.5.1 | Aggregation (M(Ω), F(Ω), DISTINCT, COUNT(*) special case) | `opAggregation` | full |  |
| 18.5.1 | scalarvals (e.g. separator) | `opAggregation`, `setGroupConcat` | full |  |
| 18.5.1 | Aggregation example (ex:agg) | example (`Ωagg`) | full | validation, `ex:agg` renders its input |
| 18.5.1 | AggregateJoin | `opAggregateJoin` | full | temporary variable names passed explicitly |
| 18.5.1 | Flatten | `flatten` | full |  |
| 18.5.1.1 | Set functions, local extensions | `SetFn`, `applySetFn`, `ExprSem.extAgg` | parameter | extensions only |
| 18.5.1.2 | Count | `setCount` | full |  |
| 18.5.1.3 | Sum (op:numeric-add, recursion, empty = 0) | `setSum`, `sumSeq`, `addOpt` | full | op:numeric-add is a parameter |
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
| 18.6 | (no rule given) Minus, inline data, SERVICE | `eval` (`.minus`, `.table`, `.service`) | simplified | supplied by analogy; SERVICE delegated to parameter `Ctx.service` |
| 18.7 | BGP equivalence (bijection on blank nodes) | `BGPEquiv`, `TriplePattern.renameB` | full |  |
| 18.7 | Entailment regime: well-formed graphs, entailment relation | `EntailmentRegime` | parameter |  |
| 18.7 | Inconsistent graphs; effect not covered | `EntailmentRegime.Consistent` | parameter |  |
| 18.7 | Solutions uniquely determined up to RDF graph equivalence; Eval-E | `EntailmentRegime.Unique`, `EntailmentRegime.EvalE` | full |  |
| 18.7 | Condition 1 (scoping graph E-equivalent to AG) | `EntailmentRegime.Cond1` | full |  |
| 18.7 | Condition 2 (μ(BGP) well-formed) | `EntailmentRegime.Cond2`, `instBGP` | full |  |
| 18.7 | Condition 3 (SG E-entails SG ∪ μ1(BGP1) ∪ ...) | `EntailmentRegime.Cond3` | full |  |
| 18.7 | Condition 4 (should prevent trivial infinite solution multisets) | - | omitted | recommendation without formal content |
| 18.7.1 | Note (b): simplified condition 3 without blank node bindings | `EntailmentRegime.Cond3NoBNodes` | full |  |
| 18.7.1 | Notes (a), (c), (d), (e) | - | omitted | informative |
| 18.7.1 | Simple entailment satisfies the conditions (proof sketch) | `SimplyEntails`, `simplyEntailsB`, `simpleScoping`, example | simplified | simple entailment via the interpolation lemma; claim checked on one example, not proved |
| — | SERVICE evaluation (Federated Query) | `Ctx.service` | parameter |  |
| — | Section 17 operators, EBV, op:numeric-add/divide, CONCAT, 15.1 ordering | `ExprSem` | parameter | small concrete instance `semEx` in `Examples` |
| — | Nondeterminism (ToList, OrderBy ties, Reduced, Sample, GroupConcat order) | `Choice`, `Choice.Admissible`, `defaultChoice` | full | one functional oracle: equal inputs get equal choices |

## Validation

All checks are in `Owl2Verify/SemWeb/Full/SparqlAlgebra/Examples.lean`, proved by `rfl`, `decide` or short proofs, with the small expression instance `semEx` (integers, booleans, simple literals) and the default choices.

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

## Stated claims not proved

- Canonical form of mappings: that `Mu.insert`, `merge`, `Mu.restrict` and `Mu.ofList` keep mappings sorted (`Canon`) is not proved; Lean equality of mappings is equality of partial functions only on canonical lists. All example results are canonical by construction. `Compatible` (Prop) and `compatible` (Bool) are not proved equivalent.
- 18.3.1: that `evalBGP` (backtracking) gives exactly the solutions and cardinalities of the definition (`IsBGPSolution`, `BGPCard`) is not proved; it is checked against the literal enumeration `evalBGPDef` on three examples.
- 18.4: that the fuel of ALP (number of nodes + 2) never runs out is argued (every visited term is in nodes(G) or the start term, and the recursion depth is bounded by the number of distinct visited terms), not proved.
- 18.5 OrderBy: that the default oracle (stable insertion sort) produces a sequence satisfying the ordering condition (`Choice.Admissible.sortBy_sorted`) is not proved (it needs the 15.1 ordering to be a strict weak order, which it is not in general). The other admissibility fields are proved for the default oracle (`default_perm_ok`, `default_sortBy_perm`, `default_reduce_card`, `default_pick_mem`).
- 18.2.2.8 "The empty graph pattern Z is the identity for join" is proved at the operator level (`join_unit_left`, `join_unit_right` for canonical mappings); that `simpA` preserves `eval` for whole algebra expressions is not proved.
- 18.5 LeftJoin "As these are distinct, the cardinality of LeftJoin is cardinality of these individual components" is proved only as the cardinality sum (`leftJoin_card`), not the disjointness of the parts.
- 18.7.1: "It is straightforward to show that SPARQL satisfies these conditions for the case where E is simple entailment" (with the RDF interpolation lemma) is not proved; condition 3 is checked on one example with `simplyEntailsB`.
- 18.3.1: "Any pattern instance mapping defines a unique solution mapping and a unique RDF instance mapping" is true by construction of `applyP` (a pair (σ, μ)); not stated as a theorem.

## Observations

Each entry: quote, choice made, relation to the errata and to the earlier audit (`audit/semweb/sparql-query.md`).

1. 18.2.2.4 "X seq(P, Q) Y | X P ?V . ?V Q P". The printed row puts the path P in an object position; cannot be transcribed. Choice: "?V Q Y" (`trPP`). Known: errata-query-18.
2. 18.2.3 BIND example "{ ?s :p ?v . {} BIND (2*?v AS ?v2) }" printed as "Join( BGP(?s :p ?v), ?v2, 2*?v) , Extend({}, ?v2, 2*?v) )" (ill-formed). Choice: follow the algorithm; it gives the errata form (checked, `gp11`). Known: errata-query-9; earlier audit SPARQLQUERY-10.
3. 18.5 LeftJoin "written in full", third clause "∃ μ2 in Ω2 ... is false". Disagrees with Filter ∪ Diff (example). Choice: the definition is `opLeftJoin`; the expansion is kept as `opLeftJoinWrittenInFull`. Known: errata-query-7, -7a; earlier SPARQLQUERY-10.
4. 18.5 Diff "expr(merge(μ, μ')) has an effective boolean value of false". With an error-valued expression the mapping is in neither part of LeftJoin (example). Choice: literal `opDiff`, clarified `opDiffErrata12`; evaluation uses the literal one. Known: errata-query-12.
5. 18.5 Filter(expr, Ω, D(G)) has a third argument the operator does not use. Choice: the dataset is carried by the expression evaluator. Known: errata-query-13.
6. 18.4 ALP "Let V = empty multiset" while V is used as a set. Choice: set. Known: errata-query-1.
7. 18.4 "Let eval(x:term, path) be the evaluation of 'path', starting at RDF term x, and returning a multiset of RDF terms reached by repeated matches of path". ALP uses it for one step and does the repetition itself. Choice: one application of the path. New (editorial wording).
8. 18.4 NPS "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G ... }" puts no bound on dom(μ). Choice: literal Prop `NPSLiteral` (with `nps_literal_unbounded`), executable version with dom(μ) = Var(x, y) as a set. Known: w3c/sparql-query#395; earlier SPARQLQUERY-4.
9. 18.4 ZeroOrMorePath var-var "{ { (vx, t), (vy, n) } | ... }" is not a mapping when vx and vy are the same variable and t ≠ n. Choice: keep only compatible pairs (`bindEnds`). Earlier audit: rejected as editorial.
10. 18.2.2.4 / 18.4: path endpoints "X and Y are RDF terms or variables"; a blank node is an RDF term, so `_:b :p* ?y` is evaluated with `x:term` = the query's blank node. ALP adds _:b itself (zero-length path), so ?y = _:b is an answer although _:b is a blank node of the query that (by 18.3.2) occurs in no graph; the one-step matches go through the BGP rule ("eval(Path(X, link(iri), Y)) = evaluation of basic graph pattern {X iri Y}"), where the same blank node acts as a variable, so ?y also takes every node with an incoming :p. Over { :a :p :b . :b :p :a } the answers are _:b, :b, :a, whereas `_:b :p ?y` (a triple pattern after 18.2.2.4) gives :b, :a. Choice: literal (theorem `bnode_path_endpoint`). Not in the errata (errata-query-17 is about label reuse only); not in the earlier audit; not checked against the issue tracker. Possible new defect (low impact; implementations treat the blank node as a variable throughout).
11. 18.2.2.2 gives the EXISTS / NOT EXISTS translation only "For each form FILTER(expr)"; EXISTS may also occur in BIND, SELECT expressions, HAVING and ORDER BY, for which no step translates it. Choice: translate in every expression (`trE`). Not in the errata; not checked against the tracker.
12. 18.2.2.5 "any adjacent triple patterns are collected together": whether triples blocks separated by a FILTER are adjacent is not said. Choice: FILTERs are collected first (summary order), so such blocks are merged into one BGP. No effect on results.
13. 18.2.3 printed unsimplified forms omit the outer Join(Z, ·) that the algorithm produces for a group containing a UNION (`gp3`), the union-of-three example has misplaced parentheses ("Union( Union( BGP(?s :p1 ?v1) , BGP(?s :p2 ?v2), BGP(?s :p3 ?v3))"), and the subquery example omits ToList ("ToMultiSet( Distinct(Project(BGP(?o ?p ?z), {?o})) )") although 18.2.5 inserts it (`gp13`). Choice: the algorithm. New, editorial.
14. 18.2.4.1 "Global i := 1 # Initially 1 for each query processed" and "A := Ai, ..., Ai-1", while AggregateJoin names its results agg1 ... aggn by position ("{ agg1→val1, ..., aggn→valn | ... }"). If i is global across query levels, the variables replaced in the query (aggi) and the names AggregateJoin produces disagree at every level but the first; "A := Ai, ..., Ai-1" should read "A1, ..., Ai-1". Choice: i restarts at 1 for each query level and AggregateJoin carries the variable names explicitly. New, editorial.
15. 18.2.4.1 "For each unaggregated variable V in X: Replace V with Sample(V)" and then "For each variable V appearing outside of an aggregate: Ai := Aggregation(V, Sample, {}, G); E := E append (V, aggi)". After the first replacement no variable of X is outside an aggregate. Choice: "unaggregated" = outside every aggregate; the second loop is read as the bare-variable SELECT items. Known: errata-query-14.
16. 18.2.1 "GROUP BY (expr AS v): v is in-scope", but 18.2.4.1 only forms "Group(exprlist, P)": no step binds v. With the literal text, `SELECT ?v ... GROUP BY (?x AS ?v)` turns ?v into Sample(?v), which is unbound in every group, so ?v is never bound. Choice: literal (only expr is used, `trGroups`). Not in the errata; not in the earlier audit; not checked against the tracker. Possible new defect (it contradicts the scope table).
17. 18.2.4.1 + 18.5.1 AggregateJoin: when a grouped query has no aggregate and no bare SELECT variable (for example `SELECT (1 AS ?one) WHERE { ?a rdf:value ?val } GROUP BY ?a`), A is empty, so AggregateJoin() has no keys and the query has no solution at all, one per group being expected. Choice: literal (example `agg_join_no_aggregates`). Not in the errata; not in the earlier audit; not checked against the tracker. Possible new defect (low impact).
18. 18.5.1 Group "{ μ' | μ' in Ω, ListEval(exprlist, μ) = ListEval(exprlist, μ') }" is a set-builder, but Count(*) needs "card[Ω]" of the group with multiplicities. Choice: groups are multisets. Related to errata-query-11 (set vs multiset in Aggregation).
19. 18.5.1 / 18.2.4.1: Group over no solutions gives no group, so implicit grouping gives no row (`COUNT(*)` and `AVG` on empty data). Test-suite cases agg-empty-group-count-2 and agg-avg-03 expect one row; the literal model gives none. Known: errata-query-21; earlier SPARQLQUERY-8.
20. 18.5.1.5 Min "ordered as per the ORDER BY ASC clause. Min(S) = S0" on Flatten(M), which retains error values; errors sort first, so Min returns an error whenever one member errs, while Max ignores it. Choice: literal. Known: errata-query-6, -23.
21. 18.3.1 "card[Ω](μ) = card[Ω](number of distinct RDF instance mappings, σ, ...)" (the left side is repeated inside) and σ is not restricted to the blank nodes of the BGP; with unrestricted σ the count is infinite. Choice: count σ restricted to the blank nodes of the BGP (`BGPCard`). New (editorial); not in the earlier audit.
22. 18.6 lists no evaluation rule for Minus, for the inline-data multiset, or for SERVICE. Choice: Minus evaluates both sides and applies the operator; data evaluates to itself; SERVICE is a parameter. New (editorial omission); not in the earlier audit.
23. 18.6 "eval(D(G), ToMultiSet(L)) = ToMultiSet(eval(D), M))": unbalanced and uses M for L. Choice: ToMultiSet(eval(D(G), L)). New (typographical). Also 18.6 Evaluation of Aggregation is stated with P instead of Group(exprlist, P): errata-query-11.
24. 18.6 substitute "replacing every occurrence of a variable v in pattern by μ(v)": some algebra positions only admit variables (Extend target, Project variables) and the inline data of VALUES has variables but no pattern occurrences. Choice: replacement in a variable-only position gives an ill-formed expression (`Err.illFormed`); inline data is left unchanged. Known: errata-query-8, -10; earlier SPARQLQUERY-1 (reproduced: `qBindEx`).
25. 18.6 substitute puts blank nodes of the data into EXISTS patterns, where 18.3.1 treats them as existential. Choice: literal (reproduced: `qBn` gives ?x = _:1). Known: CG report Issue 3, w3c/sparql-query#74; earlier SPARQLQUERY-5.
26. 18.2.4.4 "variable must not appear in VS nor in PV" checks only the pattern, while 18.2.1 says "The variable v must not be in-scope at the point of the (expr AS v) form"; a trailing VALUES on the same variable passes the check and gives an undefined Extend. Choice: literal 18.2.4.4 check (reproduced: `qValAs`). Earlier SPARQLQUERY-2 (partly known, w3c/sparql-query#215).
27. 18.2.2 "the point at which the simplification step is applied leads to ambiguous transformation". Choice: both readings (`during` flag); they differ on the earlier witness (reproduced: `qNest`). Known (stated in the text); earlier SPARQLQUERY-9.
28. 18.5 Project/Distinct "must preserve any ordering given by OrderBy". Choice: both preserve list order. Known: errata-query-20 (unclear when ordering uses non-projected variables).
29. 18.2.2.6 InlineData "omitting a binding if the BindingValue is the word UNDEF": the grammar term is DataBlockValue. Choice: UNDEF is `none`. Known: errata-query-19.
30. 18.2.5.5 "length defaults to (size(M)-start)" refers to the size of the evaluated sequence inside the translation. Choice: `none` = to the end. New (editorial).
31. Nondeterminism (ToList order, OrderBy ties, Reduced, Sample, GroupConcat order) is modelled by one functional oracle, so equal inputs at different places get the same choice, which the text does not require. This narrows the set of allowed answers; it is a modelling limit, not a specification issue.
