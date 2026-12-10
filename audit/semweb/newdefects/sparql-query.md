# SPARQL 1.1 Query (algebra, section 18; expressions and syntax, sections 15-17, 19): audit of translation observations

## Summary

50 observations: 31 from `coverage/sparql-algebra.md` (NSQ-1 to NSQ-31, same order) and 19 from
`coverage/sparql-expressions.md` (NSQ-32 to NSQ-50, same order).

Verdicts: CONFIRMED-NORMATIVE 3, CONFIRMED-NARROW 10, KNOWN 18, ALREADY AUDITED 11, REFUTED 8.

Impact (observations that got Part B work): WRONG-OR-DIVERGENT-REAL 3, DIVERGENT-CONSTRUCTED 6,
UNIFORM-REPAIR 6, NO-EFFECT 4, FOLLOWS-TEXT 0, NOT-TESTED 0. The rest are typos, already audited
or refuted (no Part B).

Five engines were run on 40 small inputs: Apache Jena ARQ 6.3.0, Eclipse RDF4J 5.3.2, rdflib 7.6.0,
Oxigraph (pyoxigraph 0.5.14) and Comunica 5.5.1.

What matters most:

1. **ASK with LIMIT/OFFSET (NSQ-34, new).** The grammar allows `ASK { ... } LIMIT 0` and the
   algebra applies Slice to it. Section 15.1 says an ASK query "does not include" these clauses,
   and 16.3 says ASK tests whether the pattern has a solution. On one triple, `ASK {?s ?p ?o} LIMIT 0`
   gives **false** in Jena, rdflib and Oxigraph and **true** in RDF4J and Comunica. `OFFSET 1`
   splits the same way.
2. **`?unbound IN ()` (NSQ-38, new).** Section 17.2 says every operator except BOUND, COALESCE and
   EXISTS raises an error on an unbound argument. Section 17.4.1.9 defines IN as a disjunction
   that is false for an empty list. Engines split three ways. RDF4J gives false/true. Jena,
   Oxigraph and Comunica leave the BIND unbound (error). In a FILTER, Jena then keeps
   `FILTER(?u NOT IN ())` while Oxigraph and Comunica drop it. rdflib loses the whole solution.
3. **Grouping with no aggregate (NSQ-17, new) and `GROUP BY (expr AS ?v)` (NSQ-16, new).** Read
   literally, the section 18.2.4.1 translation gives no rows for a grouped query with no aggregate
   and no bare SELECT variable, and never binds `?v` from `GROUP BY (expr AS ?v)`. All engines
   that evaluate these queries repair both. However, Oxigraph 0.5.14 rejects
   `SELECT ?v ... GROUP BY (?x AS ?v)`: it silently drops the AS variable when the expression is a
   bare variable, which is the literal-text behaviour. It also rejects every ASK, CONSTRUCT or
   DESCRIBE with GROUP BY ("SELECT * is not authorized with GROUP BY"), so it fails the W3C test
   `values-construct-group-by`. Both are fixed on Oxigraph's main branch but not in the released 0.5.14.

The blank-node-at-the-end-of-a-path candidate (NSQ-10) is real but already reported
(w3c/sparql-query#393, #402) and fixed in the SPARQL 1.2 draft by removing blank nodes from the
algebra (PR #417). All five engines already treat the blank node as a variable.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSQ-1 | 1.1 Query 18.2.2.4 | `seq` row reads "?V Q P" for "?V Q Y" | KNOWN | errata-query-18 | n/a (typo) |
| NSQ-2 | 18.2.3 | BIND example printed ill-formed | ALREADY AUDITED | SPARQLQUERY-10, errata-query-9 | n/a |
| NSQ-3 | 18.5 LeftJoin | "written in full" third clause wrong | ALREADY AUDITED | SPARQLQUERY-10, errata-query-7/7a | n/a |
| NSQ-4 | 18.5 Diff | error-valued filter drops μ1 from OPTIONAL | KNOWN | errata-query-12 | UNIFORM-REPAIR |
| NSQ-5 | 18.5 Filter | unused D(G) argument | KNOWN | errata-query-13 | n/a (editorial) |
| NSQ-6 | 18.4 ALP | "empty multiset" used as set | KNOWN | errata-query-1 | n/a (editorial) |
| NSQ-7 | 18.4 ALP | eval(x,path) described as "repeated matches", used as one step | KNOWN | w3c/sparql-query#352 (open) | n/a (no effect under a reasonable reading) |
| NSQ-8 | 18.4 NPS | dom(μ) unbounded | ALREADY AUDITED | SPARQLQUERY-4, #395 | n/a |
| NSQ-9 | 18.4 ZeroOrMore | `?x :p* ?x` set is not a mapping | ALREADY AUDITED | rejected candidate of earlier audit | n/a |
| NSQ-10 | 18.2.2.4 / 18.4 | query blank node at path end: constant for zero steps, variable for one step | KNOWN | #393, #402; fixed in 1.2 WD by PR #417 | UNIFORM-REPAIR |
| NSQ-11 | 18.2.2.2 | EXISTS translated only inside FILTER, not BIND/SELECT/HAVING/ORDER BY | CONFIRMED-NARROW | none found; unchanged in 1.2 WD | UNIFORM-REPAIR |
| NSQ-12 | 18.2.2.5 | whether triple blocks split by FILTER are "adjacent" | CONFIRMED-NARROW | none found | NO-EFFECT |
| NSQ-13 | 18.2.3 | printed examples disagree with the algorithm | CONFIRMED-NARROW | partly #246 (open) | n/a (examples) |
| NSQ-14 | 18.2.4.1 | "Global i", "A := Ai, ..., Ai-1", aggi undefined | KNOWN | #247 (open) | n/a (editorial) |
| NSQ-15 | 18.2.4.1 | "unaggregated variable" / automatic SAMPLE | KNOWN | errata-query-14, #165 | WRONG-OR-DIVERGENT-REAL |
| NSQ-16 | 18.2.4.1 vs 11.2, 18.2.1 | GROUP BY (expr AS v) never binds v in the algebra | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NSQ-17 | 18.2.4.1, 18.5.1 | grouped query with no aggregate and no bare variable: AggregateJoin() gives no rows | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 WD | UNIFORM-REPAIR |
| NSQ-18 | 18.5.1 Group | set-builder loses multiplicity needed by COUNT(*) | KNOWN | errata-query-11, #95 | UNIFORM-REPAIR |
| NSQ-19 | 18.5.1 | implicit grouping over no solutions gives no row | ALREADY AUDITED | SPARQLQUERY-8, errata-query-21 | n/a |
| NSQ-20 | 18.5.1.5 | MIN returns error if one member errs; MAX does not | KNOWN | errata-query-6, -23 | DIVERGENT-CONSTRUCTED |
| NSQ-21 | 18.3.1 | card definition circular, σ unrestricted | CONFIRMED-NARROW | superseded in 1.2 WD (PR #417) | n/a |
| NSQ-22 | 18.6 | no eval rule for Minus, inline data, SERVICE | KNOWN (part) | Minus: #269, fixed by #357; SERVICE is in Federated Query; inline data: #231 related | n/a |
| NSQ-23 | 18.6 | "ToMultiSet(eval(D), M))" | KNOWN | #213, fixed by #214 | n/a (typo) |
| NSQ-24 | 18.6 substitute | variable-only positions, VALUES | ALREADY AUDITED | SPARQLQUERY-1, errata-query-8/10 | n/a |
| NSQ-25 | 18.6 substitute | data blank nodes become existential | ALREADY AUDITED | SPARQLQUERY-5 | n/a |
| NSQ-26 | 18.2.4.4 vs 18.2.1 | trailing VALUES vs SELECT AS | ALREADY AUDITED | SPARQLQUERY-2, #215 | n/a |
| NSQ-27 | 18.2.2 | simplification timing ambiguous | ALREADY AUDITED | SPARQLQUERY-9 | n/a |
| NSQ-28 | 18.5 Project/Distinct | "preserve ordering" unclear | KNOWN | errata-query-20 | n/a |
| NSQ-29 | 18.2.2.6 | "BindingValue" | KNOWN | errata-query-19 | n/a (typo) |
| NSQ-30 | 18.2.5.5 | "size(M)-start" refers to unevaluated M | CONFIRMED-NARROW | none | n/a (editorial) |
| NSQ-31 | (model) | single oracle for nondeterminism | REFUTED | modelling limit, not a spec claim | n/a |
| NSQ-32 | 17.3 | `"a" = "a"^^xsd:string` is a type error | REFUTED | intended in 1.1 (test feature mf:StringSimpleLiteralCmp); same term in RDF 1.1 | n/a |
| NSQ-33 | 17.1, 17.3 | ill-typed literals and operand types | CONFIRMED-NARROW | approved test open-eq-07 fixes the reading | DIVERGENT-CONSTRUCTED |
| NSQ-34 | 15.1 vs grammar [12], 18.2.5.5, 16.3 | ASK with ORDER BY/LIMIT/OFFSET | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 WD | DIVERGENT-CONSTRUCTED |
| NSQ-35 | 15.1 | order of incomparable keys undefined | REFUTED | deliberate | n/a (engines differ, as allowed) |
| NSQ-36 | 15.1 | errors in ORDER BY count as "no value" | CONFIRMED-NARROW | none | NO-EFFECT |
| NSQ-37 | 16.2 | open list of illegal CONSTRUCT triples | REFUTED | RDF defines legality | n/a (two engines break the rule) |
| NSQ-38 | 17.4.1.9 vs 17.2 | `?unbound IN ()`: error or false | CONFIRMED-NORMATIVE | none found; 1.2 WD only adds "evaluates to false" | DIVERGENT-CONSTRUCTED |
| NSQ-39 | 17.4.3.1.3 | REPLACE result kind not listed | REFUTED | general rule covers it | n/a |
| NSQ-40 | 17.4.3.12 | CONCAT with 0 or 1 arguments | KNOWN | errata-query-4 | DIVERGENT-CONSTRUCTED |
| NSQ-41 | 19.8 [83] | ObjectList instead of ObjectListPath | KNOWN | errata-query-3 | UNIFORM-REPAIR |
| NSQ-42 | 19.8 / 18.2.1 | BIND scope in EXISTS | ALREADY AUDITED | SPARQLQUERY-1 | n/a |
| NSQ-43 | 19.8 / 18.2.4.4 | SELECT AS vs trailing VALUES | ALREADY AUDITED | SPARQLQUERY-2 | n/a |
| NSQ-44 | 17.4.3.3 | SUBSTR xsd:integer vs fn:substring doubles | KNOWN | #445 (closed, no change) | WRONG-OR-DIVERGENT-REAL |
| NSQ-45 | 17.4.3.14 | REGEX pattern typed xsd:string rejected | REFUTED | RDF 1.0 type split; same term in RDF 1.1 | n/a |
| NSQ-46 | 19.6 | which syntax counts as "blank node" in DELETE WHERE | CONFIRMED-NARROW | none | NO-EFFECT |
| NSQ-47 | 19.6 | "basic graph pattern" in the label rule (same as NSQ-12) | CONFIRMED-NARROW | none | NO-EFFECT |
| NSQ-48 | 17.4.2.7 | rdf:langString "experimental (non-normative)" | REFUTED | deliberate status note | n/a |
| NSQ-49 | 19.2 | codepoint escapes processed before parsing | KNOWN | w3c-cg/sparql-dev#77; changed in 1.2 WD (#382, #383, #189) | WRONG-OR-DIVERGENT-REAL |
| NSQ-50 | 17.2 | "either of the errors" | REFUTED | no observable consequence | n/a |

## Details

Spec URLs used throughout: SPARQL 1.1 Query Recommendation https://www.w3.org/TR/sparql11-query/
(saved copy `full/sparql-algebra/src/sec18.txt`, `full/sparql-expressions/src/query.txt`); errata
https://www.w3.org/2013/sparql-errata (rev. of 2023); SPARQL 1.2 Query WD 1 Dec 2026
https://www.w3.org/TR/sparql12-query/ (saved copy `sparql-query/src/sparql12-query.txt`). Issue
trackers: all 452 issues/PRs of https://github.com/w3c/sparql-query and all 212 of
https://github.com/w3c-cg/sparql-dev were downloaded and searched by keyword (2026-12-10). Test
suite: https://github.com/w3c/rdf-tests (sparql10, sparql11, sparql12 directories, main branch).

Inputs are in `semweb_ext/newdefects/sparql-query/cases/` (name prefix `aNN` = algebra observation
NN, `eNN` = expressions observation NN). Copies of four W3C tests are in `suite/`. Raw outputs are in
`outputs/`, commands in `COMMANDS.md`.

### NSQ-10: query blank node at the end of a zero-or-more path

- Source: sparql-algebra.md Obs 10.
- Spec text: "X and Y are RDF terms or variables" (18.2.2.4); "eval(Path(X:term, ZeroOrMorePath(path), vy:var)) = { { (vy, n) } | n in ALP(X, path) }" and "eval(Path(X, link(iri), Y)) = evaluation of basic graph pattern {X iri Y}" (18.4).
- Review: correct. A query blank node is an RDF term, so ALP starts at it and returns it for the
  zero-length step. The one-step match goes through BGP matching, where 18.3.1 treats the blank
  node existentially. Over `:a :p :b . :b :p :a`, `_:b :p* ?y` then gives {_:b, :b, :a}; the
  variable reading gives ?y = :a, :a, :b, :b. Normative text. Verdict KNOWN.
- Lean: `bnode_path_endpoint` (Examples.lean) states exactly the literal result; faithful.
- Prior knowledge: w3c/sparql-query#393 (predicate-path formulas are wrong when X or Y is a blank
  node), #394 (same for ZeroOrOnePath), #402 (A. Seaborne asks about `:s :p* _:b`). Fixed in the 1.2
  WD by PR #417, merged 2026-09-10, which replaces query blank nodes with fresh variables
  (18.3.2.2). https://github.com/w3c/sparql-query/issues/402, https://github.com/w3c/sparql-query/pull/417
- Minimal input: `a10_bnode_zero_or_more`, `..._ctrl_var`, `..._term`.
- Implementations: Jena, RDF4J, rdflib, Oxigraph and Comunica all return 4 rows (:a, :a, :b, :b),
  identical to the `?b :p* ?y` control, and none returns a blank node. `ASK { _:b :p* :c }` is true
  in all five (the literal reading would give false because :c is not reachable).
- Field evidence: #402 comment by rubensworks: "most implementations I'm aware of already have such a preprocessing step".
- Impact: UNIFORM-REPAIR. Nobody is affected in practice; the 1.1 text alone is wrong.

### NSQ-11: EXISTS translated only inside FILTER

- Source: sparql-algebra.md Obs 11.
- Spec text: 18.2.2.2 "For each form FILTER(expr) in the group graph pattern ... replace EXISTS{P} by exists(translate(P))". It is the only translation rule for EXISTS. The 1.2 WD keeps the same wording (line "For each form FILTER(expr) in the group graph pattern").
- Review: EXISTS is allowed by the grammar wherever an expression is (BIND, SELECT expressions,
  HAVING, ORDER BY), and 17.4.1.4 defines its meaning. Only the step that puts the algebra form
  into expressions is missing. The intended reading is clear, so CONFIRMED-NARROW.
- Lean: the model translates EXISTS in every expression (`trE`); this is a choice, not a theorem.
- Prior knowledge: nothing found in the errata, either tracker or the 1.2 change log.
- Input: `a11_exists_in_bind`. Implementations: all five give ?e = true for :a and false for :b.
- Impact: UNIFORM-REPAIR.

### NSQ-12 and NSQ-47: are triple blocks separated by a FILTER one BGP?

- Source: sparql-algebra.md Obs 12; sparql-expressions.md Obs 16.
- Spec text: "any adjacent triple patterns are collected together to form a basic graph pattern"
  (18.2.2.5), and 19.6: "The same blank node label cannot be used in two basic graph patterns in
  the same query."
- Review: the summary order in 18.2.2 collects FILTERs before translating BGPs, so
  `{ _:b :p ?x FILTER(true) _:b :q ?y }` is one BGP. The 19.6 rule then allows the shared label.
  If the blocks were two BGPs the query would be illegal. Without blank nodes the results are the
  same. This is an ambiguity with an intended reading: CONFIRMED-NARROW.
- Input: `a12_bnode_label_across_filter`. Implementations: all five accept it and return one row
  (x=1, y=2), so they treat it as one BGP.
- Impact: NO-EFFECT.

### NSQ-15: unaggregated projected variable (automatic SAMPLE)

- Source: sparql-algebra.md Obs 15. Verdict KNOWN (errata-query-14; w3c/sparql-query#165, open,
  https://github.com/w3c/sparql-query/issues/165).
- Input: `a15_unaggregated_projection` (`SELECT ?s { VALUES (?s ?o) {(0 0) (1 0)} } GROUP BY ?o`; this is the example from #165).
- Implementations: Jena ("Non-group key variable in SELECT"), RDF4J, Oxigraph and Comunica reject
  the query; rdflib applies SAMPLE and returns ?s = 0. #165 reports Jena, Blazegraph and Oxigraph
  rejecting it and Virtuoso sampling.
- Impact: WRONG-OR-DIVERGENT-REAL (reported in #165). The same query is rejected by some engines
  and answered by others.

### NSQ-16: GROUP BY (expr AS v) never binds v in the algebra

- Source: sparql-algebra.md Obs 16.
- Spec text: 18.2.1 table "GROUP BY (expr AS v) | v is in-scope"; 18.2.4.1 "If Q contains GROUP BY exprlist / Let G := Group(exprlist, P)", then "For each unaggregated variable V in X / Replace V with Sample(V)". Section 11.2: "Within GROUP BY clauses the binding keyword, AS, may be used, such as GROUP BY (?x + ?y AS ?z). This is equivalent to { ... BIND (?x + ?y AS ?z) } GROUP BY ?z." Section 11.4: "with GROUP BY (STR(?z) AS ?strZ) it would be possible to project ?strZ."
- Review: the algorithm in 18.2.4.1 has no step that turns the `AS v` part into an Extend.
  `SELECT ?v` then becomes Sample(?v) over group members that never bind ?v, so ?v is unbound in
  every row. The 1.2 WD algorithm (18.3.4.1) is unchanged. However, 11.2 states the intended
  meaning normatively and the scope table agrees, so a careful reader has a clear intended
  reading. CONFIRMED-NARROW rather than NORMATIVE: the two normative passages disagree, but one of
  them explicitly gives the intent.
- Lean: `group_by_as_unbound` shows `SELECT ?k (COUNT(*) AS ?n) ... GROUP BY (?a AS ?k)` gives rows
  with only ?n. It holds because `trGroups` drops the AS variable, which is the literal 18.2.4.1
  text; it faithfully expresses the gap.
- Prior knowledge: no erratum. The trackers have #375 (scope table for plain `GROUP BY ?v`), #377
  and #247, none about this. The W3C test `aggregates/agg-group-fn` (added 2025-12-26,
  https://github.com/w3c/rdf-tests/commit/80d776fba3f1e41b3dad33bfaa35f3967c3553ed, not approved)
  expects `GROUP BY (xsd:integer(?o) AS ?i)` to bind ?i.
- Input: `a16_group_by_as` (`SELECT ?v WHERE { ?s :p ?x } GROUP BY (?x AS ?v)`), `a16_group_by_as_count`.
- Implementations:

  | Tool | a16_group_by_as | a16_group_by_as_count | agg-group-fn (W3C) |
  |---|---|---|---|
  | Jena 6.3.0 | v = 1, 2 | correct | 7 rows, passes |
  | RDF4J 5.3.2 | v = 1, 2 | correct | passes |
  | rdflib 7.6.0 | v = 1, 2 | correct | 4 rows (fails, for an unrelated cast reason) |
  | Oxigraph 0.5.14 | syntax error "The SELECT contains a variable that is unbound" | correct | passes |
  | Comunica 5.5.1 | v = 1, 2 | correct | passes |

  In Oxigraph 0.5.14, `GroupClause` keeps only the variable when the grouped expression is a bare
  variable and discards the `AS` target (`if let Expression::Variable(v) = e { v }`,
  lib/spargebra/src/parser.rs at tag v0.5.14). So ?v is never bound, as in the literal algebra.
  The main branch (`algebra_builder.rs`, checked 2026-12-10) handles "Explicit renaming" first,
  which fixes it. No Oxigraph issue about this was found.
- Field evidence: none beyond the above.
- Impact: DIVERGENT-CONSTRUCTED. Users of the released Oxigraph cannot rename a grouping variable with `GROUP BY (?x AS ?v)`.

### NSQ-17: grouped query with no aggregate and no bare SELECT variable gives no rows

- Source: sparql-algebra.md Obs 17.
- Spec text: 18.2.4.1 (quoted above) ending "A := Ai, ..., Ai-1 / P := AggregateJoin(A)"; 18.5.1 "Let K = { key | key in dom(Sj) for some 1 <= j <= n } be the set of keys, then AggregateJoin(S1, ..., Sn) = { agg1→val1, ..., aggn→valn | key in K and key→vali in Si for each 1 <= i <= n }".
- Review: the GROUP BY branch applies whenever GROUP BY is present, aggregates or not. In
  `SELECT (1 AS ?one) WHERE {...} GROUP BY ?s` there is no aggregate and no bare variable, so A is
  empty. With n = 0, K is empty and AggregateJoin() is the empty multiset: no rows. The same holds
  for `ASK {...} GROUP BY ?s`, which the grammar allows (AskQuery includes SolutionModifier); it
  becomes false on any data. Section 11 says GROUP BY divides solutions into groups, which
  presupposes one row per group, but no sentence overrides the algorithm. The 1.2 WD (18.3.4.1,
  18.6.1) has the same text. This is a normative definition with a false result on a concrete
  input, so CONFIRMED-NORMATIVE (low impact). A related wording problem is that the second loop's
  "each variable V appearing outside of an aggregate" does not say which clauses it scans
  (errata-query-14). Under any reading limited to SELECT/HAVING/ORDER BY the result is still empty.
- Lean: `agg_join_no_aggregates`; faithful to the literal algorithm.
- Prior knowledge: no erratum or issue found (#105 is the related empty-input case). The W3C test
  `bindings/values-construct-group-by` (added 2026-10-07, not approved,
  https://github.com/w3c/rdf-tests/commit/c10dbb8a688144c48c843e5d76063ee5af19e266) is a CONSTRUCT
  with GROUP BY and no aggregate and expects two triples.
- Input: `a17_group_no_aggregate_select`, `..._ask`, `..._construct`; suite `values-construct-group-by`.
- Implementations:

  | Tool | SELECT (1 AS ?one) | ASK ... GROUP BY | CONSTRUCT ... GROUP BY | values-construct-group-by |
  |---|---|---|---|---|
  | Jena 6.3.0 | 3 rows | true | 1 triple | 2 triples (passes) |
  | RDF4J 5.3.2 | 3 rows | true | 1 triple | passes |
  | rdflib 7.6.0 | 3 rows | true | 1 triple | 0 triples (fails) |
  | Oxigraph 0.5.14 | 3 rows | syntax error | syntax error | syntax error |
  | Comunica 5.5.1 | 3 rows | true | 1 triple (printed 3 times) | passes |

  All engines that evaluate the queries give one row per group. Oxigraph 0.5.14 builds ASK,
  CONSTRUCT and DESCRIBE as "SELECT *" and rejects them whenever GROUP BY is present ("SELECT * is
  not authorized with GROUP BY", `build_select` with `Selection::default()`). Its main branch adds
  an `is_select_explicit` guard. rdflib's empty result needs the trailing VALUES (its plain
  CONSTRUCT with GROUP BY works), so I do not attribute it to this defect.
- Field evidence: none found (trackers, web search).
- Impact: UNIFORM-REPAIR for the evaluation question. Separately, Oxigraph 0.5.14 refuses a
  legal class of queries (ASK/CONSTRUCT with GROUP BY).

### NSQ-4, NSQ-18, NSQ-20: known aggregate and OPTIONAL errata, checked on engines

- NSQ-4 (errata-query-12). Input `a04_optional_filter_error`, where the OPTIONAL filter errors for
  "x". All five return x = :a with ?w unbound, which is the errata reading. UNIFORM-REPAIR.
- NSQ-18 (errata-query-11, w3c/sparql-query#95). Input `a18_count_star_duplicates`, where a UNION
  doubles one triple. All five give COUNT(*) = 2, so groups keep multiplicities. UNIFORM-REPAIR.
- NSQ-20 (errata-query-6 and -23). Input `a20_min_max_error`, values 1, "x", 5, aggregating MIN and
  MAX of `?v + 0`. Jena, Oxigraph and Comunica give both unbound. RDF4J gives min = 1, max = 5
  (it skips errors). rdflib crashes (TypeError). DIVERGENT-CONSTRUCTED; the errata reports are the
  field evidence (public-sparql-dev 2013OctDec/0001, linked from the errata page).

### NSQ-7, NSQ-13, NSQ-14, NSQ-21, NSQ-22, NSQ-30: editorial

- NSQ-7: "Let eval(x:term, path) be ... reached by repeated matches of path" while ALP uses it for one step. This is still in the 1.2 WD (renamed reachableTerms). KNOWN: w3c/sparql-query#352, open, "reachableTerms function is ill-defined". Under the one-step or "one or more steps" readings the results are the same; only a reading that includes zero steps would change OneOrMorePath, and nobody reads it that way. No test.
- NSQ-13: the printed unsimplified examples omit Join(Z, ·), misplace Union parentheses and omit
  ToList. CONFIRMED-NARROW (examples only). #246 (open) reports inconsistent examples in the same
  section, and the 1.2 WD has corrected the Union nesting.
- NSQ-14: KNOWN, #247 points 1-3 (open): "A := Ai, ..., Ai-1" should start at A1, and aggi is never introduced as a fresh variable.
- NSQ-21: "card[Ω](μ) = card[Ω](number of distinct RDF instance mappings, σ, ...)". Read literally
  this is circular, and with σ not restricted to the BGP's blank nodes the count would be infinite.
  The restriction is the only sensible reading. CONFIRMED-NARROW. The whole definition is gone from
  the 1.2 WD after PR #417; #110 earlier replaced the card notation.
- NSQ-22: missing evaluation rules.
  - Minus: KNOWN, #269, added by #357 in the 1.2 WD.
  - SERVICE: refuted, because SPARQL 1.1 Federated Query 3 defines "eval(D(G), Service(IRI,P,SilentOp)) = Invocation( iri, P, SilentOp )" (https://www.w3.org/TR/sparql11-federated-query/).
  - Inline data (a multiset as a sub-expression): still has no eval case in the 1.2 WD. #231
    (open) discusses multisets as algebra sub-expressions but not the missing rule.
  - Overall verdict KNOWN (part). Editorial, no test.
- NSQ-30: "length defaults to (size(M)-start)" names the translated M, not the evaluated sequence.
  CONFIRMED-NARROW, editorial, no effect.

### NSQ-32: `"a" = "a"^^xsd:string` is a type error under the 17.3 table

- Source: sparql-expressions.md Obs 1.
- Review: refuted as a defect. Under RDF Concepts 2004, which SPARQL 1.1 cites, a simple literal and
  an xsd:string literal are different terms. Falling through to RDFterm-equal and getting a type
  error is the designed behaviour. 17.3.1 allows extending the operators, and the approved SPARQL
  1.0 tests mark the comparison as an optional feature (`mf:StringSimpleLiteralCmp` in
  sparql10/open-world, test open-eq-07 with sameTerm-StringSimpleLiteralCmp). Under RDF 1.1/1.2
  both are the same term, so the question disappears. The "lower than" sentence in 15.1 is about
  ORDER BY, not `=`, so the two passages do not conflict. `"a"@en = "b"@en` giving an error is
  likewise the designed open-world behaviour.
- Side observation (not a defect of 1.1): on `1 = "a"`, Jena, rdflib and Oxigraph give false,
  Comunica leaves the value unbound (error), and RDF4J aborts the whole query ("Unable to compare
  strings with other supported types") instead of leaving the BIND unbound. All five give true for
  `"a" = "a"^^xsd:string` and false for `"a"@en = "b"@en`. The move from error to false is the
  1.2 sameValue change discussed in w3c/sparql-query#340 (open).
  Inputs `e01a`-`e01e`.

### NSQ-33: ill-typed literals and the operand types of `=`

- Source: sparql-expressions.md Obs 2.
- Spec text: 17.1 "numeric denotes typed literals with datatypes xsd:integer, xsd:decimal, xsd:float, and xsd:double"; 17.2.2 and 17.4.2.4 tie validity of the lexical form only to EBV and isNumeric.
- Review: the text does not say whether `"xyz"^^xsd:integer` is a "numeric" operand. If it is,
  op:numeric-equal fails and the comparison is an error. If it is not, the RDFterm row gives true
  for the same term. The approved test open-eq-07 (sparql10/open-world, data `:x5 :p
  "xyz"^^xsd:integer`) expects the pair (x5, x5), which fixes the reading the translator chose.
  CONFIRMED-NARROW.
- Input: `e02_illtyped_eq`; suite `open-eq-07`.
- Implementations:
  - On open-eq-07, Jena, RDF4J and Oxigraph return the 12 expected pairs. Comunica returns 11 and
    misses (x5, x5); it also leaves `"maybe"^^xsd:boolean = itself` unbound in e02.
  - rdflib returns extra pairs on open-eq-07 (17 instead of 12), and in e02 it gives false rather
    than an error for different ill-typed terms.
  - Jena, RDF4J and Oxigraph give an error for two different ill-typed integers.
- Field evidence: Comunica has an open issue "Run SPARQL 1.0 spec tests"
  (https://github.com/comunica/comunica/issues/1736), so it does not run this approved test.
- Impact: DIVERGENT-CONSTRUCTED (on W3C test data).

### NSQ-34: ASK with ORDER BY, LIMIT or OFFSET

- Source: sparql-expressions.md Obs 3.
- Spec text: 15.1 "An ASK query does not include ORDER BY, LIMIT or OFFSET." Grammar [12] "AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier", [18] "SolutionModifier ::= GroupClause? HavingClause? OrderClause? LimitOffsetClauses?". 18.2.5.5 applies Slice whenever the query has OFFSET or LIMIT, with no exception for ASK. 16.3: "Applications can use the ASK form to test whether or not a query pattern has a solution."
- Review: the normative grammar accepts `ASK {...} LIMIT 0`. Three readings remain:
  - the 15.1 sentence forbids it (syntax error);
  - the clauses are ignored, because ASK tests whether the pattern has a solution (true);
  - the algebra applies Slice (false).

  Section 15 is normative, and the sentence is unchanged in the 1.2 WD. The readings give different
  answers on a one-triple graph. CONFIRMED-NORMATIVE.
- Lean: the model follows 15.1 (`Query.wf` rejects); no theorem.
- Prior knowledge: none in the errata, either tracker or the test suite (no ASK test uses these
  clauses). Jena's tutorial says "OFFSET/LIMIT and ORDER BY ... always apply to all result forms"
  (https://jena.apache.org/tutorials/sparql_results.html).
- Input: `e03_ask_limit0`, `e03_ask_offset1`, `e03_ask_order_by` (data: one triple).
- Implementations:

  | Tool | LIMIT 0 | OFFSET 1 | ORDER BY |
  |---|---|---|---|
  | Jena 6.3.0 | false | false | true |
  | RDF4J 5.3.2 | true | true | true |
  | rdflib 7.6.0 | false | false | true |
  | Oxigraph 0.5.14 | false | false | true |
  | Comunica 5.5.1 | true | true | true |

- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. A query generator that adds `LIMIT 1` to every query (common
  for ASK-like probes) is safe, but OFFSET or LIMIT 0 give engine-dependent answers.

### NSQ-35: order of incomparable keys

- REFUTED: 15.1 says on purpose that "The relative order of two solutions is undefined if no order
  expression evaluated for the two solutions produces distinct RDF terms", and leaves the order of
  incomparable literals undefined. The fixed kind order (blank < IRI < literal) is consistent
  within each comparable type, so I found no order cycle.
- Input `e04_order_by_incomparable`: the five engines give five different orders for "b"@en,
  "a"@fr, "a"@en, "c", 1, "a"^^:dt. All are permitted.

### NSQ-36: errors in ORDER BY expressions

- 15.1 "(Lowest) no value assigned to the variable or expression in this solution": whether an
  evaluation error counts as "no value" is not stated. The translator's reading is natural.
  CONFIRMED-NARROW.
- Input `e05_order_by_error*` (ORDER BY ?o + 0 over 2, "x", 1). Jena, RDF4J, Oxigraph and Comunica
  put "x" first ascending and last descending, matching the reading; rdflib crashes (TypeError).
- Impact: NO-EFFECT among the engines that ran.

### NSQ-37: illegal CONSTRUCT triples

- REFUTED. 16.2: "If any such instantiation produces a triple containing an unbound variable or an
  illegal RDF construct, such as a literal in subject or predicate position, then that triple is
  not included". RDF defines which triples are illegal; "such as" only gives examples. A blank-node
  predicate is illegal in RDF 1.1/1.2.
- Side observation (input `e06_construct_illegal`):
  - Jena, RDF4J and Oxigraph return only the legal triple.
  - rdflib and Comunica also return a triple with a literal subject, a triple with a blank-node
    predicate and a triple with a literal predicate. These are conformance bugs, not spec defects.

### NSQ-38: `?unbound IN ()`

- Source: sparql-expressions.md Obs 7.
- Spec text:
  - 17.2: "Apart from BOUND, COALESCE, NOT EXISTS and EXISTS, all functions and operators operate on RDF Terms and will produce a type error if any arguments are unbound" and "Any expression other than logical-or (||) or logical-and (&&) that encounters an error will produce that error."
  - 17.4.1.9: "A list of zero terms on the right-hand side is legal. Errors in comparisons cause the IN expression to raise an error if the RDF term being tested is not found elsewhere in the list of terms. The IN operator is equivalent to the SPARQL expression: (lhs = expression1) || (lhs = expression2) || ...", with the example "2 IN () | false".
- Review: IN is not on the 17.2 exemption list, so `?u IN ()` is an error. The 17.4.1.9
  equivalence has no comparison to fail and gives false, and `NOT IN ()` gives true. Both passages
  are normative, so CONFIRMED-NORMATIVE.
  - clarification-query-1 only says the left side is evaluated once.
  - The 1.2 WD adds "A list of zero terms on the right-hand side is legal and evaluates to false"
    and "that expression is evaluated only once, before evaluating the IN expression". It leans
    to false but does not say what happens when that evaluation fails.
- Lean: the model raises the error (a choice; no theorem).
- Prior knowledge: errata clarification-query-1; w3c/sparql-query#68 (wording of IN/NOT IN); #340 (sameValue and NOT IN). None covers this case.
- Input: `e07_in_unbound_empty` (BIND of both forms), `e07_not_in_unbound_filter` (`FILTER(?u NOT IN ())` over one solution).
- Implementations:

  | Tool | BIND(?u IN ()) | BIND(?u NOT IN ()) | FILTER(?u NOT IN ()) |
  |---|---|---|---|
  | Jena 6.3.0 | unbound (error) | unbound (error) | row kept (true) |
  | RDF4J 5.3.2 | false | true | row kept |
  | rdflib 7.6.0 | whole solution lost | whole solution lost | row dropped |
  | Oxigraph 0.5.14 | unbound | unbound | row dropped |
  | Comunica 5.5.1 | unbound | unbound | row dropped |

  Jena disagrees with itself: it gives an error in BIND but true in FILTER.
- Field evidence: none found. w3c-cg/sparql-dev#162 mentions `filter($x in ())` as a way to get no
  solutions for an empty parameter list; with an unbound `$x` it would behave differently across
  engines.
- Impact: DIVERGENT-CONSTRUCTED.

### NSQ-39 and NSQ-45: REPLACE result kind, REGEX pattern typed xsd:string

- NSQ-39 is REFUTED. 17.4.3.1.3 "Functions that return a string literal do so with the string
  literal of the same kind as the first argument ... This includes SUBSTR, STRBEFORE and STRAFTER."
  The rule is general and the list is not exhaustive, and REPLACE's signature returns a "string
  literal". All five return "aZc"@en for REPLACE("abc"@en, "b", "Z") (`e08_replace_kind`).
- NSQ-45 is REFUTED. "simple literal pattern" excludes "b"^^xsd:string only under the RDF 1.0
  distinction, and the two are the same term in RDF 1.1. All five return true
  (`e14_regex_xsdstring_pattern`).

### NSQ-40: CONCAT with zero or one argument

- KNOWN: errata-query-4 (`CONCAT() = ""`, `CONCAT(X) = X`).
- Input `e09_concat_arity`. Jena, Oxigraph and Comunica return "" and "a"@en. RDF4J rejects
  `CONCAT()` at parse time ("unexpected number of arguments (0) for function ...fn#concat"). rdflib
  leaves `CONCAT()` unbound.
- Impact: DIVERGENT-CONSTRUCTED. Two engines do not apply the erratum.

### NSQ-41: grammar rule [83]

- KNOWN: errata-query-3. Input `e10_grammar83_path_in_bnode` (`?s :p ?o ; :q [ :r/:t ?x ]`, which
  is a syntax error under the literal rule). All five accept it and return x = 2. UNIFORM-REPAIR.

### NSQ-44: SUBSTR argument types

- KNOWN: w3c/sparql-query#445 (closed; the WG answered that only integers are defined and
  implementations may extend). https://github.com/w3c/sparql-query/issues/445
- Input `e13_substr_decimal`. Jena returns "234" and "2345" (the fn:substring reading). RDF4J,
  Oxigraph and Comunica leave both unbound (integer reading). rdflib crashes (TypeError: slice
  indices must be integers). #445 itself reports Oxigraph 0.5.13 against QLever.
- Impact: WRONG-OR-DIVERGENT-REAL (user report in #445).

### NSQ-46: blank node syntax in DELETE WHERE

- 19.6 "Blank nodes can not be used in: DELETE WHERE, DELETE DATA, a DeleteClause". It does not say
  whether `[]` and collections (which create blank nodes) count. The intended reading, that they
  do, is clear. CONFIRMED-NARROW.
- Input `e15_*.ru`:
  - Jena, RDF4J, Oxigraph and Comunica reject both `DELETE WHERE { ?s :p [] }` and
    `DELETE WHERE { ?s :p (1 2) }`, and all five accept `DELETE { ?s :p () } WHERE ...`.
  - rdflib accepts all three, so it does not check the rule at all.
- Impact: NO-EFFECT on the reading; rdflib's missing check is a separate bug.

### NSQ-49: codepoint escapes processed before parsing

- KNOWN. w3c-cg/sparql-dev#77 ("Problems with numeric character escapes",
  https://github.com/w3c-cg/sparql-dev/issues/77) lists the divergence across Jena, Blazegraph,
  RDF4J, Virtuoso, Rasqal, Comunica and rdflib. The 1.2 WD now processes escapes during parsing,
  as Turtle does (w3c/sparql-query#382, #383), and excludes surrogates (#189, #190); #164 covers
  invalid escapes.
- Input `e18_escape_*`:

  | Tool | `"""` | `"\t"` | `"\\u0074"` |
  |---|---|---|---|
  | Jena 6.3.0 | `"` | `\t` (2 chars) | `t` (6 chars) |
  | RDF4J 5.3.2 | syntax error | tab (1 char) | 6 chars |
  | rdflib 7.6.0 | syntax error | tab | tab (1 char) |
  | Oxigraph 0.5.14 | `"` | 2 chars | 6 chars |
  | Comunica 5.5.1 | `"` | 2 chars | 6 chars |

  Only rdflib follows the 1.1 text on all three inputs. Jena 6 has moved to the 1.2/Turtle rule.
- Impact: WRONG-OR-DIVERGENT-REAL (reported, with security implications, in sparql-dev#77).

### NSQ-48, NSQ-50, NSQ-31: refuted

- NSQ-48: 17.4.2.7 marks the rdf:langString result "experimental (and non-normative)" on purpose,
  pending RDF 1.1; this is a status note, not a contradiction.
- NSQ-50: "will produce either of the errors". SPARQL exposes no error identity, so this has no
  observable consequence.
- NSQ-31: the observation itself says it is a modelling limit.

## Tools and versions

- Apache Jena ARQ 6.3.0 (from the earlier audit, `$DATA/semweb-audit-scratch/sparql-query/wild/jena`), run through the Java API (`runners/RunJena.java`), OpenJDK 21.0.11.
- Eclipse RDF4J 5.3.2 SDK lib jars, MemoryStore (`runners/RunRdf4j.java`). RDF4J 6.1.0 was downloaded first but needs Java 25 (class file version 69).
- rdflib 7.6.0 and pyoxigraph 0.5.14 (latest on PyPI, 2026-12-09) in a Python 3.12 venv (`runners/run_py.py`).
- Comunica `@comunica/query-sparql-rdfjs-lite` 5.5.1 with n3 2.13.12 on Node 22.24.0 (`runners/run.mjs`). Node 20 fails to load undici.
- W3C rdf-tests main branch, sparse checkout, 2026-12-10.
- Oxigraph source checked at tag v0.5.14 (`lib/spargebra/src/parser.rs`) and main (`lib/spargebra/src/algebra_builder.rs`, `parser.rs`).

## Not done

- Blazegraph and Virtuoso were not run (both need a server); QLever was skipped as instructed.
- No search of the public-rdf-dawg-comments / public-sparql-dev mail archives beyond the errata
  links and two web searches; GitHub search hit rate limits, so the two W3C trackers were searched
  offline after downloading all issue bodies (comments only for #247, #402, #417 and #445).
- Oxigraph's issue tracker was searched for GROUP BY problems; NSQ-16/17 behaviour is not reported there, and I did not report it.
- rdflib's failures on `agg-group-fn` (4 of 7 rows) and `values-construct-group-by` (empty graph) were not traced to a cause.
- No Lean file was compiled; the cited theorems were read only.
