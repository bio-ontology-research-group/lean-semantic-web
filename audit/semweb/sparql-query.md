# SparqlQuery: specification audit

## Documents audited

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013,
  https://www.w3.org/TR/sparql11-query/ . Read line by line: 17.2 (filter evaluation, EBV),
  17.4.1.4 (EXISTS), 18.1–18.6 (initial definitions, translation to the algebra, BGP matching,
  property paths, algebra operators, aggregate algebra, evaluation semantics), 19.8 (grammar notes).
- Errata in SPARQL 1.1 (rev. 1.72, 2023-02-09), https://www.w3.org/2013/sparql-errata .
- SPARQL 1.2 Query Language, W3C Working Draft 1 December 2026,
  https://www.w3.org/TR/sparql12-query/ (sections 17.4.1.4, 18.3, 18.5, 18.6, change log).
- SPARQL EXISTS Community Group report, https://w3c.github.io/sparql-exists/docs/sparql-exists.html .
- A. Seaborne, "SPARQL Grouping and Aggregation with no matches" (2020),
  https://afs.github.io/sparql-agg-group-empty.html .
- GitHub w3c/sparql-query issues (searched: substitute, EXISTS, ContextSolution, BIND, VALUES,
  negated property set; read #73–#76, #156, #215, #232, #251, #272, #427, #441, #442);
  w3c/rdf-tests sparql11 syntax-query manifest (BINDscope1–8).
- W3C mailing lists via web search (public-rdf-dawg 2011–2012 on BIND scope; public-sparql-exists 2017).
- Implementation check: rdflib 7.6.0 (installed in the scratch area only). Queries and data in
  `semweb_ext/cases/sparql-query/`.

Saved copies: `/mnt/data2/leechuck/semweb-audit-scratch/sparql-query/src/`.

## Findings

After independent review, none of SPARQLQUERY-1 to -4 stands as a clearly new formal defect.
-4 is real but already reported and fixed (#395, PR #420). -3 is refuted and moved to
"Candidates rejected". -1 and -2 survive only in narrower form: the legality rule is not stated
clearly, and if the query is accepted the algebra is ill-formed or undefined. That consequence
is the only detail I found unrecorded. All text cited below is normative (Sections 10, 18 and 19
of the Recommendation and of the 1.2 WD) unless marked informative.

### SPARQLQUERY-1: the rule against BIND inside EXISTS re-binding an outer variable is not stated; if accepted, 1.1 gives an ill-formed term and 1.2 WD an undefined Extend
- Kind: 2 (legality unstated), with 3 (consequence: ill-formed term or undefined operator).
- Normative status: normative (1.1 18.2.1, 18.5, 18.6, 10.1; 1.2 WD 18.3.2.7, 18.6, 18.6.2).
- Spec text: SPARQL 1.1, 18.6: "substitute(pattern, μ) = the pattern formed by replacing every
  occurrence of a variable v in pattern by μ(v) for each v in dom(μ)"; 18.5: "Extend is undefined
  when var in dom(μ)."; 18.2.1: "In BIND (expr AS v) requires that the variable v is not in-scope
  from the preceeding elements in the group graph pattern in which it is used."
  SPARQL 1.2 WD, 18.3.2.7: "Let G := ContextSolution"; 18.6.2: "eval( D(G), ContextSolution,
  μctx ) = multiset that contains only μctx, with a multiplicity of 1"; 18.6:
  "Extend(μ', var, expr, D, G) is undefined if var in dom(μ')".
- Corrected claim (referee): Neither 1.1 nor the 1.2 WD states the intended rule (editor, #295)
  that a BIND inside EXISTS must not target a variable in scope outside. If such a query is
  accepted, as the literal 18.2.1/10.1 wording allows, 1.1 produces an ill-formed algebra term
  and 1.2 an undefined Extend.
- Witness: data `:a :p 2`; `SELECT * { ?s :p ?x FILTER EXISTS { BIND(1 AS ?x) } }`.
- Lean: `w_bind_exists_wf_before`, `w_bind_exists_wf_after`, `w_bind_exists_v11` (= illFormed),
  `w_bind_exists_v12` (= undefined), `w_substitute_illformed_positions`. These theorems are
  conditional on the query being accepted; the model does not express legality, which is the
  contested premise.
- Modelling gaps: legality not modelled; the 1.2 translation is written by hand.
- Prior knowledge: PARTLY KNOWN: w3c/sparql-query#295 (afs: "It is the intention in SPARQL 1.1
  that `BIND(10 AS ?n)` in the position in the example would be rejected because `?n` is
  in-scope - it is a static syntax check."); #441 (comment by kasei); CG Issue 2 / #73. Not
  recorded: the 1.2 text makes Extend undefined.
- Confidence: high on the consequence, low on the "defect" status (intent is known).
- Practical impact: low; rdflib 7.6.0 accepts the query and returns the row.
- Review: CONFIRMED-NARROWER. Intent (#295) says the query is illegal, and the semantic in-scope
  definition arguably forbids it in 1.2; only the unstated rule and its consequence remain.

### SPARQLQUERY-2: legality of trailing VALUES with SELECT (expr AS ?v) on the same variable is inconsistent; under the 18.2.4.4 reading Extend is undefined
- Kind: 2 (with 3 under one reading).
- Normative status: normative (18.2.1, 18.2.4, 18.5, 19.8).
- Spec text: 18.2.4: "In this step, we process clauses on the query level in the following order:
  Grouping Aggregates HAVING VALUES Select expressions"; 18.2.4.3: "P := Join(P, ToMultiSet(data))";
  18.2.4.4: "variable must not appear in VS nor in PV; if it does then generate a syntax error and
  stop"; versus 18.2.1: "The variable v must not be in-scope at the point of the (expr AS v) form."
  and 19.8: "Variables introduced by AS in a SELECT clause must not already be in-scope."
- Corrected claim (referee): The 1.1 text is inconsistent on whether
  `SELECT (1 AS ?x) {} VALUES ?x {2}` is legal: the general in-scope rule forbids it, and the
  18.2.4.4 check allows it. Under the 18.2.4.4 reading its algebra is an undefined Extend.
- Lean: `w_values_as_spec` (= undefined), `w_values_as_values_last` (= empty, VALUES joined last).
  Legality is not modelled.
- Prior knowledge: PARTLY KNOWN (#215: VALUES processed in the wrong order). The undefinedness is
  not mentioned there; not in the errata.
- Confidence: medium.
- Practical impact: small; three behaviours are possible (reject, empty, ?x=1). rdflib returns ?x=1.
- Review: CONFIRMED-NARROWER. The query is not cleanly legal, as I first claimed.

### SPARQLQUERY-4: the 1.1 definition of negated property sets does not restrict dom(μ)
- Kind: 3.
- Normative status: normative (18.4).
- Spec text: 18.4: "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G, such that
  the IRI of p ∉ S }".
- Defect: μ ranges over all solution mappings. For `:a !:q :b` over `{ :a :p :b }` every {?z ↦ t}
  is a solution, so there are infinitely many. The 18.4 Notation box ("each solution mapping
  having a binding for variables used") gives only a lower bound on dom(μ).
- Lean: `w_nps_unbounded`, `w_nps_spurious_binding`, `w_nps_injective`.
- Prior knowledge: KNOWN. w3c/sparql-query#395 (O. Hartig, June 2026), point 1: "The definition
  does not restrict the resulting solution mappings in terms of their domain ... there can be an
  unbounded number of resulting solution mappings". Fixed by PR #420 (merged 1 Oct 2026). Not in
  the 1.1 errata.
- Confidence: high. Impact nil in practice.
- Review: CONFIRMED, but my novelty label was wrong: KNOWN (#395, PR #420), not "silently fixed".

### SPARQLQUERY-5 (KNOWN): 1.1 EXISTS — substituted blank nodes act as variables
- Kind: 3/4. Spec text: substitute (above) and 18.3.1: "For a BGP 'x', P(x) denotes the result of
  replacing blank nodes b in x for which σ is defined with σ(b) and all variables v in x for which μ
  is defined with μ(v)."
- Witness: data `_:c :p :d . :e :q :b`; `SELECT ?x { ?x :p :d FILTER EXISTS { ?x :q :b } }`. Literal
  1.1: ?x = _:c; intended and 1.2: no rows; rdflib: no rows.
- Lean: `w_bnode_substitute`, `w_bnode_v11`, `w_bnode_v12`.
- Prior knowledge: KNOWN (CG report Issue 3; w3c/sparql-query#74). Fixed in the 1.2 WD. Confidence high. Normative (18.3.1, 18.6).
- Review: attribution confirmed by referee.

### SPARQLQUERY-6 (KNOWN): 1.1 EXISTS — substitution flips MINUS to its disjoint-domain case
- Witness: data `:d :p :c`; `SELECT ?x { ?x :p :c FILTER EXISTS { ?x :p :c MINUS { ?x :p :c } } }`.
  The inner pattern has no solution, yet EXISTS is true under 1.1. rdflib: no rows.
- Lean: `w_minus_inner_empty`, `w_minus_flip_v11`.
- Prior knowledge: KNOWN (CG Issue 4; #75). Confidence high. Normative (18.5, 18.6).
- Review: not separately reviewed (known finding).

### SPARQLQUERY-7 (KNOWN): 1.2 WD — ContextSolution makes both sides of MINUS correlated
- Spec text: 1.2 WD 18.3.2.7 "Let G := ContextSolution" (every group, including the MINUS operand).
- Witness: data `:a :p :o`; `SELECT * { ?0 :p ?1 FILTER NOT EXISTS { ?2 :p :o MINUS { ?3 :p :o } } }`.
  The inner pattern alone is non-empty, so the answer should be empty; under 1.2 every row is returned.
- Lean: `w_ctx_minus_inner_nonempty`, `w_ctx_minus_v12`, `w_ctx_minus_v11` (1.1 gives the empty answer here).
- Prior knowledge: KNOWN (w3c/sparql-query#441, open). Confidence high. Normative (1.2 WD).
- Review: not separately reviewed (known finding).

### SPARQLQUERY-8 (KNOWN): implicit grouping over no solutions gives no row
- Spec text: 18.5.1 "Group(exprlist, Ω) = { ListEval(exprlist, μ) → { μ' | μ' in Ω, ListEval(exprlist,
  μ) = ListEval(exprlist, μ') } | μ in Ω }"; 18.2.4.1 "In case of implicit grouping, a fixed
  constant (1) is used to group all solutions into a single group."
- Defect: with Ω empty there is no group, so `SELECT (COUNT(*) AS ?c) { ?s ?p ?o }` on an empty graph
  has no row (test suite and implementations: one row, 0), while `SELECT (COUNT(*) AS ?c) {}` has one
  row with 1.
- Lean: `w_count_empty_graph`, `w_count_empty_pattern`.
- Prior knowledge: KNOWN (errata-query-21; Seaborne 2020). Still not fixed in the 1.2 change log. Normative (18.2.4.1, 18.5.1).
- Review: attribution confirmed by referee.

### SPARQLQUERY-9 (KNOWN, acknowledged in the text): simplification step order is ambiguous
- Spec text: 18.2.2: "the point at which the simplification step is applied leads to ambiguous
  transformation of queries involving a doubly nested filter and pattern in an optional ...
  Applying the simpification step after all the translation of graph patterns is the preferred reading."
- Witness: data `:a :p 1 . :a :q 2`; `SELECT * { ?s :p ?v OPTIONAL { { ?s :q ?w FILTER(?v = 1) } } }`:
  preferred reading ?w unbound, other reading ?w = 2. rdflib follows the preferred reading.
- Lean: `w_nested_filter_after`, `w_nested_filter_during`.
- Normative status: normative 18.2.2 (the WG states the preferred reading itself).
- Review: not separately reviewed (known finding).

### SPARQLQUERY-10 (KNOWN): errata-query-7 and -9 certified
- "Written in full" LeftJoin uses ∃ instead of ∀: `w_leftjoin_definition`, `w_leftjoin_written_in_full`.
- BIND example `{ ?s :p ?v . {} BIND (2*?v AS ?v2) }` contradicts the algorithm:
  `w_bind_example`, `w_bind_algorithm`.
- Normative status: the "Written in full" expansion and the 18.2.3 examples are explanatory text that sits next to normative definitions.
- Review: not separately reviewed (known errata).

## Checked and found sound

- Z / Ω0 is the identity for Join (18.2.2.8, 18.3), so the simplification step preserves results,
  including multiplicities: `join_unit_left`, `join_unit_right`, `evalBGP_empty`.
- The stated reason for the disjoint-domain clause of Minus is correct: with it P MINUS {} = P;
  without it the result would be empty: `minus_unit_right`, `minus_without_disjoint_clause_empty`.
- "As these are distinct" for LeftJoin = Filter(Join) ∪ Diff holds for any expression that depends
  only on the mapping: `leftJoin_parts_disjoint`, `leftJoin_card`.
- ALP (18.4) terminates: the visited set V only grows and is bounded by the finite node set, and
  ZeroOrMore/OneOrMore return sets of distinct nodes as the text says (argued, not formalised).
- Zero-length paths with a constant end not in the graph (`:x :p* ?y` returns ?y = :x) are
  consistent across ZeroOrOnePath and ZeroOrMorePath; var–var zero-length uses nodes(G). Deliberate.
- MINUS vs NOT EXISTS with no shared variables differ, as section 8.3 says; consistent with 18.5.

## Candidates rejected

- SPARQLQUERY-3 (BIND scope 18.2.1 vs grammar note 19.8): REFUTED by review. 10.1 says: "The
  variable introduced by the BIND clause must not have been used in the group graph pattern up to
  the point of use in BIND." That agrees with 18.2.1 and rejects BINDscope7. The 19.8 note is a
  weaker, cumulative restriction, so it is editorial only. rdflib 7.6.0 accepting BINDscope7 is
  an rdflib bug: it fails an approved negative syntax test. The Lean theorem
  `w_bindscope7_note_weaker` shows only that the note does not flag BINDscope7; the former
  `w_bindscope7_undefined` was removed.

- Sum/Avg over errors, MIN/MAX inconsistencies, AggregateJoin error handling: already errata-6/23, no new angle.
- Diff with an error-valued expression drops μ1 under the literal 1.1 text: errata-query-12.
- Substitution into non-projected sub-SELECT variables: errata-query-8/10 (rdflib follows substitution).
- `?x :p* ?x` (same variable both ends) writes sets {(x,t),(x,n)} that are mappings only if t = n;
  the natural reading is clear and gives the same answer as implementations; editorial.
- 1.2 WD: the simplification step "Replace Join(Z, A) by A" no longer fires because groups start with
  ContextSolution; Join(ContextSolution, A) with μctx = μ0 is semantically the same, so no effect
  (examples are inconsistent: issue #246, editorial).
- The OPTIONAL rule "If A is of the form Filter(F, A2)" is deterministic once the simplification
  timing is fixed; covered by SPARQLQUERY-9.
- Inside EXISTS in 1.2, sub-selects see the context (correlated even for non-projected variables):
  a design choice discussed in #76/#251, not a contradiction.

## Repairs

Proposed spec repairs, Lean repair theorems and a Lean coverage table:
`audit/semweb/repairs/sparql-query.md`. Repair theorems are in Section 6 of the Lean module
(`repair_bind_exists_*`, `repair_values_as_*`, `repair_nps_*`, `repair_bnode_v12`,
`repair_minus_flip_v12`, `repair_ctx_minus_*`, `disjointOn_all`, `repair_minusOn_all`,
`repair_count_*`, `repair_nested_filter_v12`, `repair_leftjoin_fixed`, `repair_bind_example_v12`).

## Lean status

`Owl2Verify/SemWeb/SparqlQuery.lean` compiles with zero errors and zero warnings. All 36 headline
theorems of the first version were checked with `#print axioms`
in a scratch copy: only `propext`, `Classical.choice`, `Quot.sound` occur. All witnesses are
proved by `decide` or `rfl`. Revision: `w_bindscope7_rules_disagree` renamed to
`w_bindscope7_note_weaker` (same statement, same proof), and `w_bindscope7_undefined` removed;
the file recompiles with zero errors.

## Not covered

- Property paths were not formalised in Lean (only NPS); ALP termination is argued in prose.
- ORDER BY, RDFterm-equal on literals of different datatypes, EBV of literals, arithmetic, GRAPH,
  SERVICE, CONSTRUCT templates and blank-node label scoping across BGPs were read but not modelled.
- No general theorem that 1.1 EXISTS agrees with a correlated join for blank-node-free patterns.
- Only rdflib was run; Jena, Oxigraph, Virtuoso were not tested.
