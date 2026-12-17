# SparqlQuery: repairs

The Lean module is `LeanSemanticWeb/Logic/SparqlQuery.lean`; the repairs are in Section 6. It compiles
with zero errors. `#print axioms` on the repair theorems shows only `propext`,
`Classical.choice` and `Quot.sound`.

## Lean coverage

| ID | Defect certified in Lean | Repair certified | What is NOT formalised |
|---|---|---|---|
| SPARQLQUERY-1 | partly: the consequence (ill-formed / undefined), not the legality premise | partly: rejects witness, keeps examples, general only for the witness class (BIND first in the EXISTS group) | no general theorem that the repaired rule prevents every undefined Extend inside EXISTS (needs a scope invariant for all operators) |
| SPARQLQUERY-2 | partly: undefined Extend, under the 18.2.4.4 reading; the syntax check itself is modelled only as a Boolean function | yes, for the class `SELECT (t AS ?v) {} VALUES xs {rows}` (all xs, all rows) | WHERE patterns other than `{}`; constant expressions only |
| SPARQLQUERY-4 | yes (literal definition, infinitely many solutions) | on witness only (unique solution μ0; spurious mapping excluded for every t) | general uniqueness/finiteness for all graphs and endpoint kinds |
| SPARQLQUERY-5 | yes (witness) | on witness only (1.2 μctx semantics) | 1.2 "Replace Blank Nodes" step not modelled; no general theorem |
| SPARQLQUERY-6 | yes (witness) | on witness only | no general theorem |
| SPARQLQUERY-7 | yes (witness) | on witness, plus general: the repaired Minus equals 1.1 Minus when all variables are considered | in-scope variable computation is given by hand, not computed from syntax |
| SPARQLQUERY-8 | yes (COUNT(*) only) | yes: witness, plus general agreement on non-empty input | other aggregates (MAX, SUM, …) and GROUP BY keys |
| SPARQLQUERY-9 | yes (witness, both readings) | on witness only (1.2 translation) | the translation algorithm itself (syntax → algebra) is not formalised |
| SPARQLQUERY-10 | yes (witness) | yes for errata-7 (definitional, `rfl`); witness for errata-9 | — |
| SPARQLQUERY-3 (rejected; editorial) | partly (`w_bindscope7_note_weaker`) | no (text-only repair) | parser / grammar not modelled |

Gaps closed in this round:
- Repair theorems for every finding.
- General theorems for -2 (`repair_values_as_general`), -7 (`repair_minusOn_all`) and -8 (`repair_count_agrees_nonempty`).
- A class-level theorem for -1 (`repair_bind_exists_class`).

Gaps left: see the last column. The largest are:
- No scope invariant over all operators, which a general -1 repair would need.
- The syntax-to-algebra translation is not formalised (it matters for -9 and for legality in -1 and -2).
- No general negated-property-set theorem (-4).
- Property paths other than negated property sets are not modelled.

---

## SPARQLQUERY-1: BIND / SELECT-AS inside EXISTS re-binding an outer variable

- **Amended text** (1.1 §18.2.1 and 1.2 WD §18.3.1). Old: "In BIND (expr AS v) requires that the
  variable v is not in-scope from the preceeding elements in the group graph pattern in which it
  is used." New (append a sentence): "In BIND (expr AS v) requires that the variable v is not
  in-scope from the preceeding elements in the group graph pattern in which it is used. In
  addition, if the BIND, or a SELECT expression (expr AS v), occurs anywhere within the graph
  pattern P of EXISTS { P } or NOT EXISTS { P } (including within nested sub-SELECTs and nested
  EXISTS), then v must not be in-scope in the group graph pattern containing the FILTER (or
  other expression) in which the EXISTS occurs; otherwise the query is a syntax error."
  The same rule goes into the grammar notes, next to "Variables introduced by AS in a SELECT
  clause must not already be in-scope."
- **Why this repair**: it makes normative the intent the editor states in w3c/sparql-query#295
  ("it is a static syntax check"). It is also the "Limitations on Assignment" part of the
  CG Proposal B. I rejected the alternative of letting Extend overwrite or silently skip: that
  changes the algebra and contradicts "Extend is undefined when var in dom(μ)". The rule is
  static, so it does not depend on which solution reaches the FILTER.
- **Compatibility**: queries of the witness shape become syntax errors. rdflib 7.6.0 currently
  accepts them and returns rows. No approved test in the 1.1 suite uses this shape, as far as I
  checked.
- **Lean**:
  - `repair_bind_exists_rejects_witness`: the check rejects the witness.
  - `repair_bind_exists_keeps_examples`: the EXISTS patterns of W1–W3 still pass.
  - `repair_bind_exists_class`: under 1.2 semantics, for every context μ whose domain lies in
    the FILTER's scope and every `Extend(ContextSolution, ?v, t)` that passes the check, Extend
    is defined and evaluates to `[μ ∪ {?v ↦ t}]`.
  - Not proved: the general statement for arbitrary P.

## SPARQLQUERY-2: trailing VALUES and SELECT (expr AS ?v)

- **Amended text** (1.1 §18.2.4.4, 1.2 WD §18.3.4.4). Old: "variable must not appear in VS nor in
  PV; if it does then generate a syntax error and stop". New: "variable must not appear in VS,
  nor in the variable list of a trailing VALUES clause of the query level, nor in PV; if it does
  then generate a syntax error and stop".
- **Why this repair**: it brings the algorithmic check in line with the general sentences "The
  variable v must not be in-scope at the point of the (expr AS v) form" (18.2.1) and "Variables
  introduced by AS in a SELECT clause must not already be in-scope" (19.8). By the 18.2.4 order,
  the trailing VALUES is already joined in when the Extend runs. The ordering change in #215
  (join VALUES last) is a separate design question; with it, the same query would return no
  rows rather than an error. Rejecting the query avoids choosing between three behaviours.
- **Compatibility**: `SELECT (1 AS ?x) {} VALUES ?x {2}` becomes a syntax error. rdflib returns
  ?x = 1 today. Nothing else changes.
- **Lean**:
  - `repair_values_as_rejects_witness`.
  - `repair_values_as_general`: for every variable list xs, all rows, and every target ?v and
    constant t accepted by the repaired check, Extend(Join(Z, VALUES), ?v, t) is defined. Its
    value is the VALUES rows each extended by ?v ↦ t.

## SPARQLQUERY-4: negated property sets (KNOWN, repaired in the 1.2 WD)

- **Amended text**. Old (1.1 §18.4): "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p,
  μ'(μ,y)) in G, such that the IRI of p ∉ S }". The 1.2 WD §18.5 repair (PR #420) splits this
  into four cases, e.g. "ppeval(vx:var, NPS(S), vy:var) = { { (vx, s), (vy, o) } | ∃ an IRI p
  such that p ∉ S and the triple (s, p, o) is in G }" … "ppeval(x:term, NPS(S), y:term) = { {} |
  ∃ an IRI p such that p ∉ S and the triple (x, p, y) is in G }".
- **Assessment**: sufficient; adopted. An equivalent one-line 1.1 erratum (Hartig, #395) is to
  add "and dom(μ) = { v ∈ {x, y} | v is a variable }" to the set-builder.
- **Why / Compatibility**: matches every implementation; no observable change.
- **Lean**: `repair_nps_witness_unique` (with the domain restriction the witness has exactly one
  solution, μ0) and `repair_nps_excludes_spurious` (for every t the extra-binding mapping is
  excluded). The general statement is not proved.

## SPARQLQUERY-5: blank nodes substituted into BGPs (KNOWN, repaired in the 1.2 WD)

- **Amended text**. Old (1.1 §18.6): "The value exists(P), given D(G) is true if and only if
  eval(D(G), substitute(P, μ)) is a non-empty sequence."
- **1.2 WD repair** (§17.4.1.4):
  - The new EXISTS text: '"true"^^xsd:boolean if eval(D(G), A, μ) is not empty', with
    "eval( D(G), ContextSolution, μctx ) = multiset that contains only μctx" (§18.6.2) and
    "Let G := ContextSolution" (§18.3.2.7).
  - §18.3.2.2 "The algebraic syntax does not use blank nodes. Therefore, all mentions of blank
    nodes in the group graph pattern are replaced by fresh variables".
- **Assessment**: sufficient for this defect, since no substitution happens. But it creates -7
  and leaves -1 open (see those sections).
- **Compatibility**: matches rdflib (no rows for the witness) and, per the CG report, most
  implementations.
- **Lean**: `repair_bnode_v12` (= `w_bnode_v12`): the witness returns no rows under the 1.2
  semantics.

## SPARQLQUERY-6: substitution flips MINUS (KNOWN, repaired in the 1.2 WD)

- **Amended text**: the same 1.2 EXISTS definition as for -5.
- **Assessment**: sufficient for this witness.
- **Lean**: `repair_minus_flip_v12`: under the 1.2 translation and semantics, the witness gives
  no rows, which is the intended answer.

## SPARQLQUERY-7: ContextSolution correlates both MINUS operands (KNOWN, #441 open)

- **Amended text** (1.2 WD).
  - §18.3.2.7. Old: "If E is of the form MINUS{P} G := Minus(G, Translate(P))". New: "If E is of
    the form MINUS{P} Let V := the set of variables in-scope in P; G := Minus(G, Translate(P), V)".
  - §18.6 Minus. Old: "Minus(Ω1, Ω2) = { μ | μ in Ω1 . ∀ μ' in Ω2, either μ and μ' are not
    compatible or dom(μ) and dom(μ') are disjoint }". New: "Minus(Ω1, Ω2, V) = { μ | μ in Ω1 . ∀
    μ' in Ω2, either μ and μ' are not compatible or dom(μ) ∩ dom(μ') ∩ V = ∅ }".
  - This is the proposal by galgonek in #441.
- **Why this repair**: the in-scope variables are static (18.3.1 table), so the test no longer
  sees context-only variables. The alternative of not starting MINUS operands with
  ContextSolution was rejected: it would also hide context variables from FILTERs inside the
  operand, which 8.3.3 relies on. kasei notes in #441 that "in-scope" must exclude the
  context-injected variables for this to work; the amended text defines V syntactically from P
  for that reason.
- **Compatibility**: outside EXISTS (μctx = μ0) nothing changes. Inside EXISTS, MINUS operands
  with no shared in-scope variables again remove nothing.
- **Lean**:
  - `repair_ctx_minus_witness`: the #441 query gives the intended empty answer.
  - `repair_ctx_minus_keeps_w2`: the -6 witness is still correct.
  - `disjointOn_all` and `repair_minusOn_all`: in general, with V = all variables, the repaired
    Minus equals 1.1 Minus.

## SPARQLQUERY-8: implicit grouping over no solutions (KNOWN, errata-query-21; not fixed in the 1.2 WD)

- **Amended text** (Seaborne 2020, adopted).
  - §18.2.4.1. Old: "Else If Q contains an aggregate in SELECT, HAVING, ORDER BY Let G :=
    Group((1), P)". New: "Else If Q contains an aggregate in SELECT, HAVING, ORDER BY Let G :=
    Group('group-all', P)".
  - §18.5.1 Group: add "Group('group-all', Ω) = { (1 → Ω) }".
- **Why**: it matches the test suite and every implementation I know of (rdflib returns one row
  with 0). With GROUP BY, zero groups stay zero rows.
- **Compatibility**: only aggregate queries without GROUP BY over an empty solution multiset
  change: zero rows become one row.
- **Lean**:
  - `repair_count_empty_graph`: one row with count 0.
  - `repair_count_empty_pattern`: unchanged, count 1.
  - `repair_count_agrees_nonempty`: in general, the repair coincides with the 1.1 text on every
    non-empty input.

## SPARQLQUERY-9: simplification timing (KNOWN, acknowledged in the text)

- **Amended text** (1.1 §18.2.2). Old: "Applying the simpification step after all the translation
  of graph patterns is the preferred reading." New: "The simplification step is applied after all
  the translation of graph patterns." Also move it into the numbered step list.
- **1.2 WD**: it keeps the "preferred reading" sentence. But the 1.2 translation ("Let G :=
  ContextSolution") never produces Join(Z, A), so the "during" reading can no longer fire.
  This settles the question de facto; the 1.2 text should still say so.
- **Compatibility**: none for implementations that already follow the preferred reading
  (rdflib does).
- **Lean**: `repair_nested_filter_v12`: the 1.2 translation of the witness gives the
  preferred-reading answer.

## SPARQLQUERY-10: errata-7/7a and errata-9 (KNOWN)

- **Amended text**:
  - errata-7/7a: delete the "Written in full" expansion, or replace its last two clauses by the
    single clause "{ μ1 | μ1 in Ω1, ∀ μ2 in Ω2, μ1 and μ2 are not compatible or expr(merge(μ1,
    μ2)) does not have an effective boolean value of true }". The 1.2 WD deletes it ("Remove
    incorrect full example LeftJoin definition"): sufficient.
  - errata-9: the 1.2 WD example reads "Extend( Join( Join( {}, BGP(?s :p ?v)), {}), ?v2, 2*?v )".
    Sufficient; adopted.
- **Lean**:
  - `repair_leftjoin_fixed`: the merged-clause expansion equals the definition, for all inputs.
  - `repair_bind_example_v12`: the 1.2 example term gives the algorithm's answer on the witness.

## SPARQLQUERY-3 (rejected; editorial only)

- **Amended text** (19.8 note). Old: "The variable assigned in a BIND clause must not be already
  in-use within the immediately preceding TriplesBlock within a GroupGraphPattern." New: "The
  variable assigned in a BIND clause must not be in-scope from the preceding elements of the
  GroupGraphPattern in which the BIND occurs (see 18.2.1)."
- **Compatibility**: none (10.1, 18.2.1 and tests BINDscope6–8 already require this).
- **Lean**: no repair theorem (the change is text only).
