# Review: sparql-query

Referee: independent review, 10 Dec 2026. Spec copies used: the auditor's saved
SPARQL 1.1 REC (`src/sparql11-query.txt`), SPARQL 1.2 WD (`src/sparql12-query.txt`), 1.1 errata,
rdf-tests syntax manifest. GitHub issues re-fetched by me into
`/mnt/data2/leechuck/semweb-audit-scratch/sparql-query/review/issue*.txt`
(#215, #295, #305, #395, #441, #442). GitHub search was rate-limited part way through; the
w3c-cg/sparql-dev tracker could not be searched.

## SPARQLQUERY-1: BIND inside EXISTS on an outer variable  -> CONFIRMED-NARROWER
- Quote check: all quoted sentences found verbatim (1.1 18.6 substitute, 18.5 Extend, 18.2.1;
  1.2 18.3.2.7, 18.6.2, 18.6). Sections 18.x are normative.
- Closing text searched for: the auditor says "no scope rule forbids it". That is true of the
  literal 18.2.1 sentence ("not in-scope from the preceeding elements in the group graph pattern
  in which it is used") and of 10.1 ("must not have been used in the group graph pattern up to
  the point of use in BIND"), since the BIND is the first element of the inner group. But
  (a) 8.3.3 says "in a filter, variables from the group are in scope. ... the FILTER inside the
  NOT EXISTS has access to the value of ?n", and (b) the opening of 18.2.1 defines in-scope
  semantically ("a way for a variable to be in the domain of a solution mapping at that point in
  the execution of the SPARQL algebra"); in 1.2, where the inner group starts with
  ContextSolution, this definition makes ?x in-scope at the BIND, so the query is arguably
  illegal in 1.2. Most important: w3c/sparql-query#295 (Oct 2025) asks exactly this question
  (`FILTER NOT EXISTS { ?x :q ?m . BIND(10 AS ?n) }` with ?n bound outside) and the editor
  (afs) answers: "It is the intention in SPARQL 1.1 that BIND(10 AS ?n) in the position in the
  example would be rejected because ?n is in-scope - it is a static syntax check." The text does
  not say so; intent and text diverge.
- Witness rebuilt: if the query is accepted, 1.1 substitution turns Extend(Z, ?x, 1) into
  Extend(Z, 2, 1) (not an algebra expression); 1.2 gives Extend(ContextSolution, ?x, 1) with
  μctx(?x)=2, which 18.6 declares undefined. Both steps follow from the text.
- Lean vs claim: `w_bind_exists_v11` (= illFormed) and `w_bind_exists_v12` (= undefined) match
  the claim on a faithful-enough model; the 1.2 translation is written by hand (stated). The
  Lean cannot express "legal query", so it does not establish the legality premise, which is
  the contested part.
- Prior knowledge: PARTLY KNOWN, more than the report says: #295 (afs: intended illegal),
  #441 kasei comment ("should be a problem"), CG Issue 2 / #73 (extend after substitution).
  The specific point that the 1.2 text makes Extend undefined is not recorded.
- Importance: low; an editorial fix (state the rule explicitly) closes it.
- Corrected claim: Neither 1.1 nor the 1.2 WD states the intended rule (editor, #295) that a
  BIND inside EXISTS must not target a variable in scope outside; if such a query is accepted,
  as the literal 18.2.1/10.1 wording allows, 1.1 produces an ill-formed algebra term and 1.2
  an undefined Extend.

## SPARQLQUERY-2: trailing VALUES with SELECT (expr AS ?v)  -> CONFIRMED-NARROWER
- Quote check: 18.2.4 order, 18.2.4.3, 18.2.4.4 ("variable must not appear in VS nor in PV"),
  18.5 Extend: verbatim.
- Closing text searched for: 18.2.1: "The variable v must not be in-scope at the point of the
  (expr AS v) form." and 19.8 note: "Variables introduced by AS in a SELECT clause must not
  already be in-scope." The 18.2.1 table lists "VALUES varlist { values }: v is in-scope if v is
  in varlist", and the semantic definition of in-scope refers to the point in algebra
  execution; at the Extend, the trailing VALUES has already been joined (18.2.4 order), so ?x
  is in-scope there and these two sentences forbid the query. On the other hand the specific
  SELECT sentence ("must not be in-scope in the graph pattern of the SELECT clause") and the
  18.2.4.4 check (VS = variables visible in the pattern) accept it. So the query's legality is
  itself unclear; it is not cleanly legal as the report says.
- Witness rebuilt: under the 18.2.4.4 reading, Extend(Join(Z, {?x->2}), ?x, 1) is undefined
  (18.5). Confirmed.
- Lean vs claim: `w_values_as_spec` = undefined, `w_values_as_values_last` = empty; correct for
  the stated algebra terms. Lean does not model the syntax check, so it shows nothing about
  legality.
- Prior knowledge: PARTLY KNOWN (#215: VALUES in wrong order; editors agree VALUES should be
  last). Undefinedness not mentioned there; not in errata.
- Importance: small; three implementation behaviours possible (reject, empty, ?x=1).
- Corrected claim: The 1.1 text is inconsistent on whether `SELECT (1 AS ?x) {} VALUES ?x {2}`
  is legal (the general in-scope rule forbids it, the 18.2.4.4 check allows it); under the
  18.2.4.4 reading its algebra is an undefined Extend.

## SPARQLQUERY-3: BIND scope 18.2.1 vs grammar note 19.8  -> REFUTED (editorial at most)
- Quote check: both quotes verbatim (18.2.1; 19.8 note). 1.2 keeps both.
- Closing text searched for: found. 10.1 (normative body text): "The variable introduced by
  the BIND clause must not have been used in the group graph pattern up to the point of use in
  BIND." This agrees with 18.2.1 and rejects BINDscope7. The 19.8 note is a restriction
  ("must not"), not a statement that every other query is legal; restrictions are cumulative,
  so the note is merely weaker/redundant, not contradictory. Section 19 is not self-contained
  anyway: its own note "must not already be in-scope" uses the 18.2.1 notion. The 20
  Conformance pointer to Section 19 does not make section 18 or 10.1 optional. The approved
  negative syntax test BINDscope7 (resolution 2012-09-25) fixes the WG reading.
- Witness rebuilt: BINDscope7 is rejected by 10.1 and 18.2.1; the note is silent. No reading a
  careful reader would take makes it legal.
- Lean vs claim: `w_bindscope7_rules_disagree` proves only that the note predicate returns true
  and the 18.2.1 predicate false; "true" encodes "the note accepts", which assumes the note is
  an exhaustive legality test. That assumption is the whole finding and is not in the text.
  `w_bindscope7_undefined` is correct but conditional on accepting an illegal query.
- Prior knowledge: grammar note not updated after the 2012 change (as the report says); no
  issue found. 
- Importance: none for the spec; rdflib accepting BINDscope7 is an rdflib bug (it fails an
  approved negative test), not a spec defect.
- Corrected claim: The 19.8 grammar note states a weaker form of the BIND scope rule than 10.1
  and 18.2.1 (editorial); rdflib 7.6.0 fails negative syntax test BINDscope7.

## SPARQLQUERY-4: NPS definition does not restrict dom(μ)  -> CONFIRMED (novelty wrong: KNOWN)
- Quote check: 1.1 18.4 "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G,
  such that the IRI of p ∉ S }" verbatim. Normative.
- Closing text searched for: 18.4 "Notation" box: "This produces a multiset of solution
  mappings μ, each solution mapping having a binding for variables used (each of X and Y can be
  a variable)." This gives a lower bound only (must bind the variables used), not dom(μ) =
  Var(x,y); it states intent but does not exclude extra bindings. Neighbouring definitions bound
  the domain explicitly: predicate path via BGP matching ("μ is the restriction of P to the
  query variables in BGP"), ZeroOrOne/ZeroOrMore/OneOrMore by writing the mappings out as
  {(X,xn),(Y,yn)}, seq via Project(A, Var(X,Y)). NPS is the only one that ranges over all μ.
  Solution mapping is any partial function V -> RDF-T (18.1.8), so nothing else restricts it.
- Witness rebuilt: `:a !:q :b` over `{:a :p :b}`: μ0 and every {?z -> t} satisfy the
  condition. Confirmed; infinitely many solutions.
- Lean vs claim: `npsLit` transcribes the formula; `w_nps_unbounded`, `w_nps_spurious_binding`,
  `w_nps_injective` together give infinitely many distinct members (with the fixed 4-variable
  Mu, "infinitely many" comes from infinitely many terms t). Matches.
- Prior knowledge: KNOWN. w3c/sparql-query#395 (O. Hartig, 23 Jun 2026), point 1: "The
  definition does not restrict the resulting solution mappings in terms of their domain ... there
  can be an unbounded number of resulting solution mappings", fix dom(μ) = {v ∈ {x,y} | v
  variable}; fixed by PR #420 (merged 1 Oct 2026), which is the per-endpoint 1.2 text. Not
  "silently" fixed. Not in the 1.1 errata.
- Importance: nil in practice (all implementations use the obvious reading).
- Corrected claim: unchanged, but Prior knowledge must be KNOWN (#395, PR #420).

## Positive results spot-checked
- SPARQLQUERY-5: attribution correct. CG report Issue 3 "Blank nodes substituted into BGPs act
  as variables" and #74 has that exact title.
- SPARQLQUERY-8: attribution correct. errata-query-21 (public-sparql-dev/2020AprJun/0000):
  "There is a problem when aggregating when there is no GROUP BY and no matches from the WHERE
  clause", linking Seaborne's note.

## Overall
None of -1 to -4 survives as a clearly new formal defect. -4 is real but already reported and
fixed (#395/PR #420). -3 is refuted: 10.1 and 18.2.1 both reject BINDscope7, the grammar note
is merely weaker. -1 and -2 are real only as "the legality rule is not stated clearly"; the
editor's answer in #295 already says the -1 query is meant to be illegal, and for -2 the general
in-scope sentence of 18.2.1 arguably forbids the query. The report's headline "three findings
not recorded anywhere" must be withdrawn; at most the undefined-Extend consequences in -1 (1.2)
and -2 are unrecorded details.
