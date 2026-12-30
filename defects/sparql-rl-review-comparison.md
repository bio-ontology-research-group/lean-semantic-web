# SPARQL 1.2 RL: this audit compared with the design review in w3c/data-shapes#1410

Two independent readings of the same specification are compared here: the Lean translation in
this repository ([coverage/sparql-rl.md](../coverage/sparql-rl.md), observations 1 to 12, on the
Working Draft of 7 December 2026) and Andy Seaborne's design review
([w3c/data-shapes#1410](https://github.com/w3c/data-shapes/issues/1410), on the editor's
revision of 4 December 2026). Every review point named below was checked against the text of the
7 December draft and still applies to it.

## Summary

| | Count |
|---|---:|
| Points found by both | 6 |
| Points only in the review | 12 |
| Points only in the audit | 4 |
| Properties the review argues for and the audit checked in Lean | 5 |

The review finds more. It reads for design: determinism, what a processor must detect, and
wording that contradicts itself. The translation finds what stops a definition from being written
down, and it misses a defect when the affected part is left as a parameter. That happened twice
here (points 3.1 and 3.2 of the review).

## Found by both

| Review | Audit | Point | Difference |
|---|---|---|---|
| 3.5 | Obs. 7 | A rule head can instantiate to something that is not an RDF triple, and the text does not say what happens | Same finding. The translation drops such results. |
| 4.2 | Obs. 8 | The goal pattern of the query operation is not defined | Same finding. The review adds that nothing ties query to conformance. |
| 4.1 | Obs. 1 | No mapping from the grammar to the abstract syntax | The review shows why it matters: whether a rule is run-once depends on how the short forms expand. The audit only recorded the gap. |
| 2.3 | Obs. 2 | Evaluation is undefined for rule sets that are not well-formed or not stratified | The review adds that a processor is not required to detect this. The audit rated it as no defect. |
| 3.1 | Obs. 6 | "Any order of the solution mappings of the group may be used" | The review shows a defect: SUM over doubles and MIN/MAX over equal values depend on the order, so the result is not unique. The audit left the set functions as parameters and rated it as no defect. The review is right. |
| 3.3 | Obs. 9 | Results are the same only up to renaming of blank nodes | The review goes further: UUID and STRUUID give results that are not even isomorphic, and "any algorithm that generates the same outcome" cannot be met when a head has a blank node. |

## Only in the review

| Review | Point | Status in the Lean translation |
|---|---|---|
| 3.2 | UUID, STRUUID and BNODE can be called in a FILTER of a general rule, which is evaluated again in every pass | Confirmed: `uuid_filter_rule_is_general` in `Specs/SparqlRl/DefectProofs2.lean` shows such a rule is well-formed and not run-once. The audit had modelled these built-ins as depending on the solution, and did not see the consequence. |
| 3.4 | Extension functions are not restricted | Confirmed in the same file (`extension_function_rule_is_general`). |
| 4.3 | The same blank node label in the head and the body of a rule has two meanings; labels across rules and data blocks | Not recorded. Observation 11 touches the data-block part only (how imported data blocks are merged). |
| 4.4 | Rule identity is undefined: two identical run-once rules from two imports give one or two sets of new blank nodes | Not recorded. The translation uses lists, so duplicates are kept; that is a choice the audit did not flag. |
| 4.5 | Which base IRI the IRI() built-in uses | Not recorded. |
| 5.1 | A rule id may be a blank node, but the grammar allows only an IRI | Not recorded. |
| 5.2 | "Executed until no more triples are inferred" does not hold for run-once rules | Not recorded. |
| 5.3 | "SPARQL-RL document" and "conforming SPARQL-RL document" have the same definition | Not recorded. |
| 5.4 | The note on data blocks overstates: only triples not in the base graph enter the inference graph | Not recorded. |
| 5.5 | A citation points to the algorithm where the definition is meant | Not recorded. |
| 6.1 | The group element without BY is defined only in comments of the pseudocode | Not recorded; the translation follows the pseudocode. |
| 6.4, 6.6 | COUNT(DISTINCT *) always equals COUNT(*); blocks of triple patterns are stricter than SPARQL at FILTER | Not recorded (design remarks, not defects). |

## Why the audit missed the points found only by the review

Fifteen points are concerned: the thirteen points in the twelve rows of "Only in the review", and
two points that both readings saw but the audit rated as no defect (3.1 and 2.3). They
were missed for five reasons, in the order of how much each cost.

| Reason | Points | What happened |
|---|---|---|
| The affected part was a parameter of the translation | 3.1, 3.2, 3.4, 4.5 | SPARQL functions, the set functions MIN, MAX and SUM, and IRI resolution are not translated; they are arguments of the evaluation (`Env.apply`, `Env.setSum`, the resolve function). The translation states what the document assumes about them (`Env.WF`) and stops there. Whether the assumption can hold was never asked: SUM over doubles depends on the order, UUID gives a new value in each pass, an extension function can do anything, and IRI() needs a base that the document does not name. |
| Descriptive sentences were not translated | 5.2, 5.3, 5.4, 5.5 | The translation writes down definitions and algorithms. A sentence that describes them ("executed until no more triples are inferred", a note on data blocks, a citation, a second definition of the same term) has no counterpart in Lean, so nothing compares it with the definition it describes. |
| The grammar and the abstract syntax were never connected | 5.1, 4.3 | The grammar is checked only as a recogniser, and examples were turned into abstract syntax by hand (Observation 1). A disagreement between the two layers therefore cannot show up: the abstract rule in Lean allows a blank node as rule id (`Rule.id`), the grammar allows only an IRI, and no statement relates them. The scope of blank node labels belongs to the same missing step. |
| The translator settled an open question by a choice and did not record it | 4.4, 6.1 | Rule sets are lists in Lean, so two identical rules from two imports stay two rules; that answers a question the document leaves open, and the choice was not flagged. For the group element without BY the translation followed the pseudocode and did not notice that the definition is given nowhere else. |
| Outside what a translation judges | 6.4, 6.6, 2.3 | These are remarks on design: a redundant form, a rule stricter than SPARQL, and whether a processor should have to detect an ill-formed rule set. None stops a definition from being written down, and the audit records only what does, or what contradicts. |

Consequences for the method (decided 21 December 2026; so far applied only to this specification, in item 1):

1. For every parameter, the property the document relies on is written as a hypothesis, and the
   audit asks whether the delegated specification can satisfy it. Points 3.2 and 3.4 are now
   theorems (`uuid_filter_rule_is_general`, `extension_function_rule_is_general`).
2. Every place where a Lean data structure decides something the text leaves open (list or set,
   order, duplicates) is recorded as an observation.
3. Sentences that describe an algorithm are checked against the translated algorithm where they
   can be stated.

Done on 24 December 2026: Lean statements for 3.1, 4.4 and 5.2, in
`LeanSemanticWeb/Specs/SparqlRl/ReviewPoints.lean` (8 theorems, no axioms beyond Lean's standard
three). 3.1: SUM over the doubles -2^53, 1 and 2^53 gives 1 in one order and 0 in another, so one
well-formed rule set gives two inference graphs for the same base graph
(`sum_inference_depends_on_order`). 4.4: the same rule imported twice gives two triples if rules
form a list and one if they form a set (`identical_rules_two_readings`). 5.2: in the worked
example, running rule R5 again after evaluation has ended adds six triples
(`run_once_rule_still_infers_at_end`). Limits: double addition is defined for integer-valued
doubles only; the union in 4.4 is in the example algorithm of Appendix B and the sentences of 5.2
are in non-normative Section 3, so both are minor points. The theorems were written by an AI agent
and their statements read by a second one; not yet read by a human.

Not yet done: a parser from the grammar to the abstract syntax, which the second and third reason
both need.

## Only in the audit

| Audit | Point |
|---|---|
| Obs. 3 | "The longest match is chosen" when tokenising: no example or test depends on it, and the translation does not implement it. |
| Obs. 4 | The claim that the grammar is LL(1) and LALR(1) is not checked by anyone here. |
| Obs. 10 | Partial support of imports: the MUST is translated; no defect. |
| Obs. 12 | Two tests of the suite, `wellformed/inuse-04` and `wellformed/group-10`, contain the same rule. |

## Properties the review argues for, checked in Lean

| Review | Property | In Lean |
|---|---|---|
| 1.2 | A stratification exists exactly when no cycle has a closed dependency | One direction is proved (a stratification implies the condition). The other direction is not. |
| 1.2 | The stratification algorithm is correct | Proved only that its result respects the dependency edges. |
| 1.11 | The worked example: dependencies, strata and the 13 inferred triples | Checked by the kernel (`Specs/SparqlRl/Worked.lean`). |
| 1.5 to 1.8 | Well-formedness: in-scope, in-use, blank nodes confined to one block | The definitions are translated and the positive and negative well-formedness tests of the suite are checked; the general statements of the review are not proved. |
| 2.2 | Evaluation terminates | Not proved; the translation uses a step bound. |

Examples 1 to 13 of the document and the test suite (well-formedness, stratification, and six
evaluation tests) are also checked by the kernel; the review does not cover the test suite.
