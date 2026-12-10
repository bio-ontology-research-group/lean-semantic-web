# Rif: specification audit

## Documents audited

- RIF Core Dialect (Second Edition), W3C Recommendation 5 Feb 2013, https://www.w3.org/TR/rif-core/ — Sections 1, 2, 3, 4, 6 (6.1 Safeness, 6.2 Strong Safeness), 7.
- RIF Basic Logic Dialect (Second Edition), REC 5 Feb 2013, https://www.w3.org/TR/rif-bld/ — Sections 3.2–3.6 (semantic structures, truth valuation, entailment), well-formedness/signatures.
- RIF Production Rule Dialect (Second Edition), REC 5 Feb 2013, https://www.w3.org/TR/rif-prd/ — Sections 2.2 (matching, state of the fact base), 3.2, 4.1.3, 4.2 (transition system, conflict resolution, halting test), 5.2, 7 (conformance, interoperability), Appendix 12 (model theory).
- RIF RDF and OWL Compatibility (Second Edition), https://www.w3.org/TR/rif-rdf-owl/ — Sections 2, 3, 4 (incl. 4.2.2 DL combinations), Appendix 9.1.1–9.1.3 (embedding theorems, Simple entailment), skimmed 9.1.4–9.2.
- RIF Datatypes and Built-Ins 1.0 (Second Edition), https://www.w3.org/TR/rif-dtb/ — Section 3.2, Section 4 preamble (unspecified values on errors).
- SWRL, W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/ — Sections 1, 2.1, 3.
- Errata: First-edition errata (https://www.w3.org/2005/rules/wiki/Errata_First_Edition, errata 1–18, incl. Jesse Weaver's PRD equality reports 16.x/17), Second-edition errata page (http://www.w3.org/2001/sw/wiki/RIF_Errata, one erratum on OWL 2 RL prp-spo2); public-rif-comments 2012-09 (Weaver); RIF WG test case "Chaining strategy numeric-add 1"; public-rif-wg 2008–2009 threads on safety.

Saved copies: `/mnt/data2/leechuck/semweb-audit-scratch/rif/src/`.

## Findings

### RIF-1: RIF-PRD matches data constants by lexical form, BLD by value — a safe, terminating Core document has different BLD and PRD results

- Corrected claim (referee): On a safe, strongly safe, terminating RIF-Core document whose facts and rule bodies use different lexical forms of the same datatype value, RIF-PRD Sec. 2.2.1 matching (by syntactic membership) yields a final state lacking a BLD entailment, so Core Sec. 4's "identical to the semantics of RIF-PRD" is false; PRD's claimed equivalence with its Appendix 12 fails too unless Appendix 12's Herbrand-domain sentence overrides its own datatype constraint.
- Kind: 3 (false normative claim of identical semantics)
- Normative status: all quoted text is normative (Core Sec. 4 and 6 unlabelled; PRD Sec. 2.2, 2.2.1 and Appendix 12 declared normative).
- Spec text:
  - "RIF-Core is a syntactic subset of RIF-BLD, and the semantics of RIF-Core is identical to the semantics of RIF-BLD for that subset. RIF-Core is also a syntactic subset of RIF-PRD, and the semantics of RIF-Core is also identical to the semantics of RIF-PRD for that subset." (RIF-Core, Sec. 4)
  - "we restrict RIF-Core to safe rules so that the logical semantics of RIF-BLD and the operational fixed-point semantics of RIF-PRD coincide." (RIF-Core, Sec. 6)
  - "We say that the ground substitution σ matches ψ to Φ if and only if one of the following is true: ψ is an atomic formula and either σ(ψ) ∈ Φ, or ... ψ is an equality formula, t[1] = t[2], and either ... the ground terms σ(t[1]) and σ(t[2]) are constants in symbol spaces that are data types and they have the same value" (RIF-PRD, Sec. 2.2.1)
  - "The two specifications are equivalent and normative." (RIF-PRD, Sec. 2.2, about Sec. 2.2 and Appendix 12)
  - "For each constant "lit"^^dt such that lit ∈ LS[dt], I[C]("lit"^^dt) = L[dt](lit)." (RIF-BLD Sec. 3.2; same sentence in RIF-PRD Appendix 12.1)
- Defect: In BLD (and in PRD's Appendix 12), a datatype constant denotes its value, so `ex:p("01"^^xs:integer)` and `ex:p("1"^^xs:integer)` are the same fact. PRD's operational matching (Sec. 2.2.1) checks positional atoms and frames by membership of the ground formula in the fact set, i.e. by syntax; only equality atoms get a "same value" clause. Hence a condition `ex:p("1"^^xs:integer)` does not match a fact base `{ex:p("01"^^xs:integer)}`, although the logically equivalent `Exists ?x And(ex:p(?x) ?x = "1"^^xs:integer)` does. The PRD state `{ex:p("01")}` is legal under Sec. 2.2.2 but is not the atom set of any Appendix-12 structure if Appendix 12's datatype constraint applies (reading A). Appendix 12 is itself inconsistent: 12.3 says "the domain, D is the Herbrand domain that is determined by the set of all the constants", while 12.1 requires "VS[dt] ⊆ D[ind]". Under reading B (constants denote themselves) Appendix 12 agrees with 2.2.1, and then PRD as a whole differs from BLD. So the robust claim is the disjunction; the Core-vs-PRD clash holds under both readings. Note also Core Sec. 6 says normatively that "The semantics of a RIF-Core formula is the same as the semantics given to it by RIF-BLD"; the defect is the additional claim that PRD gives the same result. The same effect arises for any value-equal but lexically different constants (`"1.0"^^xs:decimal` vs `"1"^^xs:integer`, `"a"^^xs:string` vs `"a@"^^rdf:PlainLiteral`), and for which lexical form a ground external term "evaluates to" (Sec. 2.2.1 does not say).
- Witness (safe and strongly safe, no variables, no functions, PRD terminates):
  ```
  Document( Group(
    ex:p("01"^^xs:integer)
    ex:q() :- ex:p("1"^^xs:integer) ) )
  ```
  BLD entails `ex:q()`. Under PRD (rif:forwardChaining, default halting test), starting from the empty fact base, the run fires the fact and halts in the final state `{ex:p("01"^^xs:integer)}`; `ex:q()` is never derived.
- Lean (`Owl2Verify/SemWeb/Rif.lean`, namespace `Rif.Lit`):
  - `core_bld_prd_disagree`: BLD entails `ex:q()`; a reachable PRD final state exists; no reachable PRD state contains `ex:q()`.
  - `prd_match_not_value_invariant`: Sec. 2.2.1 matching fails for `ex:p("1")` on `{ex:p("01")}` but succeeds for `Exists ?x And(ex:p(?x) ?x="1")`.
  - `model_theory_value_invariant`: the two conditions have the same truth value in every BLD/Appendix-12 structure.
  - `app12_closed_under_value`: Appendix 12, reading A — every structure making `ex:p("01")` true makes `ex:p("1")` true.
  - `app12_herbrand_reading_syntactic`: Appendix 12, reading B — with constants denoting themselves, `ex:p("01")` true and `ex:p("1")` false is possible.
- Modelling gaps: `bldEntails` quantifies over a restricted structure record, not full BLD structures (sound since every BLD model induces one; argued, not proved); only the empty initial fact base; one datatype (xs:integer, digit-string lexical forms); unary/nullary predicates only; one variable; equality facts and lists in Φ omitted (Core cannot assert them); refraction modelled as "an instance fires at most once", which is exactly what `lastPicked < recency` gives for assert-only, negation-free rule sets (argued in a comment, not proved); priority/recency/tie-break not modelled (they only order firings).
- Prior knowledge: NOT FOUND. Looked at first- and second-edition errata, Jesse Weaver's 2012 public-rif-comments reports (they concern equality facts, symmetry/transitivity of `=`, `3=List()`, subclass propagation, not lexical forms in atoms), web search. Related but distinct: errata 16.1–16.5.
- Confidence: medium-high. Doubt: a reader might assume engines canonicalise literals before matching; the text does not say so, and the explicit "same value" clause for equality only suggests the WG did not intend atoms to be compared by value.
- Review: CONFIRMED-NARROWER, syntactic reading forced by PRD 2.2.1/2.2.2; the "two PRD definitions disagree" part qualified because Appendix 12 is internally inconsistent.
- Practical impact: production-rule engines that compare literals by lexical term (or that store numbers with their source lexical form) and logic engines that compare by value will exchange the same safe Core document and derive different facts. Not tested on engines.

### RIF-2: Safeness does not make BLD and PRD coincide: a safe Core rule set has no PRD final state

- Corrected claim (referee): Safeness does not guarantee PRD termination, so for safe Core documents with an infinite least model PRD's final-state semantics gives no result while BLD entails infinitely many atoms; Core Sec. 6's purpose sentence "so that ... coincide" holds only under a limit-of-the-run reading that PRD does not define. The WG knew this (Core 1, 6.2, test case).
- Kind: 1 (restriction does not achieve stated purpose; the clashing sentence is purpose prose, not a definition or theorem)
- Normative status: Core Sec. 1 and the Sec. 6 preamble are normative text (only 6.2 is marked informative); the sentence is a statement of purpose.
- Spec text: "However, due to the presence of builtin functions and predicates there are rule sets in the syntactic intersection of RIF-PRD and RIF-BLD which would not terminate under RIF-PRD semantics. We therefore define a notion of safe RIF-Core rules, which is a subset of RIF-Core rules that can be executed using a forward chaining strategy" (RIF-Core, Sec. 1) and "we restrict RIF-Core to safe rules so that the logical semantics of RIF-BLD and the operational fixed-point semantics of RIF-PRD coincide." (RIF-Core, Sec. 6). PRD: "there are zero, one or more final states of the system" (Sec. 4.2.4).
- Defect: Safeness (Sec. 6.1) only guarantees that variables can be bound; it does not bound the values that external functions create. The rule below is safe, its least model is infinite, and the PRD transition system has no final state, so the PRD result set is empty while BLD entails `ex:a(n)` for every n. Section 6.2 (informative) concedes that safeness "does not guarantee that it is possible to construct a finite grounding", which contradicts the normative "so that ... coincide".
- Witness (the WG's own approved test "Chaining strategy numeric-add 1"): `ex:a(1)`, `Forall ?x ( ex:a(External(func:numeric-add(?x 1))) :- ex:a(?x) )`.
- Lean (`Rif.Chain`): `safe_core_no_prd_final` (the rule passes the Sec. 6.1 check for this rule shape; no reachable PRD state is final; BLD entails `ex:a(n)` for all n); `prd_unbounded` (for every m a reachable state contains `ex:a(0)..ex:a(m)`).
- Modelling gaps: values as Nat, start value 0; the safeness check is specialised to rules with one body atom; same refraction simplification as RIF-1.
- Prior knowledge: KNOWN. The WG test page says "since the minimal model itself is infinite, a naive engine, which tries to materialize the whole minimal model may not terminate"; WG threads (public-rif-wg Aug 2008, Jan/Feb 2009) record no consensus on whether safety should guarantee finiteness; RIF-Core 6.2 itself. The contradiction with the normative "coincide" sentence is not stated there.
- Confidence: high.
- Review: CONFIRMED-NARROWER (KNOWN), known limitation; only the literal clash with the "coincide" purpose sentence is new; low importance.
- Practical impact: PRD consumers may legitimately loop forever on safe Core documents; conformance (Sec. 7) is defined over safe documents, so this case is inside the conformance scope.

### RIF-3: RIF-PRD consumer conformance is met by a consumer that never halts

- Corrected claim (referee): PRD Sec. 7.1 states a two-sided intent, but its own elaboration and the formal definition require only soundness (F_L ⊆ F_R), so a consumer that never reaches a final state is conformant for every rule set; the word "partially" hedges this.
- Kind: 1 (definition does not achieve the first clause of its stated purpose)
- Normative status: PRD Sec. 7.1 and 7.2 are normative. The section opens "RIF-PRD conformance is described partially in terms of semantics-preserving transformations", and the "That is:" bullets after the intent sentence already state only the soundness half; the mismatch is between the opening clause and everything that follows.
- Spec text: "The intuitive idea is that, for any initial state of facts, the conformant consumer of a conformant RIF-PRD document must reach at least one of the final state of facts intended by the conformant producer of the document, and that it must never reach any final state of facts that was not intended by the producer." and "A mapping from a RIF-PRD[Τ,Ε,C,H], R, to a rule set, R[L], expressed in a language L, is semantics-preserving if and only if, for any initial state of the fact base, w, conflict resolution strategy, c, and halting test, h, it also maps each L formula in F[L,R[L], c, h, w] onto a set of RIF-PRD ground formulas in F[R,w,c,h]" (RIF-PRD, Sec. 7.1)
- Defect: The formal definition only demands F_L ⊆ F_R (soundness). The first half of the stated intent ("must reach at least one") is not formalised, so a consumer whose translation never reaches a final state (F_L = ∅) is a conformant RIF-PRD consumer for every rule set, including ones with a unique final state. Combined with RIF-1, a consumer that returns nothing is "conformant", and one that returns the "wrong" lexical variant is not.
- Witness: any rule set with a final state, e.g. the RIF-1 document; consumer = translation into a non-terminating L program.
- Lean (`Rif.Conf`): `nonhalting_conforms` (generic), `conformance_gap` (on the RIF-1 document: semantics-preserving by the definition, but violates the stated intent).
- Modelling gaps: F sets abstracted as predicates; the theorem is short because the defect is in the shape of the definition.
- Prior knowledge: NOT FOUND (errata, public-rif-comments search).
- Confidence: medium-high; the intent sentence is labelled "intuitive idea", but it is in the normative section and the formal definition is meant to capture it. Requiring termination would clash with RIF-2 (safe sets may have no final state), which may explain the choice.
- Review: CONFIRMED-NARROWER, real but low impact and partly hedged by "partially" and the spec's own bullets.
- Practical impact: conformance claims for PRD consumers say nothing about completeness.

## Repairs

Spec repairs for RIF-1 to RIF-3, with Lean coverage, are in `audit/semweb/repairs/rif.md`. New Lean theorems:
- `Agree.agree`, `Agree.exists_final`, `Agree.final_unique`: PRD/BLD agreement on ground assert-only rule sets, previously argued by hand.
- `Repair.repair_rif1_general`, `Repair.repair_rif1_witness`, `Repair.bldK_iff_herbrand`, `Repair.holdsA_key`, `Repair.repair_value_invariant`, `Repair.repair_match_is_key`, `Repair.repair_conservative`.
- `Repair.repair_rif2_witness_not_strongly_safe`, `Repair.repair_rif3`.

## Checked and found sound

- PRD forward chaining vs BLD on negation-free, assert-only ground Core rule sets with conjunctive atomic bodies and syntactically distinct atoms: a final state is always reached, and its facts are exactly the entailed atoms. Proved: `Agree.exists_final`, `Agree.agree`, `Agree.final_unique`. The reduction of PRD refraction to fire-at-most-once is argued only.
- BLD `#`/`##` conditions: transitivity of `##` and upward closure of `#` are imposed directly; no unintended entailment found (`##` is not reflexive, as intended).
- RIF-OWL DL combinations with punning: dl-semantic structures interpret class/property positions with a separate mapping I[C'] and individuals with I[C]; class/individual punning is handled consistently. No defect found.
- RIF-RDF Simple embedding theorem (Appendix 9.1.3, informative): proof checked; holds modulo the remarks under rejected candidates.
- SWRL: undecidability claim ("OWL DL becomes undecidable when extended in this way") is correct and well known. "DL-safe" indeed does not appear in SWRL (it appears in RIF-RDF-OWL 4.1.1).

## Candidates rejected

- Strong safeness (Core 6.2) has an index slip ("p[i]=u ... such that p[i]=b", intended p[j]=b) that literally removes all edges from external predicates, and it ignores non-DTB external functions; both admit infinite strongly-safe rule sets, but 6.2 is informative and only "recommended". Not a finding.
- Safeness's "bound" is defined for variables and external terms but not for constants, so `External(func:numeric-add(?x 1))` is literally never bound; editorial.
- Ill-typed builtin arguments ("value unspecified", DTB Sec. 4; "Implementations are even allowed to abort"): BLD then entails `Exists ?z ex:p(?z)` for `ex:p(External(func:numeric-add("a"^^xs:string 1)))`, which an aborting engine does not; but DTB explicitly declares this implementation-dependent. Not a finding.
- RIF-RDF Simple embedding theorem: first half omits R^Simple from the merge (typo; proof uses it); and merge(...) is not a well-formed BLD document when an IRI is a predicate in R and a node in a graph (BLD one-context rule). Informative appendix, boundary/editorial.
- SWRL interpretation table applies S (individual mapping) to data values in the D(z) and builtIn rows, while bindings map d-variables via L; editorial slip.
- SWRL claim that sameAs/differentFrom are "syntactic sugar": informal remark; head inequality and simple body inequality can be simulated; not pursued.

## Not covered

- RIF-OWL 2 RL embedding (Appendix 9.2) lemmas and the OWL 2 RL rule set were not checked line by line.
- RDF/RDFS embedding theorems (9.1.4–9.1.5) skimmed only.
- PRD Retract/Modify/New semantics and priority/recency details (outside the Core overlap) not audited.
- No implementation tests were run.
