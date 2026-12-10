# Review: rif

Sources re-read: saved copies under `/mnt/data2/leechuck/semweb-audit-scratch/rif/src/` (RIF-Core,
RIF-PRD, RIF-BLD, RIF-DTB second editions; first- and second-edition errata). Axiom check of
the headline theorems: `/mnt/data2/leechuck/semweb-audit-scratch/rif/review/Check.lean`
(only `propext`, `Quot.sound`; no sorry).

## RIF-1: PRD matches data constants syntactically, BLD by value  -> CONFIRMED-NARROWER

- Quote check: all five quotes are verbatim. Core Sec. 4 (normative, unlabelled): "RIF-Core is
  also a syntactic subset of RIF-PRD, and the semantics of RIF-Core is also identical to the
  semantics of RIF-PRD for that subset." PRD Sec. 2.2: "The two specifications are equivalent and
  normative." PRD 2.2.1 matching: "ψ is an atomic formula and either σ(ψ) ∈ Φ, or ..." with the
  "same value" clause only under the equality bullet. PRD App. 12.1 and BLD 3.2:
  "I[C]("lit"^^dt) = L[dt](lit)". Note Core Sec. 6 also says, normatively, "The semantics of a
  RIF-Core formula is the same as the semantics given to it by RIF-BLD", so Core's own
  semantics is BLD; the defect is the extra claim that PRD gives the same result.
- Closing text searched for: (a) any closure of Φ under value equality in the definition of
  "state of the fact base" (PRD 2.2.2): not found; the only closure conditions concern equality
  facts and `##`. (b) Any sentence that constants of a datatype are compared or canonicalised by
  value in matching (PRD 2.2, 2.2.1 preamble, 3.2 Assert `Φ' = Φ ∪ {φ}`, DTB Sec. 2-3): not
  found. PRD 2.2.1 says a ground positional term is replaced by "the (non-positional) ground term
  to which it evaluates" without saying which lexical form, which makes things worse, not better.
  (c) Errata 15-17 (first edition, Weaver) repaired matching for equality facts and moved the
  `#`/`##` closure into the matching definition; none touches value-equal constants inside
  atoms. Erratum 15 itself says "the value of ground terms is not defined precisely, except for
  constants in a data types", which shows the WG thought about values only for `=`.
  (d) The informal preamble of PRD 2.2 lets an atom be satisfied if "it is implied by some
  background knowledge"; this is not formalised and does not rescue 2.2.1.
- Witness rebuilt: `"01"` is in the xs:integer lexical space (XSD `[\-+]?[0-9]+`), so
  `"01"^^xs:integer` and `"1"^^xs:integer` are distinct well-formed constants with the same
  value. The document (fact `ex:p("01")`, rule `ex:q() :- ex:p("1")`) has no variables, so it is
  safe and strongly safe. BLD: every model maps both constants to 1, so `ex:q()` is entailed.
  PRD (rif:forwardChaining, default halting test, empty initial state): the fact fires, Φ =
  {ex:p("01")}; `ex:p("1") ∈ Φ` is false, so the rule instance is never in the conflict set; the
  state is final without `ex:q()`. I find no reading of `σ(ψ) ∈ Φ` (membership of a ground
  formula in a set of ground formulas) under which it holds, short of assuming that Φ is
  value-closed, which nothing in 2.2.2 or 3.2 requires. The syntactic reading is forced by the
  text of Sec. 2.2.
- Where the claim must be narrowed: the sub-claim "PRD's two equivalent definitions disagree"
  rests on Appendix 12, which is itself incoherent as written: 12.3 says "the domain, D is the
  Herbrand domain that is determined by the set of all the constants" (ground terms), while 12.1
  requires "VS[dt] ⊆ D[ind]" and `I[C]("lit"^^dt) = L[dt](lit)`. A reader who takes the Herbrand
  sentence at face value (constants denote themselves) gets a syntactic Appendix 12 that agrees
  with 2.2.1. So the robust claim is a disjunction: either PRD's Sec. 2.2 and App. 12 disagree,
  or App. 12 drops the datatype constraint and then PRD's semantics differs from BLD. Either way
  Core Sec. 4's "identical" is false on the witness. The headline Core-vs-PRD claim survives
  under every reading.
- Lean vs claim: `core_bld_prd_disagree` states exactly BLD-entails `ex:q()`, a reachable final
  PRD state exists, no reachable state contains `ex:q()`. Faithful to 2.2.1 for the fragment.
  Gaps: (1) `bldEntails` quantifies over the restricted `Interp` record, not full BLD
  structures; this is sound because every BLD model induces an `Interp` model (VS ⊆ D gives an
  injective `ofVal`), but that is argued, not proved. (2) `Interp` ignores App. 12's Herbrand
  restriction on D, so `app12_closed_under_value` formalises the datatype-constraint reading
  only; this should be said next to the theorem. (3) Refraction modelled as fire-at-most-once
  (justified for assert-only, negation-free sets; argued in a comment). (4) Only the empty
  initial state. None makes the theorem vacuous.
- Prior knowledge: I found nothing (web search, first/second-edition errata, Weaver's reports
  are all about equality facts and `#`/`##`). NOT FOUND IN PRIOR WORK stands.
- Importance: moderate. Realistic forms (`"1.0"^^xs:decimal` vs `"1"^^xs:integer`, leading
  zeros, `"+1"`) make a production engine that follows the text literally derive less than a
  logic engine from the same safe Core document; engines that parse literals to values already
  deviate from the PRD text.
- Corrected claim: On a safe, strongly safe, terminating RIF-Core document whose facts and rule
  bodies use different lexical forms of the same datatype value, RIF-PRD Sec. 2.2.1 matching (by
  syntactic membership) yields a final state lacking a BLD entailment, so Core Sec. 4's
  "identical to the semantics of RIF-PRD" is false; PRD's claimed equivalence with its
  Appendix 12 fails too unless Appendix 12's Herbrand-domain sentence overrides its own datatype
  constraint.

## RIF-2: Safe Core rule set with no PRD final state  -> CONFIRMED-NARROWER (KNOWN)

- Quote check: verbatim. Core Sec. 1: "there are rule sets in the syntactic intersection of
  RIF-PRD and RIF-BLD which would not terminate under RIF-PRD semantics. We therefore define a
  notion of safe RIF-Core rules, which is a subset of RIF-Core rules that can be executed using
  a forward chaining strategy". Core Sec. 6 (preamble of a normative section; only 6.2 is marked
  informative): "we restrict RIF-Core to safe rules so that the logical semantics of RIF-BLD and
  the operational fixed-point semantics of RIF-PRD coincide." PRD 4.2.4: "there are zero, one or
  more final states". The "so that" sentence is a statement of purpose, not a definition or a
  theorem, and it does not say "when PRD terminates".
- Closing text searched for: Core 6.1 says safeness "guarantees that ... it is possible to find
  bindings for all the variables", not termination. Core 6.2 (informative): "While safeness
  guarantees the possibility to do forward chaining with the rules, it does not guarantee that it
  is possible to construct a finite grounding." Core 6 also states normatively that Core's
  semantics is BLD's, so Core consumers are judged by BLD entailment (Sec. 7), which a
  non-terminating PRD run need not violate. The phrase "operational fixed-point semantics"
  admits a limit reading (the union over a fair infinite run equals the BLD least model), but
  PRD itself defines results only through final states (Sec. 4.2.4, 5.2, 7.1 `F[R,w,c,h]`), and
  under that definition the result is empty.
- Witness rebuilt: `ex:a(1)`, `Forall ?x (ex:a(External(func:numeric-add(?x 1))) :- ex:a(?x))`.
  ?x occurs in the body atom (safe) and as an argument of a non-external atom (bound); external
  terms in the head need not be bound. Each firing adds a new fact whose rule instance is
  unfired, so no state has an empty conflict set after refraction. Confirmed.
- Lean vs claim: `safe_core_no_prd_final` matches the claim for this rule shape. `bldModel` is
  an ad hoc predicate-on-Nat model rather than a BLD structure, and the safeness check is
  specialised to one-body-atom rules; both are adequate for the witness. Fine.
- Prior knowledge: KNOWN. The WG's approved Core test "Chaining strategy numeric-add 1"
  (https://www.w3.org/2005/rules/wiki/Chaining_strategy_numeric-add_1) says "the minimal model
  itself is infinite" and a naive engine "may not terminate", and Core Sec. 1 and 6.2 concede it.
  The only new point is the literal clash with the "coincide" sentence.
- Importance: low. It is a known limitation; the sentence in question is purpose prose.
- Corrected claim: Safeness does not guarantee PRD termination, so for safe Core documents with
  an infinite least model PRD's final-state semantics gives no result while BLD entails
  infinitely many atoms; Core Sec. 6's purpose sentence "so that ... coincide" holds only under
  a limit-of-the-run reading that PRD does not define. The WG knew this (Core 1, 6.2, test case).

## RIF-3: PRD consumer conformance met by a never-halting consumer  -> CONFIRMED-NARROWER

- Quote check: verbatim, PRD Sec. 7.1 and 7.2 (normative). The section opens "RIF-PRD
  conformance is described partially in terms of semantics-preserving transformations."
- Closing text searched for: 7.2 adds only "must reject any document containing features it does
  not support" and SHOULD preserve annotations; nothing requires reaching a final state. Note
  that the "That is:" bullets right after the intent sentence already state only the soundness
  half ("must never produce ... a final state ... that would not be a possible result"), so the
  formal definition faithfully captures the bullets; the mismatch is between the first clause of
  the intent sentence and everything that follows it. Contrast: BLD/Core conformance uses a
  two-way ("iff") semantics-preserving mapping.
- Witness rebuilt: F_L = ∅ makes "maps each L formula in F[L,...] onto a set in F[R,...]"
  vacuously true for every rule set. Confirmed.
- Lean vs claim: `nonhalting_conforms` / `conformance_gap` are trivial but match the claim; the
  `IntendedConsumer` formalisation of "must reach at least one" is reasonable. No gap.
- Prior knowledge: nothing found; NOT FOUND stands (low-visibility point).
- Importance: low. Requiring "must reach a final state" would also be awkward given RIF-2 (safe
  sets may have none), which may explain the choice; still, the formal clause does not say what
  the opening sentence says.
- Corrected claim: PRD Sec. 7.1 states a two-sided intent, but its own elaboration and the formal
  definition require only soundness (F_L ⊆ F_R), so a consumer that never reaches a final state
  is conformant for every rule set; the word "partially" hedges this.

## Positive results spot-checked

- Assert semantics `Φ' = Φ ∪ {φ}` and the forward-chaining halting test (4.2.6) as used in the
  Lean `Reach`/`Final` models: consistent with the text for assert-only Core rule sets.
- Erratum 17 indeed moved `#`/`##` closure into matching; the auditor's description of
  Weaver's errata is accurate.

## Overall

RIF-1 is the substantive finding and survives; the syntactic reading is forced by PRD 2.2.1/2.2.2,
but the "two PRD definitions disagree" part must be qualified because Appendix 12 is internally
inconsistent (Herbrand domain vs datatype constraint). RIF-2 is real but known and concerns a
purpose sentence. RIF-3 is real, low impact, and partly hedged by the spec's own wording.
