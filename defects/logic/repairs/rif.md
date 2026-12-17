# Rif: spec repairs and Lean coverage

Lean module: `LeanSemanticWeb/Logic/Rif.lean` (namespaces `Lit`, `Chain`, `Conf`, `Agree`, `Repair`).
All theorems below depend at most on `propext`, `Classical.choice`, `Quot.sound`.

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| RIF-1 (PRD matches literals by lexical form; Core ≠ PRD) | yes, on the witness | yes, in general for ground rule sets whose bodies are conjunctions of atoms; on the witness | BLD structures are a restricted record (two predicates, xs:integer only); equality, frames, `#`, externals and variables in bodies are absent from the general repair theorem; PRD refraction modelled as fire-at-most-once |
| RIF-2 (safe Core set with no PRD final state; KNOWN) | yes (unbounded run, no final state, BLD entails all `ex:a(n)`) | yes for the amended sentence on ground rule sets (termination plus agreement); witness excluded by strong safeness on that rule shape only | general strong-safeness ⇒ termination not proved; safeness check specialised to one-body-atom rules; refraction modelled as fire-at-most-once |
| RIF-3 (PRD consumer conformance met by a non-halting consumer) | yes (abstract) | yes (abstract: non-halting consumer rejected, identity consumer accepted) | F sets are abstract predicates, not derived from an L-language semantics |

Gaps closed in this round:
- PRD/BLD agreement on ground assert-only rule sets was argued by hand. It is now proved: `Agree.exists_final` (a final state is always reached), `Agree.agree` (final facts = Herbrand-entailed atoms), `Agree.final_unique`.
- The link from the restricted BLD structures to Herbrand entailment is now proved over value keys: `Repair.bldK_iff_herbrand` and `Repair.holdsA_key`.

Gaps left:
- PRD's actual refraction test (`lastPicked < recency` over system-state histories) is not modelled. That it reduces to fire-at-most-once for monotone rule sets is argued only.
- Only the empty initial fact base is considered.
- Bodies with equality, frames, membership or external predicates are not covered by the general theorems.

---

## RIF-1: compare data constants by value in PRD matching

**Amended text** (RIF-PRD Sec. 2.2.1, Definition (Matching substitution), first sub-bullet).

Old:
> ψ is an atomic formula and either
>   + σ(ψ) ∈ Φ, or

New:
> ψ is an atomic formula and either
>   + σ(ψ) ∈ Φ, or
>   + Φ contains a ground atomic formula φ that differs from σ(ψ) only in that some constants in symbol spaces that are data types are replaced by constants that have the same value, or

Also add to RIF-PRD Sec. 2.2.1, after "a ground positional term can always be replaced by the (non-positional) ground term to which it evaluates":
> Which of the constants with that value is used is immaterial, because matching compares constants in symbol spaces that are data types by value.

Also amend RIF-PRD Sec. 12.3. Old:
> In RIF-PRD, the semantics of condition formulas is defined with respect to semantic structures where the domain, D is the Herbrand domain that is determined by the set of all the constants, Const; that is, with respect to Herbrand interpretations.

New:
> In RIF-PRD, the semantics of condition formulas is defined with respect to semantic structures where the domain D consists of the value spaces of the datatypes in DTS together with the Herbrand domain determined by the constants of Const that are not in symbol spaces that are data types; constants in datatype symbol spaces are interpreted by their values, as required in Section 12.1.

**Why this repair.** It makes PRD agree with BLD, with PRD Appendix 12.1 (the datatype constraint) and with the "same value" clause PRD already has for equality. The alternative, changing BLD and Core to compare constants by lexical form, contradicts DTB and the RDF datatype semantics. Engines that parse literals to values (the usual practice in Java and .NET rule engines) already behave as repaired.

**Compatibility.** Documents whose facts and conditions use only one lexical form per value are unchanged (`repair_conservative`). Documents that mix lexical forms of one value (`"01"` vs `"1"`, `"1.0"^^xs:decimal` vs `"1"^^xs:integer`, `"a"` vs `"a@"^^rdf:PlainLiteral`) now derive more facts under PRD, namely exactly the BLD consequences.

**Lean.**
- `Repair.repair_witness_match`: the repaired match accepts `ex:p("1")` against `{ex:p("01")}`; the original does not.
- `Repair.repair_value_invariant`: the repaired match cannot tell value-equal constants apart.
- `Repair.repair_match_is_key`: the repaired atomic match is exactly membership of the value key.
- `Repair.repair_rif1_witness`: under the repair the witness run terminates, and every final state contains `ex:q()`, as BLD requires (`bld_entails_q`).
- `Repair.repair_rif1_general`: for every ground rule set over value keys (bodies are conjunctions of atoms), a final state exists and its facts are exactly the BLD-entailed atoms. This uses `Agree.agree`, `Agree.exists_final` and `Repair.bldK_iff_herbrand`.
- `Repair.repair_conservative`: the repair keeps the positive case; when no fact is value-equal to the queried atom without being identical, repaired and original matching coincide.

## RIF-2: qualify the "coincide" sentence by termination (KNOWN)

**Amended text** (RIF-Core Sec. 6, first paragraph).

Old:
> Thus, in order to allow production rule systems and logic programming systems to interchange rules via RIF-Core, we restrict RIF-Core to safe rules so that the logical semantics of RIF-BLD and the operational fixed-point semantics of RIF-PRD coincide.

New:
> Thus, in order to allow production rule systems and logic programming systems to interchange rules via RIF-Core, we restrict RIF-Core to safe rules, so that every rule can be executed by forward chaining. When the RIF-PRD execution of a safe RIF-Core document reaches a final state, the ground atomic formulas in that state are exactly those entailed under the RIF-BLD semantics. Safeness does not guarantee that a final state is reached; see Section 6.2 for the stronger, informative notion of strong safeness, which is intended to ensure a finite grounding.

Also amend RIF-Core Sec. 1. Old: "We therefore define a notion of safe RIF-Core rules, which is a subset of RIF-Core rules that can be executed using a forward chaining strategy". New: append "; safe rules need not terminate (see Section 6)".

**Why this repair.** It states what the WG knew (Core 6.2, the "Chaining strategy numeric-add" test) without changing any definition. The alternative, making strong safeness normative and part of conformance, would exclude documents that work in practice and that backward-chaining engines handle.

**Compatibility.** No document changes status; the change is to a claim only.

**Lean.**
- `Agree.exists_final`, `Agree.agree`, `Agree.final_unique`: the amended claim holds in general for ground assert-only rule sets with conjunctive atomic bodies. A final state is always reached, all final states have the same facts, and those are exactly the entailed atoms.
- `Chain.safe_core_no_prd_final`: the qualifier "when ... reaches a final state" is needed.
- `Repair.repair_rif2_witness_not_strongly_safe`: the witness is safe but not strongly safe. This is shown only for the self-recursive one-predicate rule shape.

Not proved: strong safeness implies termination in general. That claim is informative in the spec; the amended text only uses it as guidance.

## RIF-3: add the completeness clause to PRD consumer conformance

**Amended text** (RIF-PRD Sec. 7.1, Definition (Semantics preserving mapping), first bullet).

Old:
> A mapping from a RIF-PRD[Τ,Ε,C,H], R, to a rule set, R[L], expressed in a language L, is semantics-preserving if and only if, for any initial state of the fact base, w, conflict resolution strategy, c, and halting test, h, it also maps each L formula in F[L,R[L], c, h, w] onto a set of RIF-PRD ground formulas in F[R,w,c,h];

New:
> A mapping from a RIF-PRD[Τ,Ε,C,H], R, to a rule set, R[L], expressed in a language L, is semantics-preserving if and only if, for any initial state of the fact base, w, conflict resolution strategy, c, and halting test, h, it also maps each L formula in F[L,R[L], c, h, w] onto a set of RIF-PRD ground formulas in F[R,w,c,h], and F[L,R[L], c, h, w] is not empty whenever F[R,w,c,h] is not empty;

Also align the "That is:" consumer bullet by adding: "and, if the execution of the rule set according to the semantics specified in this document can produce a final state of the fact base, the translation in L[C] must be able to produce one as well".

**Why this repair.** It formalises the first clause of the stated intent ("must reach at least one of the final state of facts intended"). It uses "can reach" (non-emptiness of the set), not "always reaches", so tie-breaking and nondeterministic engines stay conformant, and rule sets with no final state (RIF-2) impose nothing. The alternative, F_L = F_R, is too strong because the tie-break rule is implementation-specific.

**Compatibility.** Consumers that can produce a result whenever the spec has one are unaffected. Consumers that silently loop, time out or abort on rule sets that have PRD final states become non-conformant on those rule sets.

**Lean.**
- `Repair.repair_rif3`: under the repaired definition, the non-halting consumer is rejected on the RIF-1 witness, and the identity consumer (F_L = F_R) is accepted for every rule set.
- `Conf.conformance_gap`: the defect under the original definition.
