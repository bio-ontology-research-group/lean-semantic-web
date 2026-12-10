# RIF Production Rule Dialect (Second Edition): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RIF Production Rule Dialect (Second Edition) | W3C Recommendation 5 February 2013 | https://www.w3.org/TR/rif-prd/ | `semweb-audit-scratch/full/rif-prd/src/rif-prd.html` (text: `rif-prd.txt`) |
| RIF Errata (second edition) | current page; no entries for PRD | https://www.w3.org/2005/rules/wiki/Errata2 | `semweb-audit-scratch/full/rif-prd/src/errata2.html` |
| RIF Errata (first edition) | items 8-19 concern PRD; all already folded into the second edition | https://www.w3.org/2005/rules/wiki/Errata | `semweb-audit-scratch/full/rif-prd/src/errata1.html` |

Lean: `Owl2Verify/SemWeb/Full/RifPrd.lean` importing `RifPrd/Syntax.lean`, `Conditions.lean`,
`Actions.lean`, `Rules.lean`, `Soundness.lean`, `Safeness.lean`, `ModelTheory.lean`,
`Conformance.lean`, `Xml.lean`, `Examples.lean` (namespace `Owl2Verify.SemWeb.Full.RifPrd`).
Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md` (not imported, not
edited; its findings RIF-1 and RIF-3 are reproduced on the new model).

## Summary

- 114 normative items in the inventory: 86 full, 13 simplified, 8 parameter, 7 omitted.
- 4,598 lines of Lean in eleven files; 105 theorems, all proved; axioms used:
  `propext`, `Classical.choice`, `Quot.sound` only (checked with `#print axioms` on the main
  theorems). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`.
- The operational semantics is given twice: as relations that follow the text (matching,
  condition satisfaction, the transition relation of actions, the production rule system with
  rif:forwardChaining, halting, final fact sets), and as an executable interpreter with fuel
  (`matchB`, `applyAction`, `runActions`, `conflictSetE`, `stepE`, `runE`, `evalE`). The
  interpreter is proved correct for matching (`matchB_iff`, an equivalence) and sound for actions
  and runs (`applyAction_sound`, `stepE_sound`, `stepE_final`, `runE_sound`, `evalE_sound`: a final
  run of the interpreter is a final state of the system of §4.2.4). Example 4.2 runs to the
  documented result by kernel evaluation.
- Three most important limits:
  1. Existential witnesses, values for action variable bindings and the "relative" conflict set
     of the interpreter range over a finite candidate list of ground terms; the soundness theorems
     relate the interpreter to the relational semantics with matching relativised to that list
     (the spec's semantics is the special case "all ground terms", which the relations also
     support but the interpreter does not decide). Completeness of the interpreter for the
     unrestricted semantics, and sufficiency of fuel, are not proved.
  2. Built-ins (RIF-DTB functions and predicates, datatypes and their value spaces, binding
     patterns, act:print side effects), IRI resolution for imports, renaming of rif:local constants
     and XML parsing are parameters; only rif:forwardChaining is given a meaning (the only strategy
     the document defines).
  3. Appendix 12 is translated, but the stated equivalence of the model theory with the
     operational semantics is not proved; it is refuted for `Not(Exists ...)` (observation O2). The
     safeness theorems the text implies (safe rules have finitely many matching instances) are not
     proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | Running example (CheckoutRuleset) | `Examples.goldRule`, `discountRule`, `checkout` | full | Informative; used for validation |
| 2.1.1 | Constants and symbol spaces | type parameter `C`, `Builtins.isDatatype` | parameter | Lexical spaces and symbol spaces delegated to DTB |
| 2.1.1 | Variables | `Var` | full | Natural numbers |
| 2.1.1 | Positional terms (only inside External) | `Term.pos` | full | |
| 2.1.1 | List terms, ground lists | `Term.list`, `GTerm` | full | |
| 2.1.1 | External terms | `Term.pos` with `ExtSchemas.isFun` | full | |
| 2.1.2 | Positional atomic formulas | `Atomic.atom` | full | |
| 2.1.2 | Equality | `Atomic.equal` | full | |
| 2.1.2 | Membership | `Atomic.member` | full | |
| 2.1.2 | Subclass | `Atomic.subclass` | full | |
| 2.1.2 | Frame (multi-slot) | `Atomic.frame` | full | |
| 2.1.2 | Externally defined atomic formula | `Atomic.external` | full | |
| 2.1.3 | And, Or (incl. empty) | `Formula.and`, `Formula.or` | full | |
| 2.1.3 | Negation Not | `Formula.not` | full | |
| 2.1.3 | Existential Exists | `Formula.ex` | full | |
| 2.1.3 | Free variables Var(f) | `Formula.vars` | full | |
| 2.1.4 | Contexts of constants, coherent signatures | `Ctx`, `Formula.occ`, `uniqueContexts` | full | |
| 2.1.4 | External schemas (arity) | `ExtSchemas`, `Formula.wfExt` | parameter | Schemas given by name and arity |
| 2.1.4 | Well-formed formula | `Formula.wellFormed` | full | |
| 2.1.4 | Condition language | `ConditionLanguage` | full | |
| 2.2.1 | Ground substitution, extension | `GSubst`, `Substitution`, `Extends` | full | Partial maps |
| 2.2.1 | Instantiation of terms and formulas | `Term.inst`, `Atomic.inst` | full | External terms evaluated through the built-in parameter |
| 2.2.1 | Matching of atomic formulas (6 cases) | `AtomHolds` | full | Frames split into single slots; lists pointwise; datatype equality by value |
| 2.2.1 | Matching of And, Or, Not, Exists | `MatchesU`, `Matches` | full | Witness domain `U` added; spec = all ground terms |
| 2.2.1 | Built-in evaluation for External | `Builtins.evalFun`, `evalPred` | parameter | `none` = no value |
| 2.2.2 | State of the fact base (5 conditions, no multi-slot frames) | `IsState` | simplified | Finite fact sets only |
| 2.2.2 | Condition satisfaction | `Satisfied` | full | |
| 2.2.2 | Executable matcher | `matchB`, `satisfiedB`, `matchB_iff`, `satisfiedB_iff` | full | Correct when `##` transitive on all ground terms (`ExecOK`) |
| 3.1.1 | Assert | `Action.assert` | full | Positional atoms, frames, memberships |
| 3.1.1 | Retract fact | `Action.retract` | full | |
| 3.1.1 | Retract all slot values Retract(o s) | `Action.retractSlot` | full | |
| 3.1.1 | Retract object Retract(o) | `Action.retractObj` | full | |
| 3.1.1 | Execute | `Action.execute` | full | |
| 3.1.1 | Modify (compound) | `Action.modify`, `Action.expand` | full | |
| 3.1.1 | Atomic vs compound actions | `Action.isAtomic` | full | |
| 3.1.2 | Action variable declarations New() and frame binding | `Binding`, `ActionBlock` | full | |
| 3.1.2 | Var(action block) | `ActionBlock.vars` | full | Literal reading, see O4 |
| 3.1.3 | Well-formed actions | `Action.wellFormed` | full | |
| 3.1.3 | Partial order on bindings, well-formed action block | `declsPartiallyOrdered`, `ActionBlock.wellFormed` | simplified | Read as antisymmetry of the closure (O5) |
| 3.1.3 | Action language | `ActionLanguage` | full | |
| 3.2 | Transition relation (5 atomic actions) | `Transition` | full | |
| 3.2 | Compound action expansion (Modify) | `expandAll`, `instActions` | full | |
| 3.2 | Executable actions | `applyAction`, `runActions`, `applyAction_sound`, `runActions_sound` | full | |
| 3.2 | Sequence of actions, RunTrace | `RunTrace` | full | |
| 4.1.1 | Unconditional, conditional action block | `Rule.uncond`, `Rule.cond` | full | |
| 4.1.1 | Rule with variable declaration and patterns | `Rule.forallR` | full | |
| 4.1.1 | Var(r) | `Rule.vars` | full | |
| 4.1.2 | Group with strategy, priority | `Sentence`, `Group` | full | |
| 4.1.2 | Priority range -10,000..10,000 | `parseGroup` | simplified | Checked in the XML parser only |
| 4.1.3 | Binding patterns | `BP`, `BindingPatterns` | parameter | |
| 4.1.3 | DTB binding patterns (incl. iri-string, list-contains) | `dtbPatterns` | full | DTB schema list a parameter |
| 4.1.3 | Boundedness of terms and variables | `termBound`, `varBound`, `Bound` | simplified | Fuel; constants and lists bound; "argument" = direct argument (O8) |
| 4.1.3 | Variable safeness | `varSafe`, `Safe` | simplified | Fuel |
| 4.1.3 | Normal form (renaming, prefix, DNF, negated existentials) | `renameApart`, `dnf`, `normalize` | full | |
| 4.1.3 | Rule safeness (3 cases, nested declarations) | `Rule.safe`, `Rule.flat` | full | |
| 4.1.3 | Group safeness | `Sentence.safe`, `Group.safe` | full | |
| 4.1.4 | Well-formed rules and groups | `Sentence.wellFormed`, `Group.wellFormed` | full | |
| 4.2.1 | Motivation, Example 4.2 | `Examples.example_4_2_*` | full | Informative; validated |
| 4.2.2 | Rules normalisation (disjunctions) | `Rule.normalizeRule`, `normalizeRuleSet` | simplified | Existential prefix distributed; equivalence claim refuted (O3) |
| 4.2.2 | Compound action normalisation | `Action.expand` | full | |
| 4.2.3 | Rule set of a group, priorities | `flattenS`, `Group.ruleSet`, `RuleEntry` | full | |
| 4.2.3 | Rule instance, instantiate | `RI`, `RuleMatches`, `MatchV` | full | |
| 4.2.3 | Conflict set | `InCS`, `conflictSetE` | full | |
| 4.2.3 | Actions of an instance (New, frame bindings) | `ActionInst`, `ActionsOf`, `actionInstE` | simplified | Fresh constants are IRIs not in the fact base (O6); unbindable frame binding gives no instance (O13) |
| 4.2.3 | System state, history, previous, facts, instance | `Entry`, `Hist`, `Hist.cur` | full | Transitional states kept |
| 4.2.4 | Production rule system, transition relation | `PRSStep`, `Reach`, `pushStates` | full | |
| 4.2.4 | Final states, F[R,w,c,h] | `FinalFacts` | full | |
| 4.2.4 | Executable system | `stepE`, `runE`, `evalE`, `stepE_sound`, `runE_sound`, `evalE_sound` | simplified | Fuel; finite candidate values |
| 4.2.5 | Refraction (rule R1) | `refracted`, `InR1`, `fcR1` | full | |
| 4.2.5 | Priority (rule R2) | `InR2`, `fcR2` | full | |
| 4.2.5 | Recency, lastPicked (rule R3) | `recency`, `lastPicked`, `InR3` | full | |
| 4.2.5 | Tie-break (any one) | `Exec.tieBreak` | parameter | |
| 4.2.5 | rif:forwardChaining strategy | `FCStrategy`, `fcCandidates` | full | |
| 4.2.5 | Other strategies | none | omitted | Not defined by the document |
| 4.2.6 | Halting test (default), FCFinal | `DefaultHalt`, `FCFinal`, `stepE_final` | full | |
| 5.1.1 | Import directive (one/two arguments) | `Import` | full | |
| 5.1.2 | Document | `Document` | full | |
| 5.1.2 | Imported (transitively) | `Imported`, `Document.directImports` | full | Dereferencing a parameter (`Resolver`) |
| 5.1.2 | Document safeness | `DocSafe` | full | |
| 5.1.3 | Associated strategy | `AssocStrategy` | full | |
| 5.1.3 | Well-formed document (contexts, rif:local) | `DocWellFormed`, `ImportsAre` | simplified | Imported documents checked non-recursively |
| 5.2 | Semantics of documents, renaming rif:local | `documentRuleSet`, `DocumentFinalFacts`, `RenamesLocalsApart` | simplified | Renaming a parameter |
| 6 | Built-in actions behave like true predicates | `SemStruct.ActionsOK`, `execute_no_effect` | full | |
| 6.1.1 | act:print | `ActPrint` | parameter | Printing is a side effect outside the model |
| 7.1 | RIF-PRD[T,E] rules, RIF-PRD[T,E,C,H] rule sets | `IsPRDRuleTE`, `IsPRDRuleSet` | full | |
| 7.1 | Semantics-preserving mapping (both directions) | `SemPreservingToL`, `SemPreservingFromL` | full | |
| 7.2 | Conformant consumer and producer | `ConformantConsumer`, `ConformantProducer` | full | |
| 7.2 | Reject unsupported features | `RejectsUnsupported` | full | |
| 7.2 | Strict mode and processor-specific features | none | omitted | No formal content |
| 7.3 | Core-compatibility conditions | `Rule.coreCompatible` | full | |
| 7.3 | Core-ification steps 1-4 | `coreify`, `Rule.toCore` | simplified | Abstract syntax target, no XML output |
| 8.1 | Namespaces, BNF pseudo-schemas | `Tag`, `XNode` | simplified | Element trees, no namespaces |
| 8.2 | Relative IRIs, xml:base | `XmlParams` | parameter | |
| 8.3.1 | TERM: Const, Var, List, External | `parseTerm` | full | |
| 8.3.2 | ATOMIC: Atom, Equal, Member, Subclass, Frame, External | `parseAtomic`, `parseUniterm`, `parseSlots` | full | |
| 8.3.3 | FORMULA: And, Or, INeg, Exists | `parseFormula` | full | |
| 8.4.1 | ACTION: Assert, Retract (3 forms), Modify, Execute | `parseAction` | full | |
| 8.4.2 | ACTION_BLOCK: New, Do, And, Atom, Frame | `parseActionBlock` | full | |
| 8.5.1 | RULE: Implies, Forall | `parseRule` | full | |
| 8.5.2 | Group with behavior | `parseGroup` | full | |
| 8.6 | Import, Document | `parseDocument` | full | |
| 8.7.1 | Annotations (id, meta) carry no semantics | `dropMeta` | full | |
| 9 | Presentation syntax | none | omitted | Informative |
| 10 | Acknowledgements | none | omitted | Not normative |
| 11 | References | none | omitted | |
| 12.1 | Semantic structure | `SemStruct` | full | |
| 12.1 | Mapping I on terms and formulas | `SemStruct.term`, `SemStruct.atomic` | full | |
| 12.1 | Restrictions (lists, frames bags, ##, #, =) | `SemStruct.Wf` | full | |
| 12.1 | Datatypes in semantic structures | `Datatypes`, `SemStruct.DatatypeOK` | parameter | |
| 12.1 | Built-in functions and predicates | `SemStruct.BuiltinsOK` | full | Relative to the built-in parameter |
| 12.2 | Truth valuation TVal | `TVal`, `TValAll`, `TValAny` | full | |
| 12.3 | Models, Herbrand interpretation, w[I], satisfaction | `Models`, `IsHerbrand`, `stateOf`, `SatisfiedMT` | simplified | Herbrand domain given as ground terms; equivalence claim not proved (O2) |
| 13 | XML schema | `Xml.lean` | omitted | Grammar covered by the parsers of §8, schema text not translated |
| 14 | Change log | none | omitted | Not normative |

## Validation

All checks are in `RifPrd/Examples.lean` and closed by `decide` (kernel evaluation) unless noted.

- Example 3.3: the six actions take w[0] through w[1]..w[6] exactly as listed (`example_3_3`);
  the Modify of steps 4-5 and of Example 3.1 expand to Retract-slot then Assert.
- Example 4.2: the CheckoutRuleset is well formed and safe (`checkout_wf`); the initial conflict
  set is {GoldRule/(john, s1), DiscountRule/(john)}; priority picks GoldRule; the run ends in a
  final state whose facts are w[2] (John Gold, cart value 1900) (`example_4_2_result`); the
  history has the expected pick sequence; by `evalE_sound` the result is in F[R,w,c,h]
  (`example_4_2_in_F`).
- Example 4.3: the priorities of the nested groups are 0, 10, 9, 0, 0 and the default strategy is
  rif:forwardChaining.
- Example 4.4: recency = 3 confirmed; lastPicked = 2, not 1 (O1); refraction empties the
  candidates.
- Safeness: an unsafe rule is rejected; boundedness through equality with an external term and
  through pred:list-contains (b, u) behave as specified.
- XML: an `Implies` element parses to the expected rule (`rfl`).
- Earlier audit: RIF-1 reproduced (`lex_not_matched`, `lex_same_truth`: p("1") is not matched by
  p("01") operationally, while every datatype-respecting semantic structure gives both the same
  truth value). RIF-3 reproduced (`nonhalting_consumer_conforms`: a consumer that never halts is
  conformant under §7.2 while violating the stated intent of §7.1). RIF-2 (safe rule sets need not
  halt) is not re-proved here.
- Main theorems: `matchB_iff`, `atomHoldsB_iff`, `satisfiedB_iff`, `applyAction_sound`,
  `runActions_sound`, `stepE_sound`, `stepE_final`, `runE_sound`, `evalE_sound`.

## Stated claims not proved

- §2.2 / Appendix 12: "equivalent" operational and model-theoretic semantics of conditions. Not
  proved; refuted for negated existentials (O2).
- §4.1.3: safeness guarantees that matching can be done by pattern matching / finitely many
  instances. Not proved.
- §4.2.2: normalised rule sets are "equivalent, logically as well as operationally". Refuted (O3).
- Completeness of the interpreter for the unrestricted semantics and sufficiency of any fuel bound.
- §7.3: the RIF-Core rendering is semantics-preserving for core-compatible rule sets.

## Observations

- O1 (new). Example 4.4 states "lastPicked(ri, s[2]) = 1", counting only cycle states, but §4.2.3
  defines previous(s) through the transitional states created by every atomic action ("the
  system goes through as many intermediate states as there are atomic actions"); with the Modify
  of GoldRule expanding into two actions the value is 2 (`example_4_4`). The conclusion of the
  example (refraction) is unchanged. Choice: follow the definition.
- O2 (new, possible defect). §2.2.1: "σ matches ψ to Φ if and only if there exists a substitution
  σ* that extends σ"; §2.2.2: satisfied "if there is a ground substitution σ that matches ψ".
  Nothing stops σ from binding a variable that is quantified inside ψ, so `Not(Exists ?x (p(?x)))`
  is satisfied in {p(_john)} with σ = {_s1/?x} (`not_exists_satisfied`), while in every semantic
  structure of Appendix 12 where p(_john) holds it is false (`not_exists_model`), contradicting
  the stated equivalence. Choice: follow §2.2 literally; the fix is to require σ to bind only free
  variables or to let the existential override σ.
- O3 (new, possible defect). §4.2.2: If C1 Or C2 Then A "is equivalent to the set of rules ... in
  the sense that they are equivalent, logically as well as operationally". With both disjuncts
  true, the original rule has one instance and fires once; the normalised rule set has two
  instances and fires twice. With a New() action the final fact bases differ (3 vs 4 facts,
  `normalisation_not_equivalent`); Execute side effects also double. Also the split into
  disjuncts leaves the existential prefix of the normal form unattached; choice: distribute it.
- O4 (new). §3.1.2/§2.3: Var(action block) is the variables of its actions, minus the declared
  ones; a variable occurring only in a frame binding, as ?o in (?v ?o[status->?v]), is in no Var
  set, so the rule passes "Var(r[i]) = ∅" of §4.1.4 with a free variable (`free_binding_var`).
- O5. §3.1.3: the ordering "b < b' if v occurs in p'" makes b < b for every frame binding
  (its own variable occurs in its frame); read as antisymmetry of the transitive closure.
- O6. §4.2.3: two New() in one block are not required to give distinct constants, and the fresh
  constant is only required to be new to the fact base, not to the rules. Choice: fresh IRIs
  outside the fact base, generated in sequence by the interpreter.
- O7. Retract(o s) and Retract(o) are defined only when o (and s) are constants; lists excluded.
- O8. §4.1.3 "v occurs as an argument in a" does not say whether arguments of nested terms count,
  and constants are never declared bound (already noted, editorially, in the earlier audit).
  Choice: direct arguments; constants and lists bound.
- O9. Strategies attached to nested groups are ignored by §4.2.3 (only the top-level group's
  strategy is used). Followed.
- O10. The XML schema requires `items` in List while §8.3.1.3 shows it optional; `And` as an
  action block allows zero conjuncts while action blocks need m ≥ 1. Parser accepts both forms.
- O11. "recency" is named inversely (smaller value = more recent); consistent, no change.
- O12. §2.2.2 constrains `##` transitivity and equality symmetry only between constants; the
  executable matcher assumes `##` transitive on all ground terms (`ExecOK`).
- O13. An action variable with a frame binding that matches no value: the instance has no
  actions defined (erratum 13 leaves this open). Choice: no action instance, the step is stuck.
  Action variables shadow rule variables of the same name.
- Earlier audit findings RIF-1 and RIF-3 confirmed on this model (see Validation).
