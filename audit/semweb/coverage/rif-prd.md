# RIF Production Rule Dialect (Second Edition): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RIF Production Rule Dialect (Second Edition) | W3C Recommendation 5 February 2013 | https://www.w3.org/TR/rif-prd/ | `semweb-audit-scratch/full/rif-prd/src/rif-prd.html` (text: `rif-prd.txt`) |
| RIF Errata (second edition) | current page; no entries for PRD | https://www.w3.org/2005/rules/wiki/Errata2 | `semweb-audit-scratch/full/rif-prd/src/errata2.html` |
| RIF Errata (first edition) | items 8-19 concern PRD; all already folded into the second edition | https://www.w3.org/2005/rules/wiki/Errata | `semweb-audit-scratch/full/rif-prd/src/errata1.html` |

Lean: `Owl2Verify/SemWeb/Full/RifPrd.lean` importing `RifPrd/Syntax.lean`, `Conditions.lean`,
`Actions.lean`, `Rules.lean`, `Soundness.lean`, `Safeness.lean`, `ModelTheory.lean`,
`Conformance.lean`, `Xml.lean`, `Examples.lean`, and from the completion pass `Bounded.lean`,
`Completion.lean`, `Schema.lean`, `Presentation.lean`, `CoreXml.lean`, `Checks.lean`,
`TestCases.lean`, and from the gap pass `Attributes.lean` and `StateSets.lean` (namespace
`Owl2Verify.SemWeb.Full.RifPrd`).
Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md` (not imported, not
edited; its findings RIF-1 and RIF-3 are reproduced on the new model).

## Summary

- 122 items in the inventory: 106 full, 0 simplified, 10 parameter, 0 omitted, 6 informative.
- 6,368 lines of Lean in twenty files (the root file and nineteen parts); 149 theorems, all
  proved; axioms used: `propext`, `Classical.choice`, `Quot.sound` only (checked with `#print axioms`
  on the main theorems). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`.
- The operational semantics is given twice: as relations that follow the text (matching,
  condition satisfaction, the transition relation of actions, the production rule system with
  rif:forwardChaining, halting, final fact sets, on the normalised rule set of §4.2.2), and as an
  executable interpreter with fuel (`matchB`, `applyAction`, `runActions`, `conflictSetE`,
  `stepE`, `runE`, `evalE`). The interpreter is proved correct for matching (`matchB_iff`, an
  equivalence) and sound for actions and runs (`applyAction_sound`, `stepE_sound`, `stepE_final`,
  `runE_sound`, `evalE_sound`). Example 4.2 runs to the documented result by kernel evaluation,
  with and without normalisation. Boundedness and safeness (§4.1.3) are inductive relations with
  sound fuel-bounded checks. The XML schema of Appendix 13 is a validator; the presentation syntax
  of §9 is a printer checked against Example 9.1; twelve official RIF test cases for PRD pass.
- Three most important limits:
  1. Existential witnesses, values for action variable bindings and the conflict set of the
     interpreter range over a finite candidate list of ground terms; the soundness theorems relate
     the interpreter to the relational semantics with matching relativised to that list (the
     spec's semantics is the special case "all ground terms", which the relations also support but
     the interpreter does not decide). Completeness of the interpreter, sufficiency of fuel, and
     completeness of the fuel-bounded boundedness/safeness checks are not proved.
  2. Built-ins (RIF-DTB functions and predicates, datatypes and their value spaces, binding
     patterns, act:print side effects), IRI resolution for imports, constant syntax (symbol spaces,
     CURIEs) and XML parsing are parameters, as are the lexical spaces of the schema's simple types;
     only rif:forwardChaining is given a meaning (the only strategy the document defines; other
     strategies are an argument of the transition relation). The relations and the interpreter
     use finite fact bases (`IsStateSet` states the definition of a state for arbitrary sets).
  3. The stated equivalence of the model theory (Appendix 12) with the operational semantics is
     not proved; it is refuted for `Not(Exists ...)` (observation O2). The safeness theorems the
     text implies (safe rules have finitely many matching instances) are not proved.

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
| 2.1.3 | Ground formula (Var(φ) = ∅, no existential) | `Formula.isGround` | full | Row added in the completion pass |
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
| 2.2.2 | State of the fact base (5 conditions, no multi-slot frames) | `IsState`, `IsStateSet`, `isState_iff_set`, `isStateSet_empty`, `isStateSet_singleSlotFrames` | full | `IsStateSet` is the definition for an arbitrary (possibly infinite) set of ground atomic formulas; `IsState` is the same for finite lists, which the executable parts use (`isState_iff_set`) |
| 2.2.2 | Condition satisfaction | `Satisfied` | full | |
| 2.2.2 | Executable matcher | `matchB`, `satisfiedB`, `matchB_iff`, `satisfiedB_iff` | full | Correct when `##` transitive on all ground terms (`ExecOK`) |
| 3.1.1 | Assert | `Action.assert` | full | Positional atoms, frames, memberships |
| 3.1.1 | Retract fact | `Action.retract` | full | |
| 3.1.1 | Retract all slot values Retract(o s) | `Action.retractSlot` | full | |
| 3.1.1 | Retract object Retract(o) | `Action.retractObj` | full | |
| 3.1.1 | Execute | `Action.execute` | full | |
| 3.1.1 | Modify (compound) | `Action.modify`, `Action.expand` | full | |
| 3.1.1 | Atomic vs compound actions | `Action.isAtomic` | full | |
| 3.1.1 | Definition (Action): atomic or compound | `Action` | full | Row added in the completion pass |
| 3.1.1 | Ground action | `Action.targetVars`, `Action.isGround` | full | Row added in the completion pass |
| 3.1.2 | Action variable declarations New() and frame binding | `Binding`, `ActionBlock` | full | |
| 3.1.2 | Var(action block) | `ActionBlock.vars` | full | Literal reading, see O4 |
| 3.1.3 | Well-formed actions | `Action.wellFormed` | full | |
| 3.1.3 | Partial order on bindings, well-formed action block | `declsPartiallyOrdered`, `declsPartiallyOrderedLit`, `ActionBlock.wellFormed` | full | Both readings translated: the literal one (`<` a strict partial order) fails for every frame binding (`declsPartiallyOrderedLit_frame`, O5); the well-formedness check uses antisymmetry of the closure |
| 3.1.3 | Action language | `ActionLanguage` | full | |
| 3.2 | Transition relation (5 atomic actions) | `Transition` | full | |
| 3.2 | Compound action expansion (Modify) | `expandAll`, `instActions` | full | |
| 3.2 | Executable actions | `applyAction`, `runActions`, `applyAction_sound`, `runActions_sound` | full | |
| 3.2 | Sequence of actions, RunTrace | `RunTrace` | full | |
| 4.1.1 | Unconditional, conditional action block | `Rule.uncond`, `Rule.cond` | full | |
| 4.1.1 | Rule with variable declaration and patterns | `Rule.forallR` | full | |
| 4.1.1 | Var(r) | `Rule.vars` | full | |
| 4.1.4 | CVar(r), rule variables | `Rule.cvars` | full | Row added in the completion pass |
| 4.1.2 | Group with strategy, priority | `Sentence`, `Group` | full | |
| 4.1.2 | Priority range -10,000..10,000 (stated in §8.5.2 and Appendix 13) | `parseGroup`, `Sentence.prioritiesInRange`, `Group.wellFormedSerialisable` | full | Now also on the abstract syntax, for nested groups too |
| 4.1.3 | Binding patterns | `BP`, `BindingPatterns` | parameter | |
| 4.1.3 | DTB binding patterns (incl. iri-string, list-contains) | `dtbPatterns` | full | DTB schema list a parameter |
| 4.1.3 | Boundedness of terms and variables | `TermBoundR`, `VarBoundR` (relations); `termBound`, `varBound`, `Bound` (fuel) | full | Relations follow the text (least fixed point); fuel functions proved sound (`bound_sound`, `Bound_sound`), completeness of the fuel not proved; constants and lists bound, "argument" = direct argument (O8) |
| 4.1.3 | Variable safeness | `VarSafeR` (relation); `varSafe`, `Safe` (fuel) | full | Fuel functions proved sound (`varSafe_sound`, `Safe_sound`) |
| 4.1.3 | Normal form (renaming, prefix, DNF, negated existentials) | `renameApart`, `dnf`, `normalize` | full | |
| 4.1.3 | Rule safeness (3 cases, nested declarations) | `Rule.safe`, `Rule.flat` | full | |
| 4.1.3 | Group safeness | `Sentence.safe`, `Group.safe` | full | |
| 4.1.4 | Well-formed rules and groups | `Sentence.wellFormed`, `Group.wellFormed` | full | |
| 4.2.1 | Motivation, Example 4.2 | `Examples.example_4_2_*` | full | Informative; validated |
| 4.2.2 | Rules normalisation (disjunctions); semantics defined on the normalised rule set | `Rule.normalizeRule`, `normalizeRuleSet`, `PRDFinalFacts` | full | Existential prefix distributed over the disjuncts (logically equivalent); `PRDFinalFacts` = final states of the normalised rule set (review of O3) |
| 4.2.2 | Compound action normalisation | `Action.expand` | full | |
| 4.2.3 | Rule set of a group, priorities | `flattenS`, `Group.ruleSet`, `RuleEntry` | full | |
| 4.2.3 | Rule instance, instantiate | `RI`, `RuleMatches`, `MatchV` | full | |
| 4.2.3 | Labeled terminal transition system {C, L, →, T}, T = states without transitions | `LTTS`, `LTTS.FinalIsTerminal`, `fcLTTS`, `fcFinal_terminal` | full | Row added; final states have no transition (proved); the converse fails for stuck states (O14) |
| 4.2.3 | Conflict set | `InCS`, `conflictSetE` | full | |
| 4.2.3 | Actions of an instance (New, frame bindings) | `ActionInst`, `ActionsOf`, `actionInstE` | full | Relation literal: a New() constant is any rif:IRI constant not in the fact base (O6); unbindable frame binding: no instance, the text leaves it open (O13). The interpreter `actionInstE` picks fresh constants in sequence |
| 4.2.3 | System state, history, previous, facts, instance | `Entry`, `Hist`, `Hist.cur` | full | Transitional states kept |
| 4.2.4 | Production rule system, transition relation | `PRSStep`, `Reach`, `pushStates` | full | |
| 4.2.4 | Final states, F[R,w,c,h] | `FinalFacts` | full | |
| 4.2.4 | Executable system | `stepE`, `runE`, `evalE`, `stepE_sound`, `runE_sound`, `evalE_sound` | informative | not an item of the document: an executable interpreter added by this translation (it needs fuel because runs need not terminate); the relational system is the two rows above |
| 4.2.5 | Refraction (rule R1) | `refracted`, `InR1`, `fcR1` | full | |
| 4.2.5 | Priority (rule R2) | `InR2`, `fcR2` | full | |
| 4.2.5 | Recency, lastPicked (rule R3) | `recency`, `lastPicked`, `InR3` | full | |
| 4.2.5 | Tie-break (any one) | `Exec.tieBreak` | parameter | |
| 4.2.5 | rif:forwardChaining strategy | `FCStrategy`, `fcCandidates` | full | |
| 4.2.5 | Other strategies | `PRSStep` (argument `strategy`), `DefaultHalt` | parameter | the document names one strategy and leaves other (future or non-standard) strategies to producers and consumers, including strategies that pick an ordered set of instances: the strategy is an explicit argument of the transition relation |
| 4.2.6 | Halting test (default), FCFinal | `DefaultHalt`, `FCFinal`, `stepE_final` | full | |
| 5.1.1 | Import directive (one/two arguments) | `Import` | full | |
| 5.1.2 | Document | `Document` | full | |
| 5.1.2 | Imported (transitively) | `Imported`, `Document.directImports` | full | Dereferencing a parameter (`Resolver`) |
| 5.1.2 | Document safeness | `DocSafe` | full | |
| 5.1.3 | Associated strategy | `AssocStrategy` | full | |
| 5.1.3 | Well-formed document (contexts, rif:local) | `DocWF` (recursive), `docWF_of_no_imports`; earlier `DocWellFormed`, `ImportsAre` | full | Inductive definition through imported documents (one-argument imports, O16; cyclic imports never well formed, O17); the earlier one-level `DocWellFormed` kept |
| 5.2 | Semantics of documents, renaming rif:local | `DocumentSemantics`; `documentRuleSet`, `DocumentFinalFacts`, `RenamesLocalsApart` | full | `DocumentSemantics` quantifies over every enumeration of the imported documents and every renaming that renames locals apart, and uses the normalised rule set; `DocumentFinalFacts` (fixed renaming) kept |
| 6 | Built-in actions behave like true predicates | `SemStruct.ActionsOK`, `execute_no_effect` | full | |
| 6.1.1 | act:print | `ActPrint` | parameter | Printing is a side effect outside the model |
| 7.1 | RIF-PRD[T,E] rules, RIF-PRD[T,E,C,H] rule sets | `IsPRDRuleTE`, `IsPRDRuleSet` | full | |
| 7.1 | Semantics-preserving mapping (both directions) | `SemPreservingToL`, `SemPreservingFromL` | full | |
| 7.2 | Conformant consumer and producer | `ConformantConsumer`, `ConformantProducer` | full | |
| 7.2 | Reject unsupported features | `RejectsUnsupported` | full | |
| 7.2 | Admissible document | `Admissible` | full | Row added: schema-valid (`schemaValid`), parses, priorities in range, well formed (`DocWF`) |
| 7.2 | Strict mode and processor-specific features | none | informative | No formal content |
| 7.3 | Core-compatibility conditions | `Rule.coreCompatible` | full | |
| 7.3 | Core-ification steps 1-4 | `coreify`, `Rule.toCore`, `CoreRule.toXml`, `formulaX`, `atomicX`, `termX` | full | XML serialiser added; Example 7.1 checked (`example_7_1`) |
| 8.1 | Namespaces, BNF pseudo-schemas | `Tag`, `XNode`, `ANode`, `rifNs`, `ANode.erase`, `attrsOk` | full | `ANode` carries the namespace and the attributes of each element; `XNode` is the same tree without them; XML parsing itself is a parameter |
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
| 8.3-8.6 | XML serialisation of conditions | `termX`, `atomicX`, `formulaX` | full | Row added; round trip checked on Example 7.1 |
| 9 | Presentation syntax (EBNF: rule, action, condition languages) | `presTerm`, `presAtomic`, `presFormula`, `presAction`, `presActionBlock`, `presRule`, `presSentence`, `presImport`, `presDocument` | informative | the section is headed "(Informative)"; the printer `presTerm` ... `presDocument` is kept and checked against Example 9.1 (Observation O19) |
| 9 | Example 9.1 (running example in presentation syntax) | `Checks.example_9_1_text`, `Checks.group91_wf` | full | Row added: the four rules print to the tokens of the document's text |
| 10 | Acknowledgements | none | informative | Not normative |
| 11 | References | none | informative | a list of references; states no requirement |
| 12.1 | Semantic structure | `SemStruct` | full | |
| 12.1 | Mapping I on terms and formulas | `SemStruct.term`, `SemStruct.atomic` | full | |
| 12.1 | Restrictions (lists, frames bags, ##, #, =) | `SemStruct.Wf` | full | |
| 12.1 | Datatypes in semantic structures | `Datatypes`, `SemStruct.DatatypeOK` | parameter | |
| 12.1 | Built-in functions and predicates | `SemStruct.BuiltinsOK` | full | Relative to the built-in parameter |
| 12.2 | Truth valuation TVal | `TVal`, `TValAll`, `TValAny` | full | |
| 12.3 | Models, Herbrand interpretation, w[I], satisfaction | `Models`, `IsHerbrandLit`, `IsHerbrand`, `stateOf`, `SatisfiedMT` | full | Literal definition translated and shown unsatisfiable (`no_herbrand_literal`, O15); the working definition reads "ground atomic formulas" with the Herbrand domain = ground terms. The stated equivalence with §2.2 is a claim, not proved (O2) |
| 13 | XML schema: every element declaration, named group and complex type | `Ty`, `Part`, `Ty.content`, `IRIMETA`, `TERM`, `GROUNDTERM`, `UNITERM`, `GROUNDUNITERM`, `ATOMIC`, `FORMULA`, `ACTION`, `ACTION_BLOCK`, `CLAUSE`, `RULE`, `INITIALIZATION`, `valid`, `schemaValid`, `schemaValidA`, `attrDecls`, `attrsOk`, `AttrParams`, `langOnlyPlainLiteral` | parameter | all content models transcribed and checked by a backtracking validator; the attribute declarations (`ordered`, `type`, `xml:lang`) and the RIF namespace are checked by `schemaValidA`; the lexical spaces of xs:anyURI, xs:language and xs:int (Priority) are explicit parameters (`AttrParams`, `XmlParams`); xml:base is not declared in the schema (Observation O21) |
| 14 | Change log | none | informative | Not normative |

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
- Completion pass (`RifPrd/Checks.lean`):
  - Example 9.1: the four rules of the running example (GoldRule, DiscountRule,
    NewCustomerAndWidgetRule, UnknownStatusRule), each in its group, print to the tokens of the
    document's presentation-syntax text (`example_9_1_text`; the expected token lists were made
    from the saved document by the scratch script `complete/tok.py`: quoted strings, `->`, `##`,
    single punctuation, other maximal non-space runs); the whole rule set is well formed and
    safe, with priorities in range (`group91_wf`).
  - Example 7.1: rule R is core-compatible; its RIF-Core form has the shape of the example's XML
    (two `declare`, `Implies`, `if/And` with three conjuncts, `then/And` with two atoms), is valid
    for the schema, and parses back to the expected rule (`example_7_1`).
  - Example 4.2 under the normalised semantics: three rules, final state w[2]
    (`example_4_2_normalised`).
  - Boundedness relation on the examples (`bound_relation_examples`); priority range
    (`priority_range`); literal versus antisymmetric partial order on DiscountRule's declarations
    (`discount_order`); a document with the CheckoutRuleset is well formed (`checkout_doc_wf`).
  - Appendix 13 and §7.2: a small document is schema-valid, parses, and is admissible
    (`xDoc_valid`, `xDoc_admissible`); `List` without `items` is parsed but schema-invalid
    (`empty_list_schema`, O10); `Exists` needs a `declare` (`exists_needs_declare`); a `Forall`
    with `pattern` before `declare` is parsed but schema-invalid (`forall_order`); Retract targets
    with one and two terms are valid, with three not (`retract_targets`).
  - General results: `no_herbrand_literal` (O15), `declsPartiallyOrderedLit_frame` (O5),
    `fcFinal_terminal`, `bound_sound`, `varSafe_sound`.
- Official test suite (W3C RIF Test Cases, manifest PRDTests.xml, 115 named files; saved under
  `semweb-audit-scratch/full/rif-prd/complete/tests/`), sampled in `RifPrd/TestCases.lean`,
  transcribed by hand from the presentation syntax: PositiveEntailmentTest Assert, AssertRetract
  (from the normative XML premise), AssertRetract2, Modify, Frame_slots_are_independent (the
  interpreter reaches a final state satisfying the conclusion); PositiveSyntaxTest Core_Safeness,
  Core_Safeness_2, Core_Safeness_3 (well formed); NegativeSyntaxTest Core_NonSafeness,
  Core_NonSafeness_2, No_free_variables (not well formed); PositiveEntailmentTest Modify_loop
  (count-down from 10 to 0, candidate values ex:foo and 0..10). All 12 give the expected outcome
  (a negative control with a wrong conclusion fails, as it should). Not sampled: the built-in
  tests (need RIF-DTB), import, rif:local and RDF/OWL combination tests. Two
  slips in the test files themselves: the presentation syntax of AssertRetract asserts
  "unkown" and writes ex:john where the XML has "unknown" and ex:John; that of AssertRetract2
  lacks a `]`. Review (2nd round): CONFIRMED-NARROW, XRULE-15 (test-file typos; the normative
  XML is correct).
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
- §7.3: "[RIF-Core] is specified as a specialization of RIF-PRD: all valid [RIF-Core] documents are
  valid RIF-PRD documents" (needs RIF-Core in full).
- §4.1.3: the normal form can always be reached ("they can always, in principle, be put in that
  form") and the definitions of boundedness and safeness do not depend on the renaming chosen.
- Completeness of the fuel-bounded checks `termBound`/`varBound`/`varSafe` for the relations
  `TermBoundR`/`VarBoundR`/`VarSafeR` (only soundness is proved).

## Observations

- O1 (new). Example 4.4 states "lastPicked(ri, s[2]) = 1", counting only cycle states, but §4.2.3
  defines previous(s) through the transitional states created by every atomic action ("the
  system goes through as many intermediate states as there are atomic actions"); with the Modify
  of GoldRule expanding into two actions the value is 2 (`example_4_4`). The conclusion of the
  example (refraction) is unchanged. Choice: follow the definition. Review (NRULE-13): confirmed,
  narrow (an error in an example).
- O2 (new, possible defect). §2.2.1: "σ matches ψ to Φ if and only if there exists a substitution
  σ* that extends σ"; §2.2.2: satisfied "if there is a ground substitution σ that matches ψ".
  Nothing stops σ from binding a variable that is quantified inside ψ, so `Not(Exists ?x (p(?x)))`
  is satisfied in {p(_john)} with σ = {_s1/?x} (`not_exists_satisfied`), while in every semantic
  structure of Appendix 12 where p(_john) holds it is false (`not_exists_model`), contradicting
  the stated equivalence. Choice: follow §2.2 literally; the fix is to require σ to bind only free
  variables or to let the existential override σ. Review (NRULE-14): confirmed, normative; the
  intended reading is clear, and production engines (CLIPS, Drools) give the Appendix 12 answer.
- O3 (new, possible defect). §4.2.2: If C1 Or C2 Then A "is equivalent to the set of rules ... in
  the sense that they are equivalent, logically as well as operationally". With both disjuncts
  true, the original rule has one instance and fires once; the normalised rule set has two
  instances and fires twice. With a New() action the final fact bases differ (3 vs 4 facts,
  `normalisation_not_equivalent`); Execute side effects also double. Also the split into
  disjuncts leaves the existential prefix of the normal form unattached; choice: distribute it.
  Review (NRULE-15): downgraded to narrow. §4.2.2 says the operational semantics "is specified ...
  for rules ... that have been normalized", so the normalised rule set is the definition of the
  Or-rule's semantics, not a claim to test against an un-normalised instance semantics; CLIPS,
  experta and Drools all fire once per disjunct. Correction made: the semantics of a rule set is
  now `PRDFinalFacts` (final states of the normalised rule set), `DocumentSemantics` uses it, and
  the doc comment of `normalisation_not_equivalent` says it compares against a reading the text
  does not use. No longer rated a possible defect; at most the word "equivalent" is loose.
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
  Review: refuted, the observation itself says the use is consistent; no defect.
- O12. §2.2.2 constrains `##` transitivity and equality symmetry only between constants; the
  executable matcher assumes `##` transitive on all ground terms (`ExecOK`).
- O13. An action variable with a frame binding that matches no value: the instance has no
  actions defined (erratum 13 leaves this open). Choice: no action instance, the step is stuck.
  Action variables shadow rule variables of the same name.
- Earlier audit findings RIF-1 and RIF-3 confirmed on this model (see Validation).
- O14 (new, completion pass). §4.2.3 Definition (labeled terminal transition system): "T ⊆ C is the
  set of final states, that is, the set of all the states c from which there are no transitions";
  §4.2.4 then leaves T to the halting test of §4.2.6. A final state of rif:forwardChaining has no
  transition (`fcFinal_terminal`), but a non-final state whose picked instance has no action
  instance (O13) has no transition either and is not final, so the PRS is not an LTTS in the
  sense of the definition. Choice: T = the halting test (as §4.2.4, §4.2.6, §7.1 use it).
  Review (2nd round): CONFIRMED-NARROW, XRULE-8.
- O15 (new, completion pass). §12.3 Definition (Herbrand interpretation): "the set of all the
  ground formulas which are true with respect to I ... is a subset of the corresponding Herbrand
  base", the base being "the set of all the well-formed ground atomic formulas". And() is a ground
  formula, "treated as a tautology", and not atomic, so no semantic structure is a Herbrand
  interpretation (`no_herbrand_literal`). Choice: read "ground atomic formulas"; together with the
  next sentence (domain = Herbrand domain) this is `IsHerbrand`. Editorial.
  Review (2nd round): CONFIRMED-NARROW, XRULE-9 (editorial).
- O16 (new, completion pass). §5.1.3: "the locator IRI provided by all the import directives in D,
  if any, identify well-formed RIF-PRD documents"; §5.1.1: two-argument directives exist "to enable
  import of other types of documents" (RDF, OWL). Read literally, a document with a two-argument
  import is never well formed. Choice: the condition is applied to one-argument directives only
  (`DocWF`), consistent with `Imported`, which also follows only one-argument directives. The
  WG's PRD test manifest (PRDTests.xml) contains positive tests whose premises import RDF graphs
  with two-argument directives (RDF_Combination_*), so the literal reading contradicts the
  approved tests. Review (2nd round): CONFIRMED-NARROW, XRULE-10 (12 approved RDF_Combination
  tests list dialect PRD).
- O17 (new, completion pass). §5.1.3 well-formedness is recursive through imported documents
  and §5.1.2 "imported" is transitive, but nothing says whether a document may import itself,
  directly or through others. Choice: inductive definition (least fixed point), so such a document
  is never well formed. Review (2nd round): CONFIRMED-NARROW, XRULE-11.
- O18 (new, completion pass, not checked with a schema processor). Appendix 13, `Retract`: the
  `target` content model is `xs:choice` of Atom, Frame, `TERM` and the sequence `TERM TERM`; on a
  first child `Const` (or `Var`, `External`, `List`) the particle cannot be determined without
  looking at the rest of the sequence, which the Unique Particle Attribution constraint of XML
  Schema 1.0 forbids, unless the two references to group TERM are taken as the same particle.
  Choice: the validator (`valid`) backtracks, so both readings of a target are tried
  (`retract_targets`); this is a repaired reading, not the published schema's behaviour.
  Review (2nd round): KNOWN, XRULE-12 (public-rif-dev, June 2013, unanswered). The review ran
  three schema processors: libxml2 refuses to load PRD.xsd ("content model is not determinist"),
  Xerces-J and the JDK report cos-nonambig and then reject Example 8.9's two-term target; so the
  violation is real, and the "same particle" escape above does not save it.
- O19 (new, completion pass, informative section). §9 EBNF: `UNITERM ::= (IRIMETA? Const) '('
  (TERM* ')'` has an unbalanced parenthesis (as in RIF-Core, NRULE-4), and `Priority ::= Const`
  while §4.1.2 says "priority is an integer". Choice: print the integer in decimal.
  Review (2nd round): CONFIRMED-NARROW, XRULE-13 (typo, informative section).
- O20 (new, completion pass, example). Example 7.1: the condition uses
  `pred:numeric-greater-than-or-equal(?value 2000)` without `External`, which §2.1.4 makes
  ill-formed (an instance of an external schema "can occur only as an external term or atomic
  formula"); the second pattern `?customer[shoppingCart->?shoppingCart]` is shown in the XML as
  `<Member> ... </Member>`; and the `<then><And>` element is not closed (the XML is not
  well-formed). Choice: `Checks.ruleR71` restores `External`; the check compares only the shape.
  Review (2nd round): CONFIRMED-NARROW, XRULE-14 (example).

- O21 (new, gap pass, possible defect in normative text). §8.2: "Relative IRIs are allowed in
  RIF-PRD XML syntax, anywhere IRIs are allowed ... The attribute xml:base [XML-Base] is used to
  make them absolute."  The XML schema of Appendix 13 (normative) declares no `xml:base` attribute
  on any element and has no `xs:anyAttribute`, so a document that uses xml:base as §8.2 says is not
  valid for the schema.  Choice: `schemaValidA` takes a flag `allowXmlBase`; with `false` the
  schema is followed (`namespace_and_base` shows that the attribute is then rejected), with
  `true` §8.2 is.  Rating: possible defect in normative text.
- O22 (new, gap pass). §8.3.1.1: the `xml:lang` attribute "is allowed only in association with
  constants of the type rdf:plainLiteral. A compliant implementation MUST ignore the xml:lang
  attribute if the type of the Const is not rdf:plainLiteral": "allowed only" makes a document
  with another type invalid, "MUST ignore" makes it acceptable; the schema declares `xml:lang`
  on every `Const`.  Choice: both are translated (`langOnlyPlainLiteral`, `effectiveLang`), and
  `schemaValidA` follows the schema (it does not require `langOnlyPlainLiteral`).  Rating: narrow.

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/rules.md`, NRULE-13 to NRULE-25):
- O3 / NRULE-15 (downgraded): the semantics of a rule set is now defined on the normalised rule
  set (`PRDFinalFacts` in `Completion.lean`; `DocumentSemantics` uses it); the doc comment of
  `normalisation_not_equivalent` and the heading above it now say that the theorem compares
  against the un-normalised reading, which the text does not use, and that this is not a defect
  of the operational semantics. Row 4.2.2 moved to full.
- O11 / NRULE-23 (refuted): review note added; no Lean theorem claimed it.
- O1, O2 (NRULE-13, NRULE-14): review notes added; Lean unchanged (the review found the statements
  faithful).
- O4 to O10, O12, O13 were not read against the Lean by the reviewer; unchanged.

Rows moved to full: 3.1.3 partial order (both readings, literal one unsatisfiable), 4.1.2 priority
range (abstract syntax), 4.1.3 boundedness and variable safeness (inductive relations, fuel checks
proved sound), 4.2.2 normalisation (semantics on the normalised rule set), 4.2.3 actions of an
instance (the relation was literal already; the earlier "simplified" described interpreter
choices), 5.1.3 well-formed documents (recursive `DocWF`), 5.2 document semantics (renaming
quantified, normalised rule set), 7.3 Core-ification (XML output, Example 7.1), 12.3 Herbrand
interpretation (literal definition translated and shown unsatisfiable).

Rows moved from omitted to simplified: 9 presentation syntax (printer for every production, checked
on Example 9.1), 13 XML schema (validator for every content model).

Rows added (8): 2.1.3 ground formula, 3.1.1 Definition (Action), 3.1.1 ground action, 4.1.4 CVar,
4.2.3 labeled terminal transition system, 7.2 admissible document, 8.3-8.6 XML serialisation, 9
Example 9.1.

New Lean files: `Bounded.lean`, `Completion.lean`, `Schema.lean`, `Presentation.lean`,
`CoreXml.lean`, `Checks.lean`, `TestCases.lean` (twelve official test cases). Changed: `Examples.lean` (doc comments only), `RifPrd.lean`
(imports). No declaration renamed or removed.

Still simplified, with reasons:
- 2.2.2 state of the fact base: finite fact sets (lists); the ground-atom sets, the matcher and
  the interpreter are list-based, infinite fact bases would need a different representation.
- 4.2.4 executable system: an extra, not a spec item; runs need not terminate, so fuel and a
  finite candidate list are unavoidable; the relational system is full.
- 8.1 namespaces and attributes: not represented in the element-tree type that every parser uses.
- 9 presentation syntax: printer only (no parser); constant syntax delegated to RIF-DTB;
  annotations, Base and Prefix not in the abstract syntax. Informative section.
- 13 XML schema: attributes, simple-type lexical spaces and namespaces not checked.

Still omitted, with reasons: 4.2.5 other strategies (not defined by the document), 7.2 strict
mode and annotation preservation (no formal content), 10 acknowledgements, 11 references, 14
change log (not normative).

New observations: O14 to O20. Possible specification defects among them: O16 (two-argument
imports make a document ill-formed if read literally) and O18 (the Retract target content model
may violate Unique Particle Attribution; not checked with a schema processor); O15, O19, O20 are
editorial or concern examples; O14 and O17 are underspecification.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-rules.md` (XRULE-8 to XRULE-15 concern O14 to O20 and the two test-file slips named in the Validation section).

Corrections:
- XRULE-12 (O18): the doc comment of `Checks.retract_targets` said the one- and two-term Retract targets "are all schema-valid". That is true only of this module's backtracking validator, a repaired reading; with the published schema libxml2 cannot load PRD.xsd and Xerces-J and the JDK reject the two-term target. The doc comment now says so (statement unchanged), and O18 records the review's validator results.
- Review notes added to O14 to O20 and to the test-file slips (KNOWN O18; CONFIRMED-NARROW O14 to O17, O19, O20, test slips).
- No declaration renamed or removed; no theorem statement changed.

Reviewer claims not followed: none. No observation of this module was refuted in this round.

Rows moved to full: none. The remaining simplified rows (2.2.2 finite fact bases, 4.2.4 executable system with fuel, 8.1 namespaces and attributes, 9 presentation syntax printer only, 13 schema attributes and lexical spaces) would need a different representation of fact bases or of the XML tree type used by every parser, which is beyond this pass; omitted rows (4.2.5, 7.2, 10, 11, 14) have no formal content. Counts unchanged (122 items: full 104, simplified 5, parameter 8, omitted 5; 6,120 lines, 141 theorems).
