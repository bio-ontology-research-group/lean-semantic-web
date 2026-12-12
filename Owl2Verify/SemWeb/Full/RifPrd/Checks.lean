import Owl2Verify.SemWeb.Full.RifPrd.Examples
import Owl2Verify.SemWeb.Full.RifPrd.Schema
import Owl2Verify.SemWeb.Full.RifPrd.Presentation
import Owl2Verify.SemWeb.Full.RifPrd.CoreXml

/-!
# RIF-PRD Part 15 (completion pass): further validation

* Example 9.1 (the whole running example in presentation syntax): the four rules of the running
  example, written in the abstract syntax, print to the tokens of the document's text of Example
  9.1 (the expected token lists were produced from the saved document by the tokenizer script
  `semweb-audit-scratch/full/rif-prd/complete/tok.py`: quoted strings, `->`, `##`, single
  punctuation, other maximal non-space runs); the rule set is well formed and safe.
* Example 4.2 under the normalised semantics of §4.2.2.
* Boundedness: the relation of `Bounded.lean` holds on the examples of `Examples.lean`.
* Priority range, literal partial order on action variable declarations (O5).
* Documents: well-formedness (`DocWF`) of a document without imports.
* XML schema (Appendix 13): a small document is valid and admissible (§7.2); `List` without
  `items` is accepted by the §8.3.1.3 parser but not by the schema (O10); an `Exists` without
  `declare` and a `Forall` whose `pattern` precedes its `declare` are schema-invalid.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd.Checks

open Owl2Verify.SemWeb.Full.RifPrd
open Owl2Verify.SemWeb.Full.RifPrd.Examples

/-! ### Example 9.1: presentation syntax of the running example -/

/-- Printing of the constants of the running example (CURIE shortcuts and quoted strings, as in the
document). -/
def showK : K → String
  | .Customer => "ex1:Customer" | .ShoppingCart => "ex1:ShoppingCart" | .Voucher => "ex1:Voucher"
  | .Widget => "ex1:Widget" | .status => "ex1:status" | .shoppingCart => "ex1:shoppingCart"
  | .value => "ex1:value" | .voucher => "ex1:voucher" | .containsItem => "ex1:containsItem"
  | .New => "\"New\"" | .Bronze => "\"Bronze\"" | .Silver => "\"Silver\"" | .Gold => "\"Gold\""
  | .int n => toString n | .dec95 => "0.95" | .dec90 => "0.90"
  | .numMul => "func:numeric-multiply" | .numAdd => "func:numeric-add"
  | .numGE => "pred:numeric-greater-than-or-equal" | .listContains => "pred:list-contains"
  | .print => "act:print" | .concat => "func:concat" | .msg => "\"New customer: \""
  | .fc => "rif:forwardChaining"
  | _ => "ex1:other"

/-- Variable names of the running example. -/
def showVar : Var → String
  | 0 => "customer" | 1 => "shoppingCart" | 2 => "value" | 3 => "s" | 4 => "v" | 5 => "item"
  | 6 => "status" | 7 => "val" | 8 => "x" | 9 => "n" | _ => "z"

/-- The printer parameters. -/
def QK : PresParams K := ⟨showK, showVar, showK, fun _ => "0"⟩

abbrev vItem : Var := 5

/-- ex1:DiscountRule as in Example 9.1 (the pattern is the bare membership, not a conjunction). -/
def discount91 : Rule K :=
  .forallR [vCustomer] [mem (v vCustomer) (c .Customer)]
   (.cond (.or [fr (v vCustomer) (c .status) (c .Silver), fr (v vCustomer) (c .status) (c .Gold)])
     ⟨[(vS, .frame (v vCustomer) [(c .shoppingCart, v vS)]), (vV, .frame (v vS) [(c .value, v vV)])],
      [.modify (.frame (v vS) [(c .value, .pos .numMul [v vV, c .dec95])])]⟩)

/-- ex1:NewCustomerAndWidgetRule (Example 9.1). -/
def newCustomerRule : Rule K :=
  .forallR [vCustomer] [.and [mem (v vCustomer) (c .Customer), fr (v vCustomer) (c .status) (c .New)]]
   (.cond (.ex [vCart, vItem] (.and [fr (v vCustomer) (c .shoppingCart) (v vCart),
        fr (v vCart) (c .containsItem) (v vItem), mem (v vItem) (c .Widget)]))
     ⟨[(vS, .frame (v vCustomer) [(c .shoppingCart, v vS)]), (vVal, .frame (v vS) [(c .value, v vVal)])],
      [.retractSlot (v vCustomer) (c .voucher),
       .modify (.frame (v vS) [(c .value, .pos .numMul [v vVal, c .dec90])])]⟩)

/-- ex1:UnknownStatusRule (Example 9.1). -/
def unknownStatusRule : Rule K :=
  .forallR [vCustomer] [mem (v vCustomer) (c .Customer)]
   (.cond (.not (.ex [vStatus] (.and [fr (v vCustomer) (c .status) (v vStatus),
        .atomic (.external .listContains [.list [c .New, c .Bronze, c .Silver, c .Gold], v vStatus])])))
     ⟨[], [.execute .print [.pos .concat [c .msg, v vCustomer]],
           .assert (.frame (v vCustomer) [(c .status, c .New)])]⟩)

/-- The group of Example 9.1 (annotations dropped): one group per rule. -/
def group91 : Group K :=
  ⟨none, none, [.group none none [.rule goldRule], .group none none [.rule discount91],
    .group none none [.rule newCustomerRule], .group none none [.rule unknownStatusRule]]⟩

/-- Example 9.1, document lines 2265-2271 of the saved text, tokenised. -/
def ex91Gold : List String :=
  ["Group", "(", "Forall", "?", "customer", "such", "that", "And", "(", "?", "customer", "#", "ex1:Customer", "?", "customer", "[", "ex1:status", "->", "\"Silver\"", "]", ")", "(", "Forall", "?", "shoppingCart", "such", "that", "?", "customer", "[", "ex1:shoppingCart", "->", "?", "shoppingCart", "]", "(", "If", "Exists", "?", "value", "(", "And", "(", "?", "shoppingCart", "[", "ex1:value", "->", "?", "value", "]", "External", "(", "pred:numeric-greater-than-or-equal", "(", "?", "value", "2000", ")", ")", ")", ")", "Then", "Do", "(", "Modify", "(", "?", "customer", "[", "ex1:status", "->", "\"Gold\"", "]", ")", ")", ")", ")", ")"]

/-- Example 9.1, document lines 2274-2280 of the saved text, tokenised. -/
def ex91Discount : List String :=
  ["Group", "(", "Forall", "?", "customer", "such", "that", "?", "customer", "#", "ex1:Customer", "(", "If", "Or", "(", "?", "customer", "[", "ex1:status", "->", "\"Silver\"", "]", "?", "customer", "[", "ex1:status", "->", "\"Gold\"", "]", ")", "Then", "Do", "(", "(", "?", "s", "?", "customer", "[", "ex1:shoppingCart", "->", "?", "s", "]", ")", "(", "?", "v", "?", "s", "[", "ex1:value", "->", "?", "v", "]", ")", "Modify", "(", "?", "s", "[", "ex1:value", "->", "External", "(", "func:numeric-multiply", "(", "?", "v", "0.95", ")", ")", "]", ")", ")", ")", ")"]

/-- Example 9.1, document lines 2283-2293 of the saved text, tokenised. -/
def ex91NewCustomer : List String :=
  ["Group", "(", "Forall", "?", "customer", "such", "that", "And", "(", "?", "customer", "#", "ex1:Customer", "?", "customer", "[", "ex1:status", "->", "\"New\"", "]", ")", "(", "If", "Exists", "?", "shoppingCart", "?", "item", "(", "And", "(", "?", "customer", "[", "ex1:shoppingCart", "->", "?", "shoppingCart", "]", "?", "shoppingCart", "[", "ex1:containsItem", "->", "?", "item", "]", "?", "item", "#", "ex1:Widget", ")", ")", "Then", "Do", "(", "(", "?", "s", "?", "customer", "[", "ex1:shoppingCart", "->", "?", "s", "]", ")", "(", "?", "val", "?", "s", "[", "ex1:value", "->", "?", "val", "]", ")", "Retract", "(", "?", "customer", "ex1:voucher", ")", "Modify", "(", "?", "s", "[", "ex1:value", "->", "External", "(", "func:numeric-multiply", "(", "?", "val", "0.90", ")", ")", "]", ")", ")", ")", ")"]

/-- Example 9.1, document lines 2296-2302 of the saved text, tokenised. -/
def ex91Unknown : List String :=
  ["Group", "(", "Forall", "?", "customer", "such", "that", "?", "customer", "#", "ex1:Customer", "(", "If", "Not", "(", "Exists", "?", "status", "(", "And", "(", "?", "customer", "[", "ex1:status", "->", "?", "status", "]", "External", "(", "pred:list-contains", "(", "List", "(", "\"New\"", "\"Bronze\"", "\"Silver\"", "\"Gold\"", ")", "?", "status", ")", ")", ")", ")", ")", "Then", "Do", "(", "Execute", "(", "act:print", "(", "External", "(", "func:concat", "(", "\"New customer: \"", "?", "customer", ")", ")", ")", ")", "Assert", "(", "?", "customer", "[", "ex1:status", "->", "\"New\"", "]", ")", ")", ")", ")"]

/-- Example 9.1: each of the four inner groups prints, from the abstract syntax, to the tokens of
the document's text. -/
theorem example_9_1_text :
    presSentence QK (.group none none [.rule goldRule]) = ex91Gold ∧
    presSentence QK (.group none none [.rule discount91]) = ex91Discount ∧
    presSentence QK (.group none none [.rule newCustomerRule]) = ex91NewCustomer ∧
    presSentence QK (.group none none [.rule unknownStatusRule]) = ex91Unknown := by
  decide +kernel

/-- The whole running example of Example 9.1 is a well-formed (hence safe) group (§4.1.3, §4.1.4),
with priorities in range. -/
theorem group91_wf : group91.wellFormed PK EK = true ∧ group91.prioritiesInRange = true := by
  decide +kernel

/-! ### Example 4.2 under the normalised semantics (§4.2.2) -/

/-- The normalised CheckoutRuleset (DiscountRule split into its Silver and Gold disjuncts) has the
same result w[2] as in the document. -/
theorem example_4_2_normalised :
    (normalizeRuleSet checkout.ruleSet).length = 3 ∧
    (evalE (XK L42) (normalizeRuleSet checkout.ruleSet) 8 w0).isFinal = true ∧
    sameSet (evalE (XK L42) (normalizeRuleSet checkout.ruleSet) 8 w0).facts w2 = true := by
  decide

/-! ### Boundedness relation (§4.1.3) -/

/-- The examples of `Examples.lean` hold for the relation, not only for the fuel function. -/
theorem bound_relation_examples :
    VarBoundR PK vX (.and [.atomic (.atom .pP [v vN]),
      .atomic (.external .listContains [v vN, v vX])]) ∧
    VarBoundR PK vN (normalize (.and [.atomic (.atom .pP [v vX]),
      .atomic (.equal (v vN) (.pos .numAdd [v vX, c (.int 1)]))])) :=
  ⟨Bound_sound PK _ _ list_contains_binding.1, Bound_sound PK _ _ safeness_examples.2.1⟩

/-! ### Priority range and partial order -/

/-- A group with priority 20,000 is outside the range of §8.5.2; the CheckoutRuleset is inside. -/
theorem priority_range :
    checkout.prioritiesInRange = true ∧
    (⟨none, some 20000, []⟩ : Group K).prioritiesInRange = false := by decide

/-- O5: the action block of DiscountRule (two frame bindings, ?s before ?v) satisfies the
antisymmetry reading used by `ActionBlock.wellFormed` but not the literal reading. -/
theorem discount_order :
    declsPartiallyOrdered discountRule.block.decls = true ∧
    declsPartiallyOrderedLit discountRule.block.decls = false := by decide

/-! ### Documents -/

/-- Unique contexts as a property of all pairs of occurrences. -/
theorem uniqueContexts_spec {C : Type} [DecidableEq C] (o : List (C × Ctx))
    (h : uniqueContexts o = true) : ∀ c k1 k2, (c, k1) ∈ o → (c, k2) ∈ o → k1 = k2 := by
  intro c k1 k2 h1 h2
  simp only [uniqueContexts, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h _ h1 _ h2 with h' | h'
  · simp at h'
  · exact h'

/-- The document with the CheckoutRuleset as its only group and no import is well formed
(§5.1.3). -/
theorem checkout_doc_wf (res : Resolver K) :
    DocWF PK EK .fc (fun _ => false) res ⟨[], some checkout⟩ :=
  docWF_of_no_imports PK EK .fc _ res _ rfl
    (fun g h => by cases h; exact checkout_wf)
    (fun c k1 k2 _ h1 h2 => uniqueContexts_spec _ (by decide) c k1 k2 h1 h2)

/-! ### XML schema of Appendix 13 and admissible documents (§7.2) -/

/-- `<Document><payload><Group><sentence> Implies </sentence></Group></payload></Document>` with
the Implies element of `Examples.xml_implies`. -/
def xImplies : XNode (K ⊕ Var) :=
  .elem .Implies [.elem .if_ [xAtom .pP],
    .elem .then_ [.elem .Do [.elem .actions [.elem .Assert [.elem .target [xAtom .pQ]]]]]]

/-- The small document. -/
def xDoc : XNode (K ⊕ Var) :=
  .elem .Document [.elem .payload [.elem .Group [.elem .sentence [xImplies]]]]

theorem xDoc_valid : schemaValid xDoc = true ∧
    parseDocument XP (xDoc.depth + 1) xDoc =
      some ⟨[], some ⟨none, none, [.rule (.cond (.atomic (.atom .pP [])) ⟨[], [.assert (.atom .pQ [])]⟩)]⟩⟩ :=
  ⟨by decide, rfl⟩

/-- §7.2: the small document is admissible. -/
theorem xDoc_admissible (res : Resolver K) :
    Admissible XP PK EK .fc (fun _ => false) res xDoc := by
  refine ⟨xDoc_valid.1, _, xDoc_valid.2, fun g h => by cases h; decide, ?_⟩
  exact docWF_of_no_imports PK EK .fc _ res _ rfl (fun g h => by cases h; decide)
    (fun c k1 k2 _ h1 h2 => uniqueContexts_spec _ (by decide) c k1 k2 h1 h2)

/-- A constant element. -/
def xConst (k : K) : XNode (K ⊕ Var) := .elem .Const [.leaf (.inl k)]

/-- A variable element. -/
def xVar (x : Var) : XNode (K ⊕ Var) := .elem .Var [.leaf (.inr x)]

/-- Wrap a formula into a document: Document/payload/Group/sentence/Implies(if formula then q()). -/
def inDoc (f : XNode (K ⊕ Var)) : XNode (K ⊕ Var) :=
  .elem .Document [.elem .payload [.elem .Group [.elem .sentence [.elem .Implies [.elem .if_ [f],
    .elem .then_ [xAtom .pQ]]]]]]

/-- p(List()) written as `<List/>` (no `items`), as §8.3.1.3 allows ("<items ...> ... </items>?"). -/
def xEmptyList : XNode (K ⊕ Var) :=
  .elem .Atom [.elem .op [xConst .pP], .elem .args [.elem .List []]]

/-- Observation O10: the §8.3.1.3 pseudo-schema (and the parser) accept a `List` without `items`;
the XML schema of Appendix 13 (`items` with the default minOccurs=1) does not. -/
theorem empty_list_schema :
    parseTerm XP 3 (.elem .List [] : XNode (K ⊕ Var)) = some (.list []) ∧
    schemaValid (inDoc xEmptyList) = false ∧
    schemaValid (inDoc (.elem .Atom [.elem .op [xConst .pP],
      .elem .args [.elem .List [.elem .items []]]])) = true := by decide

/-- `Exists` needs at least one `declare` (schema `minOccurs="1"`, abstract syntax n > 0). -/
theorem exists_needs_declare :
    schemaValid (inDoc (.elem .Exists [.elem .formula [xAtom .pP]])) = false ∧
    schemaValid (inDoc (.elem .Exists [.elem .declare [xVar 8], .elem .formula [xAtom .pP]])) = true := by
  decide

/-- Element order matters for the schema (declare+ pattern* formula) but not for the parser of
§8.5.1, which selects the children by tag: a `Forall` with its `pattern` before its `declare` is
parsed, but is not schema-valid (so not admissible). -/
theorem forall_order :
    let fa : XNode (K ⊕ Var) := .elem .Forall [.elem .pattern [xAtom .pP], .elem .declare [xVar 8],
      .elem .formula [xImplies]]
    let doc : XNode (K ⊕ Var) := .elem .Document [.elem .payload [.elem .Group [.elem .sentence [fa]]]]
    (parseRule XP 10 fa).isSome = true ∧ schemaValid doc = false := by
  decide

/-- Retract with one TERM or two TERMs as target is accepted, three TERMs are not, by this
module's validator. The validator backtracks over the `xs:choice` of the `target` content model, so
this is the REPAIRED reading of Appendix 13 (observation O18): the published content model violates
Unique Particle Attribution, libxml2 refuses to load the schema, and Xerces-J and the JDK validator
reject the two-term target of Example 8.9 (review XRULE-12). -/
theorem retract_targets :
    let doc (t : List (XNode (K ⊕ Var))) : XNode (K ⊕ Var) :=
      .elem .Document [.elem .payload [.elem .Group [.elem .sentence [.elem .Do [.elem .actions
        [.elem .Retract [.elem .target t]]]]]]]
    schemaValid (doc [xConst .john]) = true ∧ schemaValid (doc [xConst .john, xConst .status]) = true ∧
    schemaValid (doc [xConst .john, xConst .status, xConst .Gold]) = false := by
  decide

/-! ### Example 7.1: the RIF-Core form of §7.3 -/

/-- Example 7.1, rule R: the Gold rule with only assertions in its action block (ex1:Foo and ex1:Bar
are the constants `pP` and `pQ`; the External around pred:numeric-greater-than-or-equal, missing in
the example's text, is restored, observation O20). -/
def ruleR71 : Rule K :=
  .forallR [vCustomer] [.and [mem (v vCustomer) (c .Customer), fr (v vCustomer) (c .status) (c .Silver)]]
   (.forallR [vCart] [fr (v vCustomer) (c .shoppingCart) (v vCart)]
     (.cond (.ex [vValue] (.and [fr (v vCart) (c .value) (v vValue),
                                 .atomic (.external .numGE [v vValue, c (.int 2000)])]))
        ⟨[], [.assert (.atom .pP [v vCustomer]), .assert (.atom .pQ [v vCart])]⟩))

/-- The RIF-Core XML form of R, inside a document. -/
def coreDoc (x : XNode (K ⊕ Var)) : XNode (K ⊕ Var) :=
  .elem .Document [.elem .payload [.elem .Group [.elem .sentence [x]]]]

/-- Example 7.1: R satisfies the four conditions of §7.3; its RIF-Core form is
`<Forall><declare>?customer</declare><declare>?shoppingCart</declare><formula><Implies><if><And>`
with three conjuncts (the original condition and the two patterns; the example lists the patterns
first) `</And></if><then><And>` with the two asserted atoms `</And></then></Implies></formula>
</Forall>`, as in the example; it is valid for the schema of Appendix 13 and parses back to the rule
Forall ?customer ?shoppingCart (If And(...) Then Do(Assert(Foo(?customer)) Assert(Bar(?shoppingCart)))). -/
theorem example_7_1 :
    ruleR71.coreCompatible = true ∧
    (match ruleR71.toCore with
     | some cr =>
        let x : XNode (K ⊕ Var) := cr.toXml .inl .inr
        cr.vars == [vCustomer, vCart] &&
        x.childTags == [.declare, .declare, .formula] &&
        (match x with
         | .elem .Forall [_, _, .elem .formula [.elem .Implies [.elem .if_ [.elem .And cs],
             .elem .then_ [.elem .And hs]]]] => cs.length == 3 && hs.length == 2
         | _ => false) &&
        schemaValid (coreDoc x) &&
        ((parseRule XP 20 x).map (presRule QK)) ==
          some (presRule QK (.forallR [vCustomer, vCart] []
            (.cond (match cr.body with | some b => b | none => .and []) ⟨[], cr.head.map Action.assert⟩)))
     | none => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RifPrd.Checks
