import Owl2Verify.SemWeb.Full.RifPrd.Soundness
import Owl2Verify.SemWeb.Full.RifPrd.Safeness
import Owl2Verify.SemWeb.Full.RifPrd.ModelTheory
import Owl2Verify.SemWeb.Full.RifPrd.Conformance
import Owl2Verify.SemWeb.Full.RifPrd.Xml

/-!
# RIF-PRD Part 10: validation on the specification's worked examples

Constants of the running example (§1.2, namespace ex1), a small set of built-ins (numeric
multiply/add/compare, list-contains, concat, act:print), and the interpreter instance used for the
checks. Every check is closed by `decide` (kernel evaluation of the interpreter).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd.Examples

open Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false

/-- Constants: IRIs of the running example, strings, integers (`int n`: canonical lexical form;
`ilex ds`: an xs:integer constant with the digit list `ds` as lexical form), decimals 0.95 and
0.90, built-in names, generated constants for New(). -/
inductive K where
  | Customer | ShoppingCart | Voucher | Widget
  | status | shoppingCart | value | voucher | containsItem
  | john | s1 | c1 | c2 | v1 | w1
  | New | Bronze | Silver | Gold
  | int : Nat → K
  | ilex : List Nat → K
  | dec95 | dec90
  | numMul | numAdd | numGE | listContains | iriString | print | concat | msg
  | pA | pP | pQ | pR | exC | ca | cb | fc | other
  | gen : Nat → K
  deriving DecidableEq, Repr

/-- Value of a digit list. -/
def lexValue (ds : List Nat) : Nat := ds.foldl (fun a d => 10 * a + d) 0

/-- Datatype constants. -/
def K.isDt : K → Bool
  | .New | .Bronze | .Silver | .Gold | .int _ | .ilex _ | .dec95 | .dec90 | .msg => true
  | _ => false

/-- "have the same value". -/
def K.sameVal : K → K → Bool
  | .ilex a, .ilex b => lexValue a == lexValue b
  | .ilex a, .int n => lexValue a == n
  | .int n, .ilex a => lexValue a == n
  | a, b => decide (a = b)

/-- External functions: numeric-multiply by 0.95/0.90, numeric-add, concat. -/
def evalFunK : K → List (GTerm K) → Option (GTerm K)
  | .numMul, [.const (.int v), .const .dec95] =>
      if v * 95 % 100 = 0 then some (.const (.int (v * 95 / 100))) else none
  | .numMul, [.const (.int v), .const .dec90] =>
      if v * 90 % 100 = 0 then some (.const (.int (v * 90 / 100))) else none
  | .numAdd, [.const (.int a), .const (.int b)] => some (.const (.int (a + b)))
  | .concat, _ => some (.const .msg)
  | _, _ => none

/-- External predicates: numeric-greater-than-or-equal, list-contains. -/
def evalPredK : K → List (GTerm K) → Bool
  | .numGE, [.const (.int a), .const (.int b)] => decide (b ≤ a)
  | .listContains, [.list l, x] => decide (x ∈ l)
  | _, _ => false

/-- The built-in parameter. -/
def BK : Builtins K where
  isDatatype := K.isDt
  sameValue := K.sameVal
  evalFun := evalFunK
  evalPred := evalPredK
  isAction := fun k => decide (k = .print)

/-- External schemas (name and arity). -/
def EK : ExtSchemas K where
  isFun := fun f n => (f == .numMul || f == .numAdd || f == .concat) && n == 2
  isPred := fun p n => (p == .numGE || p == .listContains) && n == 2
  isAct := fun p n => p == .print && n == 1

/-- Binding patterns: the RIF-DTB defaults of §4.1.3. -/
def PK : BindingPatterns K :=
  dtbPatterns (fun f n => (f == .numMul || f == .numAdd || f == .concat || f == .numGE ||
    f == .listContains) && n == 2) .iriString .listContains

/-- Largest generated index. -/
def maxGen : List K → Nat
  | [] => 0
  | .gen n :: l => max n (maxGen l)
  | _ :: l => maxGen l

theorem le_maxGen : ∀ (l : List K) n, K.gen n ∈ l → n ≤ maxGen l
  | [], _, h => by simp at h
  | k :: l, n, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only [maxGen]; exact Nat.le_max_left _ _
      · have := le_maxGen l n h
        cases k <;> simp [maxGen] <;> omega

/-- The interpreter instance: values drawn from `L`, `New()` generates `gen (max+1)`, the
tie-break rule takes the first remaining instance. -/
def XK (L : List (GTerm K)) : Exec K where
  B := BK
  L := L
  isIri := fun k => match k with | .gen _ => true | _ => false
  fresh := fun l => .gen (maxGen l + 1)
  fresh_not_mem := fun l h => by have := le_maxGen l _ h; omega
  fresh_iri := fun _ => rfl
  tieBreak := List.head?
  tieBreak_mem := fun l ri h => by cases l <;> simp_all

theorem XK_total (L : List (GTerm K)) : ∀ l, l ≠ [] → (XK L).tieBreak l ≠ none := by
  intro l hl; cases l <;> simp_all [XK]

/-! ### Notation -/

abbrev vCustomer : Var := 0
abbrev vCart : Var := 1
abbrev vValue : Var := 2
abbrev vS : Var := 3
abbrev vV : Var := 4
abbrev vItem : Var := 5
abbrev vStatus : Var := 6
abbrev vVal : Var := 7
abbrev vX : Var := 8
abbrev vN : Var := 9

/-- Constant term. -/
def c (k : K) : Term K := .const k
/-- Variable term. -/
def v (x : Var) : Term K := .var x
/-- Single-slot frame formula. -/
def fr (o k w : Term K) : Formula K := .atomic (.frame o [(k, w)])
/-- Membership formula. -/
def mem (o k : Term K) : Formula K := .atomic (.member o k)
/-- Ground constant. -/
def g (k : K) : GTerm K := .const k
/-- Ground single-slot frame fact. -/
def gfr (o k w : K) : GAtom K := .frame (g o) [(g k, g w)]
/-- Ground membership fact. -/
def gmem (o k : K) : GAtom K := .member (g o) (g k)

/-- Equality of fact sets (as sets). -/
def sameSet (a b : List (GAtom K)) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-! ### Example 3.3: the atomic actions and their transitions -/

/-- Example 3.3 initial state w[0]. -/
def w0_33 : List (GAtom K) :=
  [gmem .c1 .Customer, gmem .v1 .Voucher, gmem .s1 .ShoppingCart, gfr .c1 .voucher .v1,
   gfr .c1 .shoppingCart .s1, gfr .v1 .value (.int 5), gfr .s1 .value (.int 500)]

/-- Example 3.3 actions 1–6. -/
def acts_33 : List (GAction K) :=
  [.assert (gfr .c1 .status .New), .retract (gfr .c1 .voucher .v1), .retractObj (g .v1),
   .retractSlot (g .s1) (g .value), .assert (gfr .s1 .value (.int 450)),
   .execute .print [g .msg]]

/-- Example 3.3 w[6]. -/
def w6_33 : List (GAtom K) :=
  [gmem .c1 .Customer, gmem .s1 .ShoppingCart, gfr .c1 .shoppingCart .s1,
   gfr .s1 .value (.int 450), gfr .c1 .status .New]

/-- Example 3.3: the six actions lead from w[0] through w[1]..w[5] to w[6] (= w[5]). -/
theorem example_3_3 :
    (match runActions BK w0_33 acts_33 with
     | some [w1, w2, w3, w4, w5, w6] =>
        sameSet w1 (gfr .c1 .status .New :: w0_33) &&
        sameSet w2 [gmem .c1 .Customer, gmem .v1 .Voucher, gmem .s1 .ShoppingCart,
          gfr .c1 .shoppingCart .s1, gfr .v1 .value (.int 5), gfr .s1 .value (.int 500),
          gfr .c1 .status .New] &&
        sameSet w3 [gmem .c1 .Customer, gmem .s1 .ShoppingCart, gfr .c1 .shoppingCart .s1,
          gfr .s1 .value (.int 500), gfr .c1 .status .New] &&
        sameSet w4 [gmem .c1 .Customer, gmem .s1 .ShoppingCart, gfr .c1 .shoppingCart .s1,
          gfr .c1 .status .New] &&
        sameSet w5 w6_33 && sameSet w6 w5
     | _ => false) = true := by decide

/-- Example 3.3 "steps 4 and 5 can be equivalently replaced by the single compound action
Modify( _s1[ex1:value->450] )": its expansion is exactly Retract(_s1 ex1:value), Assert(...). -/
theorem example_3_3_modify :
    instActions BK GSubst.empty (expandAll [.modify (.frame (c .s1) [(c .value, c (.int 450))])])
      = some [.retractSlot (g .s1) (g .value), .assert (gfr .s1 .value (.int 450))] := by decide

/-- Example 3.1: Modify(?customer[ex1:voucher->?voucher]) "can always be equivalently replaced by
the sequence: Retract( ?customer ex1:voucher ) then Assert( ?customer[ex1:voucher->?voucher] )". -/
theorem example_3_1_modify :
    expandAll [Action.modify (.frame (v vCustomer) [(c .voucher, v vX)])] =
      [.retractSlot (v vCustomer) (c .voucher), .assert (.frame (v vCustomer) [(c .voucher, v vX)])] := by
  decide

/-! ### Example 4.2: the CheckoutRuleset -/

/-- ex1:GoldRule (Example 4.2). -/
def goldRule : Rule K :=
  .forallR [vCustomer] [.and [mem (v vCustomer) (c .Customer), fr (v vCustomer) (c .status) (c .Silver)]]
   (.forallR [vCart] [fr (v vCustomer) (c .shoppingCart) (v vCart)]
     (.cond (.ex [vValue] (.and [fr (v vCart) (c .value) (v vValue),
                                 .atomic (.external .numGE [v vValue, c (.int 2000)])]))
        ⟨[], [.modify (.frame (v vCustomer) [(c .status, c .Gold)])]⟩))

/-- ex1:DiscountRule (Example 4.2). -/
def discountRule : Rule K :=
  .forallR [vCustomer] [.and [mem (v vCustomer) (c .Customer)]]
   (.cond (.or [fr (v vCustomer) (c .status) (c .Silver), fr (v vCustomer) (c .status) (c .Gold)])
     ⟨[(vS, .frame (v vCustomer) [(c .shoppingCart, v vS)]), (vV, .frame (v vS) [(c .value, v vV)])],
      [.modify (.frame (v vS) [(c .value, .pos .numMul [v vV, c .dec95])])]⟩)

/-- ex1:CheckoutRuleset: Group rif:forwardChaining (Group 10 (GoldRule) Group (DiscountRule)). -/
def checkout : Group K :=
  ⟨some .fc, none, [.group none (some 10) [.rule goldRule], .group none none [.rule discountRule]]⟩

/-- w[0] of Example 4.2. -/
def w0 : List (GAtom K) :=
  [gmem .john .Customer, gfr .john .status .Silver, gmem .s1 .ShoppingCart,
   gfr .john .shoppingCart .s1, gfr .s1 .value (.int 2000)]

/-- w[2] of Example 4.2. -/
def w2 : List (GAtom K) :=
  [gmem .john .Customer, gfr .john .status .Gold, gmem .s1 .ShoppingCart,
   gfr .john .shoppingCart .s1, gfr .s1 .value (.int 1900)]

/-- Candidate values for Example 4.2. -/
def L42 : List (GTerm K) := [g .john, g .s1, g (.int 2000), g (.int 1900)]

/-- The rule set is well formed and safe (§4.1.3, §4.1.4). -/
theorem checkout_wf : checkout.wellFormed PK EK = true := by decide +kernel

/-- Example 4.2: "The conflict set is: {ex1:GoldRule/{(_john/?customer)(_s1/?shoppingCart)},
ex1:DiscountRule/{(_john/?customer)}}" (instance values listed in `Rule.cv` order: inner
declarations first). -/
theorem example_4_2_conflict_set :
    conflictSetE (XK L42) checkout.ruleSet w0 = [(0, [g .s1, g .john]), (1, [g .john])] := by decide

/-- Example 4.2: "The instance ex1:GoldRule/... is selected because of its higher priority". -/
theorem example_4_2_first_pick :
    fcCandidates (XK L42) checkout.ruleSet (Hist.initial w0) = [(0, [g .s1, g .john])] := by decide

/-- The run of Example 4.2. -/
def run42 : Outcome K := evalE (XK L42) checkout.ruleSet 6 w0

/-- Example 4.2: the system reaches a final state whose fact base is w[2]; "The result of the
execution of the system is w[2]." -/
theorem example_4_2_result : run42.isFinal = true ∧ sameSet run42.facts w2 = true := by decide

/-- The final history of Example 4.2. -/
def hist42 : Hist K := match run42 with
  | .final h => h
  | _ => []

theorem run42_final : run42 = .final hist42 := by
  have h := example_4_2_result.1
  unfold hist42
  generalize run42 = r at h ⊢
  cases r <;> simp_all [Outcome.isFinal]

/-- The history of the run: two cycles, GoldRule then DiscountRule, each Modify producing one
transitional state (5 system states in all). -/
theorem example_4_2_history :
    (match run42 with
     | .final h => h.map (fun e => e.picked.map Prod.fst)
     | _ => []) = [[], [], [1], [], [0]] := by decide


/-- w[0] has single-slot frames only, and no equality or subclass facts. -/
theorem w0_shape : ∀ a ∈ w0, (match a with
    | .frame _ s => decide (s.length ≤ 1)
    | .equal _ _ => false
    | .subclass _ _ => false
    | _ => true) = true := by decide

theorem w0_execOK : ExecOK w0 :=
  ⟨fun _ _ hm => by simpa using w0_shape _ hm, fun _ _ _ h1 _ => by simpa using w0_shape _ h1⟩

theorem w0_state : IsState BK w0 :=
  ⟨fun _ _ hm => by simpa using w0_shape _ hm, fun _ _ h1 => by simpa using w0_shape _ h1,
   fun _ _ h1 => by simpa using w0_shape _ h1, fun _ _ h1 => by simpa using w0_shape _ h1,
   fun _ _ _ h1 => by simpa using w0_shape _ h1, fun _ _ _ h1 => by simpa using w0_shape _ h1⟩

/-- The result is in F[R,w,c,h] (§7.1) of the relational system (values in the candidate list),
by the soundness theorem of the interpreter. -/
theorem example_4_2_in_F :
    FinalFacts BK (· ∈ L42) (XK L42).isIri checkout.ruleSet w0 hist42.cur :=
  evalE_sound (XK L42) checkout.ruleSet (XK_total L42) w0 w0_execOK w0_state 6 hist42 run42_final

/-! ### Example 4.4: recency and lastPicked in s[2] -/

/-- Example 4.4: "its recency in s[2] is: recency(ri, s[2]) = 3" holds; but with the transitional
states of §4.2.3 (previous(s[2]) is the state after Retract(_s1 ex1:value)) lastPicked(ri, s[2]) is 2,
not the "lastPicked(ri, s[2]) = 1" of the example; refraction removes the instance either way. -/
theorem example_4_4 :
    recency (inCSE (XK L42) checkout.ruleSet) (1, [g .john]) hist42 = 3 ∧
    lastPicked (1, [g .john]) hist42 = 2 ∧
    fcR1 (XK L42) checkout.ruleSet hist42 = [] := by decide

/-! ### Example 4.3: priorities of nested groups -/

/-- A placeholder rule. -/
def dummy (k : K) : Rule K := .uncond ⟨[], [.assert (.atom k [])]⟩

/-- Example 4.3 ex2:ExampleRuleSet. -/
def example43 : Group K :=
  ⟨none, none, [.rule (dummy .pA),
    .group none (some 10) [.rule (dummy .pP), .group none (some 9) [.rule (dummy .pQ)]],
    .group none none [.rule (dummy .pR), .rule (dummy .exC)]]⟩

/-- Example 4.3: Rule 1 priority 0, Rule 2 priority 10, Rule 3 priority 9, Rules 4 and 5
priority 0; the default strategy is rif:forwardChaining. -/
theorem example_4_3 : example43.ruleSet.map RuleEntry.priority = [0, 10, 9, 0, 0] ∧
    example43.strategyOrDefault .fc = .fc := by decide

/-! ### §4.1.3 safeness examples -/

/-- If p(?x) Then Assert(q(?y)): ?y is neither safe nor bound, the rule is not safe. -/
def unsafeRule : Rule K :=
  .forallR [vX, vN] [] (.cond (.atomic (.atom .pP [v vX])) ⟨[], [.assert (.atom .pQ [v vN])]⟩)

/-- With the equality ?y = External(numeric-add(?x 1)) the variable ?y is bound (the term on the
other side is an external term with an all-b binding pattern whose argument is bound) but not
safe: "all the variables in Var(A) are safe in C" fails, as the definition of safeness of
variables only follows equalities between two variables. -/
def eqRule : Rule K :=
  .forallR [vX, vN] [] (.cond (.and [.atomic (.atom .pP [v vX]),
      .atomic (.equal (v vN) (.pos .numAdd [v vX, c (.int 1)]))])
    ⟨[], [.assert (.atom .pQ [v vN])]⟩)

theorem safeness_examples :
    unsafeRule.safe PK = false ∧
    Bound PK vN (normalize (.and [.atomic (.atom .pP [v vX]),
      .atomic (.equal (v vN) (.pos .numAdd [v vX, c (.int 1)]))])) = true ∧
    eqRule.safe PK = true := by decide

/-- pred:list-contains has binding pattern (b, u): a variable is bound through it when the list is
bound, but not the other way round. -/
theorem list_contains_binding :
    Bound PK vX (.and [.atomic (.atom .pP [v vN]),
      .atomic (.external .listContains [v vN, v vX])]) = true ∧
    Bound PK vN (.and [.atomic (.atom .pP [v vX]),
      .atomic (.external .listContains [v vN, v vX])]) = false := by decide

/-! ### Observation: Exists in the scope of Not (§2.2.1 against Appendix 12) -/

/-- The fact base {p(_john)}. -/
def phiP : List (GAtom K) := [.atom .pP [g .john]]

/-- Not(Exists ?x (p(?x))). -/
def notExP : Formula K := .not (.ex [vX] (.atomic (.atom .pP [v vX])))

/-- A ground substitution that binds the quantified variable ?x (to _s1). -/
def sigmaX : GSubst K := fun x => if x = vX then some (g .s1) else none

theorem phiP_state : IsState BK phiP :=
  ⟨by simp [phiP], by simp [phiP], by simp [phiP], by simp [phiP], by simp [phiP], by simp [phiP]⟩

/-- §2.2.1: "If ψ is an existential formula Exists ?v[1] ... ?v[n] (ψ'), σ matches ψ to Φ if and
only if there exists ... σ*, that extends σ" and §2.2.2 "there is a ground substitution σ that
matches ψ to Φ": σ may bind the quantified ?x, and then Not(Exists ?x (p(?x))) is satisfied in
{p(_john)} although p(_john) is a witness. -/
theorem not_exists_satisfied : Satisfied BK phiP notExP := by
  refine ⟨phiP_state, sigmaX, by decide, ?_⟩
  simp only [notExP, MatchesU]
  rintro ⟨σ', hext, _, _, g', hinst, hhold⟩
  have hx : σ' vX = some (g .s1) := hext vX (g .s1) (by simp [sigmaX])
  simp [Atomic.inst, Term.instL, Term.inst, v, hx] at hinst
  subst hinst
  cases hhold with
  | mem hm => simp [phiP, g] at hm

/-- The executable check of §2.2.2 (some σ with values in {_john, _s1}) agrees: satisfied. Only
the empty substitution, which leaves ?x to the existential, fails to match. -/
theorem not_exists_exec : satisfiedB BK [g .john, g .s1] phiP notExP = true ∧
    matchB BK [g .john, g .s1] phiP GSubst.empty notExP = false := by decide

/-- Appendix 12: in every semantic structure in which p(_john) is true, Not(Exists ?x (p(?x)))
is false; so the operational satisfaction of §2.2.2 and the model-theoretic one of §12.3 disagree
on this formula, contrary to "the model-theoretic semantics of condition formulas ... is
equivalent to the operational semantics". -/
theorem not_exists_model (S : SemStruct K) (V : Var → S.D)
    (h : TVal S V (.atomic (.atom .pP [c .john]))) : ¬ TVal S V notExP := by
  intro hn
  apply hn
  refine ⟨fun x => if x = vX then S.IC .john else V x, fun x hx => ?_, ?_⟩
  · simp at hx; simp [hx]
  · simpa [TVal, SemStruct.atomic, SemStruct.termL, SemStruct.term, SemStruct.withV, c, v] using h

/-! ### Observation O3: normalised rule set versus the un-normalised Or-rule (reading not used by
the text, see the review note) -/

/-- If Or(p() q()) Then Do((?n New()) Assert(?n # ex1:Customer)). -/
def orRule : Rule K :=
  .cond (.or [.atomic (.atom .pP []), .atomic (.atom .pQ [])])
    ⟨[(vN, .new)], [.assert (.member (v vN) (c .Customer))]⟩

/-- The fact base {p(), q()}. -/
def phiPQ : List (GAtom K) := [.atom .pP [], .atom .pQ []]

/-- §4.2.2 "the rule R: If C[1] Or ... Or C[n] Then A is equivalent to the set of rules ... in the
sense that they are equivalent, logically as well as operationally": with both disjuncts true, the
rule taken WITHOUT normalisation (the §4.2.3 definitions applied to the Or-rule itself) fires once
and creates one new customer; the normalised rule set fires twice and creates two.
Review (NRULE-15): this compares against a reading the text does not use. §4.2.2 says the operational
semantics "is specified ... for rules ... that have been normalized", so the normalised rule set IS
the semantics of the Or-rule (`PRDFinalFacts` in `Completion.lean`), and production engines (CLIPS,
Drools, experta) also fire once per disjunct. The theorem shows only that "equivalent" cannot mean
equivalence with the un-normalised instance semantics; it is not a defect of the operational
semantics. -/
theorem normalisation_not_equivalent :
    (evalE (XK []) [⟨orRule, 0⟩] 10 phiPQ).isFinal = true ∧
    (evalE (XK []) [⟨orRule, 0⟩] 10 phiPQ).facts.length = 3 ∧
    (evalE (XK []) (normalizeRuleSet [⟨orRule, 0⟩]) 10 phiPQ).isFinal = true ∧
    (evalE (XK []) (normalizeRuleSet [⟨orRule, 0⟩]) 10 phiPQ).facts.length = 4 := by decide

/-! ### Observation: Var(r) does not see variables of action variable bindings -/

/-- If p() Then Do((?v ?o[ex1:status->?v]) Assert(q(?v))): ?o is free but occurs only in the
binding of ?v. -/
def freeBindingRule : Rule K :=
  .cond (.atomic (.atom .pP []))
    ⟨[(vV, .frame (v vX) [(c .status, v vV)])], [.assert (.atom .pQ [v vV])]⟩

/-- §2.3 "Var(A) ... the set of variables that occur in A" with the action block's variables being
those of its actions: Var(r) is empty, so the rule passes "Var(r[i]) = ∅" of §4.1.4. -/
theorem free_binding_var : freeBindingRule.vars = [] := by decide

/-! ### Reproduction of RIF-1 (earlier audit): matching is up to lexical form -/

/-- The fact p("01"^^xs:integer). -/
def phiLex : List (GAtom K) := [.atom .pP [g (.ilex [0, 1])]]

/-- Operationally (§2.2.1, matching is syntactic on ground atoms), p("1"^^xs:integer) is not
satisfied in {p("01"^^xs:integer)}. -/
theorem lex_not_matched :
    satisfiedB BK [] phiLex (.atomic (.atom .pP [c (.int 1)])) = false := by decide

/-- In Appendix 12, "I[C]("lit"^^dt) = L[dt](lit)": both constants denote the same value, so the
two atomic formulas have the same truth value in every semantic structure respecting datatypes. -/
theorem lex_same_truth (S : SemStruct K) (DT : Datatypes K) (V : Var → S.D) (w : DT.Val)
    (hd : S.DatatypeOK DT) (h1 : DT.lexVal (.int 1) = some w)
    (h2 : DT.lexVal (.ilex [0, 1]) = some w) :
    TVal S V (.atomic (.atom .pP [c (.int 1)])) ↔ TVal S V (.atomic (.atom .pP [c (.ilex [0, 1])])) := by
  obtain ⟨ofVal, _, _, hlex, _⟩ := hd
  have e1 := hlex _ _ h1
  have e2 := hlex _ _ h2
  simp [TVal, SemStruct.atomic, SemStruct.termL, SemStruct.term, SemStruct.withV, c, e1, e2]

/-! ### XML syntax -/

/-- Character content: constants or variable names. -/
def XP : XmlParams (K ⊕ Var) K where
  const := fun a => match a with | .inl k => some k | _ => none
  var := fun a => match a with | .inr x => some x | _ => none
  iri := fun a => match a with | .inl k => some k | _ => none
  int := fun _ => none

/-- An Atom element p(). -/
def xAtom (k : K) : XNode (K ⊕ Var) :=
  .elem .Atom [.elem .op [.elem .Const [.leaf (.inl k)]]]

/-- §8.5.1: <Implies><if> p() </if><then><Do><actions><Assert><target> q() </target></Assert>
</actions></Do></then></Implies> is the rule If p() Then Do(Assert(q())). -/
theorem xml_implies :
    parseRule XP 10 (.elem .Implies [.elem .if_ [xAtom .pP],
      .elem .then_ [.elem .Do [.elem .actions [.elem .Assert [.elem .target [xAtom .pQ]]]]]]) =
    some (.cond (.atomic (.atom .pP [])) ⟨[], [.assert (.atom .pQ [])]⟩) := by rfl

end Owl2Verify.SemWeb.Full.RifPrd.Examples
