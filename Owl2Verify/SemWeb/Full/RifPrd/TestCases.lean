import Owl2Verify.SemWeb.Full.RifPrd.Safeness

/-!
# RIF-PRD Part 17 (completion pass): a sample of the official RIF test cases

Test cases of the W3C RIF test suite (https://www.w3.org/TR/rif-test/, manifest
`https://www.w3.org/2005/rules/test/repository/PRDTests.xml`, saved under
`semweb-audit-scratch/full/rif-prd/complete/tests/`) whose dialect list contains PRD, transcribed
by hand from their presentation syntax (and, for AssertRetract, from the normative XML premise,
whose presentation-syntax copy misspells "unknown"). Rules written in the Core syntax
`head :- body` are read as the RIF-PRD rule `If body Then Do(Assert(head))`; a fact in a group is an
unconditional action block asserting it (§8.4.2). Expected results are the test outcomes:
* PositiveEntailmentTest: the interpreter reaches a final state in which the conclusion is
  satisfied (§2.2.2);
* PositiveSyntaxTest / NegativeSyntaxTest: the group is / is not well formed (§4.1.4, which
  includes safeness, §4.1.3).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd.TestCases

open Owl2Verify.SemWeb.Full.RifPrd

/-- Constants of the sampled tests (ex: IRIs, strings `str`, integers `n`, built-ins, generated
constants). -/
inductive T where
  | john | foo | o | status | discount | count | a | b
  | gold | normal | unknown | str : Nat → T | n : Nat → T
  | numGT | numSub | numAdd | iriString | listContains
  | p | q | r | Sell | Buy
  | gen : Nat → T
  deriving DecidableEq, Repr

/-- Largest generated index. -/
def maxGen : List T → Nat
  | [] => 0
  | .gen k :: l => max k (maxGen l)
  | _ :: l => maxGen l

theorem le_maxGen : ∀ (l : List T) k, T.gen k ∈ l → k ≤ maxGen l
  | [], _, h => by simp at h
  | x :: l, k, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only [maxGen]; exact Nat.le_max_left _ _
      · have := le_maxGen l k h
        cases x <;> simp [maxGen] <;> omega

/-- Built-ins: pred:numeric-greater-than, func:numeric-subtract, func:numeric-add on integers. -/
def BT : Builtins T where
  isDatatype := fun x => match x with | .str _ | .n _ | .gold | .normal | .unknown => true | _ => false
  sameValue := fun x y => decide (x = y)
  evalFun := fun f args => match f, args with
    | .numSub, [.const (.n x), .const (.n y)] => if y ≤ x then some (.const (.n (x - y))) else none
    | .numAdd, [.const (.n x), .const (.n y)] => some (.const (.n (x + y)))
    | _, _ => none
  evalPred := fun f args => match f, args with
    | .numGT, [.const (.n x), .const (.n y)] => decide (y < x)
    | _, _ => false
  isAction := fun _ => false

/-- External schemas. -/
def ET : ExtSchemas T where
  isFun := fun f k => (f == .numSub || f == .numAdd) && k == 2
  isPred := fun f k => (f == .numGT || f == .iriString || f == .listContains) && k == 2
  isAct := fun _ _ => false

/-- Binding patterns: the RIF-DTB defaults of §4.1.3. -/
def PT : BindingPatterns T :=
  dtbPatterns (fun f k => (f == .numSub || f == .numAdd || f == .numGT || f == .iriString ||
    f == .listContains) && k == 2) .iriString .listContains

/-- The interpreter: candidate values `L`, first-instance tie-break. -/
def XT (L : List (GTerm T)) : Exec T where
  B := BT
  L := L
  isIri := fun x => match x with | .gen _ => true | _ => false
  fresh := fun l => .gen (maxGen l + 1)
  fresh_not_mem := fun l h => by have := le_maxGen l _ h; omega
  fresh_iri := fun _ => rfl
  tieBreak := List.head?
  tieBreak_mem := fun l ri h => by cases l <;> simp_all

/-- Constant and variable terms, frames. -/
def k (x : T) : Term T := .const x
def x (i : Var) : Term T := .var i
def frm (o : Term T) (s : List (Term T × Term T)) : Atomic T := .frame o s
/-- A rule entry with priority 0. -/
def ent (r : Rule T) : RuleEntry T := ⟨r, 0⟩
/-- A fact as an unconditional action block. -/
def fact (a : Atomic T) : Rule T := .uncond ⟨[], [.assert a]⟩

/-- Run from the empty fact base and test the conclusion. -/
def entails (L : List (GTerm T)) (RS : List (Rule T)) (fuel : Nat) (concl : Formula T) : Bool :=
  let o := evalE (XT L) (RS.map ent) fuel []
  o.isFinal && satisfiedB BT [] o.facts concl

/-! ### PositiveEntailmentTest (dialect PRD) -/

/-- Assert: `Forall ?X (If ?X[ex:status -> "gold"] Then Do(Assert(?X[ex:discount -> "10"])))`,
`ex:john[ex:status -> "gold"]` entail `ex:john[ex:status -> "gold" ex:discount -> "10"]`. -/
theorem test_Assert :
    entails [.const .john]
      [.forallR [0] [] (.cond (.atomic (frm (x 0) [(k .status, k .gold)]))
          ⟨[], [.assert (frm (x 0) [(k .discount, k (.str 10))])]⟩),
       fact (frm (k .john) [(k .status, k .gold)])] 10
      (.atomic (frm (k .john) [(k .status, k .gold), (k .discount, k (.str 10))])) = true := by
  decide +kernel

/-- AssertRetract (normative XML premise): `Forall ?X (If ?X[status->"normal" discount->"10"] Then
Do(Retract(?X) Assert(?X[discount->"0"])))`, `If Not(John[status->"normal"]) Then
Do(Assert(John[status->"unknown"]))`, `John[status->"normal" discount->"10"]` entail
`John[status->"unknown" discount->"0"]`. -/
theorem test_AssertRetract :
    entails [.const .john]
      [.forallR [0] [] (.cond (.atomic (frm (x 0) [(k .status, k .normal), (k .discount, k (.str 10))]))
          ⟨[], [.retractObj (x 0), .assert (frm (x 0) [(k .discount, k (.str 0))])]⟩),
       .cond (.not (.atomic (frm (k .john) [(k .status, k .normal)])))
          ⟨[], [.assert (frm (k .john) [(k .status, k .unknown)])]⟩,
       fact (frm (k .john) [(k .status, k .normal), (k .discount, k (.str 10))])] 12
      (.atomic (frm (k .john) [(k .status, k .unknown), (k .discount, k (.str 0))])) = true := by
  decide +kernel

/-- AssertRetract2: `Retract(?X[ex:discount -> "10"])` (the presentation syntax lacks the `]`)
then `Assert(?X[ex:discount -> "0"])` entail `ex:john[ex:status -> "normal" ex:discount -> "0"]`. -/
theorem test_AssertRetract2 :
    entails [.const .john]
      [.forallR [0] [] (.cond (.atomic (frm (x 0) [(k .status, k .normal), (k .discount, k (.str 10))]))
          ⟨[], [.retract (frm (x 0) [(k .discount, k (.str 10))]),
                .assert (frm (x 0) [(k .discount, k (.str 0))])]⟩),
       fact (frm (k .john) [(k .status, k .normal), (k .discount, k (.str 10))])] 10
      (.atomic (frm (k .john) [(k .status, k .normal), (k .discount, k (.str 0))])) = true := by
  decide +kernel

/-- Modify: `Forall ?X (If ?X[ex:status -> "normal"] Then Do(Modify(?X[ex:discount -> "0"])))`,
`ex:john[ex:status -> "normal" ex:discount -> "10"]` entail
`ex:john[ex:status -> "normal" ex:discount -> "0"]`. -/
theorem test_Modify :
    entails [.const .john]
      [.forallR [0] [] (.cond (.atomic (frm (x 0) [(k .status, k .normal)]))
          ⟨[], [.modify (frm (x 0) [(k .discount, k (.str 0))])]⟩),
       fact (frm (k .john) [(k .status, k .normal), (k .discount, k (.str 10))])] 10
      (.atomic (frm (k .john) [(k .status, k .normal), (k .discount, k (.str 0))])) = true := by
  decide +kernel

/-- Frame_slots_are_independent: `ex:o[ex:a->1 ex:b->2]` entails `ex:o[ex:a->1]`. -/
theorem test_Frame_slots_are_independent :
    entails [] [fact (frm (k .o) [(k .a, k (.n 1)), (k .b, k (.n 2))])] 5
      (.atomic (frm (k .o) [(k .a, k (.n 1))])) = true := by
  decide +kernel

/-- Modify_loop: `Forall ?X ?C (If And(?X[ex:count -> ?C] pred:numeric-greater-than(?C 0)) Then
Do(Modify(?X[ex:count -> func:numeric-subtract(?C 1)])))` (the built-ins as External),
`ex:foo[ex:count -> 10]` entail `ex:foo[ex:count -> 0]`. Candidate values: ex:foo and 0..10. -/
theorem test_Modify_loop :
    entails (.const .foo :: (List.range 11).map fun i => .const (.n i))
      [.forallR [0, 1] [] (.cond (.and [.atomic (frm (x 0) [(k .count, x 1)]),
          .atomic (.external .numGT [x 1, k (.n 0)])])
          ⟨[], [.modify (frm (x 0) [(k .count, .pos .numSub [x 1, k (.n 1)])])]⟩),
       fact (frm (k .foo) [(k .count, k (.n 10))])] 15
      (.atomic (frm (k .foo) [(k .count, k (.n 0))])) = true := by
  decide +kernel

/-! ### Positive and negative syntax tests (dialects include PRD) -/

/-- Core_Safeness (positive): `ex:p(0)`, `Forall ?x (ex:p(External(func:numeric-add(?x 1))) :-
ex:p(?x))`. Core_Safeness_2 (positive): `Forall ?x ?y ?z (ex:p(?z) :- And(ex:q(?x) ?x=?y
?y=?z))`. Core_Safeness_3 (positive): `Forall ?x ?z (ex:p(?x) :- And(ex:q(?z)
External(pred:iri-string(?x ?z))))`. -/
theorem test_Core_Safeness :
    (⟨none, none, [.rule (fact (.atom .p [k (.n 0)])),
      .rule (.forallR [0] [] (.cond (.atomic (.atom .p [x 0]))
        ⟨[], [.assert (.atom .p [.pos .numAdd [x 0, k (.n 1)]])]⟩))]⟩ : Group T).wellFormed PT ET = true ∧
    (⟨none, none, [.rule (.forallR [0, 1, 2] [] (.cond (.and [.atomic (.atom .q [x 0]),
        .atomic (.equal (x 0) (x 1)), .atomic (.equal (x 1) (x 2))])
        ⟨[], [.assert (.atom .p [x 2])]⟩))]⟩ : Group T).wellFormed PT ET = true ∧
    (⟨none, none, [.rule (.forallR [0, 2] [] (.cond (.and [.atomic (.atom .q [x 2]),
        .atomic (.external .iriString [x 0, x 2])])
        ⟨[], [.assert (.atom .p [x 0])]⟩))]⟩ : Group T).wellFormed PT ET = true := by
  decide +kernel

/-- Core_NonSafeness (negative): `Forall ?y ?z (ex:p(?y) :- And(?y=?z
External(pred:numeric-greater-than(?z 0))))`. Core_NonSafeness_2 (negative): `Forall ?x ?y ?z
(ex:p() :- Or(External(pred:iri-string(?x ?z)) And(ex:q(?x) ex:r(?z))))`. No_free_variables
(negative): `Forall ?buyer ?item ?seller (eg:Buy(?buyer ?item ?seller) :- eg:Sell(?seller ?item
?buyer ?price))`. -/
theorem test_negative_syntax :
    (⟨none, none, [.rule (.forallR [1, 2] [] (.cond (.and [.atomic (.equal (x 1) (x 2)),
        .atomic (.external .numGT [x 2, k (.n 0)])])
        ⟨[], [.assert (.atom .p [x 1])]⟩))]⟩ : Group T).wellFormed PT ET = false ∧
    (⟨none, none, [.rule (.forallR [0, 1, 2] [] (.cond (.or [.atomic (.external .iriString [x 0, x 2]),
        .and [.atomic (.atom .q [x 0]), .atomic (.atom .r [x 2])]])
        ⟨[], [.assert (.atom .p [])]⟩))]⟩ : Group T).wellFormed PT ET = false ∧
    (⟨none, none, [.rule (.forallR [0, 1, 2] [] (.cond (.atomic (.atom .Sell [x 2, x 1, x 0, x 3]))
        ⟨[], [.assert (.atom .Buy [x 0, x 1, x 2])]⟩))]⟩ : Group T).wellFormed PT ET = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RifPrd.TestCases
