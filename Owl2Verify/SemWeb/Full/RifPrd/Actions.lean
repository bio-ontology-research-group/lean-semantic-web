import Owl2Verify.SemWeb.Full.RifPrd.Conditions

/-!
# RIF-PRD Part 3: operational semantics of actions (Sections 3.1.1, 3.2)

* `expand`: §3.1.1 compound actions as their "pre-defined, and fixed, sequence of atomic actions".
* `Transition`: §3.2 Definition (RIF-PRD transition relation), on finite fact sets.
* `applyAction`: an executable version, proved sound (`applyAction_sound`).
* `RunTrace`: the transitive closure →*[[RIF-PRD]] labelled by a sequence of ground atomic
  actions, with the intermediate states (they become the transitional system states of §4.2.3).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- §3.2 "L denotes the set of all the ground atomic actions": Assert(φ), Retract(φ),
Retract(o s), Retract(o), Execute(φ), all ground (no variables, no positional terms). -/
inductive GAction (C : Type) where
  | assert : GAtom C → GAction C
  | retract : GAtom C → GAction C
  | retractSlot : GTerm C → GTerm C → GAction C
  | retractObj : GTerm C → GAction C
  | execute : C → List (GTerm C) → GAction C
  deriving DecidableEq

section Expand
variable {C : Type}

/-- §3.1.1 Definition (Compound action):
1. "Assert compound fact: ... φ = o[s[1]->v[1]...s[n]->v[n]], n > 1; ... defined by the sequence
   Assert(o[s[1]->v[1]]) ... Assert(o[s[n]->v[n]])";
2. "Retract compound fact: ... the sequence Retract(o[s[1]->v[1]]) ... Retract(o[s[n]->v[n]])";
3. "Modify fact: ... φ = o[s[1]->v[1]...s[n]->v[n]], n > 0; ... the sequence: Retract(o s[1]) ...
   Retract(o s[n]), followed by Assert(φ)" (Assert(φ) itself expanded when n > 1).
Atomic actions are left unchanged (§4.2.2: "all the compound actions have been replaced by the
equivalent sequences of atomic actions"). -/
def Action.expand : Action C → List (Action C)
  | .assert (.frame o s) => if 1 < s.length then s.map (fun kv => .assert (.frame o [kv]))
      else [.assert (.frame o s)]
  | .retract (.frame o s) => if 1 < s.length then s.map (fun kv => .retract (.frame o [kv]))
      else [.retract (.frame o s)]
  | .modify (.frame o s) => s.map (fun kv => .retractSlot o kv.1) ++
      (if 1 < s.length then s.map (fun kv => .assert (.frame o [kv]))
       else [.assert (.frame o s)])
  | a => [a]

/-- Expansion of a sequence of actions. -/
def expandAll : List (Action C) → List (Action C)
  | [] => []
  | a :: as => a.expand ++ expandAll as

end Expand

section Inst
variable {C : Type} (B : Builtins C)

/-- Ground instance σ(α) of an atomic action (`none` if some variable is unbound or an external
function has no value). `modify` has no atomic instance (it is compound). -/
def Action.inst (σ : GSubst C) : Action C → Option (GAction C)
  | .assert φ => (φ.inst B σ).map GAction.assert
  | .retract φ => (φ.inst B σ).map GAction.retract
  | .retractSlot o s => match Term.inst B σ o, Term.inst B σ s with
      | some o', some s' => some (.retractSlot o' s')
      | _, _ => none
  | .retractObj t => (Term.inst B σ t).map GAction.retractObj
  | .execute p args => (Term.instL B σ args).map (GAction.execute p)
  | .modify _ => none

/-- Ground instance of a sequence of atomic actions. -/
def instActions (σ : GSubst C) : List (Action C) → Option (List (GAction C))
  | [] => some []
  | a :: as => match a.inst B σ, instActions σ as with
      | some g, some gs => some (g :: gs)
      | _, _ => none

end Inst

/-! ### 3.2 The RIF-PRD transition relation -/

section Transition
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- §3.2 Definition (RIF-PRD transition relation). "(w, α, w') ∈ →[[RIF-PRD]] if and only if
w ∈ W, w' ∈ W, α is a ground atomic action, and one of the following is true":
1. "α is Assert(φ) ... and Φ' = Φ ∪ {φ}";
2. "α is Retract(φ) ... and Φ' = Φ \ {φ}";
3. "α is Retract(o s), where o and s are constants, and Φ' = (Φ \ {o[s->v] | for all the values
   of v})";
4. "α is Retract(o), where o is a constant, and Φ' = Φ \ {o[s->v] | for all the values of terms
   s and v} - {o#c | for all the values of term c}";
5. "α is Execute(φ), where φ is a ground atomic builtin action, and Φ' = Φ".
Sets are compared extensionally (membership). -/
def Transition (Φ : List (GAtom C)) (α : GAction C) (Φ' : List (GAtom C)) : Prop :=
  IsState B Φ ∧ IsState B Φ' ∧
  match α with
  | .assert φ => ∀ a, a ∈ Φ' ↔ a ∈ Φ ∨ a = φ
  | .retract φ => ∀ a, a ∈ Φ' ↔ a ∈ Φ ∧ a ≠ φ
  | .retractSlot o s => (∃ co cs, o = .const co ∧ s = .const cs) ∧
      ∀ a, a ∈ Φ' ↔ a ∈ Φ ∧ ¬ ∃ v, a = .frame o [(s, v)]
  | .retractObj o => (∃ co, o = .const co) ∧
      ∀ a, a ∈ Φ' ↔ a ∈ Φ ∧ (¬ ∃ s v, a = .frame o [(s, v)]) ∧ ¬ ∃ c, a = .member o c
  | .execute p _ => B.isAction p = true ∧ ∀ a, a ∈ Φ' ↔ a ∈ Φ

/-- Whether a ground fact is an equality or subclass fact (the facts the state conditions of
§2.2.2 constrain, besides multi-slot frames). -/
def GAtom.structural : GAtom C → Bool
  | .equal _ _ => true
  | .subclass _ _ => true
  | _ => false

/-- Facts that cannot break the state conditions when added: positional atoms, membership
formulas, frames with at most one slot (the targets of atomic Assert actions). -/
def GAtom.harmless : GAtom C → Bool
  | .atom _ _ => true
  | .member _ _ => true
  | .frame _ [] => true
  | .frame _ [_] => true
  | _ => false

/-- The state conditions are preserved when only harmless facts are added and no structural fact
is removed. -/
theorem isState_of_sub {Φ Φ' : List (GAtom C)} (h : IsState B Φ)
    (hsub : ∀ a ∈ Φ', a ∈ Φ ∨ a.harmless = true)
    (hkeep : ∀ a ∈ Φ, a.structural = true → a ∈ Φ') : IsState B Φ' := by
  constructor
  · intro o s hm
    rcases hsub _ hm with hm | hm
    · exact h.noMulti o s hm
    · match s, hm with
      | [], _ => simp
      | [_], _ => simp
      | _ :: _ :: _, hm => simp [GAtom.harmless] at hm
  · intro a b hm
    rcases hsub _ hm with hm | hm
    · exact h.eqDt a b hm
    · simp [GAtom.harmless] at hm
  · intro a l hm
    rcases hsub _ hm with hm | hm
    · exact h.eqNotDtList a l hm
    · simp [GAtom.harmless] at hm
  · intro a b hm
    rcases hsub _ hm with hm | hm
    · exact hkeep _ (h.eqSymm a b hm) rfl
    · simp [GAtom.harmless] at hm
  · intro a b c h1 h2
    rcases hsub _ h1 with h1 | h1
    · rcases hsub _ h2 with h2 | h2
      · exact hkeep _ (h.eqTrans a b c h1 h2) rfl
      · simp [GAtom.harmless] at h2
    · simp [GAtom.harmless] at h1
  · intro a b c h1 h2
    rcases hsub _ h1 with h1 | h1
    · rcases hsub _ h2 with h2 | h2
      · exact hkeep _ (h.subTrans a b c h1 h2) rfl
      · simp [GAtom.harmless] at h2
    · simp [GAtom.harmless] at h1

/-- Whether a fact is a single-slot frame o[s->v] (any v). -/
def isSlotFact (o s : GTerm C) : GAtom C → Bool
  | .frame o' [(s', _)] => decide (o' = o) && decide (s' = s)
  | _ => false

/-- Whether a fact is a frame o[s->v] or a membership o#c about object o. -/
def isObjFact (o : GTerm C) : GAtom C → Bool
  | .frame o' [_] => decide (o' = o)
  | .member o' _ => decide (o' = o)
  | _ => false

/-- Executable §3.2: the successor fact set, or `none` when the action has no transition from Φ
in the executable fragment (Assert of a fact that is not harmless, Retract of a structural fact
or of a multi-slot frame, Retract(o s)/Retract(o) with non-constant o or s, Execute of a
non-action). -/
def applyAction (Φ : List (GAtom C)) : GAction C → Option (List (GAtom C))
  | .assert φ => if φ.harmless then some (if φ ∈ Φ then Φ else φ :: Φ) else none
  | .retract φ => if φ.structural = false ∧ φ.harmless then some (Φ.filter (· ≠ φ)) else none
  | .retractSlot (.const co) (.const cs) =>
      some (Φ.filter fun a => !isSlotFact (.const co) (.const cs) a)
  | .retractSlot _ _ => none
  | .retractObj (.const co) => some (Φ.filter fun a => !isObjFact (.const co) a)
  | .retractObj _ => none
  | .execute p _ => if B.isAction p then some Φ else none

theorem isSlotFact_iff (o s : GTerm C) (a : GAtom C) :
    isSlotFact o s a = true ↔ ∃ v, a = .frame o [(s, v)] := by
  constructor
  · intro h
    match a, h with
    | .frame o' [(s', v)], h =>
        simp only [isSlotFact, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; simp [isSlotFact]

theorem isObjFact_iff (o : GTerm C) (a : GAtom C) :
    isObjFact o a = true ↔ (∃ s v, a = .frame o [(s, v)]) ∨ ∃ c, a = .member o c := by
  constructor
  · intro h
    match a, h with
    | .frame o' [(s, v)], h =>
        simp only [isObjFact, decide_eq_true_eq] at h; subst h; exact Or.inl ⟨s, v, rfl⟩
    | .member o' c, h =>
        simp only [isObjFact, decide_eq_true_eq] at h; subst h; exact Or.inr ⟨c, rfl⟩
  · rintro (⟨s, v, rfl⟩ | ⟨c, rfl⟩) <;> simp [isObjFact]

/-- The executable action semantics implements §3.2 on states. -/
theorem applyAction_sound {Φ Φ' : List (GAtom C)} {α : GAction C} (hΦ : IsState B Φ)
    (h : applyAction B Φ α = some Φ') : Transition B Φ α Φ' := by
  refine ⟨hΦ, ?_, ?_⟩
  · -- the successor is a state
    match α, h with
    | .assert φ, h =>
        simp only [applyAction] at h
        split at h
        · rename_i hφ
          simp only [Option.some.injEq] at h; subst h
          refine isState_of_sub B hΦ (fun a ha => ?_) (fun a ha _ => ?_)
          · split at ha
            · exact Or.inl ha
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact Or.inr hφ
              · exact Or.inl ha
          · split
            · exact ha
            · exact List.mem_cons_of_mem _ ha
        · cases h
    | .retract φ, h =>
        simp only [applyAction] at h
        split at h
        · rename_i hφ
          simp only [Option.some.injEq] at h; subst h
          refine isState_of_sub B hΦ (fun a ha => Or.inl (List.mem_filter.1 ha).1)
            (fun a ha hs => List.mem_filter.2 ⟨ha, ?_⟩)
          simp only [decide_eq_true_eq]
          rintro rfl; rw [hφ.1] at hs; cases hs
        · cases h
    | .retractSlot (.const co) (.const cs), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        refine isState_of_sub B hΦ (fun a ha => Or.inl (List.mem_filter.1 ha).1)
          (fun a ha hs => List.mem_filter.2 ⟨ha, ?_⟩)
        cases a <;> simp_all [isSlotFact, GAtom.structural]
    | .retractObj (.const co), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        refine isState_of_sub B hΦ (fun a ha => Or.inl (List.mem_filter.1 ha).1)
          (fun a ha hs => List.mem_filter.2 ⟨ha, ?_⟩)
        cases a <;> simp_all [isObjFact, GAtom.structural]
    | .execute p args, h =>
        simp only [applyAction] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact hΦ
        · cases h
    | .retractSlot (.list _) _, h => simp [applyAction] at h
    | .retractSlot (.const _) (.list _), h => simp [applyAction] at h
    | .retractObj (.list _), h => simp [applyAction] at h
  · -- the set equations
    match α, h with
    | .assert φ, h =>
        simp only [applyAction] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          intro a
          split
          · rename_i hm; constructor
            · exact Or.inl
            · rintro (h | rfl); exact h; exact hm
          · simp [or_comm]
        · cases h
    | .retract φ, h =>
        simp only [applyAction] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          intro a; simp
        · cases h
    | .retractSlot (.const co) (.const cs), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        refine ⟨⟨co, cs, rfl, rfl⟩, fun a => ?_⟩
        simp only [List.mem_filter, Bool.not_eq_true', ← isSlotFact_iff]
        cases isSlotFact (.const co) (.const cs) a <;> simp
    | .retractObj (.const co), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        refine ⟨⟨co, rfl⟩, fun a => ?_⟩
        have hiff := isObjFact_iff (.const co) a
        simp only [List.mem_filter, Bool.not_eq_true']
        cases hx : isObjFact (.const co) a
        · simp only [hx, Bool.false_eq_true, false_iff, not_or] at hiff
          simp [hiff.1, hiff.2]
        · simp only [hx, true_iff] at hiff
          simp only [Bool.true_eq_false, and_false, false_iff, not_and]
          intro _ h1 h2; rcases hiff with h | h; exact h1 h; exact h2 h
    | .execute p args, h =>
        simp only [applyAction] at h
        split at h
        · rename_i hp
          simp only [Option.some.injEq] at h; subst h
          exact ⟨hp, fun _ => Iff.rfl⟩
        · cases h
    | .retractSlot (.list _) _, h => simp [applyAction] at h
    | .retractSlot (.const _) (.list _), h => simp [applyAction] at h
    | .retractObj (.list _), h => simp [applyAction] at h

/-- §4.2.4 "→*[[RIF-PRD]] denotes the transitive closure of the transition relation", labelled by
the (non-empty) sequence of ground atomic actions; the list records the states reached after
each action, the last one being the final state of the sequence. -/
inductive RunTrace : List (GAtom C) → List (GAction C) → List (List (GAtom C)) → Prop
  | one {Φ α Φ'} : Transition B Φ α Φ' → RunTrace Φ [α] [Φ']
  | cons {Φ α Φ' as sts} : Transition B Φ α Φ' → RunTrace Φ' as sts →
      RunTrace Φ (α :: as) (Φ' :: sts)

/-- Executable run of a sequence of ground atomic actions, returning the intermediate states. -/
def runActions : List (GAtom C) → List (GAction C) → Option (List (List (GAtom C)))
  | _, [] => some []
  | Φ, α :: as => match applyAction B Φ α with
      | some Φ' => (runActions Φ' as).map (Φ' :: ·)
      | none => none

theorem runActions_sound : ∀ {Φ : List (GAtom C)} {as : List (GAction C)}
    {sts : List (List (GAtom C))}, IsState B Φ → as ≠ [] → runActions B Φ as = some sts →
    RunTrace B Φ as sts
  | _, [], _, _, hne, _ => absurd rfl hne
  | Φ, α :: as, sts, hΦ, _, h => by
      simp only [runActions] at h
      split at h
      · rename_i Φ' hα
        have ht := applyAction_sound B hΦ hα
        cases as with
        | nil =>
            simp only [runActions, Option.map_some, Option.some.injEq] at h; subst h
            exact RunTrace.one ht
        | cons β bs =>
            cases hr : runActions B Φ' (β :: bs) with
            | none => rw [hr] at h; cases h
            | some sts' =>
                rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                exact RunTrace.cons ht (runActions_sound ht.2.1 (by simp) hr)
      · cases h

/-- The last state of a non-empty trace. -/
theorem RunTrace.ne_nil {Φ : List (GAtom C)} {as sts} (h : RunTrace B Φ as sts) : sts ≠ [] := by
  cases h <;> simp

end Transition

end Owl2Verify.SemWeb.Full.RifPrd
