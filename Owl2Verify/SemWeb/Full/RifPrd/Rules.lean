import Owl2Verify.SemWeb.Full.RifPrd.Actions

/-!
# RIF-PRD Part 4: operational semantics of rules and rule sets (Section 4.2)

Relational semantics (the specification):
* rule sets are the rules of a group with their priorities (`Group.ruleSet`, §4.1.2, §4.2.5);
* rule instances, matching rule instances, the conflict set (`InCS`), action instances
  (`ActionInst`), §4.2.3;
* system states with their history (`Hist`), `recency`, `lastPicked`, the four rules of
  rif:forwardChaining (`InR1`, `InR2`, `InR3`), the halting test (`FCFinal`), §4.2.5–4.2.6;
* the production rule system `PRSStep`, `Reach`, final states and results (§4.2.4).
All of it is parametrised by the set `U` of ground terms that rule variables and existential
variables may take; the specification is `U` = all ground terms (`univ`).

Executable semantics: `stepE`/`runE`, an interpreter with fuel, with `U` a finite candidate list
`L`, a deterministic choice of action-variable values and a tie-break function. Theorems
`stepE_sound` and `stepE_final` show that every interpreter step is a `PRSStep` of the
relational system (for `U = (· ∈ L)`) and that the interpreter stops exactly in final states.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Rule sets and priorities -/

/-- A rule of a rule set with the priority of §4.2.5. -/
structure RuleEntry (C : Type) where
  rule : Rule C
  priority : Int

section RuleSet
variable {C : Type}

mutual
/-- Flatten a sentence; `inh` is the priority inherited from the enclosing groups. -/
def flattenS (inh : Int) : Sentence C → List (RuleEntry C)
  | .rule r => [⟨r, inh⟩]
  | .group _ p ss => flattenL (p.getD inh) ss
/-- Flatten a list of sentences. -/
def flattenL (inh : Int) : List (Sentence C) → List (RuleEntry C)
  | [] => []
  | s :: ss => flattenS inh s ++ flattenL inh ss
end

/-- §4.2.5 "let priority(ri) denote the priority that is associated to rule(ri), or zero, if no
priority is associated to rule(ri). If rule(ri) is inside nested Groups, priority(ri) denotes the
priority that is associated with the innermost Group to which a priority is explicitly associated,
or zero." The rule set of a group: all its rules, with these priorities. -/
def Group.ruleSet (g : Group C) : List (RuleEntry C) := flattenL (g.priority.getD 0) g.sentences

/-- Remove duplicates (keeping the last occurrence). -/
def dedup : List Var → List Var
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup : ∀ (xs : List Var) x, x ∈ dedup xs ↔ x ∈ xs
  | [], _ => by simp [dedup]
  | y :: ys, x => by
      unfold dedup
      split
      · rename_i h; rw [mem_dedup ys x]; simp only [List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h'); exact h; exact h'
      · simp [mem_dedup ys x]

/-- The rule variables CVar(r) without repetitions, in a fixed order: the coordinates of a rule
instance. -/
def Rule.cv (r : Rule C) : List Var := dedup r.cvars

end RuleSet

/-! ### 4.2.3 Rule instances -/

/-- §4.2.3 Definition (Rule instance): "the result, ri = σ(r), of the substitution of the
constant σ(?x) for each variable ?x ∈ CVar(r)"; "two rule instances ri[1] and ri[2] of a same rule
r will be considered different if and only if substitution(ri[1]) and substitution(ri[2])
substitute a different constant for at least one of the rule variables". A rule instance is the
index of rule(ri) in the rule set and the values of substitution(ri) on `Rule.cv`. -/
abbrev RI (C : Type) := Nat × List (GTerm C)

section Instances
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- substitution(ri): binds the i-th rule variable to the i-th value. -/
def bindList : List Var → List (GTerm C) → GSubst C
  | x :: xs, g :: gs => fun y => if y = x then some g else bindList xs gs y
  | _, _ => fun _ => none

/-- Matching with the precondition "Var(ψ) ⊆ Dom(σ)" of §2.2.1. -/
def MatchV (U : GTerm C → Prop) (Φ : List (GAtom C)) (σ : GSubst C) (ψ : Formula C) : Prop :=
  (∀ x ∈ ψ.vars, (σ x).isSome = true) ∧ MatchesU B U Φ σ ψ

/-- §4.2.3 Definition (Matching rule instance): "rule(ri) is an unconditional action block; rule(ri)
is a conditional action block ... and substitution(ri) matches the condition formula ...; rule(ri)
is a rule with variable declaration ... substitution(ri) matches each of the condition formulas
p[i] ... and the rule instance ri' matches w, where rule(ri') = r' and substitution(ri') =
substitution(ri)". -/
def RuleMatches (U : GTerm C → Prop) (Φ : List (GAtom C)) (σ : GSubst C) : Rule C → Prop
  | .uncond _ => True
  | .cond c _ => MatchV B U Φ σ c
  | .forallR _ ps r => (∀ p ∈ ps, MatchV B U Φ σ p) ∧ RuleMatches U Φ σ r

/-- §4.2.3 Definition (Conflict set): "the set ... of all the different instances of the rules in
RS that match the state of the fact base". Values of rule variables range over `U`. -/
def InCS (U : GTerm C → Prop) (RS : List (RuleEntry C)) (Φ : List (GAtom C)) (ri : RI C) : Prop :=
  ∃ e, RS[ri.1]? = some e ∧ ri.2.length = e.rule.cv.length ∧ (∀ g ∈ ri.2, U g) ∧
    RuleMatches B U Φ (bindList e.rule.cv ri.2) e.rule

/-- Every ground term (the specification's range of substitutions). -/
def univ : GTerm C → Prop := fun _ => True

/-- Constants occurring in a ground term. -/
def GTerm.consts : GTerm C → List C
  | .const c => [c]
  | .list ts => constsL ts
where
  /-- Constants of a list of ground terms. -/
  constsL : List (GTerm C) → List C
    | [] => []
    | t :: ts => GTerm.consts t ++ constsL ts

/-- Constants occurring in a ground atomic formula (in any position). -/
def GAtom.consts : GAtom C → List C
  | .atom p args => p :: GTerm.consts.constsL args
  | .external p args => p :: GTerm.consts.constsL args
  | .equal a b => a.consts ++ b.consts
  | .member a b => a.consts ++ b.consts
  | .subclass a b => a.consts ++ b.consts
  | .frame o s => o.consts ++ (s.map fun kv => kv.1.consts ++ kv.2.consts).flatten

/-- Constants occurring in a set of facts. -/
def factsConsts (Φ : List (GAtom C)) : List C := (Φ.map GAtom.consts).flatten

/-- §4.2.3 Definition (Action instance): σ = substitution(ri) is extended to the action variables:
"if ... (v[i] New()), then σ(v[i]) = c[new], where c[new] is a constant of type rif:IRI that does
not occur in any of the ground atomic formulas in w"; "if v[i] is assigned the value of a frame's
slot ... (v[i] o[s->v[i]]), then σ(v[i]) is a ground term such that the substitution σ matches the
frame formula o[s->v[i]] to w". The action instance is the sequence of ground atomic actions
obtained from the (expanded, §4.2.2) actions with the extended substitution. `isIri` identifies
the constants of type rif:IRI (PARAMETER). Action variables shadow rule variables of the same
name. When no value exists for a frame binding, no action instance exists ("RIF-PRD does not
specify semantics for [this] case"). -/
def ActionInst (isIri : C → Bool) (Φ : List (GAtom C)) (σ : GSubst C) (blk : ActionBlock C)
    (acts : List (GAction C)) : Prop :=
  ∃ σ' : GSubst C,
    (∀ x, x ∉ blk.decls.map Prod.fst → σ' x = σ x) ∧
    (∀ d ∈ blk.decls, match d.2 with
      | .new => ∃ c, σ' d.1 = some (.const c) ∧ isIri c = true ∧ c ∉ factsConsts Φ
      | .frame o s => MatchV B univ Φ σ' (.atomic (.frame o s))) ∧
    instActions B σ' (expandAll blk.actions) = some acts

/-- The action instance of a rule instance of RS. -/
def RIActions (isIri : C → Bool) (RS : List (RuleEntry C)) (Φ : List (GAtom C)) (ri : RI C)
    (acts : List (GAction C)) : Prop :=
  ∃ e, RS[ri.1]? = some e ∧ ActionInst B isIri Φ (bindList e.rule.cv ri.2) e.rule.block acts

/-- §4.2.3 "actions(ori) denotes the sequence of ground atomic actions that is the concatenation,
preserving the order in ori, of the action instances associated to the rule instances in ori". -/
inductive ActionsOf (actInst : RI C → List (GAction C) → Prop) : List (RI C) → List (GAction C) → Prop
  | nil : ActionsOf actInst [] []
  | cons {ri rest a as} : actInst ri a → ActionsOf actInst rest as →
      ActionsOf actInst (ri :: rest) (a ++ as)

end Instances

/-! ### 4.2.3 System states -/

/-- §4.2.3 Definition (Production rule system state): a state of the fact base `facts(s)` and the
ordered set `picked(s)` (empty for transitional states, and not yet set for the current state). -/
structure Entry (C : Type) where
  facts : List (GAtom C)
  picked : List (RI C)

/-- A system state together with its history: the head is the current state, the tail lists
previous(s), previous(previous(s)), ... down to the initial state ("previous(s) = NIL"). -/
abbrev Hist (C : Type) := List (Entry C)

section History
variable {C : Type} [DecidableEq C]

/-- facts of the current system state. -/
def Hist.cur : Hist C → List (GAtom C)
  | [] => []
  | e :: _ => e.facts

/-- §4.2.5 recency: "if previous(s) = NIL, then recency(ri, s) = 1; else if ri ∈
conflictSet(RS, previous(s)), then recency(ri, s) = 1 + recency(ri, previous(s)); else,
recency(ri, s) = 1". `inCS` decides membership in the conflict set of a fact base. -/
def recency (inCS : List (GAtom C) → RI C → Bool) (ri : RI C) : Hist C → Nat
  | [] => 1
  | _ :: t => match t with
    | [] => 1
    | p :: _ => if inCS p.facts ri then 1 + recency inCS ri t else 1

/-- §4.2.5 lastPicked: "if previous(s) = NIL, then lastPicked(ri, s) = 1; else if ri ∈
picked(previous(s)), then lastPicked(ri, s) = 1; else, lastPicked(ri, s) = 1 + lastPicked(ri,
previous(s))". -/
def lastPicked (ri : RI C) : Hist C → Nat
  | [] => 1
  | _ :: t => match t with
    | [] => 1
    | p :: _ => if ri ∈ p.picked then 1 else 1 + lastPicked ri t

/-- §4.2.5 Refraction rule: "if ri ∈ cs and lastPicked(ri, s) < recency(ri, s), then cs = cs - ri". -/
def refracted (inCS : List (GAtom C) → RI C → Bool) (h : Hist C) (ri : RI C) : Prop :=
  lastPicked ri h < recency inCS ri h

/-- §4.2.5 step 2: the conflict set after refraction. -/
def InR1 (inCS : List (GAtom C) → RI C → Bool) (h : Hist C) (ri : RI C) : Prop :=
  inCS h.cur ri = true ∧ ¬ refracted inCS h ri

/-- §4.2.5 step 3, Priority rule: "if ri ∈ cs and ri' ∈ cs and priority(ri) < priority(ri'), then
cs = cs - ri". -/
def InR2 (inCS : List (GAtom C) → RI C → Bool) (prio : RI C → Int) (h : Hist C) (ri : RI C) : Prop :=
  InR1 inCS h ri ∧ ∀ ri', InR1 inCS h ri' → prio ri' ≤ prio ri

/-- §4.2.5 step 4, Recency rule: "if ri ∈ cs and ri' ∈ cs and recency(ri, s) > recency(ri', s), then
cs = cs - ri". -/
def InR3 (inCS : List (GAtom C) → RI C → Bool) (prio : RI C → Int) (h : Hist C) (ri : RI C) : Prop :=
  InR2 inCS prio h ri ∧ ∀ ri', InR2 inCS prio h ri' → recency inCS ri h ≤ recency inCS ri' h

/-- §4.2.5 rif:forwardChaining: picked(s) is a single remaining instance; step 5, Tie-break rule:
"if ri ∈ cs, then cs = {ri}. RIF-PRD does not specify the tie-break rule more precisely", so any
remaining instance may be picked. -/
def FCStrategy (inCS : List (GAtom C) → RI C → Bool) (prio : RI C → Int) (h : Hist C)
    (pk : List (RI C)) : Prop :=
  ∃ ri, pk = [ri] ∧ InR3 inCS prio h ri

/-- §4.2.6 "For the conflict resolution strategy identified by the RIF-PRD keyword
rif:forwardChaining, a system state, s, is final given a rule set, RS if and only if the remaining
conflict set is empty after application of the refraction rule to all the rule instances in
conflictSet(RS, s)." -/
def FCFinal (inCS : List (GAtom C) → RI C → Bool) (h : Hist C) : Prop :=
  ¬ ∃ ri, InR1 inCS h ri

/-- §4.2.6 the default halting test for an arbitrary strategy: "a system state is final ... if
there is no rule instance available for firing after application of the conflict resolution
strategy". -/
def DefaultHalt (strategy : Hist C → List (RI C) → Prop) (h : Hist C) : Prop :=
  ¬ ∃ pk, pk ≠ [] ∧ strategy h pk

end History

/-! ### 4.2.4 The production rule system -/

section PRS
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- The new history after firing: the transitional states (picked = ∅) and the new cycle state
are pushed on top of the old cycle state, which records picked(s). -/
def pushStates (Φ : List (GAtom C)) (pk : List (RI C)) (rest : Hist C)
    (sts : List (List (GAtom C))) : Hist C :=
  (sts.reverse.map fun s => (⟨s, []⟩ : Entry C)) ++ ⟨Φ, pk⟩ :: rest

/-- §4.2.4 Definition (RIF-PRD Production Rule System), transition relation →[[PRS]]:
"(s, a, s') ∈ →[[PRS]] if and only if ... (facts(s), a, facts(s')) ∈ →*[[RIF-PRD]] ... and
a = actions(picked(s))", with picked(s) chosen by the conflict resolution strategy (`strategy`)
in a non-final state (`halt` is the halting test). The intermediate states of →* are recorded as
the transitional states of §4.2.3. -/
inductive PRSStep (strategy : Hist C → List (RI C) → Prop) (halt : Hist C → Prop)
    (actInst : List (GAtom C) → RI C → List (GAction C) → Prop) :
    Hist C → List (GAction C) → Hist C → Prop
  | step {Φ : List (GAtom C)} {rest : Hist C} {pk acts sts} :
      ¬ halt (⟨Φ, []⟩ :: rest) → strategy (⟨Φ, []⟩ :: rest) pk →
      ActionsOf (actInst Φ) pk acts → RunTrace B Φ acts sts →
      PRSStep strategy halt actInst (⟨Φ, []⟩ :: rest) acts (pushStates Φ pk rest sts)

/-- Reflexive-transitive closure →*[[PRS]]. -/
inductive Reach (step : Hist C → List (GAction C) → Hist C → Prop) : Hist C → Hist C → Prop
  | refl {h} : Reach step h h
  | tail {h h' h'' a} : Reach step h h' → step h' a h'' → Reach step h h''

/-- §4.2.4 "Eval(RS, LS, H, w) →[[PRS]] s ∈ S, such that facts(s) = w and previous(s) = NIL". -/
def Hist.initial (w : List (GAtom C)) : Hist C := [⟨w, []⟩]

/-- The relational conflict-set membership used by the specification (classically decided). -/
noncomputable def relCS (U : GTerm C → Prop) (RS : List (RuleEntry C)) :
    List (GAtom C) → RI C → Bool :=
  fun Φ ri => @decide (InCS B U RS Φ ri) (Classical.propDecidable _)

/-- priority(ri). -/
def RuleEntry.prioOf (RS : List (RuleEntry C)) (ri : RI C) : Int :=
  match RS[ri.1]? with
  | some e => e.priority
  | none => 0

/-- The RIF-PRD production rule system for rule set RS with rif:forwardChaining and its
halting test, rule-variable values in `U`. -/
def FCStep (U : GTerm C → Prop) (isIri : C → Bool) (RS : List (RuleEntry C)) :
    Hist C → List (GAction C) → Hist C → Prop :=
  PRSStep B (FCStrategy (relCS B U RS) (RuleEntry.prioOf RS)) (FCFinal (relCS B U RS))
    (fun Φ ri acts => RIActions B isIri RS Φ ri acts)

/-- §7.1 F[R,w,c,h]: the sets of facts of the final states reachable from w (forwardChaining,
default halting test, `U` = all ground terms for the specification). -/
def FinalFacts (U : GTerm C → Prop) (isIri : C → Bool) (RS : List (RuleEntry C))
    (w : List (GAtom C)) (w' : List (GAtom C)) : Prop :=
  ∃ h, Reach (FCStep B U isIri RS) (Hist.initial w) h ∧ FCFinal (relCS B U RS) h ∧ h.cur = w'

end PRS

/-! ### The executable interpreter -/

/-- PARAMETERS of the interpreter: built-ins, the finite candidate list `L` for values of rule
variables, existential variables and frame-slot action variables, a fresh-constant generator for
`New()` (with its two properties), and the tie-break rule (which must return a member). -/
structure Exec (C : Type) where
  B : Builtins C
  L : List (GTerm C)
  isIri : C → Bool
  fresh : List C → C
  fresh_not_mem : ∀ l, fresh l ∉ l
  fresh_iri : ∀ l, isIri (fresh l) = true
  tieBreak : List (RI C) → Option (RI C)
  tieBreak_mem : ∀ l ri, tieBreak l = some ri → ri ∈ l

section Interp
variable {C : Type} [DecidableEq C] (X : Exec C)

/-- All lists of length n over L. -/
def tuples {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => L.flatMap fun g => (tuples L n).map (g :: ·)

theorem mem_tuples {α : Type} (L : List α) : ∀ (n : Nat) (vs : List α),
    vs ∈ tuples L n ↔ vs.length = n ∧ ∀ g ∈ vs, g ∈ L
  | 0, vs => by cases vs <;> simp [tuples]
  | n + 1, [] => by simp [tuples]
  | n + 1, v :: vs => by
      simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨g, hg, vs', hvs', rfl, rfl⟩
        exact ⟨((mem_tuples L n vs').1 hvs').1, hg, ((mem_tuples L n vs').1 hvs').2⟩
      · rintro ⟨hl, hv, hvs⟩
        exact ⟨v, hv, vs, (mem_tuples L n vs).2 ⟨hl, hvs⟩, rfl, rfl⟩

/-- Executable `MatchV`. -/
def matchVB (Φ : List (GAtom C)) (σ : GSubst C) (ψ : Formula C) : Bool :=
  ψ.vars.all (fun x => (σ x).isSome) && matchB X.B X.L Φ σ ψ

/-- Executable `RuleMatches`. -/
def ruleMatchesB (Φ : List (GAtom C)) (σ : GSubst C) : Rule C → Bool
  | .uncond _ => true
  | .cond c _ => matchVB X Φ σ c
  | .forallR _ ps r => ps.all (matchVB X Φ σ) && ruleMatchesB Φ σ r

/-- Conflict set of the rules from index `i` on. -/
def csAux (Φ : List (GAtom C)) : Nat → List (RuleEntry C) → List (RI C)
  | _, [] => []
  | i, e :: es => ((tuples X.L e.rule.cv.length).filter
      (fun vals => ruleMatchesB X Φ (bindList e.rule.cv vals) e.rule)).map (fun vals => (i, vals))
      ++ csAux Φ (i + 1) es

/-- Executable conflict set. -/
def conflictSetE (RS : List (RuleEntry C)) (Φ : List (GAtom C)) : List (RI C) := csAux X Φ 0 RS

/-- Executable conflict-set membership. -/
def inCSE (RS : List (RuleEntry C)) (Φ : List (GAtom C)) (ri : RI C) : Bool :=
  decide (ri ∈ conflictSetE X RS Φ)

/-- Executable §4.2.5 steps 1–2: the conflict set after the refraction rule. -/
def fcR1 (RS : List (RuleEntry C)) (h : Hist C) : List (RI C) :=
  (conflictSetE X RS h.cur).filter
    (fun ri => !decide (lastPicked ri h < recency (inCSE X RS) ri h))

/-- Executable §4.2.5 step 3: the priority rule. -/
def fcR2 (RS : List (RuleEntry C)) (h : Hist C) : List (RI C) :=
  (fcR1 X RS h).filter (fun ri => (fcR1 X RS h).all fun ri' =>
    decide (RuleEntry.prioOf RS ri' ≤ RuleEntry.prioOf RS ri))

/-- Executable rif:forwardChaining (§4.2.5 step 4, the recency rule): the remaining candidates,
from which the tie-break rule picks one. -/
def fcCandidates (RS : List (RuleEntry C)) (h : Hist C) : List (RI C) :=
  (fcR2 X RS h).filter (fun ri => (fcR2 X RS h).all fun ri' =>
    decide (recency (inCSE X RS) ri h ≤ recency (inCSE X RS) ri' h))

/-- One pass over the pending action variable declarations: bind those whose binding depends only
on bound variables; `none` if a frame binding has no value in `L` (unspecified case). -/
def bindPass (Φ : List (GAtom C)) : List C → GSubst C → List (Var × Binding C) →
    Option (List C × GSubst C × List (Var × Binding C))
  | used, σ, [] => some (used, σ, [])
  | used, σ, (v, .new) :: ds =>
      let c := X.fresh used
      bindPass Φ (c :: used) (σ.update v (.const c)) ds
  | used, σ, (v, .frame o s) :: ds =>
      if ((Binding.frame o s).vars.filter (· ≠ v)).all (fun x => (σ x).isSome) then
        match X.L.find? (fun g => matchB X.B X.L Φ (σ.update v g) (.atomic (.frame o s))) with
        | some g => bindPass Φ used (σ.update v g) ds
        | none => none
      else match bindPass Φ used σ ds with
        | some (u, σ', rest) => some (u, σ', (v, .frame o s) :: rest)
        | none => none

/-- Repeated passes (fuel = number of declarations + 1). -/
def bindAll (Φ : List (GAtom C)) : Nat → List C → GSubst C → List (Var × Binding C) →
    Option (GSubst C)
  | _, _, σ, [] => some σ
  | 0, _, _, _ :: _ => none
  | k + 1, used, σ, ds => match bindPass X Φ used σ ds with
      | some (u, σ', rest) => bindAll Φ k u σ' rest
      | none => none

/-- Final check of the action-variable conditions of §4.2.3 on the computed substitution. -/
def declsOK (Φ : List (GAtom C)) (σ : GSubst C) (ds : List (Var × Binding C)) : Bool :=
  ds.all fun d => match d.2 with
    | .new => match σ d.1 with
        | some (.const c) => X.isIri c && !decide (c ∈ factsConsts Φ)
        | _ => false
    | .frame o s => matchVB X Φ σ (.atomic (.frame o s))

/-- Executable action instance. -/
def actionInstE (Φ : List (GAtom C)) (σ : GSubst C) (blk : ActionBlock C) :
    Option (List (GAction C)) :=
  match bindAll X Φ (blk.decls.length + 1) (factsConsts Φ) σ blk.decls with
  | some σ' => if declsOK X Φ σ' blk.decls then instActions X.B σ' (expandAll blk.actions) else none
  | none => none

/-- Result of one interpreter step. -/
inductive StepRes (C : Type) where
  | final : StepRes C
  | stuck : StepRes C
  | next : RI C → List (GAction C) → Hist C → StepRes C

/-- One cycle of the production rule system under rif:forwardChaining: match, conflict
resolution, act (§1 "Match / Conflict resolution / Act"). -/
def stepE (RS : List (RuleEntry C)) : Hist C → StepRes C
  | [] => .stuck
  | e :: rest =>
    match X.tieBreak (fcCandidates X RS (e :: rest)) with
    | none => .final
    | some ri => match RS[ri.1]? with
      | none => .stuck
      | some r => match actionInstE X e.facts (bindList r.rule.cv ri.2) r.rule.block with
        | none => .stuck
        | some acts => if acts.isEmpty then .stuck else
            match runActions X.B e.facts acts with
            | none => .stuck
            | some sts => .next ri acts (pushStates e.facts [ri] rest sts)

/-- Outcome of a run. -/
inductive Outcome (C : Type) where
  | final : Hist C → Outcome C
  | stuck : Hist C → Outcome C
  | outOfFuel : Hist C → Outcome C

/-- Run the production rule system for at most `fuel` cycles (fuel is a modelling device: the
specification allows non-terminating runs, §4.2.4 "zero, one or more final states"). -/
def runE (RS : List (RuleEntry C)) : Nat → Hist C → Outcome C
  | 0, h => .outOfFuel h
  | k + 1, h => match stepE X RS h with
    | .final => .final h
    | .stuck => .stuck h
    | .next _ _ h' => runE RS k h'

/-- Facts of the outcome's last state. -/
def Outcome.facts : Outcome C → List (GAtom C)
  | .final h => h.cur
  | .stuck h => h.cur
  | .outOfFuel h => h.cur

/-- Is the outcome a final state? -/
def Outcome.isFinal : Outcome C → Bool
  | .final _ => true
  | _ => false

/-- Convenience: run from an initial fact base. -/
def evalE (RS : List (RuleEntry C)) (fuel : Nat) (w : List (GAtom C)) : Outcome C :=
  runE X RS fuel (Hist.initial w)

end Interp

end Owl2Verify.SemWeb.Full.RifPrd
