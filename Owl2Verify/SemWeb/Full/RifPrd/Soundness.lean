import Owl2Verify.SemWeb.Full.RifPrd.Rules

/-!
# RIF-PRD Part 5: the interpreter implements the production rule system

Main results (all relative to the candidate domain `U = (· ∈ X.L)`):
* `mem_conflictSetE`: the executable conflict set is the conflict set of §4.2.3;
* `mem_fcCandidates`: the executable conflict resolution computes the instances that survive the
  refraction, priority and recency rules of §4.2.5;
* `stepE_sound`: every interpreter step is a transition →[[PRS]] of §4.2.4;
* `stepE_final`: the interpreter stops (`final`) exactly in states that are final by §4.2.6;
* `runE_sound`: a terminated run ends in a final state reachable by →*[[PRS]], so its facts are in
  F[R,w,c,h] of §7.1.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Sound
variable {C : Type} [DecidableEq C] (X : Exec C)

theorem matchVB_iff {Φ : List (GAtom C)} (hok : ExecOK Φ) (σ : GSubst C) (ψ : Formula C) :
    matchVB X Φ σ ψ = true ↔ MatchV X.B (· ∈ X.L) Φ σ ψ := by
  simp only [matchVB, MatchV, Bool.and_eq_true, List.all_eq_true, matchB_iff X.B X.L Φ hok]

theorem ruleMatchesB_iff {Φ : List (GAtom C)} (hok : ExecOK Φ) (σ : GSubst C) :
    ∀ r : Rule C, ruleMatchesB X Φ σ r = true ↔ RuleMatches X.B (· ∈ X.L) Φ σ r
  | .uncond _ => by simp [ruleMatchesB, RuleMatches]
  | .cond c _ => by simp only [ruleMatchesB, RuleMatches, matchVB_iff X hok]
  | .forallR _ ps r => by
      simp only [ruleMatchesB, RuleMatches, Bool.and_eq_true, List.all_eq_true,
        matchVB_iff X hok, ruleMatchesB_iff hok σ r]

theorem mem_csAux {Φ : List (GAtom C)} (hok : ExecOK Φ) :
    ∀ (es : List (RuleEntry C)) (i : Nat) (ri : RI C),
      ri ∈ csAux X Φ i es ↔ i ≤ ri.1 ∧ ∃ e, es[ri.1 - i]? = some e ∧
        ri.2.length = e.rule.cv.length ∧ (∀ g ∈ ri.2, g ∈ X.L) ∧
        RuleMatches X.B (· ∈ X.L) Φ (bindList e.rule.cv ri.2) e.rule
  | [], i, ri => by simp [csAux]
  | e :: es, i, ⟨j, vals⟩ => by
      simp only [csAux, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq,
        mem_tuples, ruleMatchesB_iff X hok, mem_csAux hok es (i + 1) ⟨j, vals⟩]
      constructor
      · rintro (⟨vals', ⟨⟨hl, hL⟩, hm⟩, rfl, rfl⟩ | ⟨hij, e', he', hrest⟩)
        · exact ⟨Nat.le_refl _, e, by simp, hl, hL, hm⟩
        · refine ⟨by omega, e', ?_, hrest⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          rw [this]; simpa using he'
      · rintro ⟨hij, e', he', hrest⟩
        by_cases hji : j = i
        · subst hji
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he'
          subst he'
          exact Or.inl ⟨vals, ⟨⟨hrest.1, hrest.2.1⟩, hrest.2.2⟩, rfl, rfl⟩
        · refine Or.inr ⟨by omega, e', ?_, hrest⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          rw [this] at he'; simpa using he'

/-- The executable conflict set is the conflict set of §4.2.3 (values in `L`). -/
theorem mem_conflictSetE {Φ : List (GAtom C)} (hok : ExecOK Φ) (RS : List (RuleEntry C))
    (ri : RI C) : ri ∈ conflictSetE X RS Φ ↔ InCS X.B (· ∈ X.L) RS Φ ri := by
  simp only [conflictSetE, mem_csAux X hok, Nat.zero_le, true_and, Nat.sub_zero, InCS]

theorem inCSE_eq {Φ : List (GAtom C)} (hok : ExecOK Φ) (RS : List (RuleEntry C)) (ri : RI C) :
    inCSE X RS Φ ri = relCS X.B (· ∈ X.L) RS Φ ri := by
  have h := mem_conflictSetE X hok RS ri
  simp only [inCSE, relCS]
  by_cases hm : ri ∈ conflictSetE X RS Φ
  · rw [decide_eq_true hm]; exact (@decide_eq_true _ (Classical.propDecidable _) (h.1 hm)).symm
  · rw [decide_eq_false hm]
    exact (@decide_eq_false _ (Classical.propDecidable _) (fun h' => hm (h.2 h'))).symm

/-! #### Congruence of the history functions -/

theorem recency_congr (f g : List (GAtom C) → RI C → Bool) (ri : RI C) :
    ∀ h : Hist C, (∀ e ∈ h, f e.facts ri = g e.facts ri) → recency f ri h = recency g ri h
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: p :: t', hfg => by
      have ih := recency_congr f g ri (p :: t') (fun e he => hfg e (List.mem_cons_of_mem _ he))
      have hp := hfg p (by simp)
      show (if f p.facts ri then 1 + recency f ri (p :: t') else 1) =
        (if g p.facts ri then 1 + recency g ri (p :: t') else 1)
      rw [hp, ih]

theorem InR1_congr (f g : List (GAtom C) → RI C → Bool) (h : Hist C) (hne : h ≠ [])
    (hfg : ∀ e ∈ h, ∀ ri, f e.facts ri = g e.facts ri) (ri : RI C) :
    InR1 f h ri ↔ InR1 g h ri := by
  have hcur : f h.cur ri = g h.cur ri := by
    match h, hfg with
    | [], _ => exact absurd rfl hne
    | e :: _, hfg => exact hfg e (by simp) ri
  simp only [InR1, refracted, hcur, recency_congr f g ri h (fun e he => hfg e he ri)]

theorem InR2_congr (f g : List (GAtom C) → RI C → Bool) (prio : RI C → Int) (h : Hist C)
    (hne : h ≠ []) (hfg : ∀ e ∈ h, ∀ ri, f e.facts ri = g e.facts ri) (ri : RI C) :
    InR2 f prio h ri ↔ InR2 g prio h ri := by
  simp only [InR2, InR1_congr f g h hne hfg]

theorem InR3_congr (f g : List (GAtom C) → RI C → Bool) (prio : RI C → Int) (h : Hist C)
    (hne : h ≠ []) (hfg : ∀ e ∈ h, ∀ ri, f e.facts ri = g e.facts ri) (ri : RI C) :
    InR3 f prio h ri ↔ InR3 g prio h ri := by
  simp only [InR3, InR2_congr f g prio h hne hfg,
    recency_congr f g _ h (fun e he => hfg e he _)]

/-! #### Conflict resolution -/

theorem mem_fcR1 (RS : List (RuleEntry C)) (h : Hist C) (ri : RI C) :
    ri ∈ fcR1 X RS h ↔ InR1 (inCSE X RS) h ri := by
  simp [fcR1, InR1, refracted, inCSE]

theorem mem_fcR2 (RS : List (RuleEntry C)) (h : Hist C) (ri : RI C) :
    ri ∈ fcR2 X RS h ↔ InR2 (inCSE X RS) (RuleEntry.prioOf RS) h ri := by
  rw [fcR2, List.mem_filter, mem_fcR1, InR2, List.all_eq_true]
  simp only [decide_eq_true_eq, mem_fcR1]

/-- The executable conflict resolution keeps exactly the instances that survive §4.2.5 steps 1–4. -/
theorem mem_fcCandidates (RS : List (RuleEntry C)) (h : Hist C) (ri : RI C) :
    ri ∈ fcCandidates X RS h ↔ InR3 (inCSE X RS) (RuleEntry.prioOf RS) h ri := by
  rw [fcCandidates, List.mem_filter, mem_fcR2, InR3, List.all_eq_true]
  simp only [decide_eq_true_eq, mem_fcR2]

theorem exists_max {α : Type} (f : α → Int) : ∀ l : List α, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Int.le_refl _⟩
  | a :: b :: l, _ => by
      obtain ⟨x, hx, hmax⟩ := exists_max f (b :: l) (by simp)
      by_cases hax : f x ≤ f a
      · refine ⟨a, by simp, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Int.le_refl _
        · exact Int.le_trans (hmax y (by simpa using hy)) hax
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Int.le_of_lt (Int.lt_of_not_ge hax)
        · exact hmax y (by simpa using hy)

theorem exists_min {α : Type} (f : α → Nat) : ∀ l : List α, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
  | a :: b :: l, _ => by
      obtain ⟨x, hx, hmin⟩ := exists_min f (b :: l) (by simp)
      by_cases hax : f a ≤ f x
      · refine ⟨a, by simp, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hax (hmin y (by simpa using hy))
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hmin y (by simpa using hy)

/-- If some instance survives refraction, some instance survives all of §4.2.5 steps 1–4 (so the
halting test of §4.2.6 for rif:forwardChaining agrees with the default halting test). -/
theorem fcCandidates_ne_nil (RS : List (RuleEntry C)) (h : Hist C) (ri : RI C)
    (h1 : InR1 (inCSE X RS) h ri) : fcCandidates X RS h ≠ [] := by
  have hr1 : fcR1 X RS h ≠ [] := List.ne_nil_of_mem ((mem_fcR1 X RS h ri).2 h1)
  obtain ⟨x, hx, hmax⟩ := exists_max (RuleEntry.prioOf RS) _ hr1
  have hr2 : fcR2 X RS h ≠ [] := by
    refine List.ne_nil_of_mem (a := x) ?_
    rw [fcR2, List.mem_filter, List.all_eq_true]
    exact ⟨hx, fun y hy => decide_eq_true (hmax y hy)⟩
  obtain ⟨y, hy, hmin⟩ := exists_min (fun ri => recency (inCSE X RS) ri h) _ hr2
  refine List.ne_nil_of_mem (a := y) ?_
  rw [fcCandidates, List.mem_filter, List.all_eq_true]
  exact ⟨hy, fun z hz => decide_eq_true (hmin z hz)⟩

/-! #### Action instances -/

theorem update_other {σ : GSubst C} {v x : Var} {g : GTerm C} (h : x ≠ v) :
    σ.update v g x = σ x := by simp [GSubst.update, h]

theorem bindPass_frame (Φ : List (GAtom C)) : ∀ (ds : List (Var × Binding C)) (used : List C)
    (σ : GSubst C) (u : List C) (σ' : GSubst C) (rest : List (Var × Binding C)),
    bindPass X Φ used σ ds = some (u, σ', rest) →
      (∀ x, x ∉ ds.map Prod.fst → σ' x = σ x) ∧ (∀ d ∈ rest, d ∈ ds)
  | [], used, σ, u, σ', rest, h => by
      simp only [bindPass, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h; exact ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | (v, .new) :: ds, used, σ, u, σ', rest, h => by
      simp only [bindPass] at h
      obtain ⟨h1, h2⟩ := bindPass_frame Φ ds _ _ u σ' rest h
      refine ⟨fun x hx => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [h1 x hx.2, update_other hx.1]
  | (v, .frame o s) :: ds, used, σ, u, σ', rest, h => by
      simp only [bindPass] at h
      split at h
      · split at h
        · rename_i g _
          obtain ⟨h1, h2⟩ := bindPass_frame Φ ds _ _ u σ' rest h
          refine ⟨fun x hx => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          rw [h1 x hx.2, update_other hx.1]
        · cases h
      · split at h
        · rename_i u' σ'' rest' hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := bindPass_frame Φ ds _ _ _ _ _ hb
          refine ⟨fun x hx => ?_, fun d hd => ?_⟩
          · simp only [List.map_cons, List.mem_cons, not_or] at hx; exact h1 x hx.2
          · simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (h2 d hd)
        · cases h

theorem bindAll_frame (Φ : List (GAtom C)) : ∀ (k : Nat) (used : List C) (σ : GSubst C)
    (ds : List (Var × Binding C)) (σ' : GSubst C), bindAll X Φ k used σ ds = some σ' →
      ∀ x, x ∉ ds.map Prod.fst → σ' x = σ x
  | _, _, σ, [], σ', h => by
      simp only [bindAll, Option.some.injEq] at h; subst h; exact fun _ _ => rfl
  | 0, _, _, _ :: _, _, h => by simp [bindAll] at h
  | k + 1, used, σ, d :: ds, σ', h => by
      simp only [bindAll] at h
      split at h
      · rename_i u σ'' rest hb
        obtain ⟨h1, h2⟩ := bindPass_frame X Φ (d :: ds) used σ u σ'' rest hb
        have h3 := bindAll_frame Φ k u σ'' rest σ' h
        intro x hx
        rw [h3 x (fun hm => by
          obtain ⟨d', hd', hdx⟩ := List.mem_map.1 hm
          exact hx (List.mem_map.2 ⟨d', h2 d' hd', hdx⟩)), h1 x hx]
      · cases h

mutual
theorem Term.inst_some_vars : ∀ (t : Term C) (σ : GSubst C) (g : GTerm C),
    Term.inst X.B σ t = some g → ∀ x ∈ t.vars, (σ x).isSome = true
  | .const _, _, _, _, x, hx => by simp [Term.vars] at hx
  | .var y, σ, g, h, x, hx => by
      simp only [Term.vars, List.mem_singleton] at hx; subst hx
      simp only [Term.inst] at h; simp [h]
  | .list _, _, _, _, x, hx => by simp [Term.vars] at hx
  | .pos f args, σ, g, h, x, hx => by
      simp only [Term.inst] at h
      split at h
      · rename_i gs hgs; exact Term.instL_some_vars args σ gs hgs x hx
      · cases h
theorem Term.instL_some_vars : ∀ (ts : List (Term C)) (σ : GSubst C) (gs : List (GTerm C)),
    Term.instL X.B σ ts = some gs → ∀ x ∈ Term.varsL ts, (σ x).isSome = true
  | [], _, _, _, x, hx => by simp [Term.varsL] at hx
  | t :: ts, σ, gs, h, x, hx => by
      simp only [Term.instL] at h
      split at h
      · rename_i g gs' h1 h2
        simp only [Term.varsL, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Term.inst_some_vars t σ g h1 x hx
        · exact Term.instL_some_vars ts σ gs' h2 x hx
      · cases h
end

/-- Soundness of the executable action instance (§4.2.3 Definition (Action instance)). -/
theorem actionInstE_sound {Φ : List (GAtom C)} (hok : ExecOK Φ) (σ : GSubst C)
    (blk : ActionBlock C) (acts : List (GAction C))
    (h : actionInstE X Φ σ blk = some acts) : ActionInst X.B X.isIri Φ σ blk acts := by
  simp only [actionInstE] at h
  split at h
  · rename_i σ' hb
    split at h
    · rename_i hok'
      refine ⟨σ', bindAll_frame X Φ _ _ σ blk.decls σ' hb, fun d hd => ?_, h⟩
      simp only [declsOK, List.all_eq_true] at hok'
      have hd' := hok' d hd
      match hbd : d.2, hd' with
      | .new, hd' =>
          simp only [hbd] at hd'
          split at hd'
          · rename_i c hc
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd'
            exact ⟨c, hc, hd'.1, hd'.2⟩
          · cases hd'
      | .frame o s, hd' =>
          simp only [hbd] at hd'
          have := (matchVB_iff X hok σ' _).1 hd'
          exact ⟨this.1, by simpa [MatchesU] using this.2⟩
    · cases h
  · cases h

/-! #### One step -/

/-- Invariant of interpreter histories: every recorded fact set satisfies the hypotheses of the
executable matcher, the current fact set is a state of the fact base, and the current entry has no
picked instances yet. -/
structure HistOK (B : Builtins C) (h : Hist C) : Prop where
  execOK : ∀ e ∈ h, ExecOK e.facts
  state : IsState B h.cur
  head : ∃ Φ rest, h = ⟨Φ, []⟩ :: rest

theorem relCS_agree (RS : List (RuleEntry C)) (h : Hist C) (hok : ∀ e ∈ h, ExecOK e.facts) :
    ∀ e ∈ h, ∀ ri, inCSE X RS e.facts ri = relCS X.B (· ∈ X.L) RS e.facts ri :=
  fun e he ri => inCSE_eq X (hok e he) RS ri

/-- §4.2.4: an interpreter step is a transition of the RIF-PRD production rule system with the
rif:forwardChaining strategy and its halting test. -/
theorem stepE_sound (RS : List (RuleEntry C)) (h : Hist C) (hh : HistOK X.B h)
    (ri : RI C) (acts : List (GAction C)) (h' : Hist C)
    (hs : stepE X RS h = .next ri acts h') : FCStep X.B (· ∈ X.L) X.isIri RS h acts h' := by
  obtain ⟨Φ, rest, rfl⟩ := hh.head
  have hagree := relCS_agree X RS _ hh.execOK
  simp only [stepE] at hs
  split at hs
  · cases hs
  · rename_i ri' htb
    have hmem := X.tieBreak_mem _ _ htb
    have h3 : InR3 (relCS X.B (· ∈ X.L) RS) (RuleEntry.prioOf RS) (⟨Φ, []⟩ :: rest) ri' :=
      (InR3_congr _ _ _ _ (by simp) hagree ri').1 ((mem_fcCandidates X RS _ ri').1 hmem)
    split at hs
    · cases hs
    · rename_i e he
      split at hs
      · cases hs
      · rename_i acts' hai
        split at hs
        · cases hs
        · rename_i hne
          split at hs
          · cases hs
          · rename_i sts hrun
            simp only [StepRes.next.injEq] at hs
            obtain ⟨rfl, rfl, rfl⟩ := hs
            have hok0 : ExecOK Φ := hh.execOK ⟨Φ, []⟩ (by simp)
            refine PRSStep.step ?_ ⟨ri', rfl, h3⟩ ?_ ?_
            · intro hfin; exact hfin ⟨ri', h3.1.1⟩
            · have := ActionsOf.cons (actInst := fun ri acts => RIActions X.B X.isIri RS Φ ri acts)
                (rest := []) ⟨e, he, actionInstE_sound X hok0 _ _ _ hai⟩ ActionsOf.nil
              simpa using this
            · exact runActions_sound X.B hh.state (by simpa using hne) hrun

/-- §4.2.6: the interpreter reports `final` exactly when the state is final for rif:forwardChaining. -/
theorem stepE_final (RS : List (RuleEntry C)) (h : Hist C) (hh : HistOK X.B h)
    (htot : ∀ l, l ≠ [] → X.tieBreak l ≠ none) :
    stepE X RS h = .final ↔ FCFinal (relCS X.B (· ∈ X.L) RS) h := by
  obtain ⟨Φ, rest, rfl⟩ := hh.head
  have hagree := relCS_agree X RS _ hh.execOK
  constructor
  · intro hs ⟨ri, h1⟩
    have h1' := (InR1_congr _ _ _ (by simp) hagree ri).2 h1
    have hne := fcCandidates_ne_nil X RS _ ri h1'
    simp only [stepE] at hs
    split at hs
    · rename_i htb; exact htot _ hne htb
    · split at hs <;> (try split at hs) <;> (try split at hs) <;> (try split at hs) <;>
        (try split at hs) <;> cases hs
  · intro hfin
    simp only [stepE]
    split
    · rfl
    · rename_i ri htb
      have hmem := X.tieBreak_mem _ _ htb
      have h3 := (mem_fcCandidates X RS _ ri).1 hmem
      exact absurd ⟨ri, (InR1_congr _ _ _ (by simp) hagree ri).1 h3.1.1⟩ hfin

/-! #### Runs -/

theorem applyAction_execOK {Φ Φ' : List (GAtom C)} {α : GAction C} (hok : ExecOK Φ)
    (h : applyAction X.B Φ α = some Φ') : ExecOK Φ' := by
  have hsub : ∀ a ∈ Φ', a ∈ Φ ∨ a.harmless = true := by
    match α, h with
    | .assert φ, h =>
        simp only [applyAction] at h
        split at h
        · rename_i hφ
          simp only [Option.some.injEq] at h; subst h
          intro a ha; split at ha
          · exact Or.inl ha
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha
            · exact Or.inr hφ
            · exact Or.inl ha
        · cases h
    | .retract φ, h =>
        simp only [applyAction] at h; split at h
        · simp only [Option.some.injEq] at h; subst h; exact fun a ha => Or.inl (List.mem_filter.1 ha).1
        · cases h
    | .retractSlot (.const _) (.const _), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        exact fun a ha => Or.inl (List.mem_filter.1 ha).1
    | .retractObj (.const _), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        exact fun a ha => Or.inl (List.mem_filter.1 ha).1
    | .execute _ _, h =>
        simp only [applyAction] at h; split at h
        · simp only [Option.some.injEq] at h; subst h; exact fun a ha => Or.inl ha
        · cases h
    | .retractSlot (.list _) _, h => simp [applyAction] at h
    | .retractSlot (.const _) (.list _), h => simp [applyAction] at h
    | .retractObj (.list _), h => simp [applyAction] at h
  have hkeep : ∀ a b, GAtom.subclass a b ∈ Φ → GAtom.subclass a b ∈ Φ' := by
    intro a b hab
    match α, h with
    | .assert φ, h =>
        simp only [applyAction] at h; split at h
        · simp only [Option.some.injEq] at h; subst h; split
          · exact hab
          · exact List.mem_cons_of_mem _ hab
        · cases h
    | .retract φ, h =>
        simp only [applyAction] at h; split at h
        · rename_i hφ
          simp only [Option.some.injEq] at h; subst h
          refine List.mem_filter.2 ⟨hab, ?_⟩
          simp only [decide_eq_true_eq]; rintro rfl; simp [GAtom.structural] at hφ
        · cases h
    | .retractSlot (.const _) (.const _), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        exact List.mem_filter.2 ⟨hab, by simp [isSlotFact]⟩
    | .retractObj (.const _), h =>
        simp only [applyAction, Option.some.injEq] at h; subst h
        exact List.mem_filter.2 ⟨hab, by simp [isObjFact]⟩
    | .execute _ _, h =>
        simp only [applyAction] at h; split at h
        · simp only [Option.some.injEq] at h; subst h; exact hab
        · cases h
    | .retractSlot (.list _) _, h => simp [applyAction] at h
    | .retractSlot (.const _) (.list _), h => simp [applyAction] at h
    | .retractObj (.list _), h => simp [applyAction] at h
  constructor
  · intro o s hm
    rcases hsub _ hm with hm | hm
    · exact hok.noMulti o s hm
    · match s, hm with
      | [], _ => simp
      | [_], _ => simp
      | _ :: _ :: _, hm => simp [GAtom.harmless] at hm
  · intro a b c h1 h2
    rcases hsub _ h1 with h1 | h1
    · rcases hsub _ h2 with h2 | h2
      · exact hkeep _ _ (hok.subTrans a b c h1 h2)
      · simp [GAtom.harmless] at h2
    · simp [GAtom.harmless] at h1

theorem runActions_execOK : ∀ {Φ : List (GAtom C)} {as : List (GAction C)}
    {sts : List (List (GAtom C))}, ExecOK Φ → runActions X.B Φ as = some sts →
    ∀ s ∈ sts, ExecOK s
  | _, [], sts, _, h => by simp only [runActions, Option.some.injEq] at h; subst h; simp
  | Φ, α :: as, sts, hok, h => by
      simp only [runActions] at h
      split at h
      · rename_i Φ' hα
        have hok' := applyAction_execOK X hok hα
        cases hr : runActions X.B Φ' as with
        | none => rw [hr] at h; cases h
        | some sts' =>
            rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact hok'
            · exact runActions_execOK hok' hr s hs
      · cases h

theorem RunTrace.last_state {B : Builtins C} : ∀ {Φ : List (GAtom C)} {as sts},
    RunTrace B Φ as sts → ∃ s, sts.getLast? = some s ∧ IsState B s
  | _, _, _, .one ht => ⟨_, rfl, ht.2.1⟩
  | _, _, _, .cons _ ht' => by
      obtain ⟨s, hs, hst⟩ := RunTrace.last_state ht'
      refine ⟨s, ?_, hst⟩
      have := ht'.ne_nil
      rw [List.getLast?_cons]; simp [hs]

theorem stepE_histOK (RS : List (RuleEntry C)) (h : Hist C) (hh : HistOK X.B h)
    (ri : RI C) (acts : List (GAction C)) (h' : Hist C)
    (hs : stepE X RS h = .next ri acts h') : HistOK X.B h' := by
  obtain ⟨Φ, rest, rfl⟩ := hh.head
  simp only [stepE] at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i hne
          split at hs
          · cases hs
          · rename_i sts hrun
            simp only [StepRes.next.injEq] at hs
            obtain ⟨rfl, rfl, rfl⟩ := hs
            have hsts := runActions_execOK X (hh.execOK ⟨Φ, []⟩ (by simp)) hrun
            have htr := runActions_sound X.B hh.state (by simpa using hne) hrun
            · obtain ⟨s, hlast, hst⟩ := RunTrace.last_state htr
              have hhd : sts.reverse.head? = some s := by rw [List.head?_reverse]; exact hlast
              obtain ⟨t, hrev⟩ : ∃ t, sts.reverse = s :: t := by
                cases hr : sts.reverse with
                | nil => rw [hr] at hhd; cases hhd
                | cons x t => rw [hr] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
                              exact ⟨t, by rw [hhd]⟩
              refine ⟨fun e he => ?_, ?_, ?_⟩
              · simp only [pushStates, List.mem_append, List.mem_map, List.mem_reverse,
                  List.mem_cons] at he
                rcases he with ⟨st, hst', rfl⟩ | rfl | he
                · exact hsts st hst'
                · exact hh.execOK ⟨Φ, []⟩ (by simp)
                · exact hh.execOK _ (List.mem_cons_of_mem _ he)
              · simp only [pushStates, hrev, List.map_cons, List.cons_append, Hist.cur]
                exact hst
              · exact ⟨s, _, by simp only [pushStates, hrev, List.map_cons, List.cons_append]; rfl⟩

/-- A terminated interpreter run ends in a final state of the RIF-PRD production rule system that
is reachable by →*[[PRS]] (rif:forwardChaining, default halting test, values in `L`). -/
theorem runE_sound (RS : List (RuleEntry C)) (htot : ∀ l, l ≠ [] → X.tieBreak l ≠ none) :
    ∀ (n : Nat) (h h' : Hist C), HistOK X.B h → runE X RS n h = .final h' →
      Reach (FCStep X.B (· ∈ X.L) X.isIri RS) h h' ∧ FCFinal (relCS X.B (· ∈ X.L) RS) h'
  | 0, _, _, _, hr => by simp [runE] at hr
  | n + 1, h, h', hh, hr => by
      simp only [runE] at hr
      split at hr
      · rename_i hs
        simp only [Outcome.final.injEq] at hr; subst hr
        exact ⟨Reach.refl, (stepE_final X RS h hh htot).1 hs⟩
      · cases hr
      · rename_i ri acts h'' hs
        have hstep := stepE_sound X RS h hh ri acts h'' hs
        obtain ⟨hreach, hfin⟩ := runE_sound RS htot n h'' h' (stepE_histOK X RS h hh ri acts h'' hs) hr
        refine ⟨?_, hfin⟩
        clear hfin hr
        induction hreach with
        | refl => exact Reach.tail Reach.refl hstep
        | tail _ hst ih => exact Reach.tail ih hst

/-- Corollary: the facts of a terminated run from an initial state w are in F[R,w,c,h] (§7.1),
relativised to the candidate domain. -/
theorem evalE_sound (RS : List (RuleEntry C)) (htot : ∀ l, l ≠ [] → X.tieBreak l ≠ none)
    (w : List (GAtom C)) (hw : ExecOK w) (hs : IsState X.B w) (n : Nat) (h' : Hist C)
    (hr : evalE X RS n w = .final h') : FinalFacts X.B (· ∈ X.L) X.isIri RS w h'.cur := by
  have hh : HistOK X.B (Hist.initial w) :=
    ⟨fun e he => by simp [Hist.initial] at he; subst he; exact hw, hs, ⟨w, [], rfl⟩⟩
  obtain ⟨h1, h2⟩ := runE_sound X RS htot n _ h' hh hr
  exact ⟨h', h1, h2, rfl⟩

end Sound

end Owl2Verify.SemWeb.Full.RifPrd
