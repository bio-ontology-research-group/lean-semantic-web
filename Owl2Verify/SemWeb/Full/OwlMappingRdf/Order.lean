/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.Order  -- part 4 of 6 (added in the completion pass).

  Section 3 without a fixed match order. The Mapping fixes the order of the PHASES of the
  reverse mapping but, inside a phase, only says that patterns are matched, that "each time
  ... is matched, the matched triples are removed from G", and that the phase is "repeated until
  no further matches are possible" (3.2.2), "until no triple pattern can be matched to G"
  (3.2.4); 3.2.5 and Table 18 likewise. Section 3: "An OWL 2 tool MAY implement these steps in
  any way it chooses; however, the results MUST be structurally equivalent to the ones defined".

  `PhaseOut all s r`: starting from state `s`, repeatedly applying ANY single step listed by
  `all` (every row, every candidate, every match: `annStepAll`, `exprAll`, `annotatedAll`,
  `plainAll`, `t18All` from `Reverse`) until none applies can end in `r` (or fail with the error
  of a step, e.g. a 3.2.1 typing conflict). No fuel: this is the text's "repeat until".

  `ParseRel P skip G O`: O is one of the ontologies the text allows for G.

  Proved here:
  * `loop_sound`: the deterministic executable loop computes one of the outcomes of the phase;
  * `parseWith_sound`: the deterministic parser `parseWith` computes one of the ontologies of
    `ParseRel` (so every round-trip check of `Checks` is also a statement about `ParseRel`);
  * `phaseAll_sound`, `parseAll_sound`: the exhaustive enumerator `parseAllWith` (all orders,
    with fuel; for small graphs only) lists only ontologies of `ParseRel`.
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Reverse

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf

/-! ## One phase, any order -/

/-- The possible outcomes of a "repeat until no match" phase whose single steps are `all s`. -/
inductive PhaseOut (all : St → List (Except PErr St)) : St → Except PErr St → Prop
  /-- No pattern matches: the phase ends. -/
  | done (s : St) : all s = [] → PhaseOut all s (.ok s)
  /-- A match violates a MUST of the text (3.2.1): parsing fails. -/
  | fail (s : St) (e : PErr) : .error e ∈ all s → PhaseOut all s (.error e)
  /-- One match is applied (its triples removed), and the phase goes on. -/
  | step (s s' : St) (r : Except PErr St) : .ok s' ∈ all s → PhaseOut all s' r → PhaseOut all s r

theorem head?_mem' {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons b bs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

theorem head?_none' {α : Type} {l : List α} (h : l.head? = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons b bs => simp at h

/-- The deterministic loop (first match each time) ends in one of the outcomes of the phase,
unless it runs out of fuel. -/
theorem loop_sound (all : St → List (Except PErr St)) (ph : Nat) :
    ∀ (f : Nat) (s : St) (r : Except PErr St),
      loop ph (fun s => (all s).head?) f s = r → (∀ k, r ≠ .error (.fuel k)) → PhaseOut all s r := by
  intro f
  induction f with
  | zero =>
    intro s r h hf
    simp only [loop] at h
    split at h
    · rename_i hn
      subst h
      exact .done s (head?_none' hn)
    · subst h
      exact absurd rfl (hf ph)
  | succ f ih =>
    intro s r h hf
    simp only [loop] at h
    split at h
    · rename_i hn
      subst h
      exact .done s (head?_none' hn)
    · rename_i s' hs
      exact .step s s' r (head?_mem' hs) (ih s' r h hf)
    · rename_i e hs
      subst h
      exact .fail s e (head?_mem' hs)

/-! ## The whole of Section 3, any order -/

/-- `O` is an ontology that Section 3 allows for `G`: the prelude (`prelude`: 3.1.1, Tables 4-9,
fixed by the text), then the phases 3.2.2 (Table 10), 3.2.4 (Tables 11-15), 3.2.5 (Table 17
first, then Table 16, then the annotation assertions, then Table 18) in the text's order, each
with any choice of matches, and "At the end of this process, the graph G MUST be empty".
`skip` as in `runWith` (Observation 1). -/
def ParseRel (P : Params) (skip : Bool) (g0 : Graph) (O : Ontology) : Prop :=
  ∃ (pr : Prelude) (s1 s2 s3 s4 s6 : St),
    prelude P g0 = .ok pr ∧
    PhaseOut annStepAll ⟨pr.g4, pr.m, [], []⟩ (.ok s1) ∧
    PhaseOut (exprAll P) s1 (.ok s2) ∧
    PhaseOut (annotatedAll P) s2 (.ok s3) ∧
    PhaseOut (plainAll P) s3 (.ok s4) ∧
    PhaseOut (t18All P) (withAssertions pr skip s4) (.ok s6) ∧
    s6.g = [] ∧
    O = ontologyOf pr.header s6

/-- A loop that returned `.ok` did not run out of fuel. -/
theorem ok_not_fuel (s : St) : ∀ k, (Except.ok s : Except PErr St) ≠ .error (.fuel k) := by
  intro k h
  cases h

/-- The deterministic parser computes one of the ontologies that the text allows. -/
theorem parseWith_sound (P : Params) (skip : Bool) (g0 : Graph) (O : Ontology)
    (h : parseWith P skip g0 = .ok O) : ParseRel P skip g0 O := by
  unfold parseWith at h
  split at h
  · cases h
  · rename_i tr hr
    split at h
    · rename_i hempty
      cases h
      unfold runWith at hr
      split at hr
      · cases hr
      · rename_i pr hpr
        dsimp only at hr
        split at hr
        · cases hr
        · rename_i s1 h1
          split at hr
          · cases hr
          · rename_i s2 h2
            split at hr
            · cases hr
            · rename_i s3 h3
              split at hr
              · cases hr
              · rename_i s4 h4
                split at hr
                · cases hr
                · rename_i s6 h6
                  cases hr
                  exact ⟨pr, s1, s2, s3, s4, s6, hpr,
                    loop_sound annStepAll 10 _ _ _ h1 (ok_not_fuel _),
                    loop_sound (exprAll P) 11 _ _ _ h2 (ok_not_fuel _),
                    loop_sound (annotatedAll P) 17 _ _ _ h3 (ok_not_fuel _),
                    loop_sound (plainAll P) 16 _ _ _ h4 (ok_not_fuel _),
                    loop_sound (t18All P) 18 _ _ _ h6 (ok_not_fuel _),
                    List.isEmpty_iff.mp hempty, rfl⟩
    · cases h

/-! ## Exhaustive enumeration (small graphs) -/

/-- Every outcome of a phase reachable within `f` steps (every order of matches). Exponential;
for small graphs only. -/
def phaseAll (all : St → List (Except PErr St)) : Nat → St → List (Except PErr St)
  | 0, s => if (all s).isEmpty then [.ok s] else []
  | f + 1, s =>
    if (all s).isEmpty then [.ok s] else
    (all s).flatMap fun r => match r with
      | .error e => [.error e]
      | .ok s' => phaseAll all f s'

theorem phaseAll_sound (all : St → List (Except PErr St)) :
    ∀ (f : Nat) (s : St) (r : Except PErr St), r ∈ phaseAll all f s → PhaseOut all s r := by
  intro f
  induction f with
  | zero =>
    intro s r h
    simp only [phaseAll] at h
    split at h
    · rename_i he
      simp only [List.mem_singleton] at h
      subst h
      exact .done s (List.isEmpty_iff.mp he)
    · simp at h
  | succ f ih =>
    intro s r h
    simp only [phaseAll] at h
    split at h
    · rename_i he
      simp only [List.mem_singleton] at h
      subst h
      exact .done s (List.isEmpty_iff.mp he)
    · rw [List.mem_flatMap] at h
      obtain ⟨r', hr', hm⟩ := h
      cases r' with
      | error e =>
        simp only [List.mem_singleton] at hm
        subst hm
        exact .fail s e hr'
      | ok s' => exact .step s s' r hr' (ih s' r hm)

/-- Every ontology reachable by some order of matches (fuel |G| + 1 per phase), or the errors met. -/
def parseAllWith (P : Params) (skip : Bool) (g0 : Graph) : List (Except PErr Ontology) :=
  match prelude P g0 with
  | .error e => [.error e]
  | .ok pr =>
    let fuel := pr.g4.length + 1
    (phaseAll annStepAll fuel ⟨pr.g4, pr.m, [], []⟩).flatMap fun r1 => match r1 with
    | .error e => [.error e]
    | .ok s1 => (phaseAll (exprAll P) fuel s1).flatMap fun r2 => match r2 with
      | .error e => [.error e]
      | .ok s2 => (phaseAll (annotatedAll P) fuel s2).flatMap fun r3 => match r3 with
        | .error e => [.error e]
        | .ok s3 => (phaseAll (plainAll P) fuel s3).flatMap fun r4 => match r4 with
          | .error e => [.error e]
          | .ok s4 => (phaseAll (t18All P) fuel (withAssertions pr skip s4)).flatMap fun r6 =>
            match r6 with
            | .error e => [.error e]
            | .ok s6 => if s6.g.isEmpty then [.ok (ontologyOf pr.header s6)]
                        else [.error (.nonEmpty s6.g)]

/-- Every ontology listed by the enumerator is allowed by the text. -/
theorem parseAll_sound (P : Params) (skip : Bool) (g0 : Graph) (O : Ontology)
    (h : .ok O ∈ parseAllWith P skip g0) : ParseRel P skip g0 O := by
  unfold parseAllWith at h
  split at h
  · simp at h
  · rename_i pr hpr
    simp only [List.mem_flatMap] at h
    obtain ⟨r1, h1, h⟩ := h
    cases r1 with
    | error e => simp at h
    | ok s1 =>
      simp only [List.mem_flatMap] at h
      obtain ⟨r2, h2, h⟩ := h
      cases r2 with
      | error e => simp at h
      | ok s2 =>
        simp only [List.mem_flatMap] at h
        obtain ⟨r3, h3, h⟩ := h
        cases r3 with
        | error e => simp at h
        | ok s3 =>
          simp only [List.mem_flatMap] at h
          obtain ⟨r4, h4, h⟩ := h
          cases r4 with
          | error e => simp at h
          | ok s4 =>
            simp only [List.mem_flatMap] at h
            obtain ⟨r6, h6, h⟩ := h
            cases r6 with
            | error e => simp at h
            | ok s6 =>
              simp only at h
              split at h
              · rename_i he
                simp only [List.mem_singleton, Except.ok.injEq] at h
                exact ⟨pr, s1, s2, s3, s4, s6, hpr,
                  phaseAll_sound _ _ _ _ h1, phaseAll_sound _ _ _ _ h2,
                  phaseAll_sound _ _ _ _ h3, phaseAll_sound _ _ _ _ h4,
                  phaseAll_sound _ _ _ _ h6, List.isEmpty_iff.mp he, h⟩
              · simp at h

/-- Some ontology allowed by the text is structurally equivalent to `O`, as witnessed by the
enumerator. -/
def allowsEquiv (P : Params) (skip : Bool) (g : Graph) (O : Ontology) : Bool :=
  (parseAllWith P skip g).any fun r => match r with
    | .ok o => structEquiv o O
    | .error _ => false

theorem allowsEquiv_sound (P : Params) (skip : Bool) (g : Graph) (O : Ontology)
    (h : allowsEquiv P skip g O = true) : ∃ O', ParseRel P skip g O' ∧ structEquiv O' O = true := by
  unfold allowsEquiv at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, he⟩ := h
  cases r with
  | error e => simp at he
  | ok o => exact ⟨o, parseAll_sound P skip g o hr, he⟩

end Owl2Verify.SemWeb.Full.OwlMappingRdf
