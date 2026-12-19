import LeanSemanticWeb.Specs.N3.Semantics
import LeanSemanticWeb.Specs.N3.Base
/-!
  LeanSemanticWeb.Specs.N3.DefectProofs

  Statements of specification defects of Notation3 (batch d12): N3-O4, N3-O9, N3-O15, N3-O16.
  Helpers and readings defined here are named in each doc comment.
-/

namespace LeanSemanticWeb.Specs.N3.DefectProofs

open LeanSemanticWeb.Specs.N3

/-! ## N3-O4: `COMMENT ::= ( "#" - "#x" ) [^#xA#xC#xD]*` -/

theorem dropPrefix_eq_some {w s t : Text} (h : Re.dropPrefix w s = some t) : s = w ++ t := by
  induction w generalizing s with
  | nil => simp [Re.dropPrefix] at h; simp [h]
  | cons a w ih =>
    cases s with
    | nil => simp [Re.dropPrefix] at h
    | cons b s =>
      simp only [Re.dropPrefix] at h
      split at h
      · rename_i hab; subst hab; simp [ih h]
      · simp at h

/-- A literal accepts exactly its own code points (helper defined here). -/
theorem accepts_lit_imp (w s : Text) (h : Re.accepts (.lit w) s = true) : s = w := by
  unfold Re.accepts Re.runAll at h
  have hn : ∃ n, s.length + 2 * (Re.lit w).size + 4 = n + 1 := ⟨s.length + 2 * (Re.lit w).size + 3, by omega⟩
  obtain ⟨n, hn⟩ := hn
  rw [hn] at h
  simp only [Re.run] at h
  cases hd : Re.dropPrefix w s with
  | none => simp [hd] at h
  | some t =>
    simp only [hd, Re.collect] at h
    have := dropPrefix_eq_some hd
    simp [List.any] at h
    subst h
    simpa using this

/-- N3-O4 (N3 grammar [39] COMMENT): the language `"#"` and the language `"#x"` (the two
literals of the production, transcribed with `Re.str`) are disjoint, so the subtraction
`"#" - "#x"` removes nothing: every text accepted by `"#"` is still accepted after the
subtraction, which is the module's `COMMENT` prefix (`"#"` alone).  The module's `COMMENT`
accepts `"#"`, and also `"#x ..."`, which a working subtraction was presumably meant to
treat differently. -/
theorem n3_o4_comment_subtraction_vacuous :
    (∀ s, Re.accepts (Re.str "#") s = true → Re.accepts (Re.str "#x") s = false) ∧
    Re.accepts COMMENT (cps "#") = true ∧ Re.accepts COMMENT (cps "#x abc") = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro s h
  have h1 := accepts_lit_imp _ _ h
  cases h2 : Re.accepts (Re.str "#x") s with
  | false => rfl
  | true =>
    have h3 := accepts_lit_imp _ _ h2
    rw [h1] at h3
    exact absurd h3 (by decide +kernel)

/-! ## N3-O9: `M•P` need not be a bijection -/

/-- N3-O9 (Semantics 2.4, graph terms): in the clause "G1 is isomorphic to G2 under M•P", `M` is
a bijection of the variables (as in `Iso`), `P` a bijection between the variable sets, and the
combination `M•P` (the module's `override`) is not a bijection: the identity `M` and the
bijection `P : x ↦ y` from `{x}` to `{y}` give a map that sends both `x` and `y` to `y`. -/
theorem n3_o9_combination_not_bijective :
    ∃ (M P : Var → Var) (D1 D2 : List Var),
      Bijective M ∧ BijOn P D1 D2 ∧ ¬ Bijective (override M P D1) := by
  refine ⟨id, fun _ => "y", ["x"], ["y"], ⟨fun _ _ => id, fun b => ⟨b, rfl⟩⟩, ?_, ?_⟩
  · refine ⟨by simp, ?_, ?_⟩
    · intro a ha a' ha' _; simp at ha ha'; rw [ha, ha']
    · intro b hb; exact ⟨"x", by simp at hb; simp [hb]⟩
  · intro ⟨hinj, _⟩
    have := hinj "x" "y" (by simp [override])
    exact absurd this (by decide)

/-! ## N3-O15: `0 ≤ i ≤ n` for a list of length `n` -/

/-- Element `l_i` of a list when its elements are numbered from `base` (helper defined here):
`none` below `base` or past the end. -/
def elemAt (base : Nat) (xs : List Term) (i : Nat) : Option Term :=
  if i < base then none else xs[i - base]?

/-- The literal reading of "m=n and for each 0 ≤ i ≤ n, the element l_{1,i} of l1 is isomorphic
under M to l_{2,i}" (helper defined here): equal length `n`, and every index `i` with
`0 ≤ i ≤ n` has an element on both sides, numbered from `base`, that are isomorphic. -/
def ListIsoLiteral (base : Nat) (M : Var → Var) (xs ys : List Term) : Prop :=
  xs.length = ys.length ∧
    ∀ i, i ≤ xs.length → ∃ x y, elemAt base xs i = some x ∧ elemAt base ys i = some y ∧
      TermIsoUnder M x y

/-- N3-O15 (Semantics 2.4, list case): for the one-element list `[a]` (equal to itself in the
module's `ListIsoUnder`) the literal reading with indices `0 ≤ i ≤ n` fails whether the elements
are numbered from 0 or from 1, because index `n` (respectively `0`) names no element. The
readings `ListIsoLiteral 0` and `ListIsoLiteral 1` are helpers defined here. -/
theorem n3_o15_list_index_off_by_one :
    ListIsoUnder id [.iri "a"] [.iri "a"] ∧
    ¬ ListIsoLiteral 0 id [.iri "a"] [.iri "a"] ∧
    ¬ ListIsoLiteral 1 id [.iri "a"] [.iri "a"] := by
  refine ⟨by simp [ListIsoUnder, TermIsoUnder], ?_, ?_⟩
  · intro ⟨_, h⟩
    obtain ⟨x, y, hx, _⟩ := h 1 (by simp)
    simp [elemAt] at hx
  · intro ⟨_, h⟩
    obtain ⟨x, y, hx, _⟩ := h 0 (by simp)
    simp [elemAt] at hx

/-! ## N3-O16: `log:impliedBy` is not in LP -/

/-- A graph with the single triple `{} log:impliedBy {}` and the equivalent `{} log:implies {}`
(helpers defined here). -/
def impliedByGraph : Graph := ⟨[], [], [(.graph [] [] [], logImpliedBy, .graph [] [] [])]⟩
def impliesGraph : Graph := ⟨[], [], [(.graph [] [] [], logImplies, .graph [] [] [])]⟩

/-- N3-O16 (Semantics 4 "Log semantics"; Language, rules): the set LP contains only
`log:implies`.  Hence the graph with a `log:impliedBy` triple is log-free, and for every
interpretation its log satisfaction is just its basic satisfaction (existing
`logSat_iff_sat_of_logFree`): the triple gets no log semantics, although the Language report
calls `<=` rules equivalent to `=>` rules (whose graph is not log-free). Uses the helper graphs
above. -/
theorem n3_o16_impliedBy_not_logical :
    LP = [logImplies] ∧ logImpliedBy ∉ LP ∧
    impliedByGraph.logFree ∧ ¬ impliesGraph.logFree ∧
    (∀ I : BasicInterp, I.LogSat impliedByGraph ↔ I.Sat impliedByGraph) := by
  refine ⟨rfl, ?_, ?_, ?_, fun I => logSat_iff_sat_of_logFree I _ ?_⟩
  · decide +kernel
  · intro t ht; simp [impliedByGraph] at ht; subst ht; decide +kernel
  · intro h
    have := h (.graph [] [] [], logImplies, .graph [] [] []) (by simp [impliesGraph])
    exact this (by simp [LP])
  · intro t ht; simp [impliedByGraph] at ht; subst ht; decide +kernel

end LeanSemanticWeb.Specs.N3.DefectProofs
