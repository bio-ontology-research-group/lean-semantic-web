import Owl2Verify.SemWeb.Full.OwlMappingRdf.Reverse
/-!
# OWL 2 Mapping to RDF Graphs, 3.1.1: the include transformation as a relation

Section 3.1.1: "the following transformation is applied to G as long as the following rule is
applicable to G. If G contains a pair of triples `x rdf:type owl:Ontology . x owl:imports *:y .`
and the values for x and *:y have not already been considered, the following actions are
performed: ... ". The rule is a relation on states (the pairs considered so far, the graph);
"as long as applicable" is a run that ends in a state where no step is possible. The executable
`resolveIncludes` is shown to compute such a run (or to use up its fuel).
-/
namespace Owl2Verify.SemWeb.Full.OwlMappingRdf

/-- The state of the transformation: the pairs `(x, *:y)` considered so far and the graph. -/
abbrev IncState := List (Node × IRI) × Graph

/-- One application of the rule of 3.1.1. -/
inductive IncStep (P : Params) : IncState → IncState → Prop
  /-- the parsing succeeds and G' has no ontology header: G' is merged into G and the
  `owl:imports` triple is removed -/
  | merge (done : List (Node × IRI)) (g : Graph) (x : Node) (y : IRI) (h : Graph) :
      (x, y) ∈ importPairs g → (x, y) ∉ done → P.retrieve y = some h →
      (typedAs h owlOntology).isEmpty = true →
      IncStep P (done, g) ((x, y) :: done, rdfMerge (removeAll g [tr x owlImports (.iri y)]) h)
  /-- the parsing fails or G' has an ontology header: nothing changes, the pair has been
  considered -/
  | keep (done : List (Node × IRI)) (g : Graph) (x : Node) (y : IRI) :
      (x, y) ∈ importPairs g → (x, y) ∉ done →
      (P.retrieve y = none ∨ ∃ h, P.retrieve y = some h ∧ (typedAs h owlOntology).isEmpty = false) →
      IncStep P (done, g) ((x, y) :: done, g)

/-- The rule is no longer applicable. -/
def IncStuck (P : Params) (s : IncState) : Prop := ¬ ∃ s', IncStep P s s'

/-- A run of `n` applications of the rule. -/
inductive IncRun (P : Params) : Nat → IncState → IncState → Prop
  | refl (s : IncState) : IncRun P 0 s s
  | step (s s' s'' : IncState) (n : Nat) : IncStep P s s' → IncRun P n s' s'' →
      IncRun P (n + 1) s s''

/-- "Applied as long as the rule is applicable": a run from `(∅, G)` that ends where the rule
is no longer applicable; `G'` is the resulting graph. -/
def ResolvesTo (P : Params) (g g' : Graph) : Prop :=
  ∃ n done, IncRun P n ([], g) (done, g') ∧ IncStuck P (done, g')

/-- The executable `resolveIncludes` computes a run of the rule that either ends where the
rule is no longer applicable or has used all `f` steps of its fuel. -/
theorem resolveIncludes_run (P : Params) (f : Nat) :
    ∀ (done : List (Node × IRI)) (g : Graph), ∃ n ≤ f, ∃ done',
      IncRun P n (done, g) (done', resolveIncludes P f done g) ∧
      (IncStuck P (done', resolveIncludes P f done g) ∨ n = f) := by
  induction f with
  | zero =>
    intro done g
    exact ⟨0, Nat.le_refl _, done, by simpa [resolveIncludes] using IncRun.refl (done, g), Or.inr rfl⟩
  | succ f ih =>
    intro done g
    rw [resolveIncludes]
    split
    · rename_i hnil
      refine ⟨0, Nat.zero_le _, done, IncRun.refl _, Or.inl ?_⟩
      rintro ⟨s', hs⟩
      cases hs with
      | merge _ _ x y h hm hn _ _ =>
        have : (x, y) ∈ (importPairs g).filter (fun p => !done.contains p) := by
          rw [List.mem_filter]; exact ⟨hm, by simpa [List.contains_iff_mem] using hn⟩
        rw [hnil] at this; cases this
      | keep _ _ x y hm hn _ =>
        have : (x, y) ∈ (importPairs g).filter (fun p => !done.contains p) := by
          rw [List.mem_filter]; exact ⟨hm, by simpa [List.contains_iff_mem] using hn⟩
        rw [hnil] at this; cases this
    · rename_i x y rest hcons
      have hmem : (x, y) ∈ (importPairs g).filter (fun p => !done.contains p) := by
        rw [hcons]; exact List.mem_cons_self
      rw [List.mem_filter] at hmem
      have hm := hmem.1
      have hn : (x, y) ∉ done := by simpa [List.contains_iff_mem] using hmem.2
      have hstep : IncStep P (done, g) ((x, y) :: done,
          match P.retrieve y with
          | some h =>
            if (typedAs h owlOntology).isEmpty then
              rdfMerge (removeAll g [tr x owlImports (.iri y)]) h
            else g
          | none => g) := by
        cases hr : P.retrieve y with
        | none => exact IncStep.keep _ _ x y hm hn (Or.inl hr)
        | some h =>
          by_cases hh : (typedAs h owlOntology).isEmpty = true
          · simp only [hh, ite_true]
            exact IncStep.merge _ _ x y h hm hn hr hh
          · have hh' : (typedAs h owlOntology).isEmpty = false := by simpa using hh
            simp only [hh', Bool.false_eq_true, ite_false]
            exact IncStep.keep _ _ x y hm hn (Or.inr ⟨h, hr, hh'⟩)
      obtain ⟨n, hn1, done', hrun, hend⟩ := ih ((x, y) :: done) (match P.retrieve y with
          | some h =>
            if (typedAs h owlOntology).isEmpty then
              rdfMerge (removeAll g [tr x owlImports (.iri y)]) h
            else g
          | none => g)
      refine ⟨n + 1, Nat.succ_le_succ hn1, done', IncRun.step _ _ _ _ hstep hrun, ?_⟩
      rcases hend with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

end Owl2Verify.SemWeb.Full.OwlMappingRdf
