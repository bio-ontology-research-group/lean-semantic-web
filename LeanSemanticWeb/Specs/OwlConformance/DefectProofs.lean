import LeanSemanticWeb.Specs.OwlConformance.Sample
/-!
  LeanSemanticWeb.Specs.OwlConformance.DefectProofs

  Statement of audit defect NOWLS-38 (the entry's `module` is OwlManchester, but the defect is
  about the Conformance document, Section 2.2.1 Note, so it lives here).
-/

namespace LeanSemanticWeb.Specs.OwlConformance.DefectProofs

/-- Three structures: an inconsistent one and two consistent ones. -/
inductive Tri | bad | a | b
  deriving DecidableEq, Repr

/-- A toy instance of the parameters (my own helper, not a model of OWL 2) in which the
hypotheses `Hyp` of the Conformance document hold, including Theorem PR1 (`pr1`), but where the
RDF-Based Semantics entails more than the Direct Semantics: under the Direct Semantics `a` and
`b` have different models (`true` for `a`, `false` for `b`), under the RDF-Based Semantics the
one interpretation satisfies every graph but `bad`. `foDerives` is the Direct entailment. -/
def gapWorld : World where
  Doc := Tri
  Struct := Tri
  Graph := Tri
  Term := Nat
  Dt := Unit
  Interp := fun | .direct => Bool | .rdfBased => Unit
  ser := fun _ => .rdfXml
  isRdfDoc := fun _ => True
  xsdValid := fun _ => True
  fullNonRdf := fun _ => True
  rdfGraph := some
  canonicalParse := some
  restrictions := fun _ => True
  inProfile := fun _ _ => True
  structToGraph := id
  models := fun s => match s with
    | .direct => fun I o => (o = Tri.a ∧ I = true) ∨ (o = Tri.b ∧ I = false)
    | .rdfBased => fun _ g => g ≠ Tri.bad
  structEquiv := (· = ·)
  serializableRdfXml := fun _ => True
  owl2Dt := fun _ => True
  profileDt := fun _ _ => True
  dtUsed := fun _ _ => False
  docTerms := fun _ => []
  substitute := fun d _ => d
  foDerives := fun g₁ g₂ => g₁ = Tri.bad ∨ g₁ = g₂
  pr1Constraints := fun _ _ => True
  docOf := fun _ _ => Tri.bad
  oinDoc := Tri.bad

theorem tri_b_ne : Tri.b ≠ Tri.bad := by intro h; cases h
theorem tri_a_ne : Tri.a ≠ Tri.bad := by intro h; cases h

theorem gapWorld_hyp : Hyp gapWorld where
  oin_inconsistent := by
    intro s
    cases s
    · refine ⟨Tri.bad, rfl, ?_⟩
      rintro ⟨I, h⟩
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · refine ⟨Tri.bad, rfl, ?_⟩
      rintro ⟨I, h⟩
      exact h rfl
  oin_conforms := by
    intro c
    cases c with
    | full => exact trivial
    | dl => exact ⟨trivial, Tri.bad, rfl, trivial⟩
    | prof p => exact ⟨⟨trivial, Tri.bad, rfl, trivial⟩, Tri.bad, rfl, trivial⟩
  oin_valid := by
    intro s
    cases s
    · exact ⟨Tri.bad, rfl, trivial⟩
    · exact ⟨Tri.bad, rfl⟩
  structEquiv_equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  profileDt_sub := fun _ _ _ => trivial
  profile_dt := fun _ _ _ _ _ _ h => h.elim
  pr1 := by
    intro o₁ o₂ _ _ _
    cases o₁ <;> cases o₂ <;>
      simp [World.entails, gapWorld, Bool.forall_bool, tri_a_ne, tri_b_ne] <;> rfl

/-- NOWLS-38, Conformance 2.2.1 Note: "it is always safe ... to return False if d1 and d2 are
OWL 2 RL ontology documents; Ont(d1) and Ont(d2) satisfy the constraints described in Theorem
PR1; and it is not possible to derive True using the OWL 2 RL/RDF rules".  From the transcribed
hypotheses `Hyp` (which include Theorem PR1) alone this does not follow: in the toy instance
`gapWorld` there are two RL documents satisfying all three conditions whose RDF-Based entailment
holds (so "False" would be unsound), and `RdfbImpliesDirect` fails.  The module's `rl_false_safe`
needs that bridge as an extra hypothesis.  Depends on the helper instance `gapWorld`; whether
the bridge fails for the real RDF-Based Semantics is not shown. -/
theorem nowls_38_safe_false_needs_bridge :
    Hyp gapWorld ∧ ¬ RdfbImpliesDirect gapWorld ∧
    gapWorld.Conforms (.prof .RL) Tri.a ∧ gapWorld.Conforms (.prof .RL) Tri.b ∧
    gapWorld.pr1Constraints Tri.a Tri.b ∧
    ¬ gapWorld.foDerives (gapWorld.structToGraph Tri.a) (gapWorld.structToGraph Tri.b) ∧
    gapWorld.entailsDocs .rdfBased Tri.a Tri.b ∧
    ¬ gapWorld.nonEntailsDocs .rdfBased Tri.a Tri.b := by
  refine ⟨gapWorld_hyp, ?_, ?_, ?_, trivial, ?_, ?_, ?_⟩
  · intro h
    have := h Tri.a Tri.b trivial trivial trivial (fun _ _ => tri_b_ne)
    have h2 := this true (Or.inl ⟨rfl, rfl⟩)
    rcases h2 with ⟨h3, _⟩ | ⟨_, h4⟩
    · cases h3
    · exact Bool.noConfusion h4
  · exact ⟨⟨trivial, Tri.a, rfl, trivial⟩, Tri.a, rfl, trivial⟩
  · exact ⟨⟨trivial, Tri.b, rfl, trivial⟩, Tri.b, rfl, trivial⟩
  · simp [gapWorld]
  · exact ⟨Tri.a, Tri.b, rfl, rfl, fun _ _ => tri_b_ne⟩
  · rintro ⟨o₁, o₂, h₁, h₂, hn⟩
    simp only [World.ont, gapWorld] at h₁ h₂
    cases h₁; cases h₂
    exact hn fun _ _ => tri_b_ne

end LeanSemanticWeb.Specs.OwlConformance.DefectProofs
