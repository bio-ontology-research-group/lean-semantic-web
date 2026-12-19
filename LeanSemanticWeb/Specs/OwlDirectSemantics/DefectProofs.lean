import LeanSemanticWeb.Specs.OwlDirectSemantics.Semantics
/-!
  LeanSemanticWeb.Specs.OwlDirectSemantics.DefectProofs

  Statements of specification defects of the OWL 2 Direct Semantics (batch d12): NOWL-38.
  NOWL-31 (no Table 2) and NOWL-32 ("(DT)DT" for "(DR)DT") are editorial slips of numbering and
  of a symbol in prose and are recorded as not formalisable.
-/

namespace LeanSemanticWeb.Specs.OwlDirectSemantics.DefectProofs

open LeanSemanticWeb.Specs.OwlDirectSemantics

/-- The name of the construct of a class expression of the transcribed grammar (helper defined
here; the qualified rows `...Q` carry the name of their Structural Specification construct, as
the Q suffix is the module's own device). -/
def ctorName : ClassExpression → String
  | .Class _ => "Class"
  | .ObjectIntersectionOf _ => "ObjectIntersectionOf"
  | .ObjectUnionOf _ => "ObjectUnionOf"
  | .ObjectComplementOf _ => "ObjectComplementOf"
  | .ObjectOneOf _ => "ObjectOneOf"
  | .ObjectSomeValuesFrom _ _ => "ObjectSomeValuesFrom"
  | .ObjectAllValuesFrom _ _ => "ObjectAllValuesFrom"
  | .ObjectHasValue _ _ => "ObjectHasValue"
  | .ObjectHasSelf _ => "ObjectHasSelf"
  | .ObjectMinCardinality _ _ => "ObjectMinCardinality"
  | .ObjectMaxCardinality _ _ => "ObjectMaxCardinality"
  | .ObjectExactCardinality _ _ => "ObjectExactCardinality"
  | .ObjectMinCardinalityQ _ _ _ => "ObjectMinCardinality"
  | .ObjectMaxCardinalityQ _ _ _ => "ObjectMaxCardinality"
  | .ObjectExactCardinalityQ _ _ _ => "ObjectExactCardinality"
  | .DataSomeValuesFrom _ _ => "DataSomeValuesFrom"
  | .DataAllValuesFrom _ _ => "DataAllValuesFrom"
  | .DataHasValue _ _ => "DataHasValue"
  | .DataMinCardinality _ _ => "DataMinCardinality"
  | .DataMaxCardinality _ _ => "DataMaxCardinality"
  | .DataExactCardinality _ _ => "DataExactCardinality"
  | .DataMinCardinalityQ _ _ _ => "DataMinCardinality"
  | .DataMaxCardinalityQ _ _ _ => "DataMaxCardinality"
  | .DataExactCardinalityQ _ _ _ => "DataExactCardinality"

/-- NOWL-38 (DS 2.5): the sentence "Each class expression of type MinObjectCardinality,
MaxObjectCardinality, ExactObjectCardinality, and ObjectHasSelf" names three types that are no
construct of the grammar (no class expression has the construct name `MinObjectCardinality`
etc., by the helper `ctorName`), while the names `ObjectMinCardinality`, `ObjectMaxCardinality`,
`ObjectExactCardinality` are construct names of the module's grammar and `ObjectHasSelf` is
correct. The decidability restriction `restrictedOPEs` follows the real names. -/
theorem nowl_38_construct_names :
    (∀ ce : ClassExpression, ctorName ce ≠ "MinObjectCardinality" ∧
        ctorName ce ≠ "MaxObjectCardinality" ∧ ctorName ce ≠ "ExactObjectCardinality") ∧
    (∃ ce : ClassExpression, ctorName ce = "ObjectMinCardinality") ∧
    (∃ ce : ClassExpression, ctorName ce = "ObjectMaxCardinality") ∧
    (∃ ce : ClassExpression, ctorName ce = "ObjectExactCardinality") ∧
    (∃ ce : ClassExpression, ctorName ce = "ObjectHasSelf") := by
  refine ⟨?_, ⟨.ObjectMinCardinality 0 (.ObjectProperty "p"), rfl⟩, ⟨.ObjectMaxCardinality 0 (.ObjectProperty "p"), rfl⟩,
    ⟨.ObjectExactCardinality 0 (.ObjectProperty "p"), rfl⟩, ⟨.ObjectHasSelf (.ObjectProperty "p"), rfl⟩⟩
  intro ce
  cases ce <;> simp [ctorName]

end LeanSemanticWeb.Specs.OwlDirectSemantics.DefectProofs
