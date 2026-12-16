import Owl2Verify.SemWeb.Full.ShaclAf.Js

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Consistency

  Two requirements that SHACL-AF and SHACL-JS state on rule authors and on the engine's term
  representation:
  * SHACL-AF 8.2 "Rules can have multiple types ... The creator of such rules needs to make sure
    that such rules have consistent semantics": `RuleTypesConsistent`.
  * SHACL-JS 3.1.2 "That string is [to] be consistent for the same RDF node for the duration of a
    SHACL validation and processing of validation results": `jsBlankId_consistent`.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-- The execution of a rule by each of its rule types that the engine supports, in the order in
    which `execRule` chooses: sh:TripleRule, sh:SPARQLRule, then the extension types in the
    order of the rule's SHACL types. -/
def ruleExecutions (P : Params) (SG DG : Graph) (r focus : Term) : List (Except String Graph) :=
  (if hasRuleType SG r tripleRuleType then [execTripleRule P SG DG r focus] else []) ++
  (if hasRuleType SG r sparqlRuleType then [execSparqlRule P SG DG r focus] else []) ++
  ((shaclTypes SG r).filterMap P.ext.ruleType).map (fun ex => ex SG DG r focus)

/-- Two executions have the same semantics: both fail, or both succeed with the same set of
    inferred triples. -/
def SameOutcome : Except String Graph → Except String Graph → Prop
  | .ok g, .ok h => ∀ t, t ∈ g ↔ t ∈ h
  | .error _, .error _ => True
  | _, _ => False

/-- 8.2 "The creator of such rules needs to make sure that such rules have consistent
    semantics": for the given focus node, all rule types of the rule that the engine supports
    give the same outcome. -/
def RuleTypesConsistent (P : Params) (SG DG : Graph) (r focus : Term) : Prop :=
  ∀ a ∈ ruleExecutions P SG DG r focus, ∀ b ∈ ruleExecutions P SG DG r focus, SameOutcome a b

/-- A rule is consistent if it is consistent at every focus node. -/
def RuleConsistent (P : Params) (SG DG : Graph) (r : Term) : Prop :=
  ∀ focus, RuleTypesConsistent P SG DG r focus

/-- When the rule has a supported type, the engine's choice is one of the executions. -/
theorem execRule_mem (P : Params) (SG DG : Graph) (r focus : Term)
    (h : ruleExecutions P SG DG r focus ≠ []) :
    execRule P SG DG r focus ∈ ruleExecutions P SG DG r focus := by
  unfold execRule ruleExecutions at *
  by_cases h1 : hasRuleType SG r tripleRuleType = true
  · simp [h1]
  · by_cases h2 : hasRuleType SG r sparqlRuleType = true
    · simp [h1, h2]
    · have h1' : hasRuleType SG r tripleRuleType = false := by simpa using h1
      have h2' : hasRuleType SG r sparqlRuleType = false := by simpa using h2
      simp only [h1', h2', Bool.false_eq_true, ite_false, List.nil_append] at h ⊢
      cases hl : (shaclTypes SG r).filterMap P.ext.ruleType with
      | nil => simp [hl] at h
      | cons ex rest => simp

/-- For a consistent rule the engine's choice among several types does not matter: its outcome
    has the same semantics as the execution by every supported rule type. -/
theorem execRule_sameOutcome (P : Params) (SG DG : Graph) (r focus : Term)
    (hne : ruleExecutions P SG DG r focus ≠ [])
    (hc : RuleTypesConsistent P SG DG r focus) :
    ∀ b ∈ ruleExecutions P SG DG r focus, SameOutcome (execRule P SG DG r focus) b :=
  fun b hb => hc _ (execRule_mem P SG DG r focus hne) b hb

/-- Every outcome has the same semantics as itself, so a rule with one supported type is consistent. -/
theorem sameOutcome_refl (a : Except String Graph) : SameOutcome a a := by
  cases a <;> simp [SameOutcome]

/-! ## SHACL-JS 3.1.2 -/

/-- The `id` of a blank node is a function of the node: equal nodes have equal ids at every
    point of a validation, and the id is the node's label. -/
theorem jsBlankId_consistent (s t : String) (h : Term.bnode s = Term.bnode t) :
    jsAttr (.bnode s) "id" = jsAttr (.bnode t) "id" := by
  cases h; rfl

theorem jsBlankId_eq (s : String) : jsAttr (.bnode s) "id" = .str s := rfl

theorem jsBlankId_injective (s t : String)
    (h : jsAttr (.bnode s) "id" = jsAttr (.bnode t) "id") : s = t := by
  simp only [jsBlankId_eq] at h
  cases h; rfl

end Owl2Verify.SemWeb.Full.ShaclAf
