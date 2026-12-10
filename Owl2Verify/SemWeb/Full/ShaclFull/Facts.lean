import Owl2Verify.SemWeb.Full.ShaclFull.Report

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Facts

  Small structural facts the document states or relies on, proved for all inputs.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    have ih := @mem_dedup α _ x ys
    by_cases h : y ∈ dedup ys
    · simp only [dedup, h, ite_true, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; cases hx with
        | inl e => subst e; exact ih.mp h
        | inr hx => exact hx
    · simp [dedup, h, ih]

/-- 2.1.3 "The target of a shape is the union of all RDF terms produced by the individual
    targets": every node target is in the target. -/
theorem nodeTarget_mem_target {SG DG : Graph} {s t : Term} (h : t ∈ nodeTargets SG s) :
    t ∈ targetOf SG DG s := by
  unfold targetOf
  rw [mem_dedup]
  simp [h]

/-- 2.1.3.2 every SHACL instance of a declared target class is in the target. -/
theorem classTarget_mem_target {SG DG : Graph} {s t : Term} (h : t ∈ classTargets SG DG s) :
    t ∈ targetOf SG DG s := by
  unfold targetOf
  rw [mem_dedup]
  simp [h]

/-- 2.1.3.4 / 2.1.3.5 likewise for subjects-of and objects-of targets. -/
theorem subjectsOf_mem_target {SG DG : Graph} {s t : Term} (h : t ∈ subjectsOfTargets SG DG s) :
    t ∈ targetOf SG DG s := by
  unfold targetOf
  rw [mem_dedup]
  simp [h]

theorem objectsOf_mem_target {SG DG : Graph} {s t : Term} (h : t ∈ objectsOfTargets SG DG s) :
    t ∈ targetOf SG DG s := by
  unfold targetOf
  rw [mem_dedup]
  simp [h]

/-- 2.1.6 "All RDF terms conform to a deactivated shape." -/
theorem deactivated_conforms {P : Params} {DG SG : Graph} {n : Nat} {f s : Term}
    (h : isDeactivated SG s = true) : conformsTo P DG SG (n + 1) f s = .ok true := by
  simp [conformsTo, validateFocus, h, Except.map]
  rfl

/-- 3.4 deactivated shapes produce no validation results. -/
theorem deactivated_no_results {P : Params} {DG SG : Graph} {n : Nat} {f s : Term}
    (h : isDeactivated SG s = true) : validateFocus P DG SG (n + 1) f s = .ok [] := by
  simp [validateFocus, h]
  rfl

/-- Running out of nesting fuel is a failure (3.4.1), never a result. -/
theorem validateFocus_zero {P : Params} {DG SG : Graph} {f s : Term} :
    ∃ e, validateFocus P DG SG 0 f s = .error e := ⟨_, rfl⟩

/-- 3.5 "A focus node conforms to a shape if and only if the set of result of the validation
    of the focus node against the shape is empty and no failure has been reported by it." -/
theorem conformsTo_iff {P : Params} {DG SG : Graph} {n : Nat} {f s : Term} :
    conformsTo P DG SG n f s = .ok true ↔ validateFocus P DG SG n f s = .ok [] := by
  unfold conformsTo
  cases h : validateFocus P DG SG n f s with
  | error e => simp [Except.map]
  | ok rs =>
    simp only [Except.map, Except.ok.injEq]
    cases rs <;> simp

/-- 4.1.3 every RDF term matches exactly three of the six node kinds. -/
theorem nodeKind_three (v : Term) : (nodeKinds.filter (nodeKindMatches v)).length = 3 := by
  cases v <;> rfl

/-- 4.1.2 a literal that matches a datatype has that datatype. -/
theorem datatypeMatches_dt {P : Params} {l : Literal} {D : String}
    (h : datatypeMatches P l D = true) : l.dt = D := by
  unfold datatypeMatches at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- 4.4.4 (RFC 4647 via SPARQL langMatches) "*" matches exactly the non-empty tags. -/
theorem langMatches_star (t : String) : langMatches t "*" = decide (t ≠ "") := by
  simp [langMatches]

/-- 1.1 "The SHACL list rdf:nil has no members" (in a graph without rdf:first/rdf:rest on
    rdf:nil). -/
theorem nil_members_empty : listMembers [] (rdf "nil") = some [] := by decide

/-- 1.1 SHACL instance is closed under SHACL superclasses of the rdf:type values: a node typed
    with `c` is a SHACL instance of `c`. -/
theorem instance_of_type {G : Graph} {n c : Term} (h : c ∈ values G n (rdf "type")) :
    isShaclInstance G n c = true := by
  unfold isShaclInstance shaclTypes
  simp only [decide_eq_true_eq]
  rw [mem_dedup]
  exact List.mem_append_left _ h


/-- 2.3 "Note that the definitions of well-formed property shapes and node shapes make these
    two sets of nodes disjoint." -/
theorem node_property_disjoint {on : Bool} {SG : Graph} {s : Term} :
    ¬ (isNodeShape on SG s = true ∧ isPropertyShape on SG s = true) := by
  intro ⟨h1, h2⟩
  unfold isNodeShape at h1
  unfold isPropertyShape at h2
  simp only [Bool.and_eq_true] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

/-- 6.2.1 "The local name of an IRI is defined as the longest NCNAME at the end of the IRI, not
    immediately preceded by the first colon in the IRI", read literally (Observation O5):
    for "urn:lang" the longest qualifying suffix is "ang". -/
theorem localName_literal :
    localName "http://example.com/ns#lang" = some "lang" ∧ localName "urn:lang" = some "ang" := by
  decide

/-- 4.2.1 "If the minimum cardinality value is 0 then this constraint is always satisfied." -/
theorem minCount_zero {P : Params} {DG SG : Graph} {vf : Term → Term → Outcome (List ValidationResult)}
    {ctx : Ctx} {vn : List Term} :
    validateConstraint P DG SG vf ctx vn
      { component := comp1 "MinCount" "minCount", params := [(sh "minCount", intLit 0)] } = .ok [] := by
  unfold validateConstraint
  simp (config := { decide := true }) [comp1, intParam, Constraint.get, intLit, termInt, intValue,
    integerTypes, parseIntLex, parseNatChars, isDigit, inRange]
  rfl

end Owl2Verify.SemWeb.Full.ShaclFull
