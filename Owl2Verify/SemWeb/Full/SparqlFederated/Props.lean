import Owl2Verify.SemWeb.Full.SparqlFederated.Syntax

/-!
# SPARQL 1.1 Federated Query: general facts about Section 3.2 and Section 5
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

section
variable (env : Env) (ds : Dataset) (g : Graph)

/-- Section 3.2: `eval(D(G), Service(IRI,P,SilentOp)) = Invocation(iri, P, SilentOp)`. -/
theorem eval_service_iri (c : IRI) (a : Pattern) (silent : Bool) :
    eval env ds g (.service (.iri c) a silent) = invocation env c a silent := rfl

/-- Section 3.2, first case of `Invocation`: successful invocation returns the multiset of
solution mappings of the endpoint. -/
theorem invocation_success {c : IRI} {a : Pattern} {r : Remote} {l : List Mapping}
    (silent : Bool) (h : env.svc c = some r) (h2 : r a = some l) :
    invocation env c a silent = some (l.map (env.importMu c)) := by
  simp [invocation, h, h2]

/-- Second case: unsuccessful invocation with `SilentOp` true gives `Ω0`. -/
theorem invocation_failure_silent {c : IRI} {a : Pattern}
    (h : env.svc c = none ∨ ∃ r, env.svc c = some r ∧ r a = none) :
    invocation env c a true = some omega0 := by
  rcases h with h | ⟨r, h, h2⟩
  · simp [invocation, failure, h]
  · simp [invocation, failure, h, h2]

/-- Third case: unsuccessful invocation with `SilentOp` false is `error`. -/
theorem invocation_failure_error {c : IRI} {a : Pattern}
    (h : env.svc c = none ∨ ∃ r, env.svc c = some r ∧ r a = none) :
    invocation env c a false = none := by
  rcases h with h | ⟨r, h, h2⟩
  · simp [invocation, failure, h]
  · simp [invocation, failure, h, h2]

/-- A SILENT service never yields an error. -/
theorem silent_service_no_error (c : IRI) (a : Pattern) :
    ∃ l, eval env ds g (.service (.iri c) a true) = some l := by
  unfold eval invocation failure
  cases h : env.svc c with
  | none => exact ⟨omega0, by simp⟩
  | some r =>
    cases h2 : r a with
    | none => exact ⟨omega0, by simp [h2]⟩
    | some l => exact ⟨l.map (env.importMu c), by simp [h2]⟩

/-- SILENT only changes the outcome of failed invocations. -/
theorem silent_only_affects_failure (c : IRI) (a : Pattern) :
    invocation env c a false = invocation env c a true ∨ invocation env c a false = none := by
  unfold invocation failure
  cases h : env.svc c with
  | none => simp
  | some r => cases h2 : r a <;> simp [h2]

/-- An error of the left argument propagates through Join (the error outcome of Section 3.2). -/
theorem eval_join_error_left {a b : Pattern} (h : eval env ds g a = none) :
    eval env ds g (.join a b) = none := by simp [eval, h]

/-- An error of the right argument propagates through Join. -/
theorem eval_join_error_right {a b : Pattern} (h : eval env ds g b = none) :
    eval env ds g (.join a b) = none := by
  unfold eval; cases eval env ds g a <;> simp [h]

/-- Evaluation of Join in the error-free case. -/
theorem eval_join_some {a b : Pattern} {l1 l2 : List Mapping}
    (h1 : eval env ds g a = some l1) (h2 : eval env ds g b = some l2) :
    eval env ds g (.join a b) = some (joinL l1 l2) := by simp [eval, h1, h2]

/-- Section 4: a variable service endpoint is the union of the invocations. -/
theorem eval_service_var (x : Var) (a : Pattern) (silent : Bool) :
    eval env ds g (.service (.var x) a silent) =
      (env.known.mapM fun s => (invocation env s a silent).map (joinL [[(x, Term.iri s)]])).map
        List.flatten := rfl

end

/-- Join with the empty basic graph pattern `Z` on the left is the identity (so the translation of
Section 3.1, which starts from `Z`, only adds `Join(Z, _)` wrappers). -/
theorem joinL_omega0_left (l : List Mapping) : joinL omega0 l = l := by
  have h : ∀ b : Mapping, List.filter (fun _ => true) b = b := fun b => by induction b with | nil => rfl | cons x r ih => simp [List.filter, ih]
  simp [joinL, omega0, Mapping.compat, Mapping.merge, Mapping.get, h]

/-- Join with `Ω0` on the right is the identity. -/
theorem joinL_omega0_right (l : List Mapping) : joinL l omega0 = l := by
  induction l with
  | nil => simp [joinL]
  | cons a r ih =>
    have : joinL (a :: r) omega0 = a :: joinL r omega0 := by
      simp [joinL, omega0, Mapping.compat, Mapping.merge, Mapping.get]
    rw [this, ih]

/-- Join with `Z` on the left, at the level of `eval`. -/
theorem eval_join_Z (env : Env) (ds : Dataset) (g : Graph) (a : Pattern) :
    eval env ds g (.join (.bgp []) a) = eval env ds g a := by
  have hz : eval env ds g (.bgp []) = some omega0 := rfl
  cases h : eval env ds g a with
  | none => exact eval_join_error_right env ds g h
  | some l => rw [eval_join_some env ds g hz h, joinL_omega0_left]

/-- Bag equality is reflexive. -/
theorem bagEq_refl (l : List Mapping) : bagEq l l = true := by
  simp [bagEq]

/-- Section 5, conformance of query results for SERVICE (Section 3.1 "Definition of SERVICE"):
an implementation, modelled as a function from patterns to results, conforms on a pattern
when it returns an error exactly when the algebra does and otherwise the same multiset. -/
def ConformsResults (env : Env) (ds : Dataset) (impl : Pattern → Option (List Mapping))
    (p : Pattern) : Prop :=
  match evalQuery env ds p, impl p with
  | some l, some l' => bagEq l l' = true
  | none, none => True
  | _, _ => False

/-- The specification's own evaluation function conforms. -/
theorem conforms_eval (env : Env) (ds : Dataset) (p : Pattern) :
    ConformsResults env ds (evalQuery env ds) p := by
  unfold ConformsResults
  cases h : evalQuery env ds p <;> simp [bagEq_refl]

end Owl2Verify.SemWeb.Full.SparqlFederated
