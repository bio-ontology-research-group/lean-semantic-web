import Owl2Verify.SemWeb.Full.Grddl.Agent
/-!
  Owl2Verify.SemWeb.Full.Grddl.Complete

  Completeness of the agent of Section 7: with no loop check and no selection, every GRDDL
  result (Sections 2 to 6) is, up to `#rule_merge`, computed by the agent at some recursion
  depth. Together with `agentResults_sound` this shows that the fuel of `agentResults` only
  stands for the finite depth of a derivation: "discovery by namespace or profile document is
  recursive" is exactly the agent with enough fuel.

  Also the Section 8 remark that dangerous operations cannot be re-enabled by the
  transformation: the sandbox is an argument of the processor, outside the reach of the
  transformation, and a run only happens when every operation it uses is enabled.
-/

namespace Owl2Verify.SemWeb.Full.Grddl

/-- The agent with every Section 7 bullet switched on, no selection and no loop check (the
loop check only removes results, Observation 11). -/
def completePolicy : Policy := { loopCheck := false }

theorem completePolicy_follow (vis : List IRI) (d : IRI) : completePolicy.follow vis d = true := by
  simp [Policy.follow, completePolicy]

theorem agentTxsWith_vis (W : Web) (P : Policy) (hP : P.loopCheck = false)
    (sub : List IRI → IRI → List Graph) (hs : ∀ v v' ir, sub v ir = sub v' ir)
    (vis vis' : List IRI) (N : Doc) : agentTxsWith W P sub vis N = agentTxsWith W P sub vis' N := by
  simp [agentTxsWith, Policy.follow, hP, hs vis vis']

theorem agentResults_vis (W : Web) (P : Policy) (hP : P.loopCheck = false) :
    ∀ n vis vis' ir, agentResults W P n vis ir = agentResults W P n vis' ir := by
  intro n
  induction n with
  | zero =>
    intro vis vis' ir
    simp only [agentResults, agentResultsWith]
    congr 1; funext p; congr 2
    rw [agentTxsWith_vis W P hP _ (fun _ _ _ => rfl) (ir :: vis) (ir :: vis')]
  | succ n ih =>
    intro vis vis' ir
    simp only [agentResults, agentResultsWith]
    congr 1; funext p; congr 2
    rw [agentTxsWith_vis W P hP _ (fun v v' i => ih v v' i) (ir :: vis) (ir :: vis')]

/-- Membership in the objects of a graph (converse of `mem_objectsOf`). -/
theorem objectsOf_of_mem {subj pred o : IRI} {G : Graph}
    (h : Triple.mk (.iri subj) (.iri pred) (.iri o) ∈ G) : o ∈ objectsOf subj pred G := by
  simp only [objectsOf, List.mem_filterMap]
  exact ⟨_, h, by simp⟩

theorem objectsOf_mono {subj pred o : IRI} {G G' : Graph} (h : ∀ t, t ∈ G → t ∈ G')
    (ho : o ∈ objectsOf subj pred G) : o ∈ objectsOf subj pred G' :=
  objectsOf_of_mem (h _ (mem_objectsOf ho))

/-- More sub-results never lose a transformation. -/
theorem agentTxsWith_mono_sub (W : Web) (P : Policy) (sub sub' : List IRI → IRI → List Graph)
    (h : ∀ v i g, g ∈ sub v i → g ∈ sub' v i) (vis : List IRI) (N : Doc) (tx : IRI)
    (ht : tx ∈ agentTxsWith W P sub vis N) : tx ∈ agentTxsWith W P sub' vis N := by
  simp only [agentTxsWith, List.mem_append] at ht ⊢
  rcases ht with ((ht | ht) | ht) | ht
  · exact Or.inl (Or.inl (Or.inl ht))
  · exact Or.inl (Or.inl (Or.inr ht))
  · refine Or.inl (Or.inr ?_)
    split at ht
    · rename_i hc
      rw [if_pos hc]
      simp only [List.mem_flatMap] at ht ⊢
      obtain ⟨g, hg, ho⟩ := ht
      exact ⟨g, h _ _ _ hg, ho⟩
    · simp at ht
  · refine Or.inr ?_
    split at ht
    · rename_i hc
      rw [if_pos hc]
      simp only [List.mem_flatMap] at ht ⊢
      obtain ⟨pn, hpn, h2⟩ := ht
      refine ⟨pn, hpn, ?_⟩
      split at h2
      · rename_i hf
        rw [if_pos hf]
        simp only [List.mem_flatMap] at h2 ⊢
        obtain ⟨g, hg, ho⟩ := h2
        exact ⟨g, h _ _ _ hg, ho⟩
      · simp at h2
    · simp at ht

theorem agentResults_mono_succ (W : Web) (P : Policy) :
    ∀ n vis ir g, g ∈ agentResults W P n vis ir → g ∈ agentResults W P (n + 1) vis ir := by
  intro n
  induction n with
  | zero =>
    intro vis ir g hg
    simp only [agentResults, agentResultsWith, List.mem_flatMap, List.mem_append,
      List.mem_filter] at hg ⊢
    obtain ⟨p, hp, h | h⟩ := hg
    · exact ⟨p, hp, Or.inl h⟩
    · refine ⟨p, hp, Or.inr ?_⟩
      obtain ⟨tx, ⟨htx, hs⟩, h⟩ := h
      exact ⟨tx, ⟨agentTxsWith_mono_sub W P _ _ (fun _ _ _ h => by simp at h) _ _ _ htx, hs⟩, h⟩
  | succ n ih =>
    intro vis ir g hg
    simp only [agentResults, agentResultsWith, List.mem_flatMap, List.mem_append,
      List.mem_filter] at hg ⊢
    obtain ⟨p, hp, h | h⟩ := hg
    · exact ⟨p, hp, Or.inl h⟩
    · refine ⟨p, hp, Or.inr ?_⟩
      obtain ⟨tx, ⟨htx, hs⟩, h⟩ := h
      exact ⟨tx, ⟨agentTxsWith_mono_sub W P _ _ (fun v i g h => ih v i g h) _ _ _ htx, hs⟩, h⟩

theorem agentResults_mono (W : Web) (P : Policy) {n m : Nat} (h : n ≤ m) :
    ∀ vis ir g, g ∈ agentResults W P n vis ir → g ∈ agentResults W P m vis ir := by
  induction h with
  | refl => intro _ _ _ h; exact h
  | step _ ih => intro v i g h; exact agentResults_mono_succ W P _ v i g (ih v i g h)

/-- The graphs the agent can compute with some amount of fuel, closed under `#rule_merge`
("up to merge"). -/
inductive Reach (W : Web) (ir : IRI) : Graph → Prop
  | base (n : Nat) {G : Graph} : G ∈ agentResults W completePolicy n [] ir → Reach W ir G
  | merge {F G : Graph} : Reach W ir F → Reach W ir G → Reach W ir (merge F G)

/-- A triple with IRIs only, in a merge, is in one of the two graphs. -/
theorem mem_merge_iri {F G : Graph} {a b c : IRI}
    (h : Triple.mk (.iri a) (.iri b) (.iri c) ∈ merge F G) :
    Triple.mk (.iri a) (.iri b) (.iri c) ∈ F ∨ Triple.mk (.iri a) (.iri b) (.iri c) ∈ G := by
  simp only [merge, Graph.rename, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨t, ht, he⟩
  · exact Or.inl h
  · right
    obtain ⟨s, p, o⟩ := t
    simp only [Triple.rename, Triple.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have e1 : s = .iri a := by cases s <;> simp_all [Term.rename]
    have e2 : p = .iri b := by cases p <;> simp_all [Term.rename]
    have e3 : o = .iri c := by cases o <;> simp_all [Term.rename]
    subst e1 e2 e3; exact ht

theorem Reach.triple {W : Web} {ir : IRI} {G : Graph} (h : Reach W ir G) {a b c : IRI}
    (ht : Triple.mk (.iri a) (.iri b) (.iri c) ∈ G) :
    ∃ n g, g ∈ agentResults W completePolicy n [] ir ∧
      Triple.mk (.iri a) (.iri b) (.iri c) ∈ g := by
  induction h with
  | base n hg => exact ⟨n, _, hg, ht⟩
  | merge _ _ ih1 ih2 =>
    rcases mem_merge_iri ht with h | h
    · exact ih1 h
    · exact ih2 h

theorem Reach.sound {W : Web} {ir : IRI} {G : Graph} (h : Reach W ir G) : IsResult W ir G := by
  induction h with
  | base n hg => exact agentResults_sound W _ n [] ir _ hg
  | merge _ _ ih1 ih2 => exact .merge ih1 ih2

theorem mem_tpsOf_of_hasTP {W : Web} {tx : IRI} {tp : TPId} (h : HasTP W tx tp) :
    tp ∈ tpsOf W tx := by
  cases tp with
  | xsltRep t i =>
    obtain ⟨rfl, hi⟩ := h
    simp only [tpsOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    exact Or.inl ⟨i, hi, rfl⟩
  | other t =>
    have : t = tx := h
    subst this; simp [tpsOf]

mutual
theorem IsTx.complete (W : Web) {N : Doc} {tx : IRI} :
    IsTx W N tx → ∃ n, tx ∈ agentTxsWith W completePolicy (agentResults W completePolicy n) [] N
  | .attr m => ⟨0, agentTxsWith_direct W completePolicy _ [] N rfl rfl tx (Or.inl m)⟩
  | .tlrel m => ⟨0, agentTxsWith_direct W completePolicy _ [] N rfl rfl tx (Or.inr m)⟩
  | .nstx r m e => by
    obtain ⟨n, g, hg, ht⟩ := (IsResult.complete W r).triple m
    refine ⟨n, ?_⟩
    simp only [agentTxsWith, List.mem_append]
    refine Or.inl (Or.inr ?_)
    subst e
    rw [if_pos (by simp [Policy.follow, completePolicy])]
    exact List.mem_flatMap.2 ⟨g, hg, objectsOf_of_mem ht⟩
  | .profiletrans r m e => by
    obtain ⟨n, g, hg, ht⟩ := (IsResult.complete W r).triple m
    refine ⟨n, ?_⟩
    simp only [agentTxsWith, List.mem_append]
    refine Or.inr ?_
    rw [if_pos (by simp [completePolicy])]
    exact List.mem_flatMap.2 ⟨_, e, by
      rw [if_pos (completePolicy_follow _ _)]
      exact List.mem_flatMap.2 ⟨g, hg, objectsOf_of_mem ht⟩⟩

/-- Completeness (Section 7, with the rules of Sections 2 to 6): every GRDDL result is
computed by the agent at some depth, up to `#rule_merge`. -/
theorem IsResult.complete (W : Web) {ir : IRI} {G : Graph} :
    IsResult W ir G → Reach W ir G
  | @IsResult.result _ _ p tx tp _ hp ht htp ha => by
    obtain ⟨n, hn⟩ := IsTx.complete W ht
    refine .base (n + 1) ?_
    simp only [agentResults, agentResultsWith, List.mem_flatMap, List.mem_append]
    refine ⟨_, hp, Or.inr ?_⟩
    refine ⟨tx, List.mem_filter.2 ⟨?_, by simp [completePolicy]⟩, ?_⟩
    · rw [agentTxsWith_vis W completePolicy rfl _ (fun v v' i => agentResults_vis W completePolicy rfl n v v' i) _ []]
      exact hn
    · exact List.mem_filterMap.2 ⟨_, mem_tpsOf_of_hasTP htp, ha⟩
  | .merge r1 r2 => .merge (IsResult.complete W r1) (IsResult.complete W r2)
  | .rdfxbase hp hx hparse => by
    refine .base 0 ?_
    simp only [agentResults, agentResultsWith, List.mem_flatMap, List.mem_append]
    refine ⟨_, hp, Or.inl ?_⟩
    simp [completePolicy, hx, hparse]
end

/-- Section 7, with the rules: the GRDDL results are exactly the graphs the agent computes at
some depth, up to merge. -/
theorem isResult_iff_reach (W : Web) (ir : IRI) (G : Graph) : IsResult W ir G ↔ Reach W ir G :=
  ⟨IsResult.complete W, Reach.sound⟩

/-! ## Section 8: the transformation cannot re-enable an operation -/

/-- "Such disabling and/or checking should be done completely outside of the reach of the
transformation language itself; care should be taken to insure that no method exists for
re-enabling full-function versions of these operators": the set of enabled operations is the
sandbox's, an argument fixed before the transformation and its source are given, and a run
happens only when every operation it uses is enabled there. -/
theorem sandboxed_only_enabled (s : Sandbox) (c : XsltCost) (xslt : Doc → Doc → Option Doc)
    (tx src out : Doc) (h : sandboxed s c xslt tx src = some out) :
    ∀ op ∈ c.ops tx src, s.enabled op = true := by
  intro op hop
  cases hd : s.enabled op with
  | true => rfl
  | false =>
    have := sandboxed_refuses s c xslt tx src op hop hd
    rw [this] at h
    cases h

/-- Section 8: "Designers of GRDDL-aware agents are advised to guard against simply sending
GRDDL transformations to off-the-shelf interpreters": the agent's Web is guarded when its XSLT
processor is the sandboxed one for a safe sandbox (`Sandbox.Safe`) and it runs no other
mechanism, over some unguarded Web `W₀`. -/
def Web.Guarded (W W₀ : Web) : Prop :=
  ∃ (s : Sandbox) (c : XsltCost), s.Safe ∧ W = W₀.secure s c

theorem Web.secure_guarded (W₀ : Web) (steps mem : Nat) (c : XsltCost) :
    (W₀.secure (Sandbox.strict steps mem) c).Guarded W₀ :=
  ⟨_, c, Sandbox.strict_safe steps mem, rfl⟩

/-- A guarded agent only computes GRDDL results of the unguarded Web. -/
theorem Web.Guarded.sound {W W₀ : Web} (h : W.Guarded W₀) (ir : IRI) (G : Graph)
    (hr : IsResult W ir G) : IsResult W₀ ir G := by
  obtain ⟨s, c, -, rfl⟩ := h
  exact secure_results_sound W₀ s c ir G hr

end Owl2Verify.SemWeb.Full.Grddl
