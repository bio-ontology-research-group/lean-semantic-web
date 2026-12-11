import Owl2Verify.SemWeb.Full.SparqlAlgebra.Entailment

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.SimpleEntailment

  SPARQL 1.1 Query Language, 18.7.1, the closing argument: "It is straightforward to show
  that SPARQL satisfies these conditions for the case where E is simple entailment ... The
  only condition which is nontrivial is (3)."  Added in the completion pass (December 2026).

  The proof sketch of the text, step by step:
  * "For every solution mapping μi, there is, by definition of basic graph pattern matching,
    an RDF instance mapping σi such that Pi(BGPi) is a subgraph of SG" — taken as the
    hypothesis `InstSubgraph SG σi μi BGPi`;
  * "Since BGPi and SG have no blank nodes in common, the ranges of σi and μi contain no
    blank nodes from BGPi" — hypotheses: the blank nodes of the BGPi are pairwise disjoint
    and absent from SG, and every blank node bound by μi occurs in SG;
  * "[σ1 + ... + σn]( SG union μ1(BGP1) union ... union μn(BGPn) )" is a subgraph of SG —
    proved below with the combined instance mapping `sumSigma`;
  * "so is simply entailed by SG by the RDF interpolation lemma" — `SimplyEntails` is that
    characterisation.
  The result `simple_cond3` is condition 3 for simple entailment, from the sketch's first
  step on. The step from "μi in Eval(SG, BGP)" and "BGPi equivalent to BGP" to the σi of BGPi
  (renaming the blank nodes of BGP) is not formalised.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-- One solution of condition 3: the solution mapping μi, its RDF instance mapping σi, and
the pattern BGPi. -/
structure Sol3 where
  μ : Mu
  σ : Nat → Option Term
  b : BGP

/-- "[σ1 + ... + σn]": the union of the instance mappings, each on the blank nodes of its
own pattern ("the domains of the σi RDF instance mappings are all mutually exclusive"). -/
def sumSigma : List Sol3 → Nat → Option Term
  | [], _ => none
  | s :: r, n => if n ∈ bgpBNodes s.b then s.σ n else sumSigma r n

/-- All blank nodes of the patterns. -/
def allBN (sols : List Sol3) : List Nat := (sols.map fun s => bgpBNodes s.b).flatten

/-- The term map of `Graph.inst`. -/
def instTerm (σ : Nat → Option Term) : Term → Term
  | .bnode b => (σ b).getD (.bnode b)
  | t => t

theorem graph_inst_eq (σ : Nat → Option Term) (H : Graph) :
    H.inst σ = H.map fun (s, p, o) => (instTerm σ s, instTerm σ p, instTerm σ o) := by
  unfold Graph.inst
  apply List.map_congr_left
  intro x _
  rcases x with ⟨s, p, o⟩
  cases s <;> cases p <;> cases o <;> rfl

theorem sumSigma_none (sols : List Sol3) (n : Nat) (h : n ∉ allBN sols) :
    sumSigma sols n = none := by
  induction sols with
  | nil => rfl
  | cons s r ih =>
    have h1 : n ∉ bgpBNodes s.b := fun hn => h (by simp [allBN, hn])
    have h2 : n ∉ allBN r := fun hn => h (by
      simp only [allBN, List.map_cons, List.flatten_cons, List.mem_append] at hn ⊢
      exact Or.inr hn)
    simp [sumSigma, h1, ih h2]

theorem sumSigma_eq (sols : List Sol3) (hnd : (allBN sols).Nodup) (s : Sol3) (hs : s ∈ sols)
    (n : Nat) (hn : n ∈ bgpBNodes s.b) : sumSigma sols n = s.σ n := by
  induction sols with
  | nil => cases hs
  | cons t r ih =>
    have hnd' : (bgpBNodes t.b ++ allBN r).Nodup := by
      simpa [allBN] using hnd
    rw [List.nodup_append] at hnd'
    rcases List.mem_cons.mp hs with h | h
    · subst h
      simp [sumSigma, hn]
    · have hr : n ∈ allBN r := by
        simp only [allBN, List.mem_flatten, List.mem_map]
        exact ⟨bgpBNodes s.b, ⟨s, h, rfl⟩, hn⟩
      have hnt : n ∉ bgpBNodes t.b := fun h' => hnd'.2.2 n h' n hr rfl
      simp only [sumSigma, hnt, ite_false]
      exact ih hnd'.2.1 h

/-- The blank nodes of a term. -/
def termBN : Term → List Nat
  | .bnode n => [n]
  | _ => []

/-- One position: if the position instantiates under (none, μ) to `a`, then under (σi, μ) it
instantiates to the instance of `a` under the combined mapping. -/
theorem pos_inst (σc σ : Nat → Option Term) (μ : Mu) (x : TV) (a : Term)
    (hx : applyP (fun _ => none) μ x = .term a)
    (hb : ∀ n, x = .term (.bnode n) → σc n = σ n)
    (hv : ∀ v n, x = .var v → a = .bnode n → σc n = none) :
    applyP σ μ x = .term (instTerm σc a) := by
  cases x with
  | var v =>
    simp only [applyP] at hx ⊢
    cases hμ : μ.app v with
    | none => simp [hμ] at hx
    | some t =>
      simp only [hμ, TV.term.injEq] at hx ⊢
      subst hx
      cases t with
      | bnode n => simp [instTerm, hv v n rfl rfl]
      | iri i => rfl
      | lit l => rfl
  | term t =>
    cases t with
    | bnode n =>
      simp only [applyP, TV.term.injEq] at hx ⊢
      subst hx
      simp only [instTerm]
      rw [hb n rfl]
      cases σ n <;> rfl
    | iri i =>
      simp only [applyP, TV.term.injEq] at hx ⊢
      subst hx; rfl
    | lit l =>
      simp only [applyP, TV.term.injEq] at hx ⊢
      subst hx; rfl

/-- A triple pattern instantiates under (none, μ) whenever it does under (σ, μ). -/
theorem applyP_none_of_some (σ : Nat → Option Term) (μ : Mu) (x : TV) (a : Term)
    (h : applyP σ μ x = .term a) : ∃ a', applyP (fun _ => none) μ x = .term a' := by
  cases x with
  | var v =>
    simp only [applyP] at h ⊢
    cases hμ : μ.app v with
    | none => simp [hμ] at h
    | some t => exact ⟨t, rfl⟩
  | term t =>
    cases t with
    | bnode n => exact ⟨.bnode n, rfl⟩
    | iri i => exact ⟨.iri i, rfl⟩
    | lit l => exact ⟨.lit l, rfl⟩

theorem instTP_some_iff (σ : Nat → Option Term) (μ : Mu) (tp : TriplePattern) (t : Triple) :
    instTP σ μ tp = some t ↔
      applyP σ μ tp.1 = .term t.1 ∧ applyP σ μ tp.2.1 = .term t.2.1 ∧
      applyP σ μ tp.2.2 = .term t.2.2 := by
  rcases tp with ⟨x, y, z⟩
  rcases t with ⟨a, b, c⟩
  unfold instTP
  cases hx : applyP σ μ x <;> cases hy : applyP σ μ y <;> cases hz : applyP σ μ z <;>
    simp

/-- A blank node of a pattern position that is a blank node term belongs to the pattern. -/
theorem bnode_mem_bgp (b : BGP) (tp : TriplePattern) (htp : tp ∈ b) (n : Nat)
    (h : tp.1 = .term (.bnode n) ∨ tp.2.1 = .term (.bnode n) ∨ tp.2.2 = .term (.bnode n)) :
    n ∈ bgpBNodes b := by
  have key : ∀ (l : List Nat) (m : Nat), m ∈ l →
      m ∈ l.foldr (fun n acc => if acc.contains n then acc else n :: acc) [] := by
    intro l m hm
    induction l with
    | nil => cases hm
    | cons a r ih =>
      simp only [List.foldr_cons]
      split
      · rename_i hc
        rcases List.mem_cons.mp hm with h' | h'
        · subst h'; simpa using hc
        · exact ih h'
      · rcases List.mem_cons.mp hm with h' | h'
        · subst h'; simp
        · exact List.mem_cons_of_mem _ (ih h')
  unfold bgpBNodes
  apply key
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨tp, htp, ?_⟩
  rcases tp with ⟨x, y, z⟩
  rcases h with h | h | h <;> simp only at h <;> subst h <;> simp

/-- 18.7.1: condition 3 holds for simple entailment (the text's proof sketch, from its first
step on). If each Pi = (σi, μi) maps BGPi into SG, the BGPi have pairwise disjoint blank
nodes that do not occur in SG, and the blank nodes bound by the μi occur in SG, then every
μi(BGPi) is defined and SG simply entails SG ∪ μ1(BGP1) ∪ ... ∪ μn(BGPn). -/
theorem simple_cond3 (SG : Graph) (sols : List Sol3)
    (hsub : ∀ s ∈ sols, InstSubgraph SG s.σ s.μ s.b)
    (hnd : (allBN sols).Nodup)
    (hSG : ∀ n ∈ allBN sols, n ∉ SG.bnodes)
    (hμ : ∀ s ∈ sols, ∀ v n, s.μ.app v = some (.bnode n) → n ∈ SG.bnodes) :
    ∃ gs : List Graph, sols.mapM (fun s => instBGP s.μ s.b) = some gs ∧
      SimplyEntails [SG] (SG ++ gs.flatten) := by
  let σc := sumSigma sols
  -- every instantiated triple of every μi(BGPi), instantiated by σc, is in SG
  have tripleOK : ∀ s ∈ sols, ∀ tp ∈ s.b, ∀ t', instTP (fun _ => none) s.μ tp = some t' →
      (instTerm σc t'.1, instTerm σc t'.2.1, instTerm σc t'.2.2) ∈ SG := by
    intro s hs tp htp t' ht'
    obtain ⟨u, hu, huG⟩ := hsub s hs tp htp
    rw [instTP_some_iff] at ht' hu
    have hbS : ∀ (x : TV), (x = tp.1 ∨ x = tp.2.1 ∨ x = tp.2.2) →
        ∀ n, x = .term (.bnode n) → σc n = s.σ n := by
      intro x hx n hxn
      apply sumSigma_eq sols hnd s hs n
      apply bnode_mem_bgp s.b tp htp n
      rcases hx with h | h | h <;> subst h <;> simp [hxn]
    have hvS : ∀ (x : TV) (a : Term), applyP (fun _ => none) s.μ x = .term a →
        ∀ v n, x = .var v → a = .bnode n → σc n = none := by
      intro x a hxa v n hxv han
      subst hxv han
      apply sumSigma_none
      intro hin
      apply hSG n hin
      apply hμ s hs v n
      simp only [applyP] at hxa
      cases hm : s.μ.app v with
      | none => simp [hm] at hxa
      | some t => simp only [hm, TV.term.injEq] at hxa; rw [hxa]
    have e1 := pos_inst σc s.σ s.μ tp.1 t'.1 ht'.1 (hbS _ (Or.inl rfl)) (hvS _ _ ht'.1)
    have e2 := pos_inst σc s.σ s.μ tp.2.1 t'.2.1 ht'.2.1 (hbS _ (Or.inr (Or.inl rfl)))
      (hvS _ _ ht'.2.1)
    have e3 := pos_inst σc s.σ s.μ tp.2.2 t'.2.2 ht'.2.2 (hbS _ (Or.inr (Or.inr rfl)))
      (hvS _ _ ht'.2.2)
    rw [hu.1] at e1; rw [hu.2.1] at e2; rw [hu.2.2] at e3
    simp only [TV.term.injEq] at e1 e2 e3
    rcases u with ⟨u1, u2, u3⟩
    simp only at e1 e2 e3
    rw [← e1, ← e2, ← e3]
    exact huG
  -- every μi(BGPi) is defined
  have defined : ∀ s ∈ sols, ∃ g, instBGP s.μ s.b = some g ∧
      ∀ t' ∈ g, ∃ tp ∈ s.b, instTP (fun _ => none) s.μ tp = some t' := by
    intro s hs
    have : ∀ (l : BGP), (∀ tp ∈ l, tp ∈ s.b) → ∃ g, l.mapM (fun tp => instTP (fun _ => none) s.μ tp) = some g ∧
        ∀ t' ∈ g, ∃ tp ∈ s.b, instTP (fun _ => none) s.μ tp = some t' := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons tp r ih =>
        have htp : tp ∈ s.b := hl tp (by simp)
        obtain ⟨u, hu, _⟩ := hsub s hs tp htp
        rw [instTP_some_iff] at hu
        obtain ⟨a1, h1⟩ := applyP_none_of_some _ _ _ _ hu.1
        obtain ⟨a2, h2⟩ := applyP_none_of_some _ _ _ _ hu.2.1
        obtain ⟨a3, h3⟩ := applyP_none_of_some _ _ _ _ hu.2.2
        have ht : instTP (fun _ => none) s.μ tp = some (a1, a2, a3) := by
          rw [instTP_some_iff]; exact ⟨h1, h2, h3⟩
        obtain ⟨g, hg, hg2⟩ := ih (fun x hx => hl x (by simp [hx]))
        refine ⟨(a1, a2, a3) :: g, ?_, ?_⟩
        · simp [List.mapM_cons, ht, hg]
        · intro t' ht'
          rcases List.mem_cons.mp ht' with h | h
          · exact ⟨tp, htp, h ▸ ht⟩
          · exact hg2 t' h
    exact this s.b (fun _ h => h)
  -- assemble the list of graphs
  have assemble : ∀ (l : List Sol3), (∀ s ∈ l, s ∈ sols) → ∃ gs,
      l.mapM (fun s => instBGP s.μ s.b) = some gs ∧
      ∀ t' ∈ gs.flatten, ∃ s ∈ sols, ∃ tp ∈ s.b, instTP (fun _ => none) s.μ tp = some t' := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons s r ih =>
      have hs : s ∈ sols := hl s (by simp)
      obtain ⟨g, hg, hg2⟩ := defined s hs
      obtain ⟨gs, hgs, hgs2⟩ := ih (fun x hx => hl x (by simp [hx]))
      refine ⟨g :: gs, by simp [List.mapM_cons, hg, hgs], ?_⟩
      intro t' ht'
      rw [List.flatten_cons, List.mem_append] at ht'
      rcases ht' with h | h
      · obtain ⟨tp, htp, e⟩ := hg2 t' h
        exact ⟨s, hs, tp, htp, e⟩
      · exact hgs2 t' h
  obtain ⟨gs, hgs, hgs2⟩ := assemble sols (fun _ h => h)
  refine ⟨gs, hgs, σc, ?_⟩
  intro t ht
  rw [graph_inst_eq, List.mem_map] at ht
  obtain ⟨⟨a, b, c⟩, hmem, he⟩ := ht
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.mem_append] at hmem
  rcases hmem with h | h
  · -- a triple of SG: its blank nodes are in no BGPi, so it is unchanged
    have fix : ∀ x : Term, x ∈ [a, b, c] → instTerm σc x = x := by
      intro x hx
      cases x with
      | bnode n =>
        have hn : n ∈ SG.bnodes := by
          simp only [Graph.bnodes, List.mem_flatMap, List.mem_filterMap]
          refine ⟨(a, b, c), h, .bnode n, hx, rfl⟩
        have : n ∉ allBN sols := fun hin => hSG n hin hn
        simp [instTerm, sumSigma_none sols n this, σc]
      | iri i => rfl
      | lit l => rfl
    rw [← he]
    show (instTerm σc a, instTerm σc b, instTerm σc c) ∈ SG
    rw [fix a (by simp), fix b (by simp), fix c (by simp)]
    exact h
  · obtain ⟨s, hs, tp, htp, e⟩ := hgs2 _ h
    rw [← he]
    exact tripleOK s hs tp htp _ e

end Owl2Verify.SemWeb.Full.SparqlAlgebra
