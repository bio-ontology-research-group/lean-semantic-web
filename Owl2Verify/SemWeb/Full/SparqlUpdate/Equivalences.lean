import Owl2Verify.SemWeb.Full.SparqlUpdate.Validation

/-!
# SPARQL 1.1 Update: the stated equivalences as theorems

Section 3.2.3-3.2.5 say that COPY, MOVE and ADD are shortcuts ("is similar in operation to", "is
equivalent to") for sequences of DROP / INSERT.  In the model of `Model.lean` the shortcuts are
*defined* by those expansions, so "equal to the expansion" holds by construction.  This file states what
the three operations are supposed to DO, independently of the expansion, as a description of the graphs
before and after (`Dataset.graphAt`), and proves that the expansions meet it:

* ADD adds the triples of the source graph to the destination graph and changes nothing else;
* COPY replaces the destination graph by the source graph (source unchanged);
* MOVE does that and empties (drops) the source graph;
* COPY / MOVE onto the same graph do nothing;
* `MOVE SILENT` and `COPY SILENT` agree on a missing source graph (the repair of the artefact found in
  the review of NSUE-4);
* `CLEAR GRAPH g` has the effect of `DELETE { GRAPH g { ?s ?p ?o } } WHERE { GRAPH g { ?s ?p ?o } }`
  (3.1.5), on stores whose triples are valid RDF;
* a graph created implicitly by an insertion is the same store as one created by CREATE first (3.1:
  "functionally equivalent to its behavior if the graph had been created explicitly by a CREATE
  operation").

The statements about the pattern `{ ?s ?p ?o }` need the delegated function `eval'` to behave as SPARQL
Query says on that pattern: the hypothesis `SpoFaithful E`, which holds of the small evaluator
(`miniE_spoFaithful`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-! ## Lookups in a list of named graphs -/

theorem lookupG_append (l1 l2 : List (Nat × Graph)) (i : Nat) :
    lookupG (l1 ++ l2) i = (match lookupG l1 i with | some g => some g | none => lookupG l2 i) := by
  induction l1 with
  | nil => simp [lookupG]
  | cons p r ih =>
    obtain ⟨j, g⟩ := p
    by_cases h : j = i
    · simp [lookupG, h]
    · simp [lookupG, h, ih]

/-- Lookup in a list whose graphs were rewritten by a function of the name and the old graph. -/
theorem lookupG_map_key (F : Nat → Graph → Graph) (l : List (Nat × Graph)) (i : Nat) :
    lookupG (l.map (fun p => (p.1, F p.1 p.2))) i = (lookupG l i).map (F i) := by
  induction l with
  | nil => simp [lookupG]
  | cons p r ih =>
    obtain ⟨j, g⟩ := p
    by_cases h : j = i
    · subst h; simp [lookupG]
    · simp [lookupG, h, ih]

theorem lookupG_filter (c : Nat → Bool) (l : List (Nat × Graph)) (i : Nat) :
    lookupG (l.filter (fun p => c p.1)) i = if c i = true then lookupG l i else none := by
  induction l with
  | nil => simp [lookupG]
  | cons p r ih =>
    obtain ⟨j, g⟩ := p
    by_cases hc : c j = true
    · by_cases h : j = i
      · subst h; simp [lookupG, hc]
      · simp [hc, lookupG, h, ih]
    · have hc' : c j = false := by simpa using hc
      by_cases h : j = i
      · subst h; simp [hc', ih]
      · simp [hc', ih, lookupG, h]

/-- The graph named `i` in `Dataset-UNION(a, b)`: the union where both have it, the one that has it
otherwise (4.2.1, three cases). -/
theorem lookupG_unionDS (a b : Dataset) (i : Nat) :
    lookupG (unionDS a b).named i =
      (match lookupG a.named i, lookupG b.named i with
       | none, none => none
       | some g, none => some g
       | none, some h => some h
       | some g, some h => some (unionG g h)) := by
  have h1 := lookupG_map_key (fun j g => match lookupG b.named j with
    | some g' => unionG g g' | none => g) a.named i
  have h2 := lookupG_filter (fun j => (lookupG a.named j).isNone) b.named i
  unfold unionDS
  simp only [lookupG_append]
  erw [h1, h2]
  cases ha : lookupG a.named i <;> cases hb : lookupG b.named i <;> simp [ha, hb]

/-- The graph named `i` in `Dataset-DIFF(a, b)`: only names of `a` survive; shared names subtract
(4.2.2, two cases). -/
theorem lookupG_diffDS (a b : Dataset) (i : Nat) :
    lookupG (diffDS a b).named i =
      (lookupG a.named i).map (fun g => match lookupG b.named i with
        | some g' => diffG g g' | none => g) := by
  have h1 := lookupG_map_key (fun j g => match lookupG b.named j with
    | some g' => diffG g g' | none => g) a.named i
  unfold diffDS
  exact h1

/-- The graph of a dataset at a graph reference: the default graph, or the named graph (empty if
absent). -/
def Dataset.graphAt (ds : Dataset) : GraphOrDefault → Graph
  | .default => ds.dg
  | .graph i => (lookupG ds.named i).getD []

theorem graphAt_empty (d : GraphOrDefault) : Dataset.empty.graphAt d = [] := by
  cases d <;> simp [Dataset.graphAt, Dataset.empty, lookupG]

/-- Dataset-UNION, pointwise (4.2.1): the graph at every reference is the union of the two graphs. -/
theorem mem_graphAt_unionDS (a b : Dataset) (d : GraphOrDefault) (t : Triple) :
    t ∈ (unionDS a b).graphAt d ↔ t ∈ a.graphAt d ∨ t ∈ b.graphAt d := by
  cases d with
  | default => exact mem_unionG
  | graph i =>
    simp only [Dataset.graphAt, lookupG_unionDS]
    cases ha : lookupG a.named i <;> cases hb : lookupG b.named i <;> simp [mem_unionG]

/-- Dataset-DIFF, pointwise (4.2.2): the graph at every reference is the difference. -/
theorem mem_graphAt_diffDS (a b : Dataset) (d : GraphOrDefault) (t : Triple) :
    t ∈ (diffDS a b).graphAt d ↔ t ∈ a.graphAt d ∧ t ∉ b.graphAt d := by
  cases d with
  | default => exact mem_diffG
  | graph i =>
    simp only [Dataset.graphAt, lookupG_diffDS]
    cases ha : lookupG a.named i <;> cases hb : lookupG b.named i <;> simp [mem_diffG]

theorem mem_graphAt_unionAll (L : List Dataset) (d : GraphOrDefault) (t : Triple) :
    t ∈ (unionAll L).graphAt d ↔ ∃ ds ∈ L, t ∈ ds.graphAt d := by
  induction L with
  | nil => simp [unionAll, graphAt_empty]
  | cons x r ih =>
    simp only [unionAll, mem_graphAt_unionDS, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨ds, hds, h⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨ds, Or.inr hds, h⟩
    · rintro ⟨ds, rfl | hds, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨ds, hds, h⟩

/-- A name is present in a union iff it is present in one of the two. -/
theorem hasGraph_unionDS (a b : Dataset) (i : Nat) :
    (unionDS a b).hasGraph i = (a.hasGraph i || b.hasGraph i) := by
  unfold Dataset.hasGraph
  rw [lookupG_unionDS]
  cases ha : lookupG a.named i <;> cases hb : lookupG b.named i <;> simp

theorem hasGraph_diffDS (a b : Dataset) (i : Nat) : (diffDS a b).hasGraph i = a.hasGraph i := by
  unfold Dataset.hasGraph
  rw [lookupG_diffDS]
  cases ha : lookupG a.named i <;> simp

/-- A missing graph is the empty graph. -/
theorem graphAt_of_hasGraph_false {ds : Dataset} {i : Nat} (h : ds.hasGraph i = false) :
    ds.graphAt (.graph i) = [] := by
  unfold Dataset.hasGraph at h
  cases e : lookupG ds.named i with
  | none => simp [Dataset.graphAt, e]
  | some g => simp [e] at h

/-- A triple in the graph named `i` shows the graph exists. -/
theorem hasGraph_of_mem {ds : Dataset} {i : Nat} {t : Triple} (h : t ∈ ds.graphAt (.graph i)) :
    ds.hasGraph i = true := by
  unfold Dataset.hasGraph
  cases e : lookupG ds.named i with
  | none => simp [Dataset.graphAt, e] at h
  | some g => rfl

/-! ## The pattern `{ ?s ?p ?o }` -/

/-- The solution mapping that `{ ?s ?p ?o }` produces for the triple `t` (variables 0, 1, 2). -/
def solOf (t : Triple) : Mu := [(2, t.2.2), (1, t.2.1), (0, t.1)]

/-- For a valid triple, instantiating `?s ?p ?o` with `solOf t` gives exactly `t` (4.2.3). -/
theorem instTemplate_spo (ctx : Nat × Nat) (k : Nat) (t : Triple) (hv : t.valid = true) :
    instTemplate ctx k (solOf t) [spo] = [t] := by
  obtain ⟨s, p, o⟩ := t
  simp [instTemplate, instTP, instVT, spo, solOf, lookupMu, hv, unionG]

/-- Hypothesis on the delegated evaluation function: on the pattern `( GRAPH g )? { ?s ?p ?o }` it
returns exactly one solution `solOf t` for every triple `t` of the graph (SPARQL Query: a basic graph
pattern with three distinct variables matches every triple of the active graph; `GRAPH <i>` makes
the graph named `i` active, and a missing graph has no solution). -/
def SpoFaithful {Pat : Type} (E : Params Pat) : Prop :=
  ∀ (ds : Dataset) (g : GraphOrDefault) (μ : Mu),
    μ ∈ E.evalPrime ds ds.dg (g.pattern E) ↔ ∃ t ∈ ds.graphAt g, μ = solOf t

/-- The dataset `Dataset(Template, mu, DS, GS)` of the template `( GRAPH dst )? { ?s ?p ?o }`: only the
graph `dst` is mentioned. -/
theorem graphAt_datasetQP_template (ctx : Nat × Nat) (k : Nat) (μ : Mu) (DS GS : Dataset)
    (dst d : GraphOrDefault) :
    (datasetQP ctx k μ DS GS dst.template).graphAt d =
      if d = dst then instTemplate ctx k μ [spo] else [] := by
  cases dst with
  | default =>
    cases d with
    | default => simp [GraphOrDefault.template, datasetQP, Dataset.graphAt]
    | graph j => simp [GraphOrDefault.template, datasetQP, Dataset.graphAt, lookupG]
  | graph i =>
    cases d with
    | default => simp [GraphOrDefault.template, datasetQP, Dataset.graphAt, resolveVI]
    | graph j =>
      by_cases h : i = j
      · subst h; simp [GraphOrDefault.template, datasetQP, Dataset.graphAt, resolveVI, lookupG]
      · have h' : j ≠ i := fun e => h e.symm
        simp [GraphOrDefault.template, datasetQP, Dataset.graphAt, resolveVI, lookupG, h, h']

/-- The insertion part of `ADD`/`COPY`/`MOVE` puts into the graph `dst` the triples of the graph `src`
and nothing elsewhere. -/
theorem mem_graphAt_datasetP_spo {Pat : Type} (E : Params Pat) (hF : SpoFaithful E)
    (ctx : Nat × Nat) (mode : BnodeReading) (ds gs : Dataset) (src dst d : GraphOrDefault)
    (hv : ∀ t ∈ ds.graphAt src, t.valid = true) (t : Triple) :
    t ∈ (datasetP E ctx mode dst.template (src.pattern E) ds gs).graphAt d ↔
      d = dst ∧ t ∈ ds.graphAt src := by
  unfold datasetP
  rw [mem_graphAt_unionAll]
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, ⟨⟨μ, i⟩, hmem, rfl⟩, ht⟩
    rw [graphAt_datasetQP_template] at ht
    have hμ : μ ∈ E.evalPrime ds ds.dg (src.pattern E) := by
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      exact List.mem_of_getElem? hmem
    obtain ⟨t', ht', rfl⟩ := (hF ds src μ).1 hμ
    by_cases hd : d = dst
    · simp only [hd, ite_true] at ht
      rw [instTemplate_spo _ _ _ (hv t' ht')] at ht
      simp at ht
      subst ht
      exact ⟨hd, ht'⟩
    · simp only [hd, ite_false] at ht; simp at ht
  · rintro ⟨hd, ht⟩
    have hμ : solOf t ∈ E.evalPrime ds ds.dg (src.pattern E) := (hF ds src _).2 ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hμ
    refine ⟨_, ⟨(solOf t, i), ?_, rfl⟩, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; exact hi
    · rw [graphAt_datasetQP_template]
      simp only [hd, ite_true]
      rw [instTemplate_spo _ _ _ (hv t ht)]
      simp

/-! ## Names of graphs created by the shortcuts -/

theorem hasGraph_unionAll (L : List Dataset) (j : Nat) (h : (unionAll L).hasGraph j = true) :
    ∃ ds ∈ L, ds.hasGraph j = true := by
  induction L with
  | nil => simp [unionAll, Dataset.hasGraph, Dataset.empty, lookupG] at h
  | cons x r ih =>
    simp only [unionAll, hasGraph_unionDS, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨ds, hds, h'⟩ := ih h
      exact ⟨ds, List.mem_cons_of_mem _ hds, h'⟩

theorem hasGraph_datasetQP_template (ctx : Nat × Nat) (k : Nat) (μ : Mu) (DS GS : Dataset)
    (dst : GraphOrDefault) (j : Nat) (h : (datasetQP ctx k μ DS GS dst.template).hasGraph j = true) :
    dst = .graph j := by
  cases dst with
  | default => simp [GraphOrDefault.template, datasetQP, Dataset.hasGraph, lookupG] at h
  | graph i =>
    by_cases e : i = j
    · subst e; rfl
    · simp [GraphOrDefault.template, datasetQP, Dataset.hasGraph, lookupG, resolveVI, e] at h

theorem hasGraph_datasetP_template {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (P : Pat) (DS GS : Dataset) (dst : GraphOrDefault) (j : Nat)
    (h : (datasetP E ctx mode dst.template P DS GS).hasGraph j = true) : dst = .graph j := by
  unfold datasetP at h
  obtain ⟨x, hx, hj⟩ := hasGraph_unionAll _ _ h
  simp only [List.mem_map] at hx
  obtain ⟨⟨μ, i⟩, _, rfl⟩ := hx
  exact hasGraph_datasetQP_template _ _ _ _ _ _ _ hj

/-! ## ADD -/

/-- ADD, executed under the literal policy (3.2.5: "INSERT { ( GRAPH IRIref_to )? { ?s ?p ?o } } WHERE
{ ( GRAPH IRIref_from )? { ?s ?p ?o } }"): the store grows by the dataset of the INSERT clause. -/
theorem execCore_add_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (src dst : GraphOrDefault) :
    execCore E (Policy.formal ld) ctx gs (expandAdd E src dst) =
      .ok (unionDS gs (datasetP E ctx .perSolution dst.template (src.pattern E) gs gs)) := by
  simp [expandAdd, execCore, elimWith, hTr, Policy.formal, Policy.norm, createsDisallowed,
    datasetP_empty, diffDS_empty_right]

/-- What ADD does, independently of its expansion: the graph at `dst` gains the triples of the graph
at `src`, no other graph changes, and no other graph name appears. -/
theorem add_core_spec {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (src dst : GraphOrDefault)
    (hv : ∀ t ∈ gs.graphAt src, t.valid = true) :
    ∃ res, execCore E (Policy.formal ld) ctx gs (expandAdd E src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔ t ∈ gs.graphAt d ∨ (d = dst ∧ t ∈ gs.graphAt src)) ∧
      (∀ j, GraphOrDefault.graph j ≠ dst → res.hasGraph j = gs.hasGraph j) ∧
      (∀ j, dst = .graph j → (∃ t, t ∈ gs.graphAt src) → res.hasGraph j = true) := by
  refine ⟨_, execCore_add_formal E ld hTr ctx gs src dst, ?_, ?_, ?_⟩
  · intro d t
    rw [mem_graphAt_unionDS, mem_graphAt_datasetP_spo E hF ctx _ gs gs src dst d hv]
  · intro j hj
    rw [hasGraph_unionDS]
    cases hg : (datasetP E ctx .perSolution dst.template (src.pattern E) gs gs).hasGraph j
    · simp
    · exact absurd (hasGraph_datasetP_template E _ _ _ _ _ _ _ hg).symm hj
  · intro j hj ⟨t, ht⟩
    apply hasGraph_of_mem (t := t)
    rw [mem_graphAt_unionDS, mem_graphAt_datasetP_spo E hF ctx _ gs gs src dst _ hv]
    exact Or.inr ⟨hj.symm, ht⟩

/-- `execOp` on ADD, COPY, MOVE under the literal policy (no failure on a missing source). -/
theorem execOp_add_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (s : Bool) (src dst : GraphOrDefault) :
    execOp E (Policy.formal ld) ctx gs (.add s src dst) =
      Outcome.silently s gs (execCoreList E (Policy.formal ld) ctx gs [expandAdd E src dst]) := by
  simp [execOp, Policy.formal]

theorem execOp_copy_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (s : Bool) (src dst : GraphOrDefault) :
    execOp E (Policy.formal ld) ctx gs (.copy s src dst) =
      (if src = dst then .ok gs
       else Outcome.silently s gs (execCoreList E (Policy.formal ld) ctx gs (expandCopy E src dst))) := by
  simp [execOp, Policy.formal]

theorem execOp_move_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (s : Bool) (src dst : GraphOrDefault) :
    execOp E (Policy.formal ld) ctx gs (.move s src dst) =
      (if src = dst then .ok gs
       else Outcome.silently s gs (execCoreList E (Policy.formal ld) ctx gs (expandMoveS E s src dst))) := by
  simp [execOp, Policy.formal]

/-- ADD as an operation (3.2.5), under the literal policy, for a source whose triples are valid RDF. -/
theorem add_spec {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (s : Bool)
    (src dst : GraphOrDefault) (hv : ∀ t ∈ gs.graphAt src, t.valid = true) :
    ∃ res, execOp E (Policy.formal ld) ctx gs (.add s src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔ t ∈ gs.graphAt d ∨ (d = dst ∧ t ∈ gs.graphAt src)) ∧
      (∀ j, GraphOrDefault.graph j ≠ dst → res.hasGraph j = gs.hasGraph j) ∧
      (∀ j, dst = .graph j → (∃ t, t ∈ gs.graphAt src) → res.hasGraph j = true) := by
  obtain ⟨res, h1, h2, h3, h4⟩ := add_core_spec E hF ld hTr ctx gs src dst hv
  refine ⟨res, ?_, h2, h3, h4⟩
  rw [execOp_add_formal]
  simp [execCoreList, h1, Outcome.silently]

/-! ## DROP, COPY, MOVE -/

theorem graphAt_opDrop (gs : GraphStore) (i : Nat) (d : GraphOrDefault) :
    (opDrop gs i).graphAt d = if d = .graph i then [] else gs.graphAt d := by
  unfold opDrop
  cases hl : lookupG gs.named i with
  | none =>
    cases d with
    | default => simp [Dataset.graphAt]
    | graph j =>
      by_cases e : j = i
      · subst e; simp [Dataset.graphAt, hl]
      · simp [Dataset.graphAt, e]
  | some g =>
    cases d with
    | default => simp [Dataset.graphAt]
    | graph j =>
      have := lookupG_filter (fun j => decide (j ≠ i)) gs.named j
      simp only [Dataset.graphAt]
      rw [this]
      by_cases e : j = i
      · subst e; simp
      · simp [e]

theorem hasGraph_opDrop (gs : GraphStore) (i j : Nat) (h : j ≠ i) :
    (opDrop gs i).hasGraph j = gs.hasGraph j := by
  unfold opDrop Dataset.hasGraph
  cases hl : lookupG gs.named i with
  | none => simp
  | some g =>
    have := lookupG_filter (fun j => decide (j ≠ i)) gs.named j
    rw [this]
    simp [h]

/-- DROP of a graph that exists or with SILENT (3.2.2), under the literal policy: the graph at `ref`
is gone, the others are unchanged, and no other name changes. -/
theorem drop_spec {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (s : Bool) (ref : GraphOrDefault) (h : s = true ∨ ref.exists gs = true) :
    ∃ gs', execCore E (Policy.formal ld) ctx gs (.drop s ref.toRef) = .ok gs' ∧
      (∀ d t, t ∈ gs'.graphAt d ↔ d ≠ ref ∧ t ∈ gs.graphAt d) ∧
      (∀ j, GraphOrDefault.graph j ≠ ref → gs'.hasGraph j = gs.hasGraph j) := by
  cases ref with
  | default =>
    refine ⟨⟨[], gs.named⟩, by simp [execCore, GraphOrDefault.toRef, Policy.formal, Policy.norm, opDropdef, opCleardef], ?_, ?_⟩
    · intro d t
      cases d <;> simp [Dataset.graphAt]
    · intro j _; simp [Dataset.hasGraph]
  | graph i =>
    by_cases hg : gs.hasGraph i = true
    · refine ⟨opDrop gs i, ?_, ?_, ?_⟩
      · simp [execCore, GraphOrDefault.toRef, Policy.formal, Policy.norm, hg]
      · intro d t
        rw [graphAt_opDrop]
        by_cases e : d = .graph i
        · simp [e]
        · simp [e]
      · intro j hj
        exact hasGraph_opDrop gs i j (fun e => hj (by rw [e]))
    · have hg' : gs.hasGraph i = false := by simpa using hg
      have hs : s = true := by
        rcases h with h | h
        · exact h
        · simp [GraphOrDefault.exists, hg'] at h
      subst hs
      refine ⟨gs, ?_, ?_, fun _ _ => rfl⟩
      · simp [execCore, GraphOrDefault.toRef, Policy.formal, Policy.norm, hg', Outcome.silently]
      · intro d t
        have := graphAt_of_hasGraph_false hg'
        by_cases e : d = .graph i
        · subst e; simp [this]
        · simp [e]

theorem execCoreList_append {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat)
    (a b : List (Update1 Pat)) : ∀ gs : GraphStore,
    execCoreList E P ctx gs (a ++ b) =
      (match execCoreList E P ctx gs a with
       | .ok g => execCoreList E P ctx g b
       | .failure => .failure) := by
  induction a with
  | nil => intro gs; simp [execCoreList]
  | cons o r ih =>
    intro gs
    simp only [List.cons_append, execCoreList]
    cases execCore E P ctx gs o with
    | failure => rfl
    | ok g => exact ih g

/-- The expansion of COPY (3.2.3), as a list of core operations, does what COPY is meant to do: the
destination graph becomes the source graph, every other graph stays, the source is unchanged. -/
theorem copy_core_spec {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (src dst : GraphOrDefault)
    (hne : src ≠ dst) (hv : ∀ t ∈ gs.graphAt src, t.valid = true) :
    ∃ res, execCoreList E (Policy.formal ld) ctx gs (expandCopy E src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔ (d = dst ∧ t ∈ gs.graphAt src) ∨ (d ≠ dst ∧ t ∈ gs.graphAt d)) ∧
      (∀ j, GraphOrDefault.graph j ≠ dst → res.hasGraph j = gs.hasGraph j) ∧
      (∀ j, dst = .graph j → (∃ t, t ∈ gs.graphAt src) → res.hasGraph j = true) := by
  obtain ⟨g1, hd1, hd2, hd3⟩ := drop_spec E ld ctx gs true dst (Or.inl rfl)
  have hv' : ∀ t ∈ g1.graphAt src, t.valid = true := by
    intro t ht
    rw [hd2] at ht
    exact hv t ht.2
  obtain ⟨res, ha1, ha2, ha3, ha4⟩ := add_core_spec E hF ld hTr ctx g1 src dst hv'
  have hsrc : ∀ t, t ∈ g1.graphAt src ↔ t ∈ gs.graphAt src := by
    intro t; rw [hd2]; simp [hne]
  refine ⟨res, ?_, ?_, ?_, ?_⟩
  · simp [expandCopy, execCoreList, hd1, ha1]
  · intro d t
    rw [ha2, hd2, hsrc]
    by_cases e : d = dst
    · simp [e]
    · simp [e]
  · intro j hj
    rw [ha3 j hj, hd3 j hj]
  · intro j hj ⟨t, ht⟩
    exact ha4 j hj ⟨t, (hsrc t).2 ht⟩

/-- COPY as an operation (3.2.3), onto a different graph. -/
theorem copy_spec {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (s : Bool)
    (src dst : GraphOrDefault) (hne : src ≠ dst) (hv : ∀ t ∈ gs.graphAt src, t.valid = true) :
    ∃ res, execOp E (Policy.formal ld) ctx gs (.copy s src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔ (d = dst ∧ t ∈ gs.graphAt src) ∨ (d ≠ dst ∧ t ∈ gs.graphAt d)) ∧
      (∀ j, GraphOrDefault.graph j ≠ dst → res.hasGraph j = gs.hasGraph j) ∧
      (∀ j, dst = .graph j → (∃ t, t ∈ gs.graphAt src) → res.hasGraph j = true) := by
  obtain ⟨res, h1, h2, h3, h4⟩ := copy_core_spec E hF ld hTr ctx gs src dst hne hv
  refine ⟨res, ?_, h2, h3, h4⟩
  rw [execOp_copy_formal, if_neg hne]
  simp [h1, Outcome.silently]

/-- MOVE as an operation (3.2.4), onto a different graph, for a source that exists or with SILENT:
the destination becomes the source graph, the source graph is removed, every other graph stays. -/
theorem move_spec {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (s : Bool)
    (src dst : GraphOrDefault) (hne : src ≠ dst) (hv : ∀ t ∈ gs.graphAt src, t.valid = true)
    (hex : s = true ∨ src.exists gs = true) :
    ∃ res, execOp E (Policy.formal ld) ctx gs (.move s src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔
        (d = dst ∧ t ∈ gs.graphAt src) ∨ (d ≠ dst ∧ d ≠ src ∧ t ∈ gs.graphAt d)) := by
  obtain ⟨g1, h1, h2, h3, _⟩ := copy_core_spec E hF ld hTr ctx gs src dst hne hv
  have hex' : s = true ∨ src.exists g1 = true := by
    rcases hex with h | h
    · exact Or.inl h
    · right
      cases src with
      | default => rfl
      | graph j =>
        simp only [GraphOrDefault.exists] at h ⊢
        have := h3 j hne
        rw [this]; exact h
  obtain ⟨res, h4, h5, _⟩ := drop_spec E ld ctx g1 s src hex'
  refine ⟨res, ?_, ?_⟩
  · rw [execOp_move_formal, if_neg hne]
    simp only [expandMoveS, execCoreList_append, h1]
    simp [execCoreList, h4, Outcome.silently]
  · intro d t
    rw [h5, h2]
    by_cases e : d = dst
    · subst e
      constructor
      · rintro ⟨_, h | ⟨h, _⟩⟩
        · exact Or.inl h
        · exact absurd rfl h
      · rintro (h | ⟨h, _⟩)
        · exact ⟨hne.symm, Or.inl h⟩
        · exact absurd rfl h
    · constructor
      · rintro ⟨h1, h | ⟨_, h'⟩⟩
        · exact absurd h.1 e
        · exact Or.inr ⟨e, h1, h'⟩
      · rintro (h | ⟨_, h1, h'⟩)
        · exact absurd h.1 e
        · exact ⟨h1, Or.inr ⟨e, h'⟩⟩

/-- COPY and MOVE of a graph onto itself perform no operation (3.2.3, 3.2.4). -/
theorem move_self_noop {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat) (gs : GraphStore)
    (g : GraphOrDefault) (h : P.failOnMissingSource = false) :
    execOp E P ctx gs (.move false g g) = .ok gs := by
  simp [execOp, h]

/-- The repair of NSUE-4: `MOVE SILENT` and `COPY SILENT` of a graph that does not exist agree (both
drop the destination, or both do nothing when source and destination are the same name). -/
theorem move_silent_eq_copy_silent_missing {Pat : Type} (E : Params Pat) (hF : SpoFaithful E)
    (ld : Nat → Option Graph) (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore)
    (i : Nat) (hmiss : gs.hasGraph i = false) (dst : GraphOrDefault) :
    execOp E (Policy.formal ld) ctx gs (.move true (.graph i) dst) =
      execOp E (Policy.formal ld) ctx gs (.copy true (.graph i) dst) := by
  by_cases hd : GraphOrDefault.graph i = dst
  · subst hd; rw [execOp_move_formal, execOp_copy_formal]; simp
  · have hv : ∀ t ∈ gs.graphAt (.graph i), t.valid = true := by
      intro t ht; rw [graphAt_of_hasGraph_false hmiss] at ht; simp at ht
    obtain ⟨g1, h1, h2, h3, _⟩ := copy_core_spec E hF ld hTr ctx gs (.graph i) dst hd hv
    have hres : g1.hasGraph i = false := by
      rw [h3 i hd]; exact hmiss
    rw [execOp_move_formal, execOp_copy_formal, if_neg hd, if_neg hd]
    simp only [expandMoveS, execCoreList_append, h1]
    simp [execCoreList, execCore, GraphOrDefault.toRef, hres, Outcome.silently, Policy.norm, Policy.formal]

/-! ## The small evaluator meets `SpoFaithful` -/

theorem matchTP_spo (t : Triple) : matchTP [] spo t = some (solOf t) := by
  obtain ⟨s, p, o⟩ := t
  simp [matchTP, matchVT, spo, lookupMu, solOf]

theorem mem_bgpFrom_spo (g : Graph) (μ : Mu) :
    μ ∈ bgpFrom g [] [spo] ↔ ∃ t ∈ g, μ = solOf t := by
  simp only [bgpFrom, List.mem_flatMap, List.mem_filterMap, matchTP_spo, Option.some.injEq,
    List.mem_singleton]
  constructor
  · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- The small evaluator of the examples satisfies the hypothesis `SpoFaithful`. -/
theorem miniE_spoFaithful : SpoFaithful miniE := by
  intro ds g μ
  cases g with
  | default =>
    simp only [miniE, GraphOrDefault.pattern, evalS, Dataset.graphAt]
    exact mem_bgpFrom_spo _ _
  | graph i =>
    simp only [miniE, GraphOrDefault.pattern, evalS, Dataset.graphAt]
    cases hl : lookupG ds.named i with
    | none => simp
    | some g => simpa using mem_bgpFrom_spo g μ

/-- The theorems for ADD / COPY / MOVE instantiated at the small evaluator: no hypothesis on `eval'`
remains except the harmless `trDataset` (USING-free requests run against the store itself). -/
theorem miniE_trDataset : ∀ gs, miniE.trDataset gs [] = gs := defaultTrDataset_nil

theorem miniE_add_spec (ctx : Nat × Nat) (gs : GraphStore) (s : Bool) (src dst : GraphOrDefault)
    (hv : ∀ t ∈ gs.graphAt src, t.valid = true) :
    ∃ res, execOp miniE (Policy.formal) ctx gs (.add s src dst) = .ok res ∧
      (∀ d t, t ∈ res.graphAt d ↔ t ∈ gs.graphAt d ∨ (d = dst ∧ t ∈ gs.graphAt src)) :=
  let ⟨res, h1, h2, _⟩ := add_spec miniE miniE_spoFaithful (fun _ => none) miniE_trDataset ctx gs s src dst hv
  ⟨res, h1, h2⟩

/-! ## CLEAR GRAPH versus DELETE (3.1.5) -/

theorem graphAt_opClear (gs : GraphStore) (i : Nat) (d : GraphOrDefault) :
    (opClear gs i).graphAt d = if d = .graph i then [] else gs.graphAt d := by
  unfold opClear
  cases hl : lookupG gs.named i with
  | none =>
    cases d with
    | default => simp [Dataset.graphAt]
    | graph j =>
      by_cases e : j = i
      · subst e; simp [Dataset.graphAt, hl]
      · simp [Dataset.graphAt, e]
  | some g =>
    cases d with
    | default => simp [Dataset.graphAt]
    | graph j =>
      have h := lookupG_map_key (fun j g => if j = i then [] else g) gs.named j
      have e1 : (gs.named.map (fun p => if p.1 = i then (p.1, ([] : Graph)) else p)) =
          gs.named.map (fun p => (p.1, (fun j g => if j = i then ([] : Graph) else g) p.1 p.2)) := by
        apply List.map_congr_left
        intro p _
        by_cases e : p.1 = i <;> simp [e]
      simp only [Dataset.graphAt]
      rw [e1, h]
      by_cases e : j = i
      · subst e; simp [hl]
      · simp [e]

theorem hasGraph_opClear (gs : GraphStore) (i j : Nat) : (opClear gs i).hasGraph j = gs.hasGraph j := by
  unfold opClear Dataset.hasGraph
  cases hl : lookupG gs.named i with
  | none => simp
  | some g =>
    have h := lookupG_map_key (fun j g => if j = i then [] else g) gs.named j
    have e1 : (gs.named.map (fun p => if p.1 = i then (p.1, ([] : Graph)) else p)) =
        gs.named.map (fun p => (p.1, (fun j g => if j = i then ([] : Graph) else g) p.1 p.2)) := by
      apply List.map_congr_left
      intro p _
      by_cases e : p.1 = i <;> simp [e]
    rw [e1, h]
    cases lookupG gs.named j <;> simp

/-- 3.1.5: "`CLEAR GRAPH IRIref` in principle has the same effect as `DELETE { GRAPH IRIref { ?s ?p ?o } }
WHERE { GRAPH IRIref { ?s ?p ?o } }`": on a store that has the graph, the two operations give stores with
the same graph at every reference and the same graph names (the DELETE form is the Table 1 row
`OpDeleteInsert(GS, GS, QP, {}, P)`). -/
theorem clear_graph_eq_delete {Pat : Type} (E : Params Pat) (hF : SpoFaithful E) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore) (i : Nat)
    (hex : gs.hasGraph i = true) (hv : ∀ t ∈ gs.graphAt (.graph i), t.valid = true) :
    ∃ r r', execOp E (Policy.formal ld) ctx gs (.clear false (.graph i)) = .ok r ∧
      execOp E (Policy.formal ld) ctx gs
        (.modify none (.delOnly (.graph (.iri i) [spo])) [] (E.graphP (.iri i) (E.bgp [spo]))) = .ok r' ∧
      (∀ d t, t ∈ r.graphAt d ↔ t ∈ r'.graphAt d) ∧ (∀ j, r.hasGraph j = r'.hasGraph j) := by
  refine ⟨opClear gs i, _, ?_, execOp_modify_delOnly_formal E ld hTr ctx gs _ _, ?_, ?_⟩
  · simp [execOp, execCore, Policy.formal, Policy.norm, hex]
  · intro d t
    unfold opDeleteInsert
    have key : t ∈ (datasetP E ctx .perSolution (.graph (.iri i) [spo]) (E.graphP (.iri i) (E.bgp [spo]))
        gs gs).graphAt d ↔ d = .graph i ∧ t ∈ gs.graphAt (.graph i) :=
      mem_graphAt_datasetP_spo E hF ctx _ gs gs (.graph i) (.graph i) d hv t
    rw [mem_graphAt_unionDS, mem_graphAt_diffDS, graphAt_opClear, key]
    have hemp : t ∈ (datasetP E ctx .perSolution .empty (E.graphP (.iri i) (E.bgp [spo])) gs gs).graphAt d ↔ False := by
      rw [datasetP_empty, graphAt_empty]; simp
    rw [hemp]
    by_cases e : d = .graph i
    · simp [e]
    · simp [e]
  · intro j
    unfold opDeleteInsert
    rw [hasGraph_opClear, hasGraph_unionDS, hasGraph_diffDS, datasetP_empty]
    simp [Dataset.hasGraph, Dataset.empty, lookupG]

/-! ## Implicit creation behaves as CREATE (3.1) -/

theorem graphAt_opCreate (gs : GraphStore) (i : Nat) (d : GraphOrDefault) :
    (opCreate gs i).graphAt d = gs.graphAt d := by
  unfold opCreate
  cases hl : lookupG gs.named i with
  | none =>
    cases d with
    | default => simp [Dataset.graphAt]
    | graph j =>
      simp only [Dataset.graphAt, lookupG_append]
      cases hj : lookupG gs.named j with
      | some g => simp
      | none =>
        by_cases e : i = j
        · subst e; simp [lookupG, hl] at hj ⊢
        · simp [lookupG, e]
  | some g => rfl

theorem hasGraph_opCreate (gs : GraphStore) (i j : Nat) :
    (opCreate gs i).hasGraph j = (gs.hasGraph j || decide (j = i)) := by
  unfold opCreate Dataset.hasGraph
  cases hl : lookupG gs.named i with
  | none =>
    simp only [lookupG_append]
    cases hj : lookupG gs.named j with
    | some g => simp
    | none =>
      by_cases e : i = j
      · subst e; simp [lookupG]
      · have e' : ¬ j = i := fun h => e h.symm
        simp [lookupG, e, e']
  | some g =>
    by_cases e : j = i
    · subst e; simp [hl]
    · simp [e]

/-- 3.1: "If a graph is created implicitly by an update operation, then the behavior of the Graph Store
MUST be functionally equivalent to its behavior if the graph had been created explicitly by a CREATE
operation": inserting a dataset that names the graph `i` into a store gives the same graphs and the
same graph names as running CREATE of `i` first and then the insertion. -/
theorem implicit_creation_eq_create (gs ins : Dataset) (i : Nat) (hi : ins.hasGraph i = true) :
    (∀ d t, t ∈ (unionDS gs ins).graphAt d ↔ t ∈ (unionDS (opCreate gs i) ins).graphAt d) ∧
    (∀ j, (unionDS gs ins).hasGraph j = (unionDS (opCreate gs i) ins).hasGraph j) := by
  refine ⟨fun d t => ?_, fun j => ?_⟩
  · rw [mem_graphAt_unionDS, mem_graphAt_unionDS, graphAt_opCreate]
  · rw [hasGraph_unionDS, hasGraph_unionDS, hasGraph_opCreate]
    by_cases e : j = i
    · subst e; simp [hi]
    · simp [e]

end Owl2Verify.SemWeb.Full.SparqlUpdate
