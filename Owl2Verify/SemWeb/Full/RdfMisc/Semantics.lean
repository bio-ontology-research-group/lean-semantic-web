import Owl2Verify.SemWeb.Full.RdfMisc.Core

/-!
  Owl2Verify.SemWeb.Full.RdfMisc.Semantics

  RDF 1.1: On Semantics of RDF Datasets (W3C Working Group Note, 25 February 2014),
  Sections 3.1 to 3.8: every candidate dataset semantics of the note as a `DSem` (a type of
  dataset-interpretations and a satisfaction relation), with the general properties the note
  states about each, proved where the statement is precise.  Worked examples are in
  `RdfMisc.DatasetExamples`.

  Modelling notes.
  * 3.3: "I(n) = (n,g)" needs the named-graph pair itself in the universe IR.  A
    dataset-interpretation therefore carries a map `quote` from pairs into the carrier that
    is injective up to set equality of graphs, lands in IR, and never yields a literal value
    (a pair is not a data value).  The variant "the graph name denotes the RDF graph" uses
    `quoteG` from graphs.
  * 3.4: "[I+A](n) is an RDF graph" needs to know which resources are RDF graphs:
    a dataset-interpretation carries `graphOf : U → Option Graph`.
  * 3.5: the dereferencing function `d` is a parameter (the state of the Web).
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc

/-! ## 3.1 Named graphs have no meaning -/

/-- 3.1.1: "a dataset-interpretation with respect to E is an E-interpretation.  Given an
    interpretation I and a dataset D having default graph G and named graphs NG, I(D) is true
    if and only if I(G) is true." -/
def noMeaningSem (E : Regime) : DSem where
  DI := { I : Interp // E.isInterp I }
  sat I D := graphTrue I.1 D.dg

/-- Section 3 commonality for 3.1. -/
theorem noMeaning_agrees (E : Regime) : (noMeaningSem E).AgreesOnPlain E := by
  intro g h
  exact ⟨fun H I hI hg => H ⟨I, hI⟩ hg, fun H I hg => H I.1 I.2 hg⟩

/-- 3.1: "any datasets that have equivalent default graphs are dataset-equivalent". -/
theorem noMeaning_equiv_of_dg (E : Regime) (D D' : Dataset) (h : E.Equiv D.dg D'.dg) :
    (noMeaningSem E).Equiv D D' :=
  ⟨fun I hI => h.1 I.1 I.2 hI, fun I hI => h.2 I.1 I.2 hI⟩

/-- 3.1: "arbitrary modifications of the named graphs in a graph store always yield a
    logically equivalent dataset". -/
theorem noMeaning_ng_irrelevant (E : Regime) (g : Graph) (ng ng' : List NamedGraph) :
    (noMeaningSem E).Equiv ⟨g, ng⟩ ⟨g, ng'⟩ :=
  ⟨fun _ h => h, fun _ h => h⟩

/-! ## 3.2 Default graph as union or as merge -/

/-- 3.2.1: "I(D) is true if and only if I(G) is true and for all ng in NG, I(ng) is true". -/
def mergeSem (E : Regime) : DSem where
  DI := { I : Interp // E.isInterp I }
  sat I D := graphTrue I.1 D.dg ∧ ∀ p ∈ D.ng, graphTrue I.1 p.2

/-- 3.2.2: "I(D) is true if and only if I(H) is true where H is the union of all the RDF
    graphs, named or default, appearing in D". -/
def unionSem (E : Regime) : DSem where
  DI := { I : Interp // E.isInterp I }
  sat I D := graphTrue I.1 D.union

/-- 3.2.2, alternative presentation: "I(D) is true if and only if [I+A](D) is true for some
    mapping A from blank(D) to the set of resources in I" ([I+A](D): every graph of D true
    under [I+A]; graph names play no role in this semantics). -/
def unionAltSat (I : Interp) (D : Dataset) : Prop :=
  ∃ A : I.Assign, ∀ g ∈ D.graphs, graphTrueA I A.1 g

theorem graphTrueA_union (I : Interp) (A : Nat → I.U) (D : Dataset) :
    graphTrueA I A D.union ↔ ∀ g ∈ D.graphs, graphTrueA I A g := by
  unfold Dataset.union Dataset.graphs
  rw [graphTrueA_append]
  constructor
  · intro ⟨h1, h2⟩ g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h1
    · intro t ht
      exact h2 t (List.mem_flatten.2 ⟨g, hg, ht⟩)
  · intro H
    refine ⟨H _ (List.mem_cons_self ..), ?_⟩
    intro t ht
    obtain ⟨g, hg, ht⟩ := List.mem_flatten.1 ht
    exact H g (List.mem_cons_of_mem _ hg) t ht

/-- The two presentations of 3.2.2 agree. -/
theorem union_alt (I : Interp) (D : Dataset) : graphTrue I D.union ↔ unionAltSat I D :=
  ⟨fun ⟨A, h⟩ => ⟨A, (graphTrueA_union I A.1 D).1 h⟩,
   fun ⟨A, h⟩ => ⟨A, (graphTrueA_union I A.1 D).2 h⟩⟩

/-- Union truth implies merge truth (one assignment serves every graph). -/
theorem union_implies_merge (E : Regime) (I : (unionSem E).DI) (D : Dataset)
    (h : (unionSem E).sat I D) : (mergeSem E).sat I D := by
  obtain ⟨A, hA⟩ := h
  have H := (graphTrueA_union I.1 A.1 D).1 hA
  refine ⟨⟨A, H _ (List.mem_cons_self ..)⟩, fun p hp => ⟨A, H _ ?_⟩⟩
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)

/-! ### Merge of a list of graphs, and the equivalence claimed in 3.2.1 -/

/-- Rename the blank nodes of a term. -/
def Term.rename (f : Nat → Nat) : Term → Term
  | .bnode n => .bnode (f n)
  | t => t

/-- Rename the blank nodes of a graph. -/
def Graph.rename (f : Nat → Nat) (g : Graph) : Graph :=
  g.map (fun t => ⟨t.s.rename f, t.p.rename f, t.o.rename f⟩)

/-- The merge of graphs `gs` (RDF 1.1 Semantics 5.3: union after standardising blank nodes
    apart): blank node `n` of the `j`-th graph becomes `j + n * L` (`L` the number of
    graphs), so no two graphs share a blank node. -/
def mergeGraphs (gs : List Graph) : Graph :=
  (List.range gs.length).flatMap (fun j => (gs.getD j []).rename (fun n => j + n * gs.length))

theorem den_rename (I : Interp) (A : Nat → I.U) (f : Nat → Nat) (x : Term) :
    den I A (x.rename f) = den I (A ∘ f) x := by
  cases x <;> rfl

theorem graphTrueA_rename (I : Interp) (A : Nat → I.U) (f : Nat → Nat) (g : Graph) :
    graphTrueA I A (g.rename f) ↔ graphTrueA I (A ∘ f) g := by
  unfold graphTrueA Graph.rename tripleTrue
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    den_rename]

/-- 3.2.1: "This is equivalent to I(D) is true if I(H) is true where H is the merge of all the
    RDF graphs, named or default, appearing in D." -/
theorem graphs_true_iff_merge (I : Interp) (gs : List Graph) :
    (∀ g ∈ gs, graphTrue I g) ↔ graphTrue I (mergeGraphs gs) := by
  constructor
  · intro H
    have H' : ∀ j, ∃ A : I.Assign, j < gs.length → graphTrueA I A.1 (gs.getD j []) := by
      intro j
      by_cases hj : j < gs.length
      · have hm : gs.getD j [] ∈ gs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        obtain ⟨A, hA⟩ := H _ hm
        exact ⟨A, fun _ => hA⟩
      · obtain ⟨x, hx⟩ := I.ne
        exact ⟨⟨fun _ => x, fun _ => hx⟩, fun h => absurd h hj⟩
    let As := fun j => Classical.choose (H' j)
    have hAs := fun j => Classical.choose_spec (H' j)
    let L := gs.length
    let B : Nat → I.U := fun m => (As (m % L)).1 (m / L)
    refine ⟨⟨B, fun m => (As (m % L)).2 _⟩, ?_⟩
    intro t ht
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht
    have hjL : j < L := List.mem_range.1 hj
    have hB : B ∘ (fun n => j + n * L) = (As j).1 := by
      funext n
      have hpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hjL
      simp only [Function.comp, B]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjL, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hjL, Nat.zero_add]
    have := (graphTrueA_rename I B (fun n => j + n * L) (gs.getD j [])).2
      (by rw [hB]; exact hAs j hjL)
    exact this t ht
  · intro ⟨A, hA⟩ g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hsub : graphTrueA I A.1 ((gs.getD j []).rename (fun n => j + n * gs.length)) :=
      fun t ht => hA t (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ht⟩)
    rw [graphTrueA_rename] at hsub
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hsub
    simp only [Option.getD_some] at hsub
    exact ⟨⟨A.1 ∘ _, fun n => A.2 _⟩, hsub⟩

/-- 3.2.1 restated for datasets: merge semantics = truth of the merge of all graphs. -/
theorem mergeSem_iff (E : Regime) (I : (mergeSem E).DI) (D : Dataset) :
    (mergeSem E).sat I D ↔ graphTrue I.1 (mergeGraphs D.graphs) := by
  rw [← graphs_true_iff_merge]
  unfold Dataset.graphs
  constructor
  · intro ⟨h1, h2⟩ g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      exact h2 p hp
  · intro H
    exact ⟨H _ (List.mem_cons_self ..),
      fun p hp => H _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))⟩

/-- Section 3 commonality for 3.2 (both versions). -/
theorem merge_agrees (E : Regime) : (mergeSem E).AgreesOnPlain E := by
  intro g h
  constructor
  · intro H I hI hg
    exact (H ⟨I, hI⟩ ⟨hg, fun _ hp => nomatch hp⟩).1
  · intro H I ⟨hg, _⟩
    exact ⟨H I.1 I.2 hg, fun _ hp => nomatch hp⟩

theorem union_ofGraph (g : Graph) : (Dataset.ofGraph g).union = g := by
  simp [Dataset.union, Dataset.ofGraph]

theorem union_agrees (E : Regime) : (unionSem E).AgreesOnPlain E := by
  intro g h
  constructor
  · intro H I hI hg
    have := H ⟨I, hI⟩ (by show graphTrue I _; rw [union_ofGraph]; exact hg)
    simpa [unionSem, union_ofGraph] using this
  · intro H I hg
    show graphTrue I.1 _
    rw [union_ofGraph]
    exact H I.1 I.2 (by simpa [unionSem, union_ofGraph] using hg)

/-! ## 3.3 The graph name denotes the named graph or the graph -/

/-- 3.3.1: a dataset-interpretation "is an E-interpretation extended to named graphs and
    datasets": the pairs `(n,g)` are elements of IR, given by `quote`. -/
structure PairInterp (E : Regime) where
  I : Interp
  isE : E.isInterp I
  quote : NamedGraph → I.U
  /-- Two pairs are the same element iff same name and same set of triples. -/
  quote_inj : ∀ p q, quote p = quote q → p.1 = q.1 ∧ sameSet p.2 q.2
  quote_set : ∀ p q : NamedGraph, p.1 = q.1 → sameSet p.2 q.2 → quote p = quote q
  /-- "I(n) = (n,g)" with I(n) ∈ IR: the pair is a resource. -/
  quote_ir : ∀ p, I.IR (quote p)
  /-- A named-graph pair is not a literal value. -/
  quote_not_lv : ∀ p, ¬ I.LV (quote p)

/-- 3.3.1, first bullet: "if (n,g) is a named graph where the graph name is an IRI, then
    I(n,g) is true if and only if I(n) = (n,g)". -/
def PairInterp.ngTrue {E : Regime} (J : PairInterp E) (u : String) (g : Graph) : Prop :=
  J.I.IS u = J.quote (.iri u, g)

/-- 3.3.1, second bullet: "I(D) is true if and only if there exists a mapping from blank
    nodes to the universe IR of I such that [I+A](DG) is true and for all named graph (n,g)
    in NG, [I+A](n) = (n,g)". -/
def pairSem (E : Regime) : DSem where
  DI := PairInterp E
  sat J D := ∃ A : J.I.Assign, graphTrueA J.I A.1 D.dg ∧
    ∀ p ∈ D.ng, den J.I A.1 p.1 = some (J.quote p)

/-- The dataset clause agrees with the first bullet on IRI-named pairs. -/
theorem pairSem_ng_iri (E : Regime) (J : PairInterp E) (u : String) (g : Graph) :
    (pairSem E).sat J ⟨[], [(.iri u, g)]⟩ ↔ J.ngTrue u g := by
  constructor
  · intro ⟨A, _, h⟩
    have := h _ (List.mem_singleton.2 rfl)
    simpa [den, PairInterp.ngTrue] using this
  · intro h
    obtain ⟨x, hx⟩ := J.I.ne
    refine ⟨⟨fun _ => x, fun _ => hx⟩, graphTrueA_nil _ _, ?_⟩
    intro p hp
    rw [List.mem_singleton.1 hp]
    simpa [den, PairInterp.ngTrue] using h

/-- 3.3.3 variant: "the graph name denotes the RDF graph itself, rather than the pair". -/
structure GraphInterp (E : Regime) where
  I : Interp
  isE : E.isInterp I
  quoteG : Graph → I.U
  quoteG_inj : ∀ g h, quoteG g = quoteG h → sameSet g h
  quoteG_set : ∀ g h, sameSet g h → quoteG g = quoteG h
  quoteG_ir : ∀ g, I.IR (quoteG g)
  quoteG_not_lv : ∀ g, ¬ I.LV (quoteG g)

/-- 3.3.3 variant, satisfaction. -/
def graphNameSem (E : Regime) : DSem where
  DI := GraphInterp E
  sat J D := ∃ A : J.I.Assign, graphTrueA J.I A.1 D.dg ∧
    ∀ p ∈ D.ng, den J.I A.1 p.1 = some (J.quoteG p.2)

/-- 3.3.3 variant: "two occurrences of the same graph in different named graph pairs
    actually identify the same thing.  Thus, the graph names associated with the same RDF
    graphs are interchangeable". -/
theorem graphName_interchangeable (E : Regime) (J : GraphInterp E) (D : Dataset)
    (A : J.I.Assign) (h : ∀ p ∈ D.ng, den J.I A.1 p.1 = some (J.quoteG p.2))
    (n1 n2 : Term) (g1 g2 : Graph) (h1 : (n1, g1) ∈ D.ng) (h2 : (n2, g2) ∈ D.ng)
    (hs : sameSet g1 g2) : den J.I A.1 n1 = den J.I A.1 n2 := by
  rw [h _ h1, h _ h2, J.quoteG_set _ _ hs]

/-- Section 3 commonality, the direction that holds for every regime: graph entailment
    implies dataset entailment on datasets without named graphs (3.3). -/
theorem pair_plain_of_entails (E : Regime) (g h : Graph) (H : E.Entails g h) :
    (pairSem E).Entails (.ofGraph g) (.ofGraph h) := by
  intro J ⟨A, hA, _⟩
  obtain ⟨B, hB⟩ := H J.I J.isE ⟨A, hA⟩
  exact ⟨B, hB, fun _ hp => nomatch hp⟩

/-- `E` admits pair-quotation: every E-interpretation extends to a 3.3
    dataset-interpretation (true of regimes whose models can be enlarged; not of every
    abstract regime, since `quote` must be injective). -/
def Quotable (E : Regime) : Prop :=
  ∀ I, E.isInterp I → ∃ J : PairInterp E, J.I = I

/-- Section 3 commonality for 3.3, under `Quotable E`. -/
theorem pair_agrees (E : Regime) (hq : Quotable E) : (pairSem E).AgreesOnPlain E := by
  intro g h
  refine ⟨fun H I hI hg => ?_, pair_plain_of_entails E g h⟩
  obtain ⟨J, rfl⟩ := hq I hI
  obtain ⟨A, hA⟩ := hg
  obtain ⟨B, hB, _⟩ := H J ⟨A, hA, fun _ hp => nomatch hp⟩
  exact ⟨B, hB⟩

/-- 3.3.3 says "a named graph pair can only entail itself or a graph that is structurally
    equivalent if the graph name is a blank node".  Under the formal definition of 3.3.1 a
    pair with a blank graph name is entailed by EVERY dataset, whatever graph it holds,
    because the blank node may be mapped to that very pair (see Observations). -/
theorem pair_blank_name_vacuous (E : Regime) (D : Dataset) (b : Nat) (g : Graph) :
    (pairSem E).Entails D ⟨[], [(.bnode b, g)]⟩ := by
  intro J _
  refine ⟨⟨fun _ => J.quote (.bnode b, g), fun _ => J.quote_ir _⟩, graphTrueA_nil _ _, ?_⟩
  intro p hp
  rw [List.mem_singleton.1 hp]
  rfl

/-- 3.3.3: graph names "have to be handled almost like literals... their denotation is
    strictly fixed": two pairs with the same IRI name and different sets of triples cannot
    both be true. -/
theorem pair_iri_fixed (E : Regime) (J : PairInterp E) (u : String) (g g' : Graph)
    (h1 : J.ngTrue u g) (h2 : J.ngTrue u g') : sameSet g g' :=
  (J.quote_inj _ _ (h1.symm.trans h2)).2

/-! ## 3.4 Each named graph defines its own context -/

/-- 3.4.1: a dataset-interpretation is an E-interpretation that says which resources are
    RDF graphs ("[I+A](n) is an RDF graph"). -/
structure CtxInterp (E : Regime) where
  I : Interp
  isE : E.isInterp I
  graphOf : I.U → Option Graph

/-- 3.4.1, first bullet: "[I+A](ng) is true if [I+A](n) is an RDF graph and E-entails G". -/
def CtxInterp.ngTrue {E : Regime} (J : CtxInterp E) (A : Nat → J.I.U) (p : NamedGraph) :
    Prop :=
  ∃ x H, den J.I A p.1 = some x ∧ J.graphOf x = some H ∧ E.Entails H p.2

/-- 3.4.1, second and third bullets: "I(D) is true if there exists a mapping A ... such that
    [I+A](DG) is true and for all named graph ng in NG, [I+A](ng) is true; I(D) is false
    otherwise." -/
def ctxSem (E : Regime) : DSem where
  DI := CtxInterp E
  sat J D := ∃ A : J.I.Assign, graphTrueA J.I A.1 D.dg ∧ ∀ p ∈ D.ng, J.ngTrue A.1 p

/-- Section 3 commonality for 3.4. -/
theorem ctx_agrees (E : Regime) : (ctxSem E).AgreesOnPlain E := by
  intro g h
  constructor
  · intro H I hI ⟨A, hA⟩
    obtain ⟨B, hB, _⟩ := H ⟨I, hI, fun _ => none⟩ ⟨A, hA, fun _ hp => nomatch hp⟩
    exact ⟨B, hB⟩
  · intro H J ⟨A, hA, _⟩
    obtain ⟨B, hB⟩ := H J.I J.isE ⟨A, hA⟩
    exact ⟨B, hB, fun _ hp => nomatch hp⟩

/-- 3.4.3: "the truth of named graphs is preserved when replacing the RDF graphs inside named
    graphs with equivalent graphs". -/
theorem ctx_replace_equiv (E : Regime) (dg : Graph) (ng : List NamedGraph)
    (f : NamedGraph → NamedGraph) (hf : ∀ p, (f p).1 = p.1 ∧ E.Equiv p.2 (f p).2) :
    (ctxSem E).Equiv ⟨dg, ng⟩ ⟨dg, ng.map f⟩ := by
  constructor
  · intro J ⟨A, hA, hn⟩
    refine ⟨A, hA, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨x, H, h1, h2, h3⟩ := hn p hp
    exact ⟨x, H, by rw [(hf p).1]; exact h1, h2, E.entails_trans h3 (hf p).2.1⟩
  · intro J ⟨A, hA, hn⟩
    refine ⟨A, hA, fun p hp => ?_⟩
    obtain ⟨x, H, h1, h2, h3⟩ := hn (f p) (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact ⟨x, H, by rw [← (hf p).1]; exact h1, h2, E.entails_trans h3 (hf p).2.2⟩

/-- 3.4.3: "standard RDF inferences that can be drawn from the RDF graphs inside named
    graphs can be added to the graph associated with the graph name without impacting the
    truth of the RDF dataset" (for inferences `inf p` with `p.2 ⊨ p.2 ++ inf p`). -/
theorem ctx_add_inferences (E : Regime) (dg : Graph) (ng : List NamedGraph)
    (inf : NamedGraph → Graph) (h : ∀ p, E.Entails p.2 (p.2 ++ inf p)) :
    (ctxSem E).Equiv ⟨dg, ng⟩ ⟨dg, ng.map (fun p => (p.1, p.2 ++ inf p))⟩ :=
  ctx_replace_equiv E dg ng _ (fun p =>
    ⟨rfl, h p, entails_of_subgraph E (fun _ ht => List.mem_append.2 (Or.inl ht))⟩)

/-! ### 3.4.4 Variants -/

/-- 3.4.4, first variant: "The default graph is interpreted as universal truth, that is, for
    a named graph (n,G), I(n) E-entails the default graph." -/
def ctxUniversalSem (E : Regime) : DSem where
  DI := CtxInterp E
  sat J D := ∃ A : J.I.Assign, graphTrueA J.I A.1 D.dg ∧ ∀ p ∈ D.ng, J.ngTrue A.1 p ∧
    ∃ x H, den J.I A.1 p.1 = some x ∧ J.graphOf x = some H ∧ E.Entails H D.dg

/-- 3.4.4, second variant: "The graph name does not denote an RDF graph but a resource
    associated with an RDF graph." -/
structure CtxAssocInterp (E : Regime) where
  I : Interp
  isE : E.isInterp I
  assoc : I.U → Option Graph

/-- 3.4.4, second variant, satisfaction (same clauses as 3.4.1, reading `assoc x = some H`
    as "x is associated with H" instead of "x is H"). -/
def ctxAssocSem (E : Regime) : DSem where
  DI := CtxAssocInterp E
  sat J D := ∃ A : J.I.Assign, graphTrueA J.I A.1 D.dg ∧ ∀ p ∈ D.ng,
    ∃ x H, den J.I A.1 p.1 = some x ∧ J.assoc x = some H ∧ E.Entails H p.2

/-- 3.4.4, third variant: "Each named graph could be associated with a distinct
    E-interpretation and impose all interpretations to be true for their corresponding
    graph, in order for the dataset to be true." -/
structure CtxMultiInterp (E : Regime) where
  I : Interp
  isE : E.isInterp I
  ctx : Term → Interp
  ctx_isE : ∀ n, E.isInterp (ctx n)

/-- 3.4.4, third variant, satisfaction. -/
def ctxMultiSem (E : Regime) : DSem where
  DI := CtxMultiInterp E
  sat J D := graphTrue J.I D.dg ∧ ∀ p ∈ D.ng, graphTrue (J.ctx p.1) p.2

/-- In the third variant, contradictory named graphs do not make the dataset inconsistent as
    long as each one is E-consistent (the motivation of 3.4). -/
theorem ctxMulti_consistent (E : Regime) (D : Dataset) (hdg : E.Consistent D.dg)
    (hng : ∀ p ∈ D.ng, E.Consistent p.2) (hnodup : (D.ng.map Prod.fst).Nodup) :
    (ctxMultiSem E).Consistent D := by
  obtain ⟨I, hI, hg⟩ := hdg
  classical
  let pick : Term → Interp := fun n =>
    if h : ∃ p ∈ D.ng, p.1 = n then
      Classical.choose (hng _ (Classical.choose_spec h).1) else I
  have hpick : ∀ n, E.isInterp (pick n) := by
    intro n
    simp only [pick]
    split
    · exact (Classical.choose_spec (hng _ (Classical.choose_spec ‹∃ p ∈ D.ng, p.1 = n›).1)).1
    · exact hI
  refine ⟨⟨I, hI, pick, hpick⟩, hg, fun p hp => ?_⟩
  show graphTrue (pick p.1) p.2
  have hex : ∃ q ∈ D.ng, q.1 = p.1 := ⟨p, hp, rfl⟩
  rw [show pick p.1 = _ from dite_eq_left hex]
  have hq := Classical.choose_spec hex
  have key : ∀ (l : List NamedGraph), (l.map Prod.fst).Nodup → ∀ a ∈ l, ∀ b ∈ l,
      a.1 = b.1 → a = b := by
    intro l
    induction l with
    | nil => intro _ a ha; exact nomatch ha
    | cons c l ih =>
      intro hnd a ha b hb hab
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
      · rw [ha', hb']
      · subst ha'; exact absurd (hab ▸ List.mem_map.2 ⟨b, hb', rfl⟩) hnd.1
      · subst hb'; exact absurd (hab.symm ▸ List.mem_map.2 ⟨a, ha', rfl⟩) hnd.1
      · exact ih hnd.2 a ha' b hb' hab
  have fin : ∀ q (hq' : q ∈ D.ng), q = p →
      graphTrue (Classical.choose (hng q hq')) p.2 := by
    intro q hq' e
    subst e
    exact (Classical.choose_spec (hng _ hq')).2
  exact fin _ hq.1 (key _ hnodup _ hq.1 _ hp hq.2)

/-! ## 3.5 Named graph in a relationship with what the graph name dereferences to -/

/-- 3.5.1: the three relations "equals (respectively, is a subgraph of, is entailed by)". -/
inductive DerefRel where
  | equals
  | subgraphOf
  | entailedBy
  deriving DecidableEq, Repr

/-- 3.5.1: "Let d be the function that maps an IRI to an RDF graph that can be obtained from
    dereferencing the IRI.  For an IRI u, d(u) is empty when dereferencing returns an error or
    a document that does not encode an RDF graph."  `d` is a parameter; a blank graph name
    dereferences to nothing, read as the empty graph. -/
def dOf (d : String → Graph) : Term → Graph
  | .iri u => d u
  | _ => []

/-- 3.5.1 literally: "I(ng) is true if d(n) equals (respectively, is a subgraph of, is
    entailed by) G". -/
def relHolds (E : Regime) : DerefRel → Graph → Graph → Prop
  | .equals, dn, G => sameSet dn G
  | .subgraphOf, dn, G => subgraph dn G
  | .entailedBy, dn, G => E.Entails G dn

/-- The reverse reading, which the examples of 3.5.2 presuppose: G is a subgraph of d(n),
    G is entailed by d(n). -/
def relHoldsRev (E : Regime) : DerefRel → Graph → Graph → Prop
  | .equals, dn, G => sameSet dn G
  | .subgraphOf, dn, G => subgraph G dn
  | .entailedBy, dn, G => E.Entails dn G

/-- 3.5.1: "I(D) is true if I(DG) is true and for all named graph ng in NG, I(ng) is true;
    I(D) is false otherwise."  `rev` chooses the reverse reading of the relations. -/
def derefSem (E : Regime) (d : String → Graph) (r : DerefRel) (rev : Bool := false) :
    DSem where
  DI := { I : Interp // E.isInterp I }
  sat I D := graphTrue I.1 D.dg ∧ ∀ p ∈ D.ng,
    (if rev then relHoldsRev E r else relHolds E r) (dOf d p.1) p.2

/-- Section 3 commonality for 3.5. -/
theorem deref_agrees (E : Regime) (d : String → Graph) (r : DerefRel) (rev : Bool) :
    (derefSem E d r rev).AgreesOnPlain E := by
  intro g h
  constructor
  · intro H I hI hg
    exact (H ⟨I, hI⟩ ⟨hg, fun _ hp => nomatch hp⟩).1
  · intro H I ⟨hg, _⟩
    exact ⟨H I.1 I.2 hg, fun _ hp => nomatch hp⟩

/-- 3.5.2: "if the reasoner is offline, then the dereferencing function d ... always return
    an empty graph". -/
def offline : String → Graph := fun _ => []

/-- 3.5.2 claims that offline, under "subgraph of", "only empty named graphs can be true".
    Under the literal definition of 3.5.1 EVERY named graph is true offline. -/
theorem offline_subgraph_literal (E : Regime) (u : String) (G : Graph) :
    relHolds E .subgraphOf (dOf offline (.iri u)) G :=
  fun _ h => nomatch h

/-- 3.5.2 claims that offline, under "entailed by", "only named graphs containing axiomatic
    triples are true".  Under the literal definition every named graph is true offline. -/
theorem offline_entailedBy_literal (E : Regime) (u : String) (G : Graph) :
    relHolds E .entailedBy (dOf offline (.iri u)) G :=
  entails_nil E G

/-- 3.5.2, "equals" offline: only empty named graphs are true (both readings agree). -/
theorem offline_equals (E : Regime) (u : String) (G : Graph) :
    relHolds E .equals (dOf offline (.iri u)) G ↔ G = [] := by
  constructor
  · intro h
    cases G with
    | nil => rfl
    | cons t _ => exact nomatch ((h t).2 (List.mem_cons_self ..))
  · intro h; subst h; exact fun _ => Iff.rfl

/-- 3.5.2 under the reverse reading, "subgraph of" offline: only empty named graphs. -/
theorem offline_subgraph_rev (E : Regime) (u : String) (G : Graph) :
    relHoldsRev E .subgraphOf (dOf offline (.iri u)) G ↔ G = [] := by
  constructor
  · intro h
    cases G with
    | nil => rfl
    | cons t _ => exact nomatch (h t (List.mem_cons_self ..))
  · intro h; subst h; exact fun _ h => nomatch h

/-- 3.5.2 under the reverse reading, "entailed by" offline: exactly the named graphs that
    the empty graph entails (the "axiomatic triples"). -/
theorem offline_entailedBy_rev (E : Regime) (u : String) (G : Graph) :
    relHoldsRev E .entailedBy (dOf offline (.iri u)) G ↔ E.Entails [] G := Iff.rfl

/-- 3.5.2: "In general, if the relationship is “equals”, named graph do not provide extra
    entailments" (stated for every relation: once the named graphs hold, entailment of plain
    datasets is entailment from the default graph). -/
theorem deref_no_extra (E : Regime) (d : String → Graph) (r : DerefRel) (rev : Bool)
    (D : Dataset) (hD : ∀ p ∈ D.ng, (if rev then relHoldsRev E r else relHolds E r)
      (dOf d p.1) p.2) (h : Graph) :
    (derefSem E d r rev).Entails D (.ofGraph h) ↔ E.Entails D.dg h := by
  constructor
  · intro H I hI hg
    exact (H ⟨I, hI⟩ ⟨hg, hD⟩).1
  · intro H I ⟨hg, _⟩
    exact ⟨H I.1 I.2 hg, fun _ hp => nomatch hp⟩

/-! ## 3.6 Quad semantics -/

/-- A quad: subject, predicate, object, graph name. -/
structure Quad where
  s : Term
  p : Term
  o : Term
  g : Term
  deriving DecidableEq, Repr

/-- 3.6.1: "A quad-interpretation is a tuple (IR,IP,IEXT,IS,IL,LV) where IR, IP, IS, IL and LV
    are defined as in RDF and IEXT is a mapping from IP into the powerset of IR × IR union
    IR × IR × IR."  `IEXT2` is the binary part, `IEXT3` the ternary part. -/
structure QuadInterp where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT2 : U → U → U → Prop
  IEXT3 : U → U → U → U → Prop
  IS : String → U
  IL : Lit → Option U
  LV : U → Prop
  ne : ∃ x, IR x
  il_ir : ∀ l x, IL l = some x → IR x
  iext2_ir : ∀ p x y, IEXT2 p x y → IR x ∧ IR y
  iext3_ir : ∀ p x y z, IEXT3 p x y z → IR x ∧ IR y ∧ IR z

/-- The simple interpretation underlying a quad-interpretation (its binary part). -/
def QuadInterp.toInterp (Q : QuadInterp) : Interp :=
  ⟨Q.U, Q.IR, Q.IP, Q.IEXT2, Q.IS, Q.IL, Q.LV, Q.ne, Q.il_ir, Q.iext2_ir⟩

/-- A simple interpretation as a quad-interpretation with empty ternary part. -/
def Interp.toQuad (I : Interp) : QuadInterp :=
  ⟨I.U, I.IR, I.IP, I.IEXT, fun _ _ _ _ => False, I.IS, I.IL, I.LV, I.ne, I.il_ir,
    I.iext_ir, fun _ _ _ _ h => h.elim⟩

/-- 3.6: "Each quadruple is interpreted similarly to a triple in RDF, except that the relation
    that the predicate denotes is not indicating a binary relation but a ternary relation". -/
def quadTrue (Q : QuadInterp) (A : Nat → Q.U) (q : Quad) : Prop :=
  ∃ s p o g, den Q.toInterp A q.s = some s ∧ den Q.toInterp A q.p = some p ∧
    den Q.toInterp A q.o = some o ∧ den Q.toInterp A q.g = some g ∧
    Q.IP p ∧ Q.IEXT3 p s o g

/-- 3.6: "considering named graph as sets of quadruples, having the subject, predicate and
    object of the triples as first three components, and the graph IRI as the fourth". -/
def Dataset.quads (D : Dataset) : List Quad :=
  D.ng.flatMap (fun p => p.2.map (fun t => ⟨t.s, t.p, t.o, p.1⟩))

/-- Quad semantics: the default graph by the binary part, the named graphs as quads; blank
    nodes existential over the whole dataset.  Only the simple version: the note says "it is
    not clear how it can be extended to arbitrary entailment regimes". -/
def quadSem : DSem where
  DI := QuadInterp
  sat Q D := ∃ A : Nat → Q.U, (∀ n, Q.IR (A n)) ∧
    graphTrueA Q.toInterp A D.dg ∧ ∀ q ∈ D.quads, quadTrue Q A q

/-- Section 3 commonality for 3.6 (simple entailment). -/
theorem quad_agrees : quadSem.AgreesOnPlain simpleRegime := by
  intro g h
  constructor
  · intro H I _ ⟨A, hA⟩
    obtain ⟨B, hB, hh, _⟩ := H I.toQuad ⟨A.1, A.2, hA, fun _ hq => nomatch hq⟩
    exact ⟨⟨B, hB⟩, hh⟩
  · intro H Q ⟨A, hA, hg, _⟩
    obtain ⟨B, hB⟩ := H Q.toInterp trivial ⟨⟨A, hA⟩, hg⟩
    exact ⟨B.1, B.2, hB, fun _ hq => nomatch hq⟩

/-! ## 3.7 Quoted graphs -/

/-- 3.7: "An RDF graph is “quoted” by using a literal having a lexical form that is a
    syntactic expression of the graph."  The datatype IRI and its parser (Turtle in the
    example) are parameters. -/
def quotedGraph (dt : String) (parse : String → Option Graph) (l : Lit) : Option Graph :=
  if l.dt = dt then parse l.lex else none

/-! ## 3.8 Relationship with SPARQL entailment regimes -/

/-- An ASK query without variables: a list of patterns, each a basic graph pattern on the
    default graph (`none`) or a `GRAPH n { ... }` pattern. -/
abbrev AskQuery := List (Option Term × Graph)

/-- 3.8 (with 2.3): "If such a graph query Q returns true when issued against an RDF graph G
    with entailment regime E, then G E-entails Q.  If it returns false, then G does not
    E-entail Q."  The answer of an ASK query without variables is taken to be this entailment,
    pattern by pattern, a GRAPH pattern being evaluated on the named graph with that name
    (SPARQL evaluation itself is not modelled). -/
def askAnswer (E : Regime) (D : Dataset) (Q : AskQuery) : Prop :=
  ∀ pat ∈ Q, match pat.1 with
    | none => E.Entails D.dg pat.2
    | some n => ∃ G, (n, G) ∈ D.ng ∧ E.Entails G pat.2

/-- The dataset read off an ASK query: default patterns joined into the default graph, GRAPH
    patterns as named graphs. -/
def AskQuery.toDataset (Q : AskQuery) : Dataset :=
  ⟨Q.flatMap (fun pat => if pat.1 = none then pat.2 else []),
   Q.filterMap (fun pat => pat.1.map (fun n => (n, pat.2)))⟩

/-- 3.8: a dataset semantics is "SPARQL-ASK-compatible" if dataset-entailment of the query's
    dataset agrees with the ASK answer. -/
def SparqlAskCompatible (S : DSem) (E : Regime) : Prop :=
  ∀ D Q, D.WF → Q.toDataset.WF → (S.Entails D Q.toDataset ↔ askAnswer E D Q)

end Owl2Verify.SemWeb.Full.RdfMisc
