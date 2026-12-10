import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax
import Owl2Verify.SemWeb.Full.RdfConcepts.Datatypes

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.Comparison

  RDF 1.1 Concepts, section 3.6 (graph comparison) and section 4.1 (RDF dataset
  comparison), with the checks of the earlier audit fragment `RdfModel` (language tags,
  RDFMODEL-5) restated against the full model.
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts

variable {B : Type}

/-- The image of a triple under a node map: `M(<s, p, o>) = <M(s), M(p), M(o)>`
    (section 4.1, third condition).  The predicate is kept: `M` is the identity on IRIs and
    predicates are IRIs (the document writes `M(p)`, but a predicate need not be a node, so
    `M` is only defined on nodes: see Observations). -/
def mapTriple (M : Term B → Term B) (t : Triple B) : Triple B := ⟨M t.s, t.p, M t.o⟩

/-- Section 4.1: "For every graph G={t1, ..., tn}, M(G)={M(t1), ..., M(tn)}". -/
def mapGraph (M : Term B → Term B) (G : Graph B) : Graph B :=
  fun t' => ∃ t, G t ∧ t' = mapTriple M t

/-! ## 3.6 Graph comparison -/

/-- Section 3.6: "Two RDF graphs G and G' are isomorphic (that is, they have an identical
    form) if there is a bijection M between the sets of nodes of the two graphs, such that:
    M maps blank nodes to blank nodes. M(lit)=lit for all RDF literals lit which are nodes
    of G. M(iri)=iri for all IRIs iri which are nodes of G. The triple (s, p, o) is in G if
    and only if the triple (M(s), p, M(o)) is in G'."  `M` is a total function; the first
    three lines say it is a bijection from the nodes of `G` onto the nodes of `H`. -/
def Graph.Iso (G H : Graph B) : Prop :=
  ∃ M : Term B → Term B,
    -- bijection between the sets of nodes: injective ...
    (∀ x, G.nodes x → ∀ y, G.nodes y → M x = M y → x = y) ∧
    -- ... into the nodes of H ...
    (∀ x, G.nodes x → H.nodes (M x)) ∧
    -- ... and onto them
    (∀ y, H.nodes y → ∃ x, G.nodes x ∧ M x = y) ∧
    -- "M maps blank nodes to blank nodes."
    (∀ x, G.nodes x → x.isBlank → (M x).isBlank) ∧
    -- "M(lit)=lit for all RDF literals lit which are nodes of G."
    (∀ x, G.nodes x → x.isLit → M x = x) ∧
    -- "M(iri)=iri for all IRIs iri which are nodes of G."
    (∀ x, G.nodes x → x.isIri → M x = x) ∧
    -- "The triple (s, p, o) is in G if and only if the triple (M(s), p, M(o)) is in G'."
    (∀ s, G.nodes s → ∀ p o, G.nodes o → (G ⟨s, p, o⟩ ↔ H ⟨M s, p, M o⟩))

/-- Section 3.6: isomorphism is reflexive (the identity bijection). -/
theorem Graph.iso_refl (G : Graph B) : G.Iso G :=
  ⟨id, fun _ _ _ _ h => h, fun _ h => h, fun y h => ⟨y, h, rfl⟩, fun _ _ h => h,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

/-- Section 3.6: isomorphism is transitive (composition of bijections). -/
theorem Graph.iso_trans {G H K : Graph B} (h1 : G.Iso H) (h2 : H.Iso K) : G.Iso K := by
  obtain ⟨M, i1, m1, o1, b1, l1, r1, t1⟩ := h1
  obtain ⟨N, i2, m2, o2, b2, l2, r2, t2⟩ := h2
  refine ⟨fun x => N (M x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    exact i1 x hx y hy (i2 _ (m1 x hx) _ (m1 y hy) h)
  · intro x hx; exact m2 _ (m1 x hx)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := o2 z hz
    obtain ⟨x, hx, rfl⟩ := o1 y hy
    exact ⟨x, hx, rfl⟩
  · intro x hx hb; exact b2 _ (m1 x hx) (b1 x hx hb)
  · intro x hx hl
    have e := l1 x hx hl
    have hh : H.nodes x := e ▸ m1 x hx
    show N (M x) = x; rw [e]; exact l2 x hh hl
  · intro x hx hi
    have e := r1 x hx hi
    have hh : H.nodes x := e ▸ m1 x hx
    show N (M x) = x; rw [e]; exact r2 x hh hi
  · intro s hs p o ho
    exact (t1 s hs p o ho).trans (t2 _ (m1 s hs) p _ (m1 o ho))

private theorem term_trichotomy (x : Term B) : x.isBlank ∨ x.isLit ∨ x.isIri := by
  cases x <;> simp [Term.isBlank, Term.isLit, Term.isIri]

private theorem not_blank_of_lit {x : Term B} (h : x.isLit) : ¬ x.isBlank := by
  cases x <;> simp_all [Term.isBlank, Term.isLit]

private theorem not_blank_of_iri {x : Term B} (h : x.isIri) : ¬ x.isBlank := by
  cases x <;> simp_all [Term.isBlank, Term.isIri]

/-- Section 3.6: isomorphism is symmetric (the inverse bijection, chosen classically). -/
theorem Graph.iso_symm {G H : Graph B} (h : G.Iso H) : H.Iso G := by
  classical
  obtain ⟨M, inj, into, onto, bl, li, ir, tr⟩ := h
  let M' : Term B → Term B := fun y =>
    if hy : ∃ x, G.nodes x ∧ M x = y then Classical.choose hy else y
  have spec : ∀ y, H.nodes y → G.nodes (M' y) ∧ M (M' y) = y := by
    intro y hy
    have hex := onto y hy
    simp only [M', hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have back : ∀ x, G.nodes x → M' (M x) = x := by
    intro x hx
    have := spec (M x) (into x hx)
    exact inj _ this.1 x hx this.2
  have nonblank : ∀ y, H.nodes y → ¬ y.isBlank → M' y = y := by
    intro y hy hnb
    obtain ⟨hg, hm⟩ := spec y hy
    rcases term_trichotomy (M' y) with hb | hl | hi
    · exact absurd (hm ▸ bl _ hg hb) hnb
    · exact (li _ hg hl).symm.trans hm
    · exact (ir _ hg hi).symm.trans hm
  refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← (spec x hx).2, ← (spec y hy).2, hxy]
  · intro y hy; exact (spec y hy).1
  · intro x hx; exact ⟨M x, into x hx, back x hx⟩
  · intro y hy hb
    obtain ⟨hg, hm⟩ := spec y hy
    rcases term_trichotomy (M' y) with h1 | h1 | h1
    · exact h1
    · exfalso; rw [li _ hg h1] at hm; rw [← hm] at hb; exact not_blank_of_lit h1 hb
    · exfalso; rw [ir _ hg h1] at hm; rw [← hm] at hb; exact not_blank_of_iri h1 hb
  · intro y hy hl; exact nonblank y hy (fun hb => by cases y <;> simp_all [Term.isBlank, Term.isLit])
  · intro y hy hi; exact nonblank y hy (fun hb => by cases y <;> simp_all [Term.isBlank, Term.isIri])
  · intro s hs p o ho
    obtain ⟨gs, ms⟩ := spec s hs
    obtain ⟨go, mo⟩ := spec o ho
    have := tr _ gs p _ go
    rw [ms, mo] at this
    exact this.symm

/-- Section 3.6: isomorphism is an equivalence relation. -/
theorem Graph.iso_equivalence : Equivalence (@Graph.Iso B) :=
  ⟨Graph.iso_refl, Graph.iso_symm, Graph.iso_trans⟩

/-! ### A decidable check for finite graphs -/

/-- Nodes of a finite graph given by a list. -/
def nodesL (l : List (Triple B)) : List (Term B) := l.flatMap (fun t => [t.s, t.o])

theorem nodes_ofList (l : List (Triple B)) (x : Term B) :
    (Graph.ofList l).nodes x ↔ x ∈ nodesL l := by
  simp only [Graph.nodes, Graph.ofList, nodesL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- A boolean check that `M` witnesses the isomorphism of the finite graphs `l` and `l'`. -/
def isoCheck [DecidableEq B] (M : Term B → Term B) (l l' : List (Triple B)) : Bool :=
  (nodesL l).all (fun x => decide (M x ∈ nodesL l')) &&
  (nodesL l).all (fun x => (nodesL l).all (fun y => decide (M x = M y → x = y))) &&
  (nodesL l').all (fun y => (nodesL l).any (fun x => decide (M x = y))) &&
  (nodesL l).all (fun x => decide (x.isBlank → (M x).isBlank)) &&
  (nodesL l).all (fun x => decide (x.isLit → M x = x)) &&
  (nodesL l).all (fun x => decide (x.isIri → M x = x)) &&
  l.all (fun t => decide (mapTriple M t ∈ l')) &&
  l'.all (fun t' => l.any (fun t => decide (t' = mapTriple M t)))

/-- Soundness of `isoCheck`: a successful check gives `Graph.Iso`. -/
theorem iso_of_check [DecidableEq B] {M : Term B → Term B} {l l' : List (Triple B)}
    (h : isoCheck M l l' = true) : (Graph.ofList l).Iso (Graph.ofList l') := by
  simp only [isoCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact h2 x ((nodes_ofList _ _).mp hx) y ((nodes_ofList _ _).mp hy) hxy
  · intro x hx; exact (nodes_ofList _ _).mpr (h1 x ((nodes_ofList _ _).mp hx))
  · intro y hy
    obtain ⟨x, hx, e⟩ := h3 y ((nodes_ofList _ _).mp hy)
    exact ⟨x, (nodes_ofList _ _).mpr hx, e⟩
  · intro x hx; exact h4 x ((nodes_ofList _ _).mp hx)
  · intro x hx; exact h5 x ((nodes_ofList _ _).mp hx)
  · intro x hx; exact h6 x ((nodes_ofList _ _).mp hx)
  · intro s hs p o ho
    constructor
    · intro hg; exact h7 _ hg
    · intro hh
      obtain ⟨t, ht, e⟩ := h8 _ hh
      have hts : t.s ∈ nodesL l := by simp only [nodesL, List.mem_flatMap]; exact ⟨t, ht, by simp⟩
      have hto : t.o ∈ nodesL l := by simp only [nodesL, List.mem_flatMap]; exact ⟨t, ht, by simp⟩
      simp only [mapTriple, Triple.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      have hs' := h2 s ((nodes_ofList _ _).mp hs) t.s hts e1
      have ho' := h2 o ((nodes_ofList _ _).mp ho) t.o hto e3
      have : t = ⟨s, p, o⟩ := by cases t; simp_all
      rw [← this]; exact ht

/-! ### Checks of section 3.6 -/

/-- Section 3.6: "M shows how each blank node in G can be replaced with a new blank node to
    give G'": renaming one blank node gives an isomorphic graph. -/
theorem iso_rename_blank :
    (Graph.ofList [(⟨.iri "s", .iri "p", .bnode 0⟩ : Triple Nat), ⟨.bnode 0, .iri "q", .lit (Literal.simple "x")⟩]).Iso
    (Graph.ofList [⟨.iri "s", .iri "p", .bnode 7⟩, ⟨.bnode 7, .iri "q", .lit (Literal.simple "x")⟩]) :=
  iso_of_check (M := fun x => if x = .bnode 0 then .bnode 7 else x) (by decide)

/-- Two blank nodes cannot be merged by an isomorphism (M is a bijection). -/
theorem not_iso_merge_blanks :
    ¬ (Graph.ofList [(⟨.iri "s", .iri "p", .bnode 0⟩ : Triple Nat), ⟨.iri "s", .iri "p", .bnode 1⟩]).Iso
      (Graph.ofList [⟨.iri "s", .iri "p", .bnode 5⟩]) := by
  rintro ⟨M, inj, into, onto, bl, li, ir, tr⟩
  have n0 : (Graph.ofList [(⟨.iri "s", .iri "p", .bnode 0⟩ : Triple Nat), ⟨.iri "s", .iri "p", .bnode 1⟩]).nodes (.bnode 0) :=
    (nodes_ofList _ _).mpr (by decide)
  have n1 : (Graph.ofList [(⟨.iri "s", .iri "p", .bnode 0⟩ : Triple Nat), ⟨.iri "s", .iri "p", .bnode 1⟩]).nodes (.bnode 1) :=
    (nodes_ofList _ _).mpr (by decide)
  have hsn : (Graph.ofList [(⟨.iri "s", .iri "p", .bnode 0⟩ : Triple Nat), ⟨.iri "s", .iri "p", .bnode 1⟩]).nodes (.iri "s") :=
    (nodes_ofList _ _).mpr (by decide)
  have e0 := (tr _ hsn (.iri "p") _ n0).mp (by simp [Graph.ofList])
  have e1 := (tr _ hsn (.iri "p") _ n1).mp (by simp [Graph.ofList])
  have hs : M (.iri "s") = .iri "s" := ir _ hsn trivial
  rw [hs] at e0 e1
  simp only [Graph.ofList, List.mem_singleton, Triple.mk.injEq] at e0 e1
  have := inj _ n0 _ n1 (by rw [e0.2.2, e1.2.2])
  cases this

/-! ## 4.1 RDF dataset comparison -/

/-- Section 4.1: "Two RDF datasets (the RDF dataset D1 with default graph DG1 and any named
    graph NG1 and the RDF dataset D2 with default graph DG2 and any named graph NG2) are
    dataset-isomorphic if and only if there is a bijection M between the nodes, triples and
    graphs in D1 and those in D2 such that: M maps blank nodes to blank nodes; M is the
    identity map on literals and URIs; For every triple <s p o>, M(<s, p, o>)=
    <M(s), M(p), M(o)>; For every graph G={t1, ..., tn}, M(G)={M(t1), ..., M(tn)}; DG2 =
    M(DG1); and <n, G> is in NG1 if and only if <M(n), M(G)> is in NG2."

    Conditions 3 and 4 define the extension of `M` to triples and graphs (`mapTriple`,
    `mapGraph`).  Condition 6 is read with `NG1`, `NG2` as the sets of named-graph pairs of
    D1 and D2 (the reading proposed in the erratum cited in Observations).  "Bijection
    between nodes, triples and graphs" gives injectivity and surjectivity for each of the
    three kinds; the nodes of a dataset include the graph names (`Dataset.nodes`). -/
def Dataset.Iso (D1 D2 : Dataset B) : Prop :=
  ∃ M : Term B → Term B,
    -- bijection between the nodes
    (∀ x, D1.nodes x → ∀ y, D1.nodes y → M x = M y → x = y) ∧
    (∀ x, D1.nodes x → D2.nodes (M x)) ∧
    (∀ y, D2.nodes y → ∃ x, D1.nodes x ∧ M x = y) ∧
    -- bijection between the triples (injectivity of `mapTriple M` follows from the nodes)
    (∀ t, D1.triples t → D2.triples (mapTriple M t)) ∧
    (∀ t', D2.triples t' → ∃ t, D1.triples t ∧ mapTriple M t = t') ∧
    -- bijection between the graphs
    (∀ G, D1.graphs G → D2.graphs (mapGraph M G)) ∧
    (∀ G', D2.graphs G' → ∃ G, D1.graphs G ∧ mapGraph M G = G') ∧
    (∀ G, D1.graphs G → ∀ G', D1.graphs G' → mapGraph M G = mapGraph M G' → G = G') ∧
    -- "M maps blank nodes to blank nodes"
    (∀ x, D1.nodes x → x.isBlank → (M x).isBlank) ∧
    -- "M is the identity map on literals and URIs"
    (∀ x, D1.nodes x → x.isLit → M x = x) ∧
    (∀ x, D1.nodes x → x.isIri → M x = x) ∧
    -- "DG2 = M(DG1)"
    D2.default = mapGraph M D1.default ∧
    -- "<n, G> is in NG1 if and only if <M(n), M(G)> is in NG2"
    (∀ n G, D1.named n G → D2.named (M n) (mapGraph M G)) ∧
    (∀ n' G', D2.named n' G' → ∃ n G, D1.named n G ∧ M n = n' ∧ mapGraph M G = G')

/-- Dataset isomorphism is reflexive. -/
theorem Dataset.iso_refl (D : Dataset B) : D.Iso D := by
  have mg : ∀ G : Graph B, mapGraph id G = G := by
    intro G; funext t; apply propext
    constructor
    · rintro ⟨t0, h0, rfl⟩; exact h0
    · intro h; exact ⟨t, h, rfl⟩
  refine ⟨id, fun _ _ _ _ h => h, fun _ h => h, fun y h => ⟨y, h, rfl⟩, fun t h => h,
    fun t h => ⟨t, h, rfl⟩, ?_, ?_, ?_, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro G h; rw [mg]; exact h
  · intro G h; exact ⟨G, h, mg G⟩
  · intro G _ G' _ h; rw [mg, mg] at h; exact h
  · rw [mg]
  · intro n G h; rw [mg]; exact h
  · intro n G h; exact ⟨n, G, h, rfl, mg G⟩

/-- For the dataset with only a default graph, nodes are the graph's nodes. -/
theorem Dataset.nodes_ofGraph (G : Graph B) (x : Term B) :
    (Dataset.ofGraph G).nodes x ↔ G.nodes x := by
  simp [Dataset.nodes, Dataset.ofGraph]

/-- Consistency of sections 3.6 and 4.1: graph isomorphism implies dataset isomorphism of the
    datasets having only those default graphs. -/
theorem Dataset.iso_of_graph_iso {G H : Graph B} (h : G.Iso H) :
    (Dataset.ofGraph G).Iso (Dataset.ofGraph H) := by
  obtain ⟨M, inj, into, onto, bl, li, ir, tr⟩ := h
  have hmg : ∀ t, (mapGraph M G) t ↔ H t := by
    intro t'
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (tr t.s (mem_nodes_s ht) t.p t.o (mem_nodes_o ht)).mp ht
    · intro ht
      obtain ⟨x, hx, ex⟩ := onto t'.s (mem_nodes_s ht)
      obtain ⟨y, hy, ey⟩ := onto t'.o (mem_nodes_o ht)
      refine ⟨⟨x, t'.p, y⟩, ?_, ?_⟩
      · exact (tr x hx t'.p y hy).mpr (by rw [ex, ey]; exact ht)
      · simp [mapTriple, ex, ey]
  have mge : mapGraph M G = H := by funext t; exact propext (hmg t)
  have gr : ∀ K, (Dataset.ofGraph G).graphs K ↔ K = G := by
    intro K; simp [Dataset.graphs, Dataset.ofGraph]
  have gr' : ∀ K, (Dataset.ofGraph H).graphs K ↔ K = H := by
    intro K; simp [Dataset.graphs, Dataset.ofGraph]
  have tp : ∀ K : Graph B, ∀ t, (Dataset.ofGraph K).triples t ↔ K t := by
    intro K t; simp [Dataset.triples, Dataset.ofGraph]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; exact inj x ((Dataset.nodes_ofGraph _ _).mp hx) y ((Dataset.nodes_ofGraph _ _).mp hy)
  · intro x hx; exact (Dataset.nodes_ofGraph _ _).mpr (into x ((Dataset.nodes_ofGraph _ _).mp hx))
  · intro y hy
    obtain ⟨x, hx, e⟩ := onto y ((Dataset.nodes_ofGraph _ _).mp hy)
    exact ⟨x, (Dataset.nodes_ofGraph _ _).mpr hx, e⟩
  · intro t ht; rw [tp] at ht ⊢
    exact (tr t.s (mem_nodes_s ht) t.p t.o (mem_nodes_o ht)).mp ht
  · intro t' ht'; rw [tp] at ht'
    have := (hmg t').mpr ht'
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, (tp _ _).mpr ht, e.symm⟩
  · intro K hK; rw [gr] at hK; subst hK; rw [gr']; exact mge
  · intro K' hK'; rw [gr'] at hK'; subst hK'; exact ⟨G, (gr G).mpr rfl, mge⟩
  · intro K hK K' hK' _; rw [gr] at hK hK'; rw [hK, hK']
  · intro x hx; exact bl x ((Dataset.nodes_ofGraph _ _).mp hx)
  · intro x hx; exact li x ((Dataset.nodes_ofGraph _ _).mp hx)
  · intro x hx; exact ir x ((Dataset.nodes_ofGraph _ _).mp hx)
  · exact mge.symm
  · intro n K hK; exact absurd hK (by simp [Dataset.ofGraph])
  · intro n K hK; exact absurd hK (by simp [Dataset.ofGraph])

/-! ### Checks of section 4.1 -/

section DatasetChecks

/-- A dataset with one named graph. -/
def Dataset.single (d : Graph B) (n0 : Term B) (G0 : Graph B) : Dataset B :=
  ⟨d, fun n G => n = n0 ∧ G = G0⟩

theorem Dataset.nodes_single (d G0 : Graph B) (n0 x : Term B) :
    (Dataset.single d n0 G0).nodes x ↔ d.nodes x ∨ x = n0 ∨ G0.nodes x := by
  constructor
  · rintro (h | ⟨n, G, ⟨rfl, rfl⟩, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨n0, G0, ⟨rfl, rfl⟩, Or.inl h⟩
    · exact Or.inr ⟨n0, G0, ⟨rfl, rfl⟩, Or.inr h⟩

theorem Dataset.graphs_single (d G0 G : Graph B) (n0 : Term B) :
    (Dataset.single d n0 G0).graphs G ↔ G = d ∨ G = G0 := by
  simp [Dataset.graphs, Dataset.single]

theorem Dataset.triples_single (d G0 : Graph B) (n0 : Term B) (t : Triple B) :
    (Dataset.single d n0 G0).triples t ↔ d t ∨ G0 t := by
  constructor
  · rintro (h | ⟨n, G, ⟨rfl, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨n0, G0, ⟨rfl, rfl⟩, h⟩

private def cIri : Term Nat := .iri "c"
private def pIri : Term Nat := .iri "p"
private def qIri : Term Nat := .iri "q"
private def nIri : Term Nat := .iri "n"

/-- "Blank nodes can be shared between graphs in an RDF dataset" and isomorphism respects the
    sharing: the dataset whose default and named graph mention the same blank node is not
    isomorphic to one using two different blank nodes. -/
def dsShared : Dataset Nat :=
  Dataset.single (Graph.ofList [⟨.bnode 0, pIri, cIri⟩]) nIri (Graph.ofList [⟨.bnode 0, qIri, cIri⟩])

def dsSplit : Dataset Nat :=
  Dataset.single (Graph.ofList [⟨.bnode 1, pIri, cIri⟩]) nIri (Graph.ofList [⟨.bnode 2, qIri, cIri⟩])

theorem dataset_not_iso_shared_blank : ¬ dsShared.Iso dsSplit := by
  rintro ⟨M, inj, into, onto, tri, tri2, gr, gr2, grinj, bl, li, ir, hdef, hn1, hn2⟩
  have hc : M cIri = cIri := ir _ (Or.inl ⟨⟨.bnode 0, pIri, cIri⟩, by simp [dsShared, Dataset.single, Graph.ofList], Or.inr rfl⟩) trivial
  have hn : M nIri = nIri := ir _ (Or.inr ⟨nIri, Graph.ofList [⟨.bnode 0, qIri, cIri⟩], ⟨rfl, rfl⟩, Or.inl rfl⟩) trivial
  -- the default graph forces M (_:0) = _:1
  have h1 : (Graph.ofList [(⟨.bnode 1, pIri, cIri⟩ : Triple Nat)]) (mapTriple M ⟨.bnode 0, pIri, cIri⟩) := by
    have : dsSplit.default (mapTriple M ⟨.bnode 0, pIri, cIri⟩) := by
      rw [hdef]; exact ⟨_, (by simp [Graph.ofList] : Graph.ofList [(⟨.bnode 0, pIri, cIri⟩ : Triple Nat)] _), rfl⟩
    exact this
  simp only [Graph.ofList, mapTriple, hc, List.mem_singleton, Triple.mk.injEq] at h1
  -- the named graph forces M (_:0) = _:2
  have h2 := hn1 nIri _ (⟨rfl, rfl⟩ : dsShared.named nIri (Graph.ofList [⟨.bnode 0, qIri, cIri⟩]))
  rw [hn] at h2
  obtain ⟨_, h3⟩ := h2
  have h4 : mapGraph M (Graph.ofList [⟨.bnode 0, qIri, cIri⟩]) (mapTriple M ⟨.bnode 0, qIri, cIri⟩) :=
    ⟨_, by simp [Graph.ofList], rfl⟩
  rw [h3] at h4
  simp only [Graph.ofList, mapTriple, hc, List.mem_singleton, Triple.mk.injEq] at h4
  have := h1.1.symm.trans h4.1
  cases this

/-- The same dataset with the blank node renamed consistently in both graphs is isomorphic. -/
def dsRenamed : Dataset Nat :=
  Dataset.single (Graph.ofList [⟨.bnode 5, pIri, cIri⟩]) nIri (Graph.ofList [⟨.bnode 5, qIri, cIri⟩])

theorem dataset_iso_renamed : dsShared.Iso dsRenamed := by
  let M : Term Nat → Term Nat := fun x => if x = .bnode 0 then .bnode 5 else x
  have mg : ∀ l : List (Triple Nat), mapGraph M (Graph.ofList l) = Graph.ofList (l.map (mapTriple M)) := by
    intro l; funext t; apply propext
    simp only [mapGraph, Graph.ofList, List.mem_map]
    constructor
    · rintro ⟨t0, h0, rfl⟩; exact ⟨t0, h0, rfl⟩
    · rintro ⟨t0, h0, rfl⟩; exact ⟨t0, h0, rfl⟩
  have nd : ∀ x, dsShared.nodes x ↔ x = .bnode 0 ∨ x = cIri ∨ x = nIri := by
    intro x
    unfold dsShared
    rw [Dataset.nodes_single, nodes_ofList, nodes_ofList]
    simp [nodesL, or_comm, or_left_comm, or_assoc]
  have nd' : ∀ x, dsRenamed.nodes x ↔ x = .bnode 5 ∨ x = cIri ∨ x = nIri := by
    intro x
    unfold dsRenamed
    rw [Dataset.nodes_single, nodes_ofList, nodes_ofList]
    simp [nodesL, or_comm, or_left_comm, or_assoc]
  have hM0 : M (.bnode 0) = .bnode 5 := by simp [M]
  have hMc : M cIri = cIri := by simp [M, cIri]
  have hMn : M nIri = nIri := by simp [M, nIri]
  have mt1 : mapTriple M ⟨.bnode 0, pIri, cIri⟩ = ⟨.bnode 5, pIri, cIri⟩ := by simp [mapTriple, hM0, hMc]
  have mt2 : mapTriple M ⟨.bnode 0, qIri, cIri⟩ = ⟨.bnode 5, qIri, cIri⟩ := by simp [mapTriple, hM0, hMc]
  have mgd : mapGraph M dsShared.default = dsRenamed.default := by
    rw [show dsShared.default = Graph.ofList [⟨.bnode 0, pIri, cIri⟩] from rfl, mg]
    simp only [List.map, mt1]; rfl
  have mgn : mapGraph M (Graph.ofList [⟨.bnode 0, qIri, cIri⟩]) = Graph.ofList [⟨.bnode 5, qIri, cIri⟩] := by
    rw [mg]; simp [List.map, mt2]
  have gsh : ∀ G, dsShared.graphs G ↔ G = Graph.ofList [⟨.bnode 0, pIri, cIri⟩] ∨ G = Graph.ofList [⟨.bnode 0, qIri, cIri⟩] :=
    fun G => Dataset.graphs_single _ _ _ _
  have gre : ∀ G, dsRenamed.graphs G ↔ G = Graph.ofList [⟨.bnode 5, pIri, cIri⟩] ∨ G = Graph.ofList [⟨.bnode 5, qIri, cIri⟩] :=
    fun G => Dataset.graphs_single _ _ _ _
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mgd.symm, ?_, ?_⟩
  · intro x hx y hy h
    rw [nd] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert h; simp [M, cIri, nIri])
  · intro x hx; rw [nd] at hx; rw [nd']
    rcases hx with rfl | rfl | rfl
    · exact Or.inl hM0
    · exact Or.inr (Or.inl hMc)
    · exact Or.inr (Or.inr hMn)
  · intro y hy; rw [nd'] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨.bnode 0, (nd _).mpr (Or.inl rfl), hM0⟩
    · exact ⟨cIri, (nd _).mpr (Or.inr (Or.inl rfl)), hMc⟩
    · exact ⟨nIri, (nd _).mpr (Or.inr (Or.inr rfl)), hMn⟩
  · intro t ht
    rcases (Dataset.triples_single _ _ _ _).mp ht with h | h
    · have : t = ⟨.bnode 0, pIri, cIri⟩ := by simpa [Graph.ofList] using h
      subst this; rw [mt1]
      exact (Dataset.triples_single _ _ _ _).mpr (Or.inl (by simp [Graph.ofList]))
    · have : t = ⟨.bnode 0, qIri, cIri⟩ := by simpa [Graph.ofList] using h
      subst this; rw [mt2]
      exact (Dataset.triples_single _ _ _ _).mpr (Or.inr (by simp [Graph.ofList]))
  · intro t' ht'
    rcases (Dataset.triples_single _ _ _ _).mp ht' with h | h
    · have : t' = ⟨.bnode 5, pIri, cIri⟩ := by simpa [Graph.ofList] using h
      subst this
      exact ⟨⟨.bnode 0, pIri, cIri⟩, (Dataset.triples_single _ _ _ _).mpr (Or.inl (by simp [Graph.ofList])), mt1⟩
    · have : t' = ⟨.bnode 5, qIri, cIri⟩ := by simpa [Graph.ofList] using h
      subst this
      exact ⟨⟨.bnode 0, qIri, cIri⟩, (Dataset.triples_single _ _ _ _).mpr (Or.inr (by simp [Graph.ofList])), mt2⟩
  · intro G hG; rw [gsh] at hG; rw [gre]
    rcases hG with rfl | rfl
    · left; rw [mg]; simp [List.map, mt1]
    · right; rw [mgn]
  · intro G' hG'; rw [gre] at hG'
    rcases hG' with rfl | rfl
    · exact ⟨_, (gsh _).mpr (Or.inl rfl), by rw [mg]; simp [List.map, mt1]⟩
    · exact ⟨_, (gsh _).mpr (Or.inr rfl), mgn⟩
  · intro G hG G' hG' h
    rw [gsh] at hG hG'
    rcases hG with rfl | rfl <;> rcases hG' with rfl | rfl
    · rfl
    · rw [mg, mg] at h; simp [List.map, mt1, mt2] at h
      have := congrFun h ⟨.bnode 5, pIri, cIri⟩
      simp [Graph.ofList, pIri, qIri] at this
    · rw [mg, mg] at h; simp [List.map, mt1, mt2] at h
      have := congrFun h ⟨.bnode 5, pIri, cIri⟩
      simp [Graph.ofList, pIri, qIri] at this
    · rfl
  · intro x hx hb; rw [nd] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hM0]; trivial
    · exact absurd hb (by simp [cIri, Term.isBlank])
    · exact absurd hb (by simp [nIri, Term.isBlank])
  · intro x hx hl; rw [nd] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [Term.isLit, cIri, nIri]
  · intro x hx _; rw [nd] at hx
    rcases hx with rfl | rfl | rfl
    · simp_all [Term.isIri]
    · exact hMc
    · exact hMn
  · rintro n G ⟨rfl, rfl⟩
    exact ⟨rfl, mgn⟩
  · rintro n' G' ⟨rfl, rfl⟩
    exact ⟨nIri, _, ⟨rfl, rfl⟩, hMn, mgn⟩

end DatasetChecks

/-! ## Restating RdfModel's RDFMODEL-5 against the full model

  Section 3.3: "Lexical representations of language tags MAY be converted to lower case."
  and "Literal term equality ... compare equal, character by character." -/

section LangTags

private def exS : Term Nat := .iri "http://example.org/s"
private def exP : Term Nat := .iri "http://example.org/p"
private def chatFr : Term Nat := .lit (Literal.langString "chat" "fr")
private def chatFR : Term Nat := .lit (Literal.langString "chat" "FR")

/-- The graph a Turtle parser builds from `<s> <p> "chat"@fr . <s> <p> "chat"@FR .` without
    case conversion. -/
def gLang : Graph Nat := Graph.ofList [⟨exS, exP, chatFr⟩, ⟨exS, exP, chatFR⟩]

/-- The same document with the permitted lower-casing applied to every literal. -/
def gLangLower : Graph Nat := Graph.ofList [⟨exS, exP, chatFr⟩]

/-- The two literals are different RDF terms (term equality is character by character) but
    have the same literal value (the value space of language tags is lower case). -/
theorem lang_terms_differ_values_equal :
    chatFr ≠ chatFR ∧
    SameValue concreteMap (Literal.langString "chat" "fr") (Literal.langString "chat" "FR") := by
  refine ⟨by decide, Or.inl ⟨"fr", "FR", rfl, rfl, rfl, by decide⟩⟩

/-- The headline finding of the earlier audit (RDFMODEL-5), in the full model: the
    conformant processing without conversion and the one with conversion give graphs that are
    not isomorphic. -/
theorem lang_lowercasing_not_iso : ¬ gLang.Iso gLangLower := by
  rintro ⟨M, inj, into, onto, bl, li, ir, tr⟩
  have hn : gLang.nodes chatFR := (nodes_ofList _ _).mpr (by decide)
  have hs : gLang.nodes exS := (nodes_ofList _ _).mpr (by decide)
  have hM : M chatFR = chatFR := li _ hn (by simp [chatFR, Term.isLit])
  have := (tr _ hs exP _ hn).mp (by simp [gLang, Graph.ofList])
  rw [hM] at this
  simp only [gLangLower, Graph.ofList, List.mem_singleton, Triple.mk.injEq] at this
  exact absurd this.2.2 (by decide)

end LangTags

end Owl2Verify.SemWeb.Full.RdfConcepts
