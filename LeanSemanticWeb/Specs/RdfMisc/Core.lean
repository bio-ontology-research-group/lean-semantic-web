/-!
  LeanSemanticWeb.Specs.RdfMisc.Core

  RDF 1.1: On Semantics of RDF Datasets (W3C Working Group Note, 25 February 2014),
  the shared background of Section 3 ("Formal definitions"): RDF terms, graphs, datasets,
  simple interpretations with the blank-node extension `[I+A]` of RDF 1.1 Semantics, an
  entailment regime `E` as a black box (Section 3, "we parameterize most of the definitions
  below with an unspecified entailment regime E"), and the generic notions
  dataset-entailment / -equivalence / -consistency (Section 3, "Similarly, we will use the
  terms dataset-interpretation, dataset-entailment, dataset-equivalence,
  dataset-consistency").

  Modelling notes.
  * The module imports no other `LeanSemanticWeb` module.  Terms, graphs and interpretations are
    defined here, following RDF 1.1 Semantics (Sections 5.1-5.2 there) as the note asks
    ("one has to be familiar with the definitions given in RDF Semantics").
  * Graphs are lists of triples read as sets: only membership is observed by the semantics.
  * An interpretation has one carrier `U` (the set IR ∪ IP of RDF 1.1) with predicates
    `IR`, `IP`, `LV`.  `LV` (literal values) is kept because Section 3.6 lists it in the
    tuple `(IR,IP,IEXT,IS,IL,LV)`; RDF 1.1 itself no longer has it.  `IL` is partial
    (`Option`), as in D-interpretations, where an ill-typed literal denotes nothing.
  * An entailment regime is a predicate on interpretations ("E-interpretation"): every
    regime of RDF 1.1 (simple, D, RDF, RDFS) restricts simple interpretations this way.
    The regime is a PARAMETER: none of the semantics of the note depends on its content.
-/

namespace LeanSemanticWeb.Specs.RdfMisc

/-! ## RDF abstract syntax (RDF 1.1 Concepts, as used by the note) -/

/-- A literal: lexical form, datatype IRI, optional language tag. -/
structure Lit where
  lex : String
  dt : String
  lang : Option String := none
  deriving DecidableEq, Repr

/-- An RDF term: IRI, blank node, or literal.  Blank nodes are numbered. -/
inductive Term where
  | iri (s : String)
  | bnode (n : Nat)
  | lit (l : Lit)
  deriving DecidableEq, Repr

/-- An RDF triple (generalised: positions are not restricted here; RDF 1.1 Semantics
    interprets generalised triples the same way). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, a set of triples (as a list). -/
abbrev Graph := List Triple

/-- Graphs as sets: same members. -/
def sameSet (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

/-- Subgraph: every triple of `g` is in `h`. -/
def subgraph (g h : Graph) : Prop := ∀ t, t ∈ g → t ∈ h

/-- A named graph: a pair (graph name, graph).  Section 1: "named graphs associated with an
    IRI or blank node (the graph name)". -/
abbrev NamedGraph := Term × Graph

/-- Section 1 / Abstract: "a structure composed of a distinguished RDF graph and zero or more
    named graphs, being pairs comprising an IRI or blank node and an RDF graph". -/
structure Dataset where
  dg : Graph
  ng : List NamedGraph
  deriving DecidableEq, Repr

/-- A graph name is an IRI or a blank node. -/
def isGraphName : Term → Prop
  | .iri _ => True
  | .bnode _ => True
  | .lit _ => False

/-- Well-formedness of a dataset (RDF 1.1 Concepts 4): graph names are IRIs or blank nodes
    and "each graph name is unique within an RDF dataset". -/
def Dataset.WF (D : Dataset) : Prop :=
  (∀ p ∈ D.ng, isGraphName p.1) ∧ (D.ng.map Prod.fst).Nodup

/-- A dataset with no named graph, made from a graph. -/
def Dataset.ofGraph (g : Graph) : Dataset := ⟨g, []⟩

/-- Blank nodes of a term. -/
def Term.blanks : Term → List Nat
  | .bnode n => [n]
  | _ => []

/-- Blank nodes of a graph. -/
def Graph.blanks (g : Graph) : List Nat :=
  g.flatMap (fun t => t.s.blanks ++ t.p.blanks ++ t.o.blanks)

/-- `blank(D)` (Section 3.2.2): the blank nodes of the dataset (graphs and graph names). -/
def Dataset.blanks (D : Dataset) : List Nat :=
  D.dg.blanks ++ D.ng.flatMap (fun p => p.1.blanks ++ Graph.blanks p.2)

/-- All graphs of a dataset, default first. -/
def Dataset.graphs (D : Dataset) : List Graph := D.dg :: D.ng.map Prod.snd

/-- Section 3.2.2: "H is the union of all the RDF graphs, named or default, appearing in D". -/
def Dataset.union (D : Dataset) : Graph := D.dg ++ (D.ng.map Prod.snd).flatten

/-! ## Simple interpretations (RDF 1.1 Semantics 5.1, 5.2) -/

/-- A (simple) interpretation.  `U` is the carrier holding IR and IP; `IEXT p x y` says
    `(x,y) ∈ IEXT(p)`.  `IS` maps IRIs, `IL` literals (partial). -/
structure Interp where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IS : String → U
  IL : Lit → Option U
  LV : U → Prop
  /-- IR is non-empty. -/
  ne : ∃ x, IR x
  /-- IL maps into IR. -/
  il_ir : ∀ l x, IL l = some x → IR x
  /-- IEXT(p) ⊆ IR × IR. -/
  iext_ir : ∀ p x y, IEXT p x y → IR x ∧ IR y

/-- A blank-node mapping into IR: "A is a mapping from a set of blank nodes to the universe IR
    of I" (RDF 1.1 Semantics 5.2, quoted in 3.3.1).  Total on all blank nodes; only the
    nodes that occur matter. -/
abbrev Interp.Assign (I : Interp) : Type := { A : Nat → I.U // ∀ n, I.IR (A n) }

/-- `[I+A](x)`: "I on names, and A on blank nodes". -/
def den (I : Interp) (A : Nat → I.U) : Term → Option I.U
  | .iri s => some (I.IS s)
  | .bnode n => some (A n)
  | .lit l => I.IL l

/-- Truth of a triple under `[I+A]` (RDF 1.1 Semantics 5.2: "true if I(p) is in IP and the
    pair <I(s),I(o)> is in IEXT(I(p))"). -/
def tripleTrue (I : Interp) (A : Nat → I.U) (t : Triple) : Prop :=
  ∃ s p o, den I A t.s = some s ∧ den I A t.p = some p ∧ den I A t.o = some o ∧
    I.IP p ∧ I.IEXT p s o

/-- `[I+A](G)` is true: every triple true. -/
def graphTrueA (I : Interp) (A : Nat → I.U) (g : Graph) : Prop := ∀ t ∈ g, tripleTrue I A t

/-- `I(G)` is true: "true under I if and only if [I+A](G) is true for some mapping A". -/
def graphTrue (I : Interp) (g : Graph) : Prop := ∃ A : I.Assign, graphTrueA I A.1 g

/-! ## Entailment regimes (Section 3, "an unspecified entailment regime E") -/

/-- An entailment regime: which simple interpretations are E-interpretations. -/
structure Regime where
  isInterp : Interp → Prop

/-- Simple entailment: every interpretation is a simple-interpretation. -/
def simpleRegime : Regime := ⟨fun _ => True⟩

/-- E-entailment of graphs. -/
def Regime.Entails (E : Regime) (g h : Graph) : Prop :=
  ∀ I, E.isInterp I → graphTrue I g → graphTrue I h

/-- E-equivalence of graphs. -/
def Regime.Equiv (E : Regime) (g h : Graph) : Prop := E.Entails g h ∧ E.Entails h g

/-- E-consistency (satisfiability) of a graph. -/
def Regime.Consistent (E : Regime) (g : Graph) : Prop := ∃ I, E.isInterp I ∧ graphTrue I g

theorem Regime.entails_refl (E : Regime) (g : Graph) : E.Entails g g := fun _ _ h => h

theorem Regime.entails_trans (E : Regime) {g h k : Graph} (h1 : E.Entails g h)
    (h2 : E.Entails h k) : E.Entails g k := fun I hI hg => h2 I hI (h1 I hI hg)

/-! ## Generic dataset semantics (Section 3) -/

/-- A dataset semantics: a type of dataset-interpretations (possibly carrying more structure
    than an E-interpretation) and the truth of a dataset in it. -/
structure DSem where
  DI : Type 1
  sat : DI → Dataset → Prop

/-- dataset-entailment. -/
def DSem.Entails (S : DSem) (D D' : Dataset) : Prop := ∀ I, S.sat I D → S.sat I D'

/-- dataset-equivalence. -/
def DSem.Equiv (S : DSem) (D D' : Dataset) : Prop := S.Entails D D' ∧ S.Entails D' D

/-- dataset-consistency. -/
def DSem.Consistent (S : DSem) (D : Dataset) : Prop := ∃ I, S.sat I D

/-- dataset-inconsistency. -/
def DSem.Inconsistent (S : DSem) (D : Dataset) : Prop := ¬ S.Consistent D

/-- Section 3, first commonality: "entailment between datasets having no named graph is
    carried out in the same way as entailment between RDF graphs". -/
def DSem.AgreesOnPlain (S : DSem) (E : Regime) : Prop :=
  ∀ g h : Graph, S.Entails (.ofGraph g) (.ofGraph h) ↔ E.Entails g h

/-! ## Basic lemmas -/

theorem graphTrueA_append (I : Interp) (A : Nat → I.U) (g h : Graph) :
    graphTrueA I A (g ++ h) ↔ graphTrueA I A g ∧ graphTrueA I A h := by
  constructor
  · intro H
    exact ⟨fun t ht => H t (List.mem_append.2 (Or.inl ht)),
      fun t ht => H t (List.mem_append.2 (Or.inr ht))⟩
  · intro ⟨H1, H2⟩ t ht
    rcases List.mem_append.1 ht with h | h
    · exact H1 t h
    · exact H2 t h

theorem graphTrueA_nil (I : Interp) (A : Nat → I.U) : graphTrueA I A [] :=
  fun _ h => nomatch h

/-- The empty graph is true in every interpretation. -/
theorem graphTrue_nil (I : Interp) : graphTrue I [] := by
  obtain ⟨x, hx⟩ := I.ne
  exact ⟨⟨fun _ => x, fun _ => hx⟩, graphTrueA_nil I _⟩

/-- Truth depends only on the set of triples. -/
theorem graphTrueA_sameSet (I : Interp) (A : Nat → I.U) {g h : Graph} (hs : sameSet g h) :
    graphTrueA I A g ↔ graphTrueA I A h :=
  ⟨fun H t ht => H t ((hs t).2 ht), fun H t ht => H t ((hs t).1 ht)⟩

theorem graphTrueA_sub (I : Interp) (A : Nat → I.U) {g h : Graph} (hs : subgraph g h)
    (H : graphTrueA I A h) : graphTrueA I A g := fun t ht => H t (hs t ht)

/-- Subgraph entailment ("a graph entails all its subgraphs"). -/
theorem entails_of_subgraph (E : Regime) {g h : Graph} (hs : subgraph h g) : E.Entails g h :=
  fun I _ ⟨A, hA⟩ => ⟨A, graphTrueA_sub I A.1 hs hA⟩

/-- Every graph E-entails the empty graph. -/
theorem entails_nil (E : Regime) (g : Graph) : E.Entails g [] := fun I _ _ => graphTrue_nil I

theorem DSem.entails_refl (S : DSem) (D : Dataset) : S.Entails D D := fun _ h => h

theorem DSem.entails_trans (S : DSem) {D1 D2 D3 : Dataset} (h1 : S.Entails D1 D2)
    (h2 : S.Entails D2 D3) : S.Entails D1 D3 := fun I h => h2 I (h1 I h)

/-- An inconsistent dataset entails every dataset. -/
theorem DSem.inconsistent_entails (S : DSem) {D : Dataset} (h : S.Inconsistent D)
    (D' : Dataset) : S.Entails D D' := fun I hI => absurd ⟨I, hI⟩ h

end LeanSemanticWeb.Specs.RdfMisc
