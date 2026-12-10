import Owl2Verify.SemWeb.Full.SparqlAlgebra.Translate

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Entailment

  SPARQL 1.1 Query Language, Section 18, part 6 of 6: 18.7 Extending SPARQL Basic Graph
  Matching (BGP equivalence, entailment regimes and their conditions 1-4) and the simple
  entailment case discussed after 18.7.1.

  RDF entailment itself belongs to RDF Semantics (and the regimes to SPARQL 1.1 Entailment
  Regimes): an entailment regime is a PARAMETER (structure). For simple entailment the
  interpolation lemma of RDF Semantics ("S entails a graph E if and only if a subgraph of S
  is an instance of E") is used as the characterisation, as the text of 18.7 itself does.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-- Rename the blank nodes of a term-or-variable. -/
def TV.renameB (f : Nat → Nat) : TV → TV
  | .term (.bnode b) => .term (.bnode (f b))
  | x => x

/-- Rename the blank nodes of a triple pattern. -/
def TriplePattern.renameB (f : Nat → Nat) (tp : TriplePattern) : TriplePattern :=
  (tp.1.renameB f, tp.2.1.renameB f, tp.2.2.renameB f)

/-- 18.7 "two basic graph patterns are said to be equivalent if there is a bijection M
between the terms of the triple patterns that maps blank nodes to blank nodes and maps
variables, literals and IRIs to themselves, such that a triple ( s, p, o ) is in the first
pattern if and only if the triple ( M(s), M(p), M(o) ) is in the second." -/
def BGPEquiv (b1 b2 : BGP) : Prop :=
  ∃ f g : Nat → Nat, (∀ n, g (f n) = n) ∧ (∀ n, f (g n) = n) ∧
    ∀ tp, tp ∈ b1 ↔ tp.renameB f ∈ b2

/-- μ(BGP): the graph obtained by replacing every variable by its value; `none` if a
variable of the BGP is unbound (blank nodes of the BGP remain). -/
def instBGP (μ : Mu) (b : BGP) : Option Graph :=
  b.mapM fun tp => instTP (fun _ => none) μ tp

/-- Blank nodes of an RDF graph and of a BGP do not overlap. -/
def NoSharedBNodes (b : BGP) (G : Graph) : Prop := ∀ n, n ∈ bgpBNodes b → n ∉ G.bnodes

/-- Rename blank nodes in a solution mapping (for "unique up to RDF graph equivalence"). -/
def Mu.renameB (f : Nat → Nat) (μ : Mu) : Mu :=
  μ.map fun (v, t) => (v, match t with
    | .bnode b => .bnode (f b)
    | t => t)

/-- 18.7 "An entailment regime specifies a subset of RDF graphs called well-formed for the
regime; an entailment relation between subsets of well-formed graphs and well-formed graphs."
Also the notions the conditions use: E-consistency ("Some entailment regimes can categorize
some RDF graphs as inconsistent"), the scoping graph the regime specifies, the conditions
on BGP evaluation, and Eval-E(G, BGP). -/
structure EntailmentRegime where
  WellFormed : Graph → Prop
  entails : List Graph → Graph → Prop
  Consistent : Graph → Prop
  scoping : Graph → Graph
  /-- "conditions on basic graph pattern evaluation" -/
  Cond : Graph → BGP → Multiset → Prop
  /-- "We denote the multiset of solutions from evaluating BGP over G using E with
  Eval-E(G, BGP)." -/
  EvalE : Graph → BGP → Multiset

/-- E-equivalence of graphs (mutual E-entailment). -/
def EntailmentRegime.Equiv (E : EntailmentRegime) (G H : Graph) : Prop :=
  E.entails [G] H ∧ E.entails [H] G

/-- 18.7 "An entailment regime E must provide conditions on basic graph pattern evaluation
such that for any basic graph pattern BGP, any RDF graph G, and any evaluation that
satisfies the conditions, the resulting multiset of solutions is uniquely determined up to
RDF graph equivalence." -/
def EntailmentRegime.Unique (E : EntailmentRegime) : Prop :=
  (∀ G b, E.Cond G b (E.EvalE G b)) ∧
  ∀ G b Ω1 Ω2, E.Cond G b Ω1 → E.Cond G b Ω2 →
    ∃ f g : Nat → Nat, (∀ n, g (f n) = n) ∧ (∀ n, f (g n) = n) ∧
      MsEq (Ω1.map (Mu.renameB f)) Ω2

/-- Condition 1: "For any E-consistent active graph AG, the entailment regime E uniquely
specifies a scoping graph SG that is E-equivalent to AG." -/
def EntailmentRegime.Cond1 (E : EntailmentRegime) : Prop :=
  ∀ AG, E.Consistent AG → E.Equiv (E.scoping AG) AG

/-- Condition 2: "A set of well-formed graphs for E is specified such that, for any basic
graph pattern BGP, scoping graph SG, and solution mapping μ in Eval-E(SG, BGP), the graph
μ(BGP) is well-formed for E." -/
def EntailmentRegime.Cond2 (E : EntailmentRegime) : Prop :=
  ∀ AG b μ, μ ∈ E.EvalE (E.scoping AG) b → ∃ g, instBGP μ b = some g ∧ E.WellFormed g

/-- Condition 3: "For any basic graph pattern BGP and scoping graph SG, if μ1, ..., μn in
Eval-E(SG, BGP) and BGP1, ..., BGPn are basic graph patterns all equivalent to BGP but not
sharing any blank nodes with each other or with SG, then SG E-entails (SG union μ1(BGP1)
union ... union μn(BGPn))". -/
def EntailmentRegime.Cond3 (E : EntailmentRegime) : Prop :=
  ∀ AG b (sols : List (Mu × BGP)),
    let SG := E.scoping AG
    (∀ p ∈ sols, p.1 ∈ E.EvalE SG b ∧ BGPEquiv b p.2 ∧ NoSharedBNodes p.2 SG) →
    (sols.map fun p => bgpBNodes p.2).flatten.Nodup →
    ∃ gs : List Graph, sols.mapM (fun p => instBGP p.1 p.2) = some gs ∧
      E.entails [SG] (SG ++ gs.flatten)

/-- 18.7.1 note (b): "If the extension does not allow bindings to blank nodes, then this
condition can be simplified to the condition: SG E-entails μ(BGP) for each solution
mapping μ." -/
def EntailmentRegime.Cond3NoBNodes (E : EntailmentRegime) : Prop :=
  ∀ AG b μ, μ ∈ E.EvalE (E.scoping AG) b →
    ∃ g, instBGP μ b = some g ∧ E.entails [E.scoping AG] g

/-- Conditions 1 to 3 together with uniqueness. Condition 4 ("Entailment regimes should
provide conditions to prevent trivial infinite solution multisets as appropriate to the
regime") is a recommendation without formal content and is not translated. -/
def EntailmentRegime.Valid (E : EntailmentRegime) : Prop :=
  E.Unique ∧ E.Cond1 ∧ E.Cond2 ∧ E.Cond3

/-! ## Simple entailment (the case argued after 18.7.1) -/

/-- An instance of a graph: blank nodes replaced by terms. -/
def Graph.inst (σ : Nat → Option Term) (H : Graph) : Graph :=
  H.map fun (s, p, o) =>
    let r : Term → Term := fun | .bnode b => (σ b).getD (.bnode b) | t => t
    (r s, r p, r o)

/-- Simple entailment, by the interpolation lemma of RDF Semantics: G simply entails H iff
an instance of H is a subgraph of G. (Parameter-free characterisation; the model theory is
in RDF Semantics.) The premise set is merged by union. -/
def SimplyEntails (Gs : List Graph) (H : Graph) : Prop :=
  ∃ σ : Nat → Option Term, ∀ t ∈ H.inst σ, t ∈ Gs.flatten

/-- Executable simple entailment for small graphs: try every assignment of the blank nodes
of H to terms of the premises. -/
def simplyEntailsB (Gs : List Graph) (H : Graph) : Bool :=
  let G := Gs.flatten
  let bs := dedup H.bnodes
  (allAssign (Graph.terms G) bs).any fun s => (H.inst fun b => s.lookup b).all fun t => G.contains t

/-- The scoping graph SPARQL uses for simple entailment: blank nodes renamed apart by an
offset (18.3.2). -/
def simpleScoping (off : Nat) (AG : Graph) : Graph := AG.shiftB off

end Owl2Verify.SemWeb.Full.SparqlAlgebra
