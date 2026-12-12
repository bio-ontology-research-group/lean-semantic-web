import Owl2Verify.SemWeb.Full.Sparql12.Terms

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Entailment

  * SPARQL 1.2 Query 18.6.3 "Extending SPARQL Basic Graph Matching" (changed: conditions stated
    for basic graph patterns "free of blank nodes"; condition 3 without renamed copies BGPi) and
    the note that simple entailment satisfies them (condition 3 proved below);
  * SPARQL 1.2 Entailment Regimes (W3C Working Draft 9 April 2026), the changed parts: 1.1.3
    preliminary definitions (RDF-TT, the set of triple terms; RDF-T includes it; the triple
    pattern set), pattern instance mappings, scoping graphs, and the RDF entailment regime of
    section 2 with conditions (C1) and (C2) over the RDF 1.2 vocabulary.  Entailment relations
    (RDF, RDFS, D, OWL, RIF) are PARAMETERS (formalised elsewhere).
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## Query 18.6.3 -/

/-- mu(BGP) as a graph (only fully instantiated triples). -/
def BGP.instG (μ : Mu) (B : BGP) : Graph := B.filterMap (·.inst μ)

/-- An entailment regime E (Query 18.6.3): "a subset of RDF graphs called well-formed for the
regime" and "an entailment relation between subsets of well-formed graphs and well-formed
graphs", plus its BGP evaluation Eval-E(G, BGP). -/
structure Regime where
  wellFormed : Graph → Prop
  entails : Graph → Graph → Prop
  evalE : Graph → BGP → List Mu
  /-- "the entailment regime E uniquely specifies a scoping graph SG" -/
  scoping : Graph → Graph
  consistent : Graph → Prop

def Regime.equiv (E : Regime) (G H : Graph) : Prop := E.entails G H ∧ E.entails H G

/-- Query 18.6.3, the three conditions (for basic graph patterns free of blank nodes):
1. "For any E-consistent active graph AG, the entailment regime E uniquely specifies a scoping
graph SG that is E-equivalent to AG."
2. "for any basic graph pattern BGP that is free of blank nodes, scoping graph SG, and solution
mapping mu in Eval-E(SG, BGP), the graph mu(BGP) is well-formed for E."
3. "For any basic graph pattern BGP that is free of blank nodes and any scoping graph SG, if
mu1, ..., mun in Eval-E(SG, BGP), then SG E-entails (SG union mu1(BGP) union ... union
mun(BGP))". -/
structure Regime.Conditions (E : Regime) : Prop where
  c1 : ∀ AG, E.consistent AG → E.equiv (E.scoping AG) AG
  c2 : ∀ (B : BGP) SG μ, B.freeOfBnodes = true → μ ∈ E.evalE SG B → E.wellFormed (B.instG μ)
  c3 : ∀ (B : BGP) SG (sols : List Mu), B.freeOfBnodes = true →
    (∀ μ ∈ sols, μ ∈ E.evalE SG B) → E.entails SG (SG ++ sols.flatMap (fun μ => B.instG μ))

/-- Simple entailment on ground-or-blank graphs, via the interpolation lemma: G simply entails H
iff some instance of H (a mapping of its blank nodes) is a subgraph of G. -/
def Term.mapB (m : String → Term) : Term → Term
  | .bnode l => m l
  | .tt s p o => .tt (s.mapB m) (p.mapB m) (o.mapB m)
  | t => t

def simplyEntails (G H : Graph) : Prop :=
  ∃ m : String → Term, ∀ t ∈ H, (t.1.mapB m, t.2.1.mapB m, t.2.2.mapB m) ∈ G

theorem Term.mapB_id : ∀ t : Term, t.mapB Term.bnode = t
  | .bnode _ => rfl
  | .iri _ => rfl
  | .lit _ => rfl
  | .tt s p o => by simp [Term.mapB, Term.mapB_id s, Term.mapB_id p, Term.mapB_id o]

/-- Query 18.6.3.1: "For the third condition, note that SG union mu1(BGP) union ... union
mun(BGP) has an instance which is a subgraph of SG, so is simply entailed by SG": proved for the
solutions of 18.4.1 (mu(BGP) ⊆ SG). -/
theorem simple_condition3 (SG : Graph) (B : BGP) (sols : List Mu)
    (h : ∀ μ ∈ sols, IsBgpSolution B SG μ) :
    simplyEntails SG (SG ++ sols.flatMap (fun μ => B.instG μ)) := by
  refine ⟨Term.bnode, ?_⟩
  intro t ht
  obtain ⟨a, b, c⟩ := t
  simp only [Term.mapB_id]
  rcases List.mem_append.mp ht with h1 | h1
  · exact h1
  · obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp h1
    obtain ⟨tp, htp, hinst⟩ := List.mem_filterMap.mp hm
    obtain ⟨tr, htr, hG⟩ := (h μ hμ).2 tp htp
    rw [hinst] at htr
    cases htr
    exact hG

/-- ... and condition 2 for simple entailment (well-formed = every triple an RDF 1.2 triple):
mu(BGP) ⊆ SG, so it is well-formed when SG is. -/
theorem simple_condition2 (SG : Graph) (hwf : SG.wf = true) (B : BGP) (μ : Mu)
    (h : IsBgpSolution B SG μ) : (B.instG μ).wf = true := by
  unfold Graph.wf at *
  rw [List.all_eq_true] at *
  intro t ht
  obtain ⟨tp, htp, hinst⟩ := List.mem_filterMap.mp ht
  obtain ⟨tr, htr, hG⟩ := h.2 tp htp
  rw [hinst] at htr
  cases htr
  exact hwf _ hG

/-! ## Entailment Regimes 1.1.3 Preliminary definitions -/

/-- 1.1.3 "I denotes the set of all RDF IRIs, RDF-L the set of all RDF Literals, RDF-B the set
of all blank nodes, and RDF-TT the set of all triple terms. The set of RDF Terms, RDF-T, is
I ∪ RDF-L ∪ RDF-B ∪ RDF-TT."  These are the constructors of `Term`; a triple term must be an
RDF triple (`Term.wfObj`). -/
def inRDFT (t : Term) : Bool := t.wfObj

/-- 1.1.3 "A triple pattern is a member of the set: (I ∪ RDF-B ∪ V) x (I ∪ V) x (RDF-T ∪ V)".
Unlike Query 18.1.3 this admits blank nodes and excludes literal subjects and nested triple
patterns (Observation 17). -/
def isEntTriplePattern (t : TriplePattern) : Bool :=
  (match t.s with | .term (.iri _) | .term (.bnode _) | .var _ => true | _ => false) &&
  t.p.isIriOrVar &&
  (match t.o with | .term a => inRDFT a | .var _ => true | .tp .. => false)

/-- The Query 18.1.3 nested pattern `?r rdf:reifies <<( ?s ?p ?o )>>` (from 4.3.1) is not a
triple pattern of Entailment Regimes 1.1.3. -/
example : isEntTriplePattern ⟨.var ⟨"r"⟩, .term (.iri rdfReifies),
    .tp (.var ⟨"s"⟩) (.var ⟨"p"⟩) (.var ⟨"o"⟩)⟩ = false := by decide

/-- RDF instance mapping sigma (blank nodes to terms) and 1.1.3 "A pattern instance mapping P is
the combination of an RDF instance mapping sigma and solution mapping mu ... P(x) = mu(sigma(x))".
-/
def PNode.applyP (σ : String → Option Term) (μ : Mu) : PNode → Option Term
  | .term t => some (t.mapB fun l => (σ l).getD (.bnode l))
  | .var v => μ.lookup v
  | .tp s p o => do
      let a ← s.applyP σ μ; let b ← p.applyP σ μ; let c ← o.applyP σ μ; pure (.tt a b c)

def TriplePattern.applyP (σ : String → Option Term) (μ : Mu) (t : TriplePattern) : Option Triple := do
  let a ← t.s.applyP σ μ; let b ← t.p.applyP σ μ; let c ← t.o.applyP σ μ; pure (a, b, c)

/-! ## Entailment Regimes 2: the RDF entailment regime -/

/-- 2 "The set rdfV contains the IRIs of the RDF vocabulary and rdfV-Minus is the set of IRIs in
rdfV minus IRIs of the form rdf:_n" (the RDF 1.2 vocabulary, with rdf:reifies and
rdf:dirLangString), as listed in RDF 1.2 Semantics 8 "RDF vocabulary": rdf:type rdf:reifies
rdf:subject rdf:predicate rdf:object rdf:first rdf:rest rdf:value rdf:nil rdf:List
rdf:langString rdf:dirLangString rdf:Property rdf:Statement rdf:Alt rdf:Bag rdf:Seq rdf:_1 ... -/
def rdfVMinus : List Iri :=
  ["type", "reifies", "subject", "predicate", "object", "first", "rest", "value", "nil", "List",
   "langString", "dirLangString", "Property", "Statement", "Alt", "Bag", "Seq"].map rdfI

/-- 2 Query Answers: "A solution mapping mu is a possible solution for BGP from G under RDF
entailment if dom(mu) = V(BGP) and there is an RDF instance mapping sigma from B(BGP) to RDF
terms such that dom(sigma)=B(BGP) and the pattern instance mapping P=(mu, sigma) is such that
P(BGP) are well-formed RDF triples that are RDF entailed by SG(G,BGP)."  `ent` is RDF
entailment (parameter), `sk` the Skolemization of SG. -/
def PossibleSolution (ent : Graph → Graph → Prop) (SG : Graph) (B : BGP) (μ : Mu) : Prop :=
  (∀ v, v ∈ μ.dom ↔ v ∈ B.vars) ∧
  ∃ σ : String → Option Term, ∃ inst : Graph,
    (∀ t ∈ B, ∃ tr ∈ inst, t.applyP σ μ = some tr) ∧
    (∀ tr ∈ inst, isRdfTriple tr.1 tr.2.1 tr.2.2 = true) ∧ ent SG inst

/-- (C1) "The RDF triples sk(P(BGP)) are ground and RDF entailed by sk(SG)" and (C2) "For each
variable x in V(BGP), mu(x) occurs in SG or in rdfV-Minus".  "Occurs in SG" is read as:
appears as a subject, predicate or object of a triple of SG, or inside a triple term
there (Observation 18). -/
def Term.subterm (t : Term) : Term → Prop
  | .tt s p o => t = s ∨ t = p ∨ t = o ∨ Term.subterm t s ∨ Term.subterm t o
  | _ => False

def Term.occursIn (G : Graph) (t : Term) : Prop :=
  ∃ tr ∈ G, t = tr.1 ∨ t = tr.2.1 ∨ t = tr.2.2 ∨ Term.subterm t tr.2.2

def RdfSolution (ent : Graph → Graph → Prop) (sk : Graph → Graph) (SG : Graph) (B : BGP)
    (μ : Mu) : Prop :=
  PossibleSolution ent SG B μ ∧
  (∃ σ : String → Option Term, ∃ inst : Graph,
    (∀ t ∈ B, ∃ tr ∈ inst, t.applyP σ μ = some tr) ∧
    (∀ tr ∈ sk inst, tr.1.hasBnode = false ∧ tr.2.1.hasBnode = false ∧ tr.2.2.hasBnode = false) ∧
    ent (sk SG) (sk inst)) ∧
  (∀ v ∈ B.vars, ∀ t, μ.lookup v = some t →
    Term.occursIn SG t ∨ ∃ i ∈ rdfVMinus, t = .iri i)

end Owl2Verify.SemWeb.Full.Sparql12
