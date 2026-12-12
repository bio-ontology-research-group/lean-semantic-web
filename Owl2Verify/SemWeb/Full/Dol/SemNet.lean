import Owl2Verify.SemWeb.Full.Dol.Params
/-!
  Owl2Verify.SemWeb.Full.Dol.SemNet

  DOL 1.0, clause 10.3.2 "Semantics of Networks": the auxiliary functions `insert`,
  `removeElement`, `removePaths`, `addImports`, and the semantic rules 10.3.2.1-10.3.2.6
  (network definitions with their conservativity conditions, networks, sets of network elements,
  network elements, sets of excluded elements, excluded elements).

  Choices (coverage file): an OMS is looked up under its IRI and, failing that, under
  `postfixLogicIRI(IRI, Γ.logic)` (OMS definitions store OMS only under the latter);
  refinements and network equivalences contribute the union of their graphs to `insert`;
  `removePaths` removes every import edge lying on a path between the two nodes (reachability is
  computed with fuel = number of edges + 1, which suffices in a finite graph).
-/

namespace Owl2Verify.SemWeb.Full.Dol

variable {H : HetLogicEnv}

/-- The graph contributed by a value of the global environment. -/
def Entity.graph? : Entity H → Option (Graph H)
  | .oms _ => none
  | .mapping G _ _ => some G
  | .network G => some G
  | .refinement r => some (r.g1.union r.g2)
  | .netEquiv _ _ G3 => some G3

/-- The OMS denoted by an IRI in `Γ`. -/
def GEnv.omsAt? (Γ : GEnv H) (iri : String) : Option (OMSSem H) :=
  match Γ.get? iri with
  | some (.oms s) => some s
  | _ => match Γ.get? (postfixLogicIRI iri (H.logicName Γ.logic)) with
    | some (.oms s) => some s
    | _ => none

/-- 10.3.2 `insert(G, Γ, iri, id)`: "if iri denotes an OMS in Γ, then a new node named iri and
    labeled with Γ(iri) and with id is added to G, unless a node named iri already exists in G ...;
    if iri denotes an OMS mapping or a network in Γ, the result is the union of G with the graph
    of Γ(iri)". -/
def netInsert (G : Graph H) (Γ : GEnv H) (iri : String) (id : Option String) : Option (Graph H) :=
  match Γ.omsAt? iri with
  | some s => some (G.addNode ⟨iri, id, s⟩)
  | none => match Γ.get? iri with
    | some e => e.graph?.map fun G' => G.union G'
    | none => none

/-- Remove the edges of `G` whose key is among the keys of `es`. -/
def Graph.removeEdgesOf (G : Graph H) (es : List (Edge H)) : Graph H :=
  ⟨G.nodes, G.edges.filter fun e => !(es.any fun e' => Graph.Edge.key e' == Graph.Edge.key e)⟩

/-- 10.3.2 `removeElement(Γ, G, anIRI)`. -/
def removeElement (Γ : GEnv H) (G : Graph H) (iri : String) : Option (Graph H) :=
  match Γ.omsAt? iri with
  | some _ => some (G.removeNode iri)
  | none => match Γ.get? iri with
    | some (.mapping G' N1 N2) =>
      let G1 := G.removeEdgesOf G'.edges
      some (G'.nodes.foldl (fun acc n =>
        if n.name == N1.name || n.name == N2.name then acc else acc.removeNode n.name) G1)
    | some (.network G') => some (G'.nodes.foldl (fun acc n => acc.removeNode n.name) G)
    | _ => none

/-- The names reachable from `start` along the edges `es`, after `fuel` rounds. -/
def reachFrom (es : List (String × String)) : Nat → List String → List String
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := es.foldl (fun a (s, t) => if acc.contains s && !a.contains t then a ++ [t] else a) acc
    reachFrom es fuel next

/-- `b` is reachable from `a` (paths of length ≥ 0). -/
def reaches (es : List (String × String)) (a b : String) : Bool :=
  (reachFrom es (es.length + 1) [a]).contains b

/-- 10.3.2 `removePaths(Γ, G, iri1, iri2)`: "all paths of imports in G between the nodes labeled
    with iri1 and iri2 are removed from G" — every import edge on such a path is removed. -/
def removePaths (_Γ : GEnv H) (G : Graph H) (i1 i2 : String) : Graph H :=
  let imp := (G.edges.filter (·.kind == .import_)).map fun e => (e.src.name, e.tgt.name)
  ⟨G.nodes, G.edges.filter fun e =>
    !(e.kind == .import_ && reaches imp i1 e.src.name && reaches imp e.tgt.name i2)⟩

/-- 10.3.2 `addImports(Γ, G, [iri1, ..., irin])` "adds to G all import edges in Γ.imports between
    nodes which appear in the subgraph" (the nodes of `G`). -/
def addImports (Γ : GEnv H) (G : Graph H) : Graph H :=
  let es := Γ.imports.edges.filter fun e =>
    e.kind == .import_ && G.hasNode e.src.name && G.hasNode e.tgt.name
  G.union ⟨[], es⟩

/-- 10.3.2.4 semantics of a network element: `insert(G, Γ, elementRef.iri, id)`. -/
def semNetElement (Γ : GEnv H) (G : Graph H) (e : NetworkElement) : Option (Graph H) := do
  let iri ← Γ.resolve e.ref
  netInsert G Γ iri e.id

/-- 10.3.2.3 semantics of sets of network elements: insert one after the other into `G∅`, then
    `addImports`. -/
def semNetElements (Γ : GEnv H) (es : List NetworkElement) : Option (Graph H) := do
  let G ← es.foldlM (fun G e => semNetElement Γ G e) Graph.empty
  pure (addImports Γ G)

/-- 10.3.2.6 semantics of excluded elements. -/
def semExcluded (Γ : GEnv H) (G : Graph H) : ExcludedElement → Option (Graph H)
  | .ref r => do
    let iri ← Γ.resolve r
    removeElement Γ G iri
  | .path a b => do
    let i1 ← Γ.resolve a
    let i2 ← Γ.resolve b
    pure (removePaths Γ G i1 i2)

/-- 10.3.2.2 semantics of networks; 10.3.2.5 sets of excluded elements left to right. -/
def semNetwork (Γ : GEnv H) (n : Network) : Option (Graph H) := do
  let G ← semNetElements Γ n.elements
  n.excluded.foldlM (fun G x => semExcluded Γ G x) G

/-- "all signature-free sentences that follow from the network ... are tautologies": a sentence
    over the empty signature of a node's logic that holds (after reduct) in every node of every
    compatible family holds in every realization of the empty signature. -/
def Graph.SigFreeTaut (G : Graph H) : Prop :=
  ∀ n ∈ G.nodes, ∀ φ : (H.inst n.sem.sp.logic).Sen (H.incl n.sem.sp.logic).empty,
    (∀ F, G.Compatible F →
      (H.inst n.sem.sp.logic).sat
        ((H.inst n.sem.sp.logic).reduct
          ((H.incl n.sem.sp.logic).inclMor ((H.incl n.sem.sp.logic).empty_least n.sem.sp.sig))
          (F n)) φ) →
    ∀ M, (H.inst n.sem.sp.logic).sat M φ

/-- 10.3.2.1 the definedness conditions of a network definition, by conservativity strength. -/
def netConsOK (cs : Option ConservativityStrength) (G : Graph H) : Prop :=
  match cs with
  | some .modelConservative => ∃ F, G.Compatible F
  | some .consequenceConservative => G.SigFreeTaut
  | some .monomorphic => ∃ F0, G.Compatible F0 ∧
      ∀ F, G.Compatible F → ∀ n ∈ G.nodes, Institution.Iso (F n) (F0 n)
  | some .weakDefinitional => ∀ F F', G.Compatible F → G.Compatible F' → G.AgreeOn F F'
  | some .definitional => ∃ F, G.Compatible F ∧ ∀ F', G.Compatible F' → G.AgreeOn F' F
  | some .notModelConservative => ¬ ∃ F, G.Compatible F
  | some .notConsequenceConservative => ¬ G.SigFreeTaut
  | _ => True

/-- 10.3.2.1 `sem(Γ, n) = Γ[n.networkName ↦ sem(Γ, n.network)]`, with the condition. -/
def semNetDef (Γ : GEnv H) (d : NetworkDefinition) : Option (GEnv H × Prop) := do
  let name ← Γ.resolve d.name
  let G ← semNetwork Γ d.network
  pure (Γ.set name (.network G), netConsOK d.cs G)

end Owl2Verify.SemWeb.Full.Dol
