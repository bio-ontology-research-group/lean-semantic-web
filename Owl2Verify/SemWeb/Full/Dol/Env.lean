import Owl2Verify.SemWeb.Full.Dol.Institution
import Owl2Verify.SemWeb.Full.Dol.Lexical
/-!
  Owl2Verify.SemWeb.Full.Dol.Env

  DOL 1.0, clause 10.3 (introduction): the heterogeneous logical environment, the semantic
  domains (OMS semantics `(I, Σ, M, ∆)`, node labels, heterogeneous signature morphisms, OMS
  graphs with import and theorem links, families of realizations compatible with a graph), the
  global environment `Γ` with `Γ[IRI ↦ S]`, `Γ∅`, `Γ1 ∪ Γ2`, `Γ.{prefix = ...}`,
  `Γ.{current = ...}`, and `postfixLogicIRI`.

  The language-, logic- and serialization-specific functions that 10.3 requires
  (`semBasic`, `semNative`, `makeMorphism`, `sameName`, `relativize`,
  `theoryOfCorrespondences`, the colimit and amalgamation selection, the symbol and sub-signature
  functions) are fields of `HetParams`, with the properties the text states of them.
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-- 10.3 "A heterogeneous logical environment is given by a collection of OMS languages and OMS
    language translations, a collection of institutions, institution morphisms and institution
    comorphisms ..., and a collection of serializations. Moreover, some of the institution
    comorphisms are marked as default translations (but only at most one between a given source
    and target institution), and there is a binary relation supports between OMS languages and
    institutions, and ... between OMS languages and serializations. Each language is required to
    have a default logic and serialization." Names (IRIs) resolve to entities (`Γ(n)`). -/
structure HetLogicEnv where
  Lang : Type
  Logic : Type
  Ser : Type
  decLang : DecidableEq Lang
  decLogic : DecidableEq Logic
  decSer : DecidableEq Ser
  inst : Logic → Institution
  incl : (l : Logic) → Inclusive (inst l)
  logicName : Logic → String
  langs : List Lang
  logics : List Logic
  supportsLogic : Lang → Logic → Bool
  supportsSer : Lang → Ser → Bool
  defaultLogic : Lang → Logic
  defaultSer : Lang → Ser
  /-- "the default language and serialization for logic logic'" (10.3.3.10) -/
  logicDefaultLang : Logic → Lang
  logicDefaultSer : Logic → Ser
  /-- "the current triple contains the error logic together with its language and
      serialization" (Γ∅) -/
  errorLang : Lang
  errorLogic : Logic
  errorSer : Ser
  resolveLang : String → Option Lang
  resolveLogic : String → Option Logic
  resolveSer : String → Option Ser
  namedComor : String → Option (Σ a b : Logic, Comorphism (inst a) (inst b))
  /-- at most one default comorphism between two institutions -/
  defaultComor : (a b : Logic) → Option (Comorphism (inst a) (inst b))
  namedMorph : String → Option (Σ a b : Logic, InstMorphism (inst a) (inst b))
  /-- at most one default projection between two institutions -/
  defaultProj : (a b : Logic) → Option (InstMorphism (inst a) (inst b))
  /-- 10.3 "a partial union operation on institutions ... L1 ∪ L2 = (L, ρ1, ρ2)" -/
  instUnion : (a b : Logic) →
    Option (Σ c : Logic, Comorphism (inst a) (inst c) × Comorphism (inst b) (inst c))

variable {H : HetLogicEnv}

instance : DecidableEq H.Logic := H.decLogic
instance : DecidableEq H.Lang := H.decLang
instance : DecidableEq H.Ser := H.decSer

/-- A signature together with its institution (logic). -/
structure SigP (H : HetLogicEnv) where
  logic : H.Logic
  sig : (H.inst logic).Sig

/-- Realizations over a signature. -/
abbrev RealP (p : SigP H) : Type := (H.inst p.logic).Real p.sig
/-- Sentences over a signature. -/
abbrev SenP (p : SigP H) : Type := (H.inst p.logic).Sen p.sig

/-- Decidable equality of signatures with their logic. -/
def SigP.decEq : (a b : SigP H) → Decidable (a = b)
  | ⟨l1, s1⟩, ⟨l2, s2⟩ =>
    if h : l1 = l2 then by
      subst h
      exact match (H.incl l1).decSig s1 s2 with
        | isTrue e => isTrue (e ▸ rfl)
        | isFalse ne => isFalse (fun e => ne (by cases e; rfl))
    else isFalse (fun e => h (congrArg SigP.logic e))

instance : DecidableEq (SigP H) := SigP.decEq

/-- Transport of a realization along an equality of signatures. -/
def castReal {a b : SigP H} (h : a = b) (M : RealP a) : RealP b := h ▸ M

/-- 10.3 "the semantics of O is the tuple sem(O) = (I, Σ, M, ∆)": institution and signature,
    class of realizations, and the theory-level semantics, which may be undefined (`none`, the
    `⊥` of the rules). -/
structure OMSSem (H : HetLogicEnv) where
  sp : SigP H
  real : RealP sp → Prop
  th : Option (SenP sp → Prop)

/-- The class of `∆`-realizations over a signature. -/
def classOf (p : SigP H) (Δ : SenP p → Prop) : RealP p → Prop :=
  fun M => ∀ δ, Δ δ → (H.inst p.logic).sat M δ

/-- `Real(O) = {M ∈ Real(Sig(O)) | M |= Th(O)}` (10.3: compatibility of the two semantics). -/
def OMSSem.Compatible (s : OMSSem H) : Prop :=
  ∀ Δ, s.th = some Δ → ∀ M, s.real M ↔ classOf s.sp Δ M

/-- The OMS semantics of a theory `(Σ, ∆)`: model class and theory. -/
def OMSSem.ofTheory (p : SigP H) (Δ : SenP p → Prop) : OMSSem H := ⟨p, classOf p Δ, some Δ⟩

/-- A node label `(Name(N), Inst(N), Sig(N), Real(N), Th(N))`, with the optional `Id` of a
    network element (10.3.2). -/
structure NodeLabel (H : HetLogicEnv) where
  name : String
  id : Option String := none
  sem : OMSSem H

/-- A heterogeneous signature morphism given by a comorphism `ρ = (Φ, α, β) : Inst(S) → Inst(T)`
    and `σ : Φ(Sig(S)) → Sig(T)` (10.3). -/
structure CoMor (a b : SigP H) where
  ρ : Comorphism (H.inst a.logic) (H.inst b.logic)
  σ : (H.inst b.logic).Mor (ρ.Φ a.sig) b.sig

/-- Edge labels: a comorphism-based heterogeneous signature morphism (10.3), or the
    morphism-based label used by the rules for reductions and approximations ("labeled with
    ((Φ, α, β), σ)" where `(Φ, α, β)` is an institution morphism from the target's logic to the
    source's logic and `σ : Sig(source) → Φ(Sig(target))`). -/
inductive HetMor (a b : SigP H) where
  | co (m : CoMor a b)
  | mo (ρ : InstMorphism (H.inst b.logic) (H.inst a.logic))
      (σ : (H.inst a.logic).Mor a.sig (ρ.Φ b.sig))

/-- The reduct of a target realization along a comorphism-based morphism: `βΣ(M|σ)`. -/
def CoMor.reduce {a b : SigP H} (m : CoMor a b) (M : RealP b) : RealP a :=
  m.ρ.β a.sig ((H.inst b.logic).reduct m.σ M)

/-- Sentence translation along a comorphism-based morphism: `σ(αΣ(φ))`. -/
def CoMor.senTrans {a b : SigP H} (m : CoMor a b) (φ : SenP a) : SenP b :=
  (H.inst b.logic).senMap m.σ (m.ρ.α a.sig φ)

/-- The reduct along an edge label (Definition 11, heterogeneous: `Mp = Mq|D(e)`). -/
def HetMor.reduce {a b : SigP H} : HetMor a b → RealP b → RealP a
  | .co m, M => m.reduce M
  | .mo ρ σ, M => (H.inst a.logic).reduct σ (ρ.β b.sig M)

/-- The identity/inclusion label within one logic. -/
def CoMor.ofIncl {l : H.Logic} {S S' : (H.inst l).Sig} (h : (H.incl l).incl S S') :
    CoMor (⟨l, S⟩ : SigP H) ⟨l, S'⟩ :=
  ⟨Comorphism.id _, (H.incl l).inclMor h⟩

/-- The identity label. -/
def CoMor.idm (p : SigP H) : CoMor p p := ⟨Comorphism.id _, (H.inst p.logic).idM p.sig⟩

/-- Composition of comorphism-based morphisms `(ρ1, σ1) ; (ρ2, σ2) = (ρ1;ρ2, Φ2(σ1);σ2)`. -/
def CoMor.comp {a b c : SigP H} (m1 : CoMor a b) (m2 : CoMor b c) : CoMor a c :=
  ⟨m1.ρ.comp m2.ρ, (H.inst c.logic).compM (m2.ρ.Φm m1.σ) m2.σ⟩

/-- Reduct along a composite is the composite of reducts. -/
theorem CoMor.reduce_comp {a b c : SigP H} (m1 : CoMor a b) (m2 : CoMor b c) (M : RealP c) :
    (m1.comp m2).reduce M = m1.reduce (m2.reduce M) := by
  simp only [CoMor.comp, CoMor.reduce, Comorphism.comp, Institution.reduct_comp,
    m2.ρ.β_nat]

/-- Reduct along the identity label. -/
theorem CoMor.reduce_idm (p : SigP H) (M : RealP p) : (CoMor.idm p).reduce M = M := by
  simp only [CoMor.idm, CoMor.reduce, Comorphism.id, Institution.reduct_id]

/-- 10.3 the two kinds of edges: import links (`S → T`) and theorem links (`S ⇒ T`). -/
inductive EdgeKind where
  | import_ | theorem_
  deriving DecidableEq, Repr

/-- An edge of an OMS graph, labelled with a heterogeneous signature morphism between the
    signatures of its source and target nodes. -/
structure Edge (H : HetLogicEnv) where
  src : NodeLabel H
  tgt : NodeLabel H
  kind : EdgeKind
  name : Option String := none
  mor : HetMor src.sem.sp tgt.sem.sp

/-- An OMS graph: labelled nodes (identified by their unique names) and labelled edges. -/
structure Graph (H : HetLogicEnv) where
  nodes : List (NodeLabel H)
  edges : List (Edge H)

namespace Graph

/-- The empty graph `G∅`. -/
def empty : Graph H := ⟨[], []⟩

/-- The node names of a graph. -/
def names (G : Graph H) : List String := G.nodes.map (·.name)

/-- The source and target names of the edges. -/
def edgeNames (G : Graph H) : List (String × String) := G.edges.map fun e => (e.src.name, e.tgt.name)

/-- A node with the given name exists. -/
def hasNode (G : Graph H) (n : String) : Bool := G.names.contains n

/-- Add a node unless a node with this name already exists. -/
def addNode (G : Graph H) (N : NodeLabel H) : Graph H :=
  if G.hasNode N.name then G else ⟨G.nodes ++ [N], G.edges⟩

/-- Add an edge (and its end nodes). -/
def addEdge (G : Graph H) (e : Edge H) : Graph H :=
  let G' := (G.addNode e.src).addNode e.tgt
  ⟨G'.nodes, G'.edges ++ [e]⟩

/-- The key identifying an edge (source, target, kind, name). -/
def Edge.key (e : Edge H) : String × String × EdgeKind × Option String :=
  (e.src.name, e.tgt.name, e.kind, e.name)

/-- Union of graphs: nodes identified by name, edges identified by their key. -/
def union (G1 G2 : Graph H) : Graph H :=
  let nodes := G2.nodes.foldl (fun acc n => if acc.any (·.name == n.name) then acc else acc ++ [n])
    G1.nodes
  let edges := G2.edges.foldl (fun acc e =>
    if acc.any (fun e' => Edge.key e' == Edge.key e) then acc else acc ++ [e]) G1.edges
  ⟨nodes, edges⟩

/-- Remove the node with this name and all its incoming and outgoing edges. -/
def removeNode (G : Graph H) (n : String) : Graph H :=
  ⟨G.nodes.filter (·.name != n), G.edges.filter fun e => e.src.name != n && e.tgt.name != n⟩

/-- The node with this name. -/
def node? (G : Graph H) (n : String) : Option (NodeLabel H) := G.nodes.find? (·.name == n)

/-- A graph with one isolated node. -/
def single (N : NodeLabel H) : Graph H := ⟨[N], []⟩

/-- `Shape(G)`: nodes and edges without labels (10.3.4.5). -/
def shape (G : Graph H) : List String × List (String × String) := (G.names, G.edgeNames)

end Graph

/-- A family of realizations indexed by nodes. Values at labels that are not nodes of a graph
    are irrelevant; equality of families is always taken on the nodes of a graph (`AgreeOn`). -/
abbrev Family (H : HetLogicEnv) := (n : NodeLabel H) → RealP n.sem.sp

/-- Definition 11, for OMS graphs: the family is compatible with `G` if `Mp ∈ Real(p)` for each
    node and `Mp = Mq|D(e)` for each edge `e : p → q`. -/
def Graph.Compatible (G : Graph H) (F : Family H) : Prop :=
  (∀ n ∈ G.nodes, n.sem.real (F n)) ∧ ∀ e ∈ G.edges, F e.src = e.mor.reduce (F e.tgt)

/-- Two families agree on the nodes of `G`. -/
def Graph.AgreeOn (G : Graph H) (F F' : Family H) : Prop := ∀ n ∈ G.nodes, F n = F' n

/-- A network morphism entry: node `n1` of the source graph is mapped to node `n2` of the target
    graph with the heterogeneous signature morphism `m` (10.3.4.5). -/
structure NetMorEntry (H : HetLogicEnv) where
  n1 : NodeLabel H
  n2 : NodeLabel H
  m : CoMor n1.sem.sp n2.sem.sp

/-- A network morphism `σ : G1 → G2`, as the list of its node components. -/
abbrev NetMor (H : HetLogicEnv) := List (NetMorEntry H)

/-- 10.3.4.5 "F|σ is defined as the family of realizations {Mi} such that Mi = F_{σG(i)}|σM_i". -/
def NetMor.Restricts (σ : NetMor H) (F F1 : Family H) : Prop :=
  ∀ en ∈ σ, F1 en.n1 = en.m.reduce (F en.n2)

/-- 10.3.4.5 the semantics of a refinement: refinement signature `(G1, G2)`, network morphism
    `σ` and refinement realization `M` (a class of pairs of families). -/
structure RefSem (H : HetLogicEnv) where
  g1 : Graph H
  g2 : Graph H
  σ : NetMor H
  real : Family H → Family H → Prop

/-- Values stored in the global environment: OMS semantics, mapping graphs with their two
    distinguished nodes, network graphs, refinements, network equivalences. -/
inductive Entity (H : HetLogicEnv) where
  | oms (s : OMSSem H)
  | mapping (G : Graph H) (n1 n2 : NodeLabel H)
  | network (G : Graph H)
  | refinement (r : RefSem H)
  | netEquiv (G1 G2 G3 : Graph H)

/-- 10.3 the global environment `Γ`: the import graph `Γ.imports`, the mapping from IRIs to
    semantic values, the prefix map `Γ.prefix` and the current triple `Γ.current`. `counter`
    supplies unique names for anonymous OMS ("it is required that any OMS can be assigned a
    unique name"). -/
structure GEnv (H : HetLogicEnv) where
  imports : Graph H
  defs : List (String × Entity H)
  prefix_ : PrefixMap
  current : H.Lang × H.Logic × H.Ser
  counter : Nat := 0

namespace GEnv
variable (Γ : GEnv H)

/-- `lang(Γ.current)`. -/
def lang : H.Lang := Γ.current.1
/-- `logic(Γ.current)`, written `Γ.logic`. -/
def logic : H.Logic := Γ.current.2.1
/-- `ser(Γ.current)`. -/
def ser : H.Ser := Γ.current.2.2

/-- `Γ(IRI)`. -/
def get? (iri : String) : Option (Entity H) := (Γ.defs.find? (·.1 == iri)).map (·.2)

/-- The domain of `Γ`. -/
def dom : List String := Γ.defs.map (·.1)

/-- `Γ[IRI ↦ S]`. -/
def set (iri : String) (S : Entity H) : GEnv H := { Γ with defs := (iri, S) :: Γ.defs }

/-- `Γ.{prefix = PMap}`. -/
def withPrefix (pm : PrefixMap) : GEnv H := { Γ with prefix_ := pm }

/-- `Γ.{current = (lang, logic, ser)}`. -/
def withCurrent (c : H.Lang × H.Logic × H.Ser) : GEnv H := { Γ with current := c }

/-- `Γ.logic = I`: change only the current logic. -/
def withLogic (l : H.Logic) : GEnv H := { Γ with current := (Γ.lang, l, Γ.ser) }

/-- Add a node to `Γ.imports`. -/
def addImportNode (N : NodeLabel H) : GEnv H := { Γ with imports := Γ.imports.addNode N }

/-- Add an edge to `Γ.imports`. -/
def addImportEdge (e : Edge H) : GEnv H := { Γ with imports := Γ.imports.addEdge e }

/-- A fresh name for an anonymous OMS. -/
def fresh : String × GEnv H := ("_:oms" ++ toString Γ.counter, { Γ with counter := Γ.counter + 1 })

end GEnv

/-- `Γ∅`: empty domain, empty import graph, empty prefix map, the error logic with its language
    and serialization. -/
def GEnv.empty (H : HetLogicEnv) : GEnv H :=
  ⟨Graph.empty, [], [], (H.errorLang, H.errorLogic, H.errorSer), 0⟩

/-- `Γ1 ∪ Γ2`, "defined only if the domains of Γ1 and Γ2, and of Γ1.prefix and Γ2.prefix are
    disjoint". -/
def GEnv.union (Γ1 Γ2 : GEnv H) : Option (GEnv H) :=
  if Γ1.dom.any (fun i => Γ2.dom.contains i) ||
     Γ1.prefix_.any (fun b => Γ2.prefix_.any (fun b' => b'.pfx == b.pfx)) then none
  else some ⟨Γ1.imports.union Γ2.imports, Γ1.defs ++ Γ2.defs, Γ1.prefix_ ++ Γ2.prefix_,
    Γ1.current, Γ1.counter + Γ2.counter⟩

/-- 10.3.1, 10.3.3.3 `postfixLogicIRI(o, l)` "is the string o?logic = l". -/
def postfixLogicIRI (o l : String) : String := o ++ "?logic=" ++ l

/-- `Γ1 ∪ Γ2 (IRI) = Γ1(IRI)` for IRIs of `Γ1` (when the union is defined). -/
theorem GEnv.union_get_left (Γ1 Γ2 Γ : GEnv H) (h : Γ1.union Γ2 = some Γ) (i : String)
    (e : Entity H) (hi : Γ1.get? i = some e) : Γ.get? i = some e := by
  unfold GEnv.union at h
  split at h
  · cases h
  · cases h
    simp only [GEnv.get?, List.find?_append] at hi ⊢
    cases h1 : List.find? (fun x => x.1 == i) Γ1.defs with
    | none => simp [h1] at hi
    | some x => simp [h1] at hi ⊢; exact hi

end Owl2Verify.SemWeb.Full.Dol
