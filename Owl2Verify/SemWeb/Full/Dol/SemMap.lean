import Owl2Verify.SemWeb.Full.Dol.SemOMS
/-!
  Owl2Verify.SemWeb.Full.Dol.SemMap

  DOL 1.0, clause 10.3.4 "Semantics of OMS Mappings": interpretation definitions (10.3.4.2) and
  interpretation types (10.3.4.4), refinement definitions and refinements with network
  morphisms and refinement realizations (10.3.4.3, 10.3.4.5-7), entailments (10.3.4.8-9),
  equivalences (10.3.4.10-12), conservative extension definitions (10.3.4.13), alignments
  (10.3.4.14-18).
-/

namespace Owl2Verify.SemWeb.Full.Dol

variable {H : HetLogicEnv}

/-- Transport the target of a comorphism-based morphism along an equality. -/
def CoMor.castTgt {a b b' : SigP H} (h : b = b') (m : CoMor a b) : CoMor a b' := h ▸ m
/-- Transport the source of a comorphism-based morphism along an equality. -/
def CoMor.castSrc {a a' b : SigP H} (h : a = a') (m : CoMor a b) : CoMor a' b := h ▸ m

/-- `Name(O)` of a group OMS: the IRI of an OMS reference; other OMS get the name of their node. -/
def omsName (Γ : GEnv H) : OMS → Option String
  | .extending (.closable (.ref r _)) => Γ.resolve r
  | _ => none

/-- 10.3.4.2 the conservativity conditions of an interpretation. -/
def interpConsOK {a b : SigP H} (cs : Option ConservativityStrength) (m : CoMor a b)
    (R1 : RealP a → Prop) (R2 : RealP b → Prop) : Prop :=
  match cs with
  | some .modelConservative => ∀ M1, R1 M1 → ∃ M2, R2 M2 ∧ m.reduce M2 = M1
  | some .consequenceConservative => ∀ φ : SenP a,
      (∀ M2, R2 M2 → (H.inst b.logic).sat M2 (m.senTrans φ)) → ∀ M1, R1 M1 → (H.inst a.logic).sat M1 φ
  | some .notModelConservative => ∃ M1, R1 M1 ∧ ¬ ∃ M2, R2 M2 ∧ m.reduce M2 = M1
  | some .notConsequenceConservative => ∃ φ : SenP a,
      (∀ M2, R2 M2 → (H.inst b.logic).sat M2 (m.senTrans φ)) ∧ ¬ ∀ M1, R1 M1 → (H.inst a.logic).sat M1 φ
  | _ => True

section
variable (P : HetParams H)

/-- 10.3.4.4 `sem(Γ, InterpretationType) = (L1, L2)`: the node labels of source and target. -/
def semInterpType (Γ : GEnv H) (src tgt : OMS) : Option (NodeLabel H × NodeLabel H × Prop) := do
  let r1 ← semOMS P Γ src
  let r2 ← semOMS P Γ tgt
  let L1 : NodeLabel H := ⟨(omsName Γ src).getD r1.node.name, none, r1.sem⟩
  let L2 : NodeLabel H := ⟨(omsName Γ tgt).getD r2.node.name, none, r2.sem⟩
  pure (L1, L2, r1.ok ∧ r2.ok)

/-- The heterogeneous morphism of an interpretation or OMS refinement map (10.3.4.2, 10.3.4.7):
    `ρ` from the language translations (or the default comorphism between the logics), `σ` from
    the symbol map in `Φ(Sig(L1))`, `Sig(L2)` (or the identity, when `Φ(Sig(L1)) = Sig(L2)`). -/
def semRefMapOMS (Γ : GEnv H) (a b : SigP H) (trans : List LangTrans)
    (smap : Option (List GSymMapItem)) : Option (CoMor a b) := do
  let ρ ← (if trans.isEmpty then H.defaultComor a.logic b.logic else do
      let ⟨J, c⟩ ← semLangTransSeq Γ a.logic trans
      if h : J = b.logic then pure (h ▸ c) else none :
      Option (Comorphism (H.inst a.logic) (H.inst b.logic)))
  let σ ← (match smap with
    | none =>
      match (H.incl b.logic).decSig (ρ.Φ a.sig) b.sig with
      | isTrue h => some (cast (congrArg ((H.inst b.logic).Mor (ρ.Φ a.sig)) h) ((H.inst b.logic).idM _))
      | isFalse _ => none
    | some sm => do
      let pairs ← semSymbolMapItems P Γ b.logic (ρ.Φ a.sig) (P.symOf b.logic b.sig) sm
      P.makeMorphism2 b.logic (ρ.Φ a.sig) b.sig pairs : Option ((H.inst b.logic).Mor (ρ.Φ a.sig) b.sig))
  pure ⟨ρ, σ⟩

/-- 10.3.4.2 semantics of interpretation definitions:
    `Γ' = Γ[d.interpretationName ↦ (G, (ρ, σ), L1, L2)]`, `G = L1 -(ρ,σ)-> L2`, defined only if
    `βSig(L1)(M2|σ) ∈ Real(L1)` for each `M2 ∈ Real(L2)`, plus the conservativity condition. -/
def semInterpDef (Γ : GEnv H) (d : InterpretationDefinition) : Option (GEnv H × Prop) := do
  let name ← Γ.resolve d.name
  let (L1, L2, okT) ← semInterpType P Γ d.source d.target
  let m ← semRefMapOMS P Γ L1.sem.sp L2.sem.sp d.trans d.smap
  let G : Graph H := ⟨[L1, L2], [⟨L1, L2, .theorem_, some name, .co m⟩]⟩
  pure (Γ.set name (.mapping G L1 L2),
    okT ∧ (∀ M2, L2.sem.real M2 → L1.sem.real (m.reduce M2)) ∧
      interpConsOK d.cs m L1.sem.real L2.sem.real)

/-- Composition of network morphisms `σ1 ; σ2` (by node names; the signatures of the middle
    nodes must agree). -/
def NetMor.compose (σ1 σ2 : NetMor H) : NetMor H :=
  σ1.filterMap fun e1 =>
    match σ2.find? (·.n1.name == e1.n2.name) with
    | some e2 =>
      if h : e1.n2.sem.sp = e2.n1.sem.sp then some ⟨e1.n1, e2.n2, (e1.m.castTgt h).comp e2.m⟩
      else none
    | none => none

/-- The only node of a one-node graph. -/
def Graph.theNode? (G : Graph H) : Option (NodeLabel H) :=
  match G.nodes with
  | [N] => some N
  | _ => none

/-- 10.3.4.6 the network morphism of a set of refinements: the union of their morphisms, where
    the graphs `Gi1` (resp. `Gi2`) have pairwise disjoint nodes and make up `G1` (resp. `G2`), and
    the result is total on the nodes of `G1`. -/
def refSetMor (G1 G2 : Graph H) (rs : List (RefSem H)) : Option (NetMor H) :=
  let n1 := rs.flatMap fun r => r.g1.names
  let n2 := rs.flatMap fun r => r.g2.names
  let σ := rs.flatMap (·.σ)
  if n1.Nodup ∧ n2.Nodup ∧ (∀ x ∈ n1, x ∈ G1.names) ∧ (∀ x ∈ G1.names, x ∈ n1) ∧
     (∀ x ∈ n2, x ∈ G2.names) ∧ (∀ x ∈ G2.names, x ∈ n2) ∧
     (∀ x ∈ G1.names, x ∈ σ.map (·.n1.name)) then some σ else none

/-- 10.3.4.5 semantics of refinements: refinement signature `(G1, G2)`, network morphism `σ`,
    refinement realization `M`, and the correctness conditions ("the refinement is correct only
    if ..."). -/
def semRefinement (Γ : GEnv H) : Refinement → Option (RefSem H × Prop)
  | .oms o =>
    -- a reference to a network in Γ is a `RefinementNetwork`
    match (match o with
           | .extending (.closable (.ref r none)) => (Γ.resolve r).bind Γ.get?
           | _ => none) with
    | some (.network G) =>
      some (⟨G, G, G.nodes.map fun N => ⟨N, N, CoMor.idm _⟩,
        fun F1 F2 => G.Compatible F1 ∧ G.AgreeOn F1 F2⟩, True)
    | _ => do
      let r ← semOMS P Γ o
      let N : NodeLabel H := ⟨(omsName Γ o).getD r.node.name, none, r.sem⟩
      pure (⟨Graph.single N, Graph.single N, [⟨N, N, CoMor.idm _⟩],
        fun F1 F2 => N.sem.real (F1 N) ∧ F1 N = F2 N⟩, r.ok)
  | .network n => do
    let iri ← Γ.resolve n
    match Γ.get? iri with
    | some (.network G) =>
      some (⟨G, G, G.nodes.map fun N => ⟨N, N, CoMor.idm _⟩,
        fun F1 F2 => G.Compatible F1 ∧ G.AgreeOn F1 F2⟩, True)
    | _ => none
  | .omsRefined r1 trans smap r2 => do
    let (R1, ok1) ← semRefinement Γ r1
    let (R2, ok2) ← semRefinement Γ r2
    let N1' ← R1.g2.theNode?
    let N2 ← R2.g1.theNode?
    let m ← semRefMapOMS P Γ N1'.sem.sp N2.sem.sp (trans.toList) smap
    let mid : NetMor H := [⟨N1', N2, m⟩]
    let σ' := (R1.σ.compose mid).compose R2.σ
    let real := fun F1 F3 => ∃ F2, R2.real F2 F3 ∧ ∃ F', F' N1' = m.reduce (F2 N2) ∧ R1.real F1 F'
    pure (⟨R1.g1, R2.g2, σ', real⟩, ok1 ∧ ok2 ∧
      ∀ F2 F3, R2.real F2 F3 → ∃ F1 F', F' N1' = m.reduce (F2 N2) ∧ R1.real F1 F')
  | .interpreted r1 trans smap r2 => do
    -- no semantics is given for `interpreted ... by`; treated as `refined ... to`
    let (R1, ok1) ← semRefinement Γ r1
    let (R2, ok2) ← semRefinement Γ r2
    let N1' ← R1.g2.theNode?
    let N2 ← R2.g1.theNode?
    let m ← semRefMapOMS P Γ N1'.sem.sp N2.sem.sp (trans.toList) smap
    let σ' := (R1.σ.compose [⟨N1', N2, m⟩]).compose R2.σ
    let real := fun F1 F3 => ∃ F2, R2.real F2 F3 ∧ ∃ F', F' N1' = m.reduce (F2 N2) ∧ R1.real F1 F'
    pure (⟨R1.g1, R2.g2, σ', real⟩, ok1 ∧ ok2 ∧
      ∀ F2 F3, R2.real F2 F3 → ∃ F1 F', F' N1' = m.reduce (F2 N2) ∧ R1.real F1 F')
  | .netRefined r1 maps r2 => do
    let (R1, ok1) ← semRefinement Γ r1
    let (R2, ok2) ← semRefinement Γ r2
    let comps ← semRefinements maps
    let σ ← refSetMor R1.g2 R2.g1 (comps.map (·.1))
    let σ' := (R1.σ.compose σ).compose R2.σ
    let real := fun F1 F3 => ∃ F2, R2.real F2 F3 ∧ ∃ F', σ.Restricts F2 F' ∧ R1.real F1 F'
    pure (⟨R1.g1, R2.g2, σ', real⟩, ok1 ∧ ok2 ∧ (∀ c ∈ comps, c.2) ∧
      ∀ F2 F3, R2.real F2 F3 → ∃ F1 F', σ.Restricts F2 F' ∧ R1.real F1 F')
where
  semRefinements : List Refinement → Option (List (RefSem H × Prop))
    | [] => some []
    | r :: rs => do
      let x ← semRefinement Γ r
      let xs ← semRefinements rs
      pure (x :: xs)

/-- 10.3.4.3 semantics of refinement definitions: `Γ' = Γ[d.interpretationName ↦ sem(Γ, d.refinement)]`. -/
def semRefDef (Γ : GEnv H) (name : IRI) (r : Refinement) : Option (GEnv H × Prop) := do
  let n ← Γ.resolve name
  let (R, ok) ← semRefinement P Γ r
  pure (Γ.set n (.refinement R), ok)

/-- 10.3.4.5 / 10.3.4.9 `Shape(G1) = Shape(G2)`: "its shape Shape(G) is a graph with same nodes
    and edges as G but with no labels of nodes". Nodes are identified by their names, so the two
    shapes are equal when they have the same node names and the same edges (as sets). -/
def Graph.sameShape (G1 G2 : Graph H) : Bool :=
  G1.names.all G2.names.contains && G2.names.all G1.names.contains &&
    G1.edgeNames.all G2.edgeNames.contains && G2.edgeNames.all G1.edgeNames.contains

/-- 10.3.4.9 semantics of entailment types (as an OMS graph with a theorem link). -/
def semEntailmentType (Γ : GEnv H) : EntailmentType → Option (Graph H × Prop)
  | .omsOms prem concl => do
    let r1 ← semOMS P Γ prem
    let r2 ← semOMS P Γ concl
    let L1 : NodeLabel H := ⟨(omsName Γ prem).getD r1.node.name, none, r1.sem⟩
    let L2 : NodeLabel H := ⟨(omsName Γ concl).getD r2.node.name, none, r2.sem⟩
    if h : L1.sem.sp = L2.sem.sp then
      let e : Edge H := ⟨L2, L1, .theorem_, none, .co ((CoMor.idm L1.sem.sp).castSrc h)⟩
      pure (⟨[L1, L2], [e]⟩, r1.ok ∧ r2.ok ∧ ∀ M, L1.sem.real M → L2.sem.real (castReal h M))
    else none
  | .networkOms nm n concl => do
    let G' ← semNetwork Γ n
    let nn ← Γ.resolve nm
    let Np ← G'.node? nn
    let r ← semOMS P Γ concl
    let Lc : NodeLabel H := ⟨(omsName Γ concl).getD r.node.name, none, r.sem⟩
    if h : Np.sem.sp = Lc.sem.sp then
      let e : Edge H := ⟨Lc, Np, .theorem_, none, .co ((CoMor.idm Np.sem.sp).castSrc h)⟩
      pure (G'.addEdge e, r.ok ∧ ∀ F, G'.Compatible F → Lc.sem.real (castReal h (F Np)))
    else none
  | .networkNetwork n1 n2 => do
    let G1 ← semNetwork Γ n1
    let G2 ← semNetwork Γ n2
    if G1.sameShape G2 then
      let pairs := G1.nodes.filterMap fun a => (G2.node? a.name).map fun b => (a, b)
      let links : List (Option (Edge H × Prop)) := pairs.map fun (a, b) =>
        if h : a.sem.sp = b.sem.sp then
          some (⟨a, b, .theorem_, none, .co ((CoMor.idm b.sem.sp).castSrc h.symm)⟩,
            ∀ F1, G1.Compatible F1 → ∃ F2, G2.Compatible F2 ∧ castReal h (F1 a) = F2 b)
        else none
      let ls ← links.mapM id
      pure (⟨(G1.union G2).nodes, (G1.union G2).edges ++ ls.map (·.1)⟩, ∀ x ∈ ls, x.2)
    else none

/-- 10.3.4.8 semantics of entailment definitions. -/
def semEntailDef (Γ : GEnv H) (name : IRI) (t : EntailmentType) : Option (GEnv H × Prop) := do
  let n ← Γ.resolve name
  let (G, ok) ← semEntailmentType P Γ t
  pure (Γ.set n (.network G), ok)

/-- 10.3.4.11 the condition of an OMS equivalence for one side: "for each realization
    Mi ∈ Real(Oi) there exists a unique realization M ∈ M such that M|Sig(Oi) = Mi". -/
def UniqueExt {I : Institution} (X : Inclusive I) {S S3 : I.Sig} (h : X.incl S S3)
    (R3 : I.Real S3 → Prop) (R : I.Real S → Prop) : Prop :=
  ∀ Mi, R Mi → ∃ M, (R3 M ∧ I.reduct (X.inclMor h) M = Mi) ∧
    ∀ M', R3 M' ∧ I.reduct (X.inclMor h) M' = Mi → M' = M

/-- 10.3.4.11 semantics of OMS equivalences: the mediating OMS `O3` in the local environment
    `(I, Sig(O1) ∪ Sig(O2), Real_I(Sig(O1) ∪ Sig(O2)), ∅)`, the graph `N1 → N3 ← N2` of inclusions,
    and the condition "for each i = 1, 2 and each realization Mi ∈ Real(Oi) there exists a unique
    realization M ∈ M such that M|Sig(Oi) = Mi". A missing `O3` is read as the empty extension. -/
def semOMSEquiv (Γ : GEnv H) (o1 o2 : OMS) (o3 : Option OMS) :
    Option (Graph H × NodeLabel H × NodeLabel H × Prop) := do
  let r1 ← semOMS P Γ o1
  let r2 ← semOMS P Γ o2
  let l := r1.sem.sp.logic
  let x1 := r1.sem.toL
  let x2 ← r2.sem.inLogic l
  let X := H.incl l
  let U := X.union x1.sig x2.sig
  let L : LSem H l := ⟨U, fun _ => True, some fun _ => False⟩
  let (x3, ok3, nm3) ← (match o3 with
    | none => some (L, True, "_:mediating")
    | some (.extending e) => do
      let r3 ← semExtendingL P Γ L e
      let x3 ← r3.sem.inLogic l
      pure (x3, r3.ok, r3.node.name)
    | some _ => none : Option (LSem H l × Prop × String))
  if h1 : X.incl x1.sig x3.sig then
    if h2 : X.incl x2.sig x3.sig then
      let N1 : NodeLabel H := ⟨(omsName Γ o1).getD r1.node.name, none, x1.toOMS⟩
      let N2 : NodeLabel H := ⟨(omsName Γ o2).getD r2.node.name, none, x2.toOMS⟩
      let N3 : NodeLabel H := ⟨nm3, none, x3.toOMS⟩
      let G : Graph H := ⟨[N1, N2, N3],
        [⟨N1, N3, .import_, none, .co (CoMor.ofIncl h1)⟩, ⟨N2, N3, .import_, none, .co (CoMor.ofIncl h2)⟩]⟩
      pure (G, N1, N2, r1.ok ∧ r2.ok ∧ ok3 ∧ UniqueExt X h1 x3.real x1.real ∧
        UniqueExt X h2 x3.real x2.real)
    else none
  else none

/-- 10.3.4.12 semantics of network equivalences: `G1`, `G2` subgraphs of `G3` and unique
    compatible extension of every compatible family. A missing mediating network is read as the
    union of the two networks. -/
def semNetEquiv (Γ : GEnv H) (n1 n2 : Network) (n3 : Option Network) :
    Option (Graph H × Graph H × Graph H × Prop) := do
  let G1 ← semNetwork Γ n1
  let G2 ← semNetwork Γ n2
  let G3 ← match n3 with
    | some n => semNetwork Γ n
    | none => some (G1.union G2)
  if (G1.names.all fun x => G3.names.contains x) && (G2.names.all fun x => G3.names.contains x) then
    let uniq := fun (Gi : Graph H) => ∀ Fi, Gi.Compatible Fi → ∃ F, (G3.Compatible F ∧ Gi.AgreeOn F Fi) ∧
      ∀ F', G3.Compatible F' ∧ Gi.AgreeOn F' Fi → G3.AgreeOn F' F
    pure (G1, G2, G3, uniq G1 ∧ uniq G2)
  else none

/-- 10.3.4.10 semantics of equivalence definitions. -/
def semEquivDef (Γ : GEnv H) (name : IRI) : EquivalenceType → Option (GEnv H × Prop)
  | .oms o1 o2 o3 => do
    let n ← Γ.resolve name
    let (G, N1, N2, ok) ← semOMSEquiv P Γ o1 o2 o3
    pure (Γ.set n (.mapping G N1 N2), ok)
  | .network n1 n2 n3 => do
    let n ← Γ.resolve name
    let (G1, G2, G3, ok) ← semNetEquiv Γ n1 n2 n3
    pure (Γ.set n (.netEquiv G1 G2 G3), ok)

/-- 10.3.4.13 the signature conditions of a conservative extension definition, as printed:
    `Σ ⊆ Sig(O2) ⊆ Sig(O1)`, together with `ι : N1 → N2` being an inclusion (`Sig(O1) ⊆ Sig(O2)`). -/
def ConsExtSigCond {I : Institution} (X : Inclusive I) (S S1 S2 : I.Sig) : Prop :=
  X.incl S S2 ∧ X.incl S2 S1 ∧ X.incl S1 S2

instance ConsExtSigCond.instDec {I : Institution} (X : Inclusive I) (S S1 S2 : I.Sig) :
    Decidable (ConsExtSigCond X S S1 S2) := by
  unfold ConsExtSigCond; exact instDecidableAnd

/-- As printed, a conservative extension definition can only be defined when the module and the
    whole OMS have the same signature. -/
theorem consExt_same_sig {I : Institution} (X : Inclusive I) (S S1 S2 : I.Sig)
    (h : ConsExtSigCond X S S1 S2) : S1 = S2 :=
  X.incl_antisymm h.2.2 h.2.1

/-- 10.3.4.13 semantics of conservative extension definitions, literally: `O1 = module`,
    `O2 = whole`, `Σ = sem(Γ, d.interfaceSignature)` (resolved in `Sig(O2)`),
    `Γ' = Γ[d.moduleName ↦ (G, ι, N2, N1)]`, `G = N1 -ι-> N2`, when `Σ ⊆ Sig(O2) ⊆ Sig(O1)` and,
    for `c = model-conservative`, each `M ∈ Real(O2)` has `M' ∈ Real(O1)` with `M'|Σ = M|Σ`; for
    `c = consequence-conservative`, `O1 |= φ` implies `O2 |= φ` for `φ ∈ Sen(Σ)`. -/
def semConsExtDef (Γ : GEnv H) (d : ConsExtDefinition) : Option (GEnv H × Prop) := do
  let n ← Γ.resolve d.name
  let r1 ← semOMS P Γ d.module
  let r2 ← semOMS P Γ d.whole
  let l := r1.sem.sp.logic
  let x1 := r1.sem.toL
  let x2 ← r2.sem.inLogic l
  let X := H.incl l
  let S ← semSymbolSet P Γ l x2.sig d.iface
  if hc : ConsExtSigCond X S x1.sig x2.sig then
    let hS1 := X.incl_trans hc.1 hc.2.1
    let N1 : NodeLabel H := ⟨(omsName Γ d.module).getD r1.node.name, none, x1.toOMS⟩
    let N2 : NodeLabel H := ⟨(omsName Γ d.whole).getD r2.node.name, none, x2.toOMS⟩
    let G : Graph H := ⟨[N1, N2], [⟨N1, N2, .import_, none, .co (CoMor.ofIncl hc.2.2)⟩]⟩
    let I := H.inst l
    let cond : Prop := match d.cs with
      | some .modelConservative => ∀ M, x2.real M → ∃ M', x1.real M' ∧
          I.reduct (X.inclMor hS1) M' = I.reduct (X.inclMor hc.1) M
      | some .consequenceConservative => ∀ φ : I.Sen S,
          Institution.classEntails x1.real (I.senMap (X.inclMor hS1) φ) →
          Institution.classEntails x2.real (I.senMap (X.inclMor hc.1) φ)
      | _ => True
    pure (Γ.set n (.mapping G N2 N1), r1.ok ∧ r2.ok ∧ cond)
  else none

/-! ## Alignments -/

/-- 10.3.4.18 semantics of correspondences, with the defaults `(defaultConf, defaultRel)`:
    `(clist, cvalues)`. For a single correspondence, as printed, `sym1` is the generalized term
    resolved in `Σ1` and `sym2` the symbol resolved in `Σ2`. -/
def semCorr (Γ : GEnv H) (l : H.Logic) (S1 S2 : (H.inst l).Sig) (dc : Confidence) (dr : Relation) :
    Correspondence → Option (List (Relation × (H.incl l).Sym × (H.incl l).Sym) × Bool)
  | .default_ => some ((P.sameName l S1 S2).map fun (a, b) => (dr, a, b), !dc.isOne)
  | .single sym rel conf term _ => do
    let c := conf.getD dc
    let r := rel.getD dr
    let s1 ← semSymbol P Γ l S1 term
    let s2 ← semSymbol P Γ l S2 sym
    pure ([(r, s1, s2)], !c.isOne)
  | .block rel conf cs => do
    let r := rel.getD dr
    let c := conf.getD dc
    let xs ← semCorrList Γ l S1 S2 c r cs
    pure (xs.flatMap (·.1), xs.any (·.2))
where
  semCorrList (Γ : GEnv H) (l : H.Logic) (S1 S2 : (H.inst l).Sig) (dc : Confidence) (dr : Relation) :
      List Correspondence → Option (List (List (Relation × (H.incl l).Sym × (H.incl l).Sym) × Bool))
    | [] => some []
    | c :: cs => do
      let x ← semCorr Γ l S1 S2 dc dr c
      let xs ← semCorrList Γ l S1 S2 dc dr cs
      pure (x :: xs)

/-- 10.3.4.16 cardinality restrictions on the map of symbols `smap` of an alignment:
    '?' injective, '+' total, '1' injective and total, '*' none (for the second component, of
    `smap⁻¹`). -/
def cardOK {α : Type} (syms : α → Prop) (smap : List (α × α)) (proj inv : α × α → α) :
    AlignmentCardinality → Prop
  | .opt => ∀ p ∈ smap, ∀ q ∈ smap, inv p = inv q → proj p = proj q
  | .plus => ∀ s, syms s → ∃ p ∈ smap, proj p = s
  | .one => (∀ p ∈ smap, ∀ q ∈ smap, inv p = inv q → proj p = proj q) ∧
            ∀ s, syms s → ∃ p ∈ smap, proj p = s
  | .star => True

/-- 10.3.4.18 `sem(Γ, L1, L2, AlignmentSemantics)`: unchanged for single-domain, otherwise the
    relativized theories (`relativize_I`), named `'relativized' ++ aName`. -/
def relLabel (aSem : AlignmentSemantics) (L : NodeLabel H) : Option (NodeLabel H) :=
  match aSem with
  | .singleDomain => some L
  | _ => do
    let Δ ← L.sem.th
    let T := P.relativize L.sem.sp.logic ⟨L.sem.sp.sig, Δ⟩
    pure ⟨"relativized" ++ L.name, none, OMSSem.ofTheory ⟨L.sem.sp.logic, T.sig⟩ T.ax⟩

/-- 10.3.4.14-17 semantics of alignment definitions: alignment type, relativization, the
    correspondences with defaults `(1, equivalent)`, `theoryOfCorrespondences`, the
    confidence and cardinality conditions, and the W-shaped graph `L1 ← Ls → LB ← Lt → L2`.
    Both OMS are required to be in the current logic (`theoryOfCorrespondences_{Γ.logic}`). -/
def semAlignDef (Γ : GEnv H) (d : AlignmentDefinition) : Option (GEnv H × Prop) := do
  let name ← Γ.resolve d.name
  let r1 ← semOMS P Γ d.source
  let r2 ← semOMS P r1.env d.target
  let Γ' := r2.env
  let aSem := d.semantics.getD .singleDomain
  let (c1, c2) := d.card.getD (.one, .one)
  let L1 ← relLabel P aSem r1.srcNode
  let L2 ← relLabel P aSem r2.srcNode
  let l := Γ.logic
  let x1 ← L1.sem.inLogic l
  let x2 ← L2.sem.inLogic l
  let res ← semCorr.semCorrList P Γ l x1.sig x2.sig Confidence.one (.std .equivalent) d.correspondences
  let clist := res.flatMap (·.1)
  let cvalues := res.any (·.2)
  if cvalues then none else do
  let smap := clist.map fun (_, a, b) => (a, b)
  let T ← P.theoryOfCorrespondences l aSem x1.sig x2.sig clist
  let X := H.incl l
  let Ls : NodeLabel H := ⟨name ++ "_source", none, ⟨⟨l, T.sigS⟩, fun _ => True, some fun _ => False⟩⟩
  let Lt : NodeLabel H := ⟨name ++ "_target", none, ⟨⟨l, T.sigT⟩, fun _ => True, some fun _ => False⟩⟩
  let LB : NodeLabel H := ⟨name ++ "_bridge", none, OMSSem.ofTheory ⟨l, T.sig⟩ T.ax⟩
  let N1 : NodeLabel H := ⟨L1.name, none, x1.toOMS⟩
  let N2 : NodeLabel H := ⟨L2.name, none, x2.toOMS⟩
  let G : Graph H := ⟨[N1, Ls, LB, Lt, N2],
    [⟨Ls, N1, .import_, none, .co (CoMor.ofIncl T.inclS)⟩,
     ⟨Ls, LB, .import_, none, .co ⟨Comorphism.id _, T.φs⟩⟩,
     ⟨Lt, LB, .import_, none, .co ⟨Comorphism.id _, T.φt⟩⟩,
     ⟨Lt, N2, .import_, none, .co (CoMor.ofIncl T.inclT)⟩]⟩
  pure (Γ'.set name (.mapping G N1 N2), r1.ok ∧ r2.ok ∧
    cardOK (X.syms x1.sig) smap Prod.fst Prod.snd c1 ∧
    cardOK (X.syms x2.sig) smap Prod.snd Prod.fst c2)

/-- 10.3.4.1 semantics of mapping definitions. -/
def semMapDef (Γ : GEnv H) : MappingDefinition → Option (GEnv H × Prop)
  | .interpretation d => semInterpDef P Γ d
  | .refinement _ n r => semRefDef P Γ n r
  | .entailment n t => semEntailDef P Γ n t
  | .equivalence n t => semEquivDef P Γ n t
  | .consExt d => semConsExtDef P Γ d
  | .alignment d => semAlignDef P Γ d

end

end Owl2Verify.SemWeb.Full.Dol
