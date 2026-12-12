import Owl2Verify.SemWeb.Full.Dol.SemNet
/-!
  Owl2Verify.SemWeb.Full.Dol.SemOMS

  DOL 1.0, clause 10.3.3 "Semantics of OMS": basic OMS (10.3.3.1, in a local environment
  10.3.3.2), closable OMS / OMS references (10.3.3.3, 10.3.3.4, 10.3.3.21), extending OMS and
  relative closures (10.3.3.5, 10.3.3.6), every alternative of OMS (10.3.3.7: closure,
  translation, reduction, extraction, approximation, filtering, union, extension, qualified OMS,
  combination), circumscription symbols (10.3.3.8-9), translations (10.3.3.10), reductions
  (10.3.3.12), extractions (10.3.3.15), approximations (10.3.3.16), filtering (10.3.3.17),
  extensions (10.3.3.18), OMS definitions (10.3.3.20).

  The semantics is a partial function: `none` where a rule is undefined for a computable
  reason (a lookup fails, two logics differ, a signature inclusion does not hold), and a
  proposition `ok` collecting the definedness conditions that are statements about classes of
  realizations ("the semantics is only defined if ..."). `sem(Γ, O)` is defined iff the result
  is `some r` with `r.ok`.
-/

namespace Owl2Verify.SemWeb.Full.Dol

variable {H : HetLogicEnv}

/-- The result `(Γ', (I, Σ, M, ∆))` of the semantics of an OMS, with the node added for it to
    `Γ'.imports` (needed by the rules that draw "an edge from the node of O.oms") and the
    definedness conditions. -/
structure OmsRes (H : HetLogicEnv) where
  env : GEnv H
  sem : OMSSem H
  node : NodeLabel H
  ok : Prop

/-- The node of the OMS, labelled with its semantics. -/
def OmsRes.srcNode (r : OmsRes H) : NodeLabel H := { r.node with sem := r.sem }

/-- A fresh node name. -/
def GEnv.freshName (Γ : GEnv H) : String := "_:oms" ++ toString Γ.counter
/-- Consume the fresh node name. -/
def GEnv.bump (Γ : GEnv H) : GEnv H := { Γ with counter := Γ.counter + 1 }

/-- 10.3.3.5-6: selection of the minimal / maximal / initial / terminal realizations of a class. -/
def closureSel {I : Institution} {S : I.Sig} (t : ClosureType) (C : I.Real S → Prop)
    (M : I.Real S) : Prop :=
  match t with
  | .minimize => Institution.IsMinimal C M
  | .maximize => Institution.IsMaximal C M
  | .free => Institution.IsInitial C M
  | .cofree => Institution.IsTerminal C M

/-- 10.3.3.18 (also used for `and` with a strength, 10.3.3.7) the definedness conditions of an
    extension along `m` of the class `C1` by the class `C2`: model-conservative or implied (each
    realization of `C1` is a reduct of one of `C2`; for implied also `Σ = Σ'`),
    consequence-conservative, definitional (unique expansion). The other strengths impose no
    condition in 10.3.3.18. -/
def consOK {a b : SigP H} (cs : Option ConservativityStrength) (m : CoMor a b)
    (C1 : RealP a → Prop) (C2 : RealP b → Prop) : Prop :=
  match cs with
  | some .modelConservative => ∀ M1, C1 M1 → ∃ M2, C2 M2 ∧ m.reduce M2 = M1
  | some .implied => (∀ M1, C1 M1 → ∃ M2, C2 M2 ∧ m.reduce M2 = M1) ∧ a = b
  | some .consequenceConservative => ∀ φ : SenP a,
      (∀ M2, C2 M2 → (H.inst b.logic).sat M2 (m.senTrans φ)) → ∀ M1, C1 M1 → (H.inst a.logic).sat M1 φ
  | some .definitional => ∀ M1, C1 M1 → ∃ M2, (C2 M2 ∧ m.reduce M2 = M1) ∧
      ∀ N, C2 N ∧ m.reduce N = M1 → N = M2
  | _ => True

section
variable (P : HetParams H)

/-- 10.3.3.1 semantics of a basic OMS: `(Σ', ∆') = semBasic(Γ.lang,Γ.logic,Γ.ser)(O)` (from the
    trivial signature), `M' = {M ∈ Real(Σ') | M |= ∆'}`, and a new node in `Γ.imports`. -/
def semBasicG (Γ : GEnv H) (b : BasicOMS) : Option (OmsRes H) := do
  let l := Γ.logic
  let r ← P.semBasic Γ.lang l Γ.ser (H.incl l).empty b
  let s : OMSSem H := OMSSem.ofTheory ⟨l, r.sig⟩ r.ax
  let N : NodeLabel H := ⟨Γ.freshName, none, s⟩
  pure ⟨Γ.bump.addImportNode N, s, N, True⟩

/-- 10.3.3.2 semantics of a basic OMS in a local environment `(I, Σ, M, ∆)`, "defined only if
    Γ.logic = I": `(Σ', ∆') = semBasic(...)(Σ, O)`, `M' = {M ∈ Real(Σ') | M|Σ ∈ M, M |= ∆'}`
    (the printed `{M ∈ M | M |= ∆'}` mixes Σ- and Σ'-realizations). -/
def semBasicL (Γ : GEnv H) {l : H.Logic} (L : LSem H l) (b : BasicOMS) : Option (OmsRes H) :=
  if Γ.logic = l then do
    let r ← P.semBasic Γ.lang l Γ.ser L.sig b
    let s : OMSSem H := ⟨⟨l, r.sig⟩,
      fun M => L.real ((H.inst l).reduct ((H.incl l).inclMor r.sub) M) ∧
        classOf ⟨l, r.sig⟩ r.ax M, some r.ax⟩
    let N : NodeLabel H := ⟨Γ.freshName, none, s⟩
    pure ⟨Γ.bump.addImportNode N, s, N, True⟩
  else none

/-- 10.3.3.3 semantics of an OMS reference: the value of `Γ(locId)`,
    `locId = postfixLogicIRI(O.omsRef, name(Γ.logic))`; a new node named `O.importName` (or
    `locId`) and an edge from the node `locId`, labelled with the identity. -/
def semRefG (Γ : GEnv H) (ref : IRI) (imp : Option IRI) : Option (OmsRes H) := do
  let iri ← Γ.resolve ref
  let locId := postfixLogicIRI iri (H.logicName Γ.logic)
  let s ← match Γ.get? locId with
    | some (.oms s) => some s
    | _ => none
  let impName ← match imp with
    | some i => (Γ.resolve i).map some
    | none => some none
  let N : NodeLabel H := ⟨impName.getD locId, none, s⟩
  let src : NodeLabel H := ⟨locId, none, s⟩
  let e : Edge H := ⟨src, N, .import_, impName, .co (CoMor.idm s.sp)⟩
  pure ⟨Γ.addImportEdge e, s, N, True⟩

/-- 10.3.3.4 semantics of an OMS reference in a local environment, "defined only if
    Inst(Γ(locId)) = I": `Σ' = Sig(Γ(locId)) ∪ Σ`, `M' = {M | M|Σ ∈ M, M|Sig(Γ(locId)) ∈
    Real(Γ(locId))}`, `∆' = ι(Th(Γ(locId))) ∪ ι(∆)`. The edge from `locId` is labelled with the
    inclusion of `Sig(Γ(locId))` in `Σ'` (the printed "inclusion of Σ in Σ'" does not have the
    source node's signature as domain). -/
def semRefL (Γ : GEnv H) {l : H.Logic} (L : LSem H l) (ref : IRI) (imp : Option IRI) :
    Option (OmsRes H) := do
  let iri ← Γ.resolve ref
  let locId := postfixLogicIRI iri (H.logicName Γ.logic)
  let s ← match Γ.get? locId with
    | some (.oms s) => some s
    | _ => none
  let R ← s.inLogic l
  let impName ← match imp with
    | some i => (Γ.resolve i).map some
    | none => some none
  let X := H.incl l
  let S' := X.union R.sig L.sig
  let h1 := X.union_ub1 R.sig L.sig
  let h2 := X.union_ub2 R.sig L.sig
  let th : Option ((H.inst l).Sen S' → Prop) := match R.th, L.th with
    | some a, some b => some fun ψ =>
        Institution.img (X.inclMor h1) a ψ ∨ Institution.img (X.inclMor h2) b ψ
    | _, _ => none
  let so : OMSSem H := ⟨⟨l, S'⟩, fun M =>
      L.real ((H.inst l).reduct (X.inclMor h2) M) ∧ R.real ((H.inst l).reduct (X.inclMor h1) M),
    th⟩
  let N : NodeLabel H := ⟨impName.getD Γ.freshName, none, so⟩
  let src : NodeLabel H := ⟨locId, none, R.toOMS⟩
  let e : Edge H := ⟨src, N, .import_, impName, .co (CoMor.ofIncl h1)⟩
  pure ⟨Γ.bump.addImportEdge e, so, N, True⟩

/-- 10.3.3.3 semantics of closable OMS. -/
def semClosableG (Γ : GEnv H) : ClosableOMS → Option (OmsRes H)
  | .basic b => semBasicG P Γ b
  | .ref r i => semRefG Γ r i

/-- 10.3.3.4 semantics of closable OMS in a local environment. -/
def semClosableL (Γ : GEnv H) {l : H.Logic} (L : LSem H l) : ClosableOMS → Option (OmsRes H)
  | .basic b => semBasicL P Γ L b
  | .ref r i => semRefL Γ L r i

/-- 10.3.3.5 semantics of `ExtendingOMS`: for a `RelativeClosureOMS`, the minimal / maximal /
    initial / terminal realizations of `Real(O')`, `∆ = ⊥`, a new node and an identity edge. -/
def semExtendingG (Γ : GEnv H) : ExtendingOMS → Option (OmsRes H)
  | .closable c => semClosableG P Γ c
  | .relClosure t c => do
    let r ← semClosableG P Γ c
    let so : OMSSem H := ⟨r.sem.sp, closureSel t r.sem.real, none⟩
    let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
    let e : Edge H := ⟨r.srcNode, N, .import_, none, .co (CoMor.idm r.sem.sp)⟩
    pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩

/-- 10.3.3.6 semantics of `ExtendingOMS` in a local environment: minimization etc. among the
    realizations "with the same interpretation for the local environment"
    (`M'' = {M ∈ M' | M minimal in {M' ∈ M' | M'|Σ = M|Σ}}`), `∆'' = ⊥`. -/
def semExtendingL (Γ : GEnv H) {l : H.Logic} (L : LSem H l) : ExtendingOMS → Option (OmsRes H)
  | .closable c => semClosableL P Γ L c
  | .relClosure t c => do
    let r ← semClosableL P Γ L c
    let x ← r.sem.inLogic l
    let X := H.incl l
    if h : X.incl L.sig x.sig then
      let red := fun M => (H.inst l).reduct (X.inclMor h) M
      let so : OMSSem H := ⟨⟨l, x.sig⟩,
        fun M => closureSel t (fun M' => x.real M' ∧ red M' = red M) M, none⟩
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨⟨r.node.name, none, x.toOMS⟩, N, .import_, none,
        .co (CoMor.idm ⟨l, x.sig⟩)⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none

/-- The theory of a combination: `∆' = ∪_{i ∈ |G|} µi(Th(Oi))` (undefined if some `Th(Oi)` is). -/
def colimTh (c : ColimitRes H) : Option (SenP c.sp → Prop) :=
  c.μ.foldr (fun x acc => match x.1.sem.th, acc with
    | some Δ, some A => some fun ψ => (∃ δ, Δ δ ∧ x.2.senTrans δ = ψ) ∨ A ψ
    | _, _ => none) (some fun _ => False)

/-- 10.3.3.7 semantics of OMS (and the auxiliary rules 10.3.3.8-10.3.3.19). -/
def semOMS (Γ : GEnv H) : OMS → Option (OmsRes H)
  | .extending e => semExtendingG P Γ e
  | .closure o t circ vars => do
    -- ClosureOMS: Σclosure, Σvar, Σfixed = Σ \ (Σclosure ∪ Σvar)
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let S := s.sp.sig
    let X := H.incl l
    let Sc ← semSymbolSet P r.env l S circ
    let Sv ← semSymbolSet P r.env l S vars
    let Sf := X.diff S (X.union Sc Sv)
    let U := X.union Sc Sf
    if h1 : X.incl U S then
      let h2 := X.union_ub2 Sc Sf
      let red := fun M => (H.inst l).reduct (X.inclMor h1) M
      let fx := fun N => (H.inst l).reduct (X.inclMor h2) N
      let so : OMSSem H := ⟨s.sp, fun M => s.real M ∧
        closureSel t (fun N => (∃ M', s.real M' ∧ red M' = N) ∧ fx N = fx (red M)) (red M), none⟩
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨r.srcNode, N, .import_, none, .co (CoMor.idm s.sp)⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none
  | .translation o trans smap => do
    -- TranslationOMS with 10.3.3.10: ρ = sem(languageTranslation), σ = sem(Φ(Σ), symbolMap)
    let r ← semOMS Γ o
    let s := r.sem
    let ⟨J, ρ⟩ ← semLangTransSeq Γ s.sp.logic trans
    let SΦ := ρ.Φ s.sp.sig
    let ⟨S', σ⟩ ← (if smap.isEmpty then some ⟨SΦ, (H.inst J).idM SΦ⟩ else do
        let pairs ← semSymbolMapItems P Γ J SΦ (P.symByName J) smap
        P.makeMorphism J SΦ pairs : Option (Σ S' : (H.inst J).Sig, (H.inst J).Mor SΦ S'))
    let m : CoMor s.sp ⟨J, S'⟩ := ⟨ρ, σ⟩
    let so : OMSSem H := ⟨⟨J, S'⟩, fun M => s.real (m.reduce M),
      s.th.map fun Δ ψ => ∃ δ, Δ δ ∧ m.senTrans δ = ψ⟩
    let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
    let e : Edge H := ⟨r.srcNode, N, .import_, none, .co m⟩
    pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
  | .reduction o .keep _ syms => do
    -- 10.3.3.12, removalKind = keep: ρ the identity, σ the inclusion of sem(Σ, symbolList)
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let S' ← semSymbolSet P Γ l s.sp.sig syms
    if h : (H.incl l).incl S' s.sp.sig then
      let m : CoMor ⟨l, S'⟩ ⟨l, s.sp.sig⟩ := CoMor.ofIncl h
      let so : OMSSem H := ⟨⟨l, S'⟩, fun N => ∃ M, s.real M ∧ m.reduce M = N, none⟩
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨N, r.srcNode, .import_, none, .co m⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none
  | .reduction o .remove trans syms => do
    -- 10.3.3.12, removalKind = remove (hide): ρ the logic reduction, σ = ι : Σ' → Φ(Σ) where
    -- Σ' = sem(Φ(Σ), O.reduction.symbolList) as printed; M = {βΣ(M)|σ | M ∈ Real(O.oms)}
    let r ← semOMS Γ o
    let s := r.sem
    let ⟨J, ρ⟩ ← semLogicRedSeq Γ s.sp.logic trans
    let SΦ := ρ.Φ s.sp.sig
    let S' ← if syms.isEmpty then some SΦ else semSymbolSet P Γ J SΦ syms
    if h : (H.incl J).incl S' SΦ then
      let σ := (H.incl J).inclMor h
      let so : OMSSem H := ⟨⟨J, S'⟩,
        fun N => ∃ M, s.real M ∧ (H.inst J).reduct σ (ρ.β s.sp.sig M) = N, none⟩
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨N, r.srcNode, .import_, none, .mo ρ σ⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none
  | .extraction o k iface => do
    -- ExtractionOMS with 10.3.3.15: the smallest depleting Σ''-module of (Sig, Th)
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let Δ ← s.th
    let S'' ← semInterface P Γ l s.sp.sig k iface
    let ⟨S', Δ'⟩ ← P.depletingModule l s.sp.sig Δ S''
    if h : (H.incl l).incl S' s.sp.sig then
      let so : OMSSem H := OMSSem.ofTheory ⟨l, S'⟩ Δ'
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨N, r.srcNode, .import_, none,
        .co (CoMor.ofIncl h : CoMor ⟨l, S'⟩ ⟨l, s.sp.sig⟩)⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none
  | .approximation o k iface lg => do
    -- ApproximationOMS with 10.3.3.16: ρ the default projection to the logic (or the
    -- identity), Σ the interface signature; ∆ = α⁻¹(Th(O.oms)•) over Φ(Σ)
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let ⟨J, ρ⟩ ← (match lg with
      | none => some ⟨l, InstMorphism.id _⟩
      | some li => do
        let l' ← Γ.logicOf li
        let p ← H.defaultProj l l'
        pure ⟨l', p⟩ : Option (MorphFrom H l))
    let Si ← match iface with
      | none => some s.sp.sig
      | some is => semInterface P Γ l s.sp.sig k is
    if h : (H.incl l).incl Si s.sp.sig then
      let ιΦ := ρ.Φm ((H.incl l).inclMor h)
      let Δ : (H.inst J).Sen (ρ.Φ Si) → Prop := fun φ =>
        Institution.classEntails s.real (ρ.α s.sp.sig ((H.inst J).senMap ιΦ φ))
      let so : OMSSem H := OMSSem.ofTheory ⟨J, ρ.Φ Si⟩ Δ
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨N, r.srcNode, .import_, none, .mo ρ ιΦ⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
    else none
  | .filtering o k arg => do
    -- FilteringOMS with 10.3.3.17
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let X := H.incl l
    let Δ ← s.th
    let ⟨S', Δ'⟩ ← (match arg with
      | .basic b => do
        let rb ← semBasicL P r.env s.toL b
        let x ← rb.sem.inLogic l
        let Δ' ← x.th
        pure ⟨x.sig, Δ'⟩
      | .syms is => do
        let S' ← semSymbolSet P Γ l s.sp.sig is
        pure ⟨S', fun _ => False⟩ : Option (Σ S' : (H.inst l).Sig, (H.inst l).Sen S' → Prop))
    match k with
    | .keep =>
      -- Σ'' the smallest signature with Σ' ⊆ Σ'' and ∆' ⊆ Sen(Σ''), i.e. Σ'' = Σ'
      if h : X.incl S' s.sp.sig then
        let Δ'' : (H.inst l).Sen S' → Prop := fun ψ => Δ ((H.inst l).senMap (X.inclMor h) ψ) ∨ Δ' ψ
        let so : OMSSem H := OMSSem.ofTheory ⟨l, S'⟩ Δ''
        let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
        let e : Edge H := ⟨N, r.srcNode, .import_, none,
          .co (CoMor.ofIncl h : CoMor ⟨l, S'⟩ ⟨l, s.sp.sig⟩)⟩
        pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
      else none
    | .remove =>
      -- Σ'' = Σ \ Σ', ∆'' = (∆ ∩ Sen(Σ'')) \ ∆'
      let S'' := X.diff s.sp.sig S'
      let h := X.diff_sub s.sp.sig S'
      let hu1 := X.incl_trans h (X.union_ub1 s.sp.sig S')
      let hu2 := X.union_ub2 s.sp.sig S'
      let Δ'' : (H.inst l).Sen S'' → Prop := fun ψ =>
        Δ ((H.inst l).senMap (X.inclMor h) ψ) ∧
        ¬ ∃ δ, Δ' δ ∧ (H.inst l).senMap (X.inclMor hu2) δ = (H.inst l).senMap (X.inclMor hu1) ψ
      let so : OMSSem H := OMSSem.ofTheory ⟨l, S''⟩ Δ''
      let N : NodeLabel H := ⟨r.env.freshName, none, so⟩
      let e : Edge H := ⟨N, r.srcNode, .import_, none,
        .co (CoMor.ofIncl h : CoMor ⟨l, S''⟩ ⟨l, s.sp.sig⟩)⟩
      pure ⟨r.env.bump.addImportEdge e, so, N, r.ok⟩
  | .union o1 cs o2 => do
    -- UnionOMS: Inst(O1) ∪ Inst(O2) = (I, ρ1, ρ2), Σ' = Φ1(Sig(O1)) ∪ Φ2(Sig(O2))
    let r1 ← semOMS Γ o1
    let r2 ← semOMS r1.env o2
    let s1 := r1.sem
    let s2 := r2.sem
    let ⟨I, ρ1, ρ2⟩ ← H.instUnion s1.sp.logic s2.sp.logic
    let X := H.incl I
    let A := ρ1.Φ s1.sp.sig
    let B := ρ2.Φ s2.sp.sig
    let m1 : CoMor s1.sp ⟨I, X.union A B⟩ := ⟨ρ1, X.inclMor (X.union_ub1 A B)⟩
    let m2 : CoMor s2.sp ⟨I, X.union A B⟩ := ⟨ρ2, X.inclMor (X.union_ub2 A B)⟩
    let th : Option ((H.inst I).Sen (X.union A B) → Prop) := match s1.th, s2.th with
      | some a, some b => some fun ψ => (∃ δ, a δ ∧ m1.senTrans δ = ψ) ∨ (∃ δ, b δ ∧ m2.senTrans δ = ψ)
      | _, _ => none
    let so : OMSSem H := ⟨⟨I, X.union A B⟩, fun M => s1.real (m1.reduce M) ∧ s2.real (m2.reduce M), th⟩
    let N : NodeLabel H := ⟨r2.env.freshName, none, so⟩
    let e1 : Edge H := ⟨r1.srcNode, N, .import_, none, .co m1⟩
    let e2 : Edge H := ⟨r2.srcNode, N, .import_, none, .co m2⟩
    pure ⟨(r2.env.bump.addImportEdge e1).addImportEdge e2, so, N,
      r1.ok ∧ r2.ok ∧ consOK cs m1 s1.real so.real⟩
  | .extension o cs _ e => do
    -- ExtensionOMS with 10.3.3.18: Σ' = Sig(O.oms) ∪ Sig(O.extension), Γ'' = Env(Env(Γ, O.oms),
    -- O.extension); no node of its own is created by the rule (the node of the extending OMS is
    -- used as "the node of O")
    let r ← semOMS Γ o
    let s := r.sem
    let l := s.sp.logic
    let X := H.incl l
    let re ← semExtendingL P r.env s.toL e
    let x ← re.sem.inLogic l
    if h : X.incl s.sp.sig x.sig then
      let h1 := X.union_ub1 s.sp.sig x.sig
      let h2 := X.union_ub2 s.sp.sig x.sig
      let th : Option ((H.inst l).Sen (X.union s.sp.sig x.sig) → Prop) := match s.th, x.th with
        | some a, some b => some fun ψ =>
            Institution.img (X.inclMor h1) a ψ ∨ Institution.img (X.inclMor h2) b ψ
        | _, _ => none
      let so : OMSSem H := ⟨⟨l, X.union s.sp.sig x.sig⟩, fun M =>
        s.real ((H.inst l).reduct (X.inclMor h1) M) ∧ x.real ((H.inst l).reduct (X.inclMor h2) M), th⟩
      pure ⟨re.env, so, re.node,
        r.ok ∧ re.ok ∧ consOK cs (CoMor.ofIncl h : CoMor ⟨l, s.sp.sig⟩ ⟨l, x.sig⟩) s.real x.real⟩
    else none
  | .qualified qs o => do
    -- QualifiedOMS: the semantics of O.oms in sem(Γ, O.qualification); "the change of context
    -- is local to O.oms": the current triple of Γ is restored
    let Γq ← semQuals Γ qs
    let r ← semOMS Γq o
    pure { r with env := r.env.withCurrent Γ.current }
  | .combination n => do
    -- CombinationOMS: the colimit (I, Σ, {µi}) of G = sem(Γ, O.network)
    let G ← semNetwork Γ n
    let c ← P.colimit G
    let so : OMSSem H := ⟨c.sp, fun M => ∀ x ∈ c.μ, x.1.sem.real (x.2.reduce M), colimTh c⟩
    let N : NodeLabel H := ⟨Γ.freshName, none, so⟩
    let Γ1 := c.μ.foldl (fun (Γ' : GEnv H) x => Γ'.addImportEdge ⟨x.1, N, .import_, none, .co x.2⟩)
      (Γ.bump.addImportNode N)
    pure ⟨Γ1, so, N, True⟩

/-- 10.3.3.20 the definedness conditions of an OMS definition, on `sem(Γ, O.oms)` in the current
    logic: model-conservative (`M ≠ ∅`), consequence-conservative ("∆ has only tautologies as
    signature-free logical consequences"), monomorphic (one isomorphism class), weak-definitional
    (empty or a singleton), definitional (a singleton). The two negative strengths are not listed
    in 10.3.3.20 and impose no condition. -/
def omsDefConsOK (cs : Option ConservativityStrength) (s : OMSSem H) : Prop :=
  match cs with
  | some .modelConservative => ∃ M, s.real M
  | some .consequenceConservative => ∀ φ : (H.inst s.sp.logic).Sen (H.incl s.sp.logic).empty,
      Institution.classEntails s.real
        ((H.inst s.sp.logic).senMap ((H.incl s.sp.logic).inclMor
          ((H.incl s.sp.logic).empty_least s.sp.sig)) φ) →
      ∀ M, (H.inst s.sp.logic).sat M φ
  | some .monomorphic => ∃ M0, s.real M0 ∧ ∀ M, s.real M → Institution.Iso M M0
  | some .weakDefinitional => ∀ M M', s.real M → s.real M' → M = M'
  | some .definitional => ∃ M, s.real M ∧ ∀ M', s.real M' → M' = M
  | _ => True

/-- 10.3.3.20 semantics of OMS definitions: "for each of the institutions I1, ..., In supported
    by Γ.lang", `Γi = Γ'i[postfixLogicIRI(O.omsName, Ii) ↦ (Ii, Σi, Mi, ∆i)]` where
    `sem(Γ'(i-1).logic = Ii, O.oms) = (Γ'i, ...)`; the conditions refer to `sem(Γ, O.oms)`. -/
def semOMSDef (Γ : GEnv H) (d : OMSDefinition) : Option (GEnv H × Prop) := do
  let name ← Γ.resolve d.name
  let r0 ← semOMS P Γ d.oms
  let step := fun (acc : GEnv H × Prop) (li : H.Logic) => do
    let r ← semOMS P (acc.1.withLogic li) d.oms
    pure (r.env.set (postfixLogicIRI name (H.logicName li)) (.oms r.sem), acc.2 ∧ r.ok)
  let res ← (H.logics.filter (H.supportsLogic Γ.lang)).foldlM step (Γ, True)
  pure (res.1, res.2 ∧ r0.ok ∧ omsDefConsOK d.cs r0.sem)

end

end Owl2Verify.SemWeb.Full.Dol
