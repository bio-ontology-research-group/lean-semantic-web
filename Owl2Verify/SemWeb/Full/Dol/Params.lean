import Owl2Verify.SemWeb.Full.Dol.Env
/-!
  Owl2Verify.SemWeb.Full.Dol.Params

  DOL 1.0, clause 10.3: the functions required "for each institution I in the heterogeneous
  logical environment" (`semBasic`, `makeMorphism`, `sameName`, `relativize`,
  `theoryOfCorrespondences`), the language-specific semantics of native documents, the
  selection functions for colimits (10.2 "a function colimit taking as argument a network of
  heterogeneous signatures and returning the selected weakly amalgamable cocone"), and the
  semantic functions on symbols that clause 10.3.3 defines by a property (smallest
  sub-signature, unique symbol-map morphism, smallest depleting module) — each with the
  property the text states as a field.

  Also: semantics of references (10.3.3.25), qualifications (10.3.1.4, 10.3.1.5), OMS language
  translations (10.3.3.11) and logic reductions along institution morphisms.
-/

namespace Owl2Verify.SemWeb.Full.Dol

variable {H : HetLogicEnv}

/-- A signature, realization class and theory in one fixed logic `l`. -/
structure LSem (H : HetLogicEnv) (l : H.Logic) where
  sig : (H.inst l).Sig
  real : (H.inst l).Real sig → Prop
  th : Option ((H.inst l).Sen sig → Prop)

/-- From a fixed-logic semantics to `(I, Σ, M, ∆)`. -/
def LSem.toOMS {l : H.Logic} (x : LSem H l) : OMSSem H := ⟨⟨l, x.sig⟩, x.real, x.th⟩

/-- The fixed-logic view of `(I, Σ, M, ∆)`. -/
def OMSSem.toL (s : OMSSem H) : LSem H s.sp.logic := ⟨s.sp.sig, s.real, s.th⟩

/-- View `s` in the logic `l`, if `Inst(s) = l`. -/
def OMSSem.inLogic (s : OMSSem H) (l : H.Logic) : Option (LSem H l) :=
  if h : s.sp.logic = l then some (h ▸ s.toL) else none

theorem OMSSem.inLogic_self (s : OMSSem H) : s.inLogic s.sp.logic = some s.toL := by
  simp [OMSSem.inLogic]

theorem LSem.toOMS_toL (s : OMSSem H) : s.toL.toOMS = s := rfl

/-- The result of `semBasic(lang,logic,ser)(Σ, O) = (Σ', ∆')` with the required `Σ ⊆ Σ'`. -/
structure BasicRes (H : HetLogicEnv) (l : H.Logic) (S : (H.inst l).Sig) where
  sig : (H.inst l).Sig
  sub : (H.incl l).incl S sig
  ax : (H.inst l).Sen sig → Prop

/-- 10.3.3.13 "Σ' is the smallest sub-signature of Σ containing sem(Γ, Σ, s1), ...". -/
def IsSmallestSubsig (l : H.Logic) (S : (H.inst l).Sig) (syms : List (H.incl l).Sym)
    (S' : (H.inst l).Sig) : Prop :=
  (H.incl l).incl S' S ∧ (∀ s ∈ syms, (H.incl l).syms S' s) ∧
  ∀ S'', (H.incl l).incl S'' S → (∀ s ∈ syms, (H.incl l).syms S'' s) → (H.incl l).incl S' S''

/-- 10.3.3.14 conditions 1-3 on the morphism of a symbol map `r` (as pairs; a bare `Symbol s`
    contributes `(s, s)`): matches `r`, identity outside the domain of `r`, surjective. -/
def SymbolMapProps (l : H.Logic) {S S' : (H.inst l).Sig} (σ : (H.inst l).Mor S S')
    (r : List ((H.incl l).Sym × (H.incl l).Sym)) : Prop :=
  (∀ p ∈ r, (H.incl l).symMap σ p.1 = p.2) ∧
  (∀ s, (H.incl l).syms S s → (∀ p ∈ r, p.1 ≠ s) → (H.incl l).symMap σ s = s) ∧
  (∀ y, (H.incl l).syms S' y → ∃ x, (H.incl l).syms S x ∧ (H.incl l).symMap σ x = y)

/-- 10.3.3.14 condition 4 ("σ is final"): every map of symbols `r'` out of `|Σ'|` that makes
    `|σ|; r'` a signature morphism is itself a signature morphism. -/
def SymbolMapFinal (l : H.Logic) {S S' : (H.inst l).Sig} (σ : (H.inst l).Mor S S') : Prop :=
  ∀ (S'' : (H.inst l).Sig) (r' : (H.incl l).Sym → (H.incl l).Sym),
    (∃ τ : (H.inst l).Mor S S'', ∀ s, (H.incl l).syms S s →
        (H.incl l).symMap τ s = r' ((H.incl l).symMap σ s)) →
    ∃ τ' : (H.inst l).Mor S' S'', ∀ s, (H.incl l).syms S' s → (H.incl l).symMap τ' s = r' s

/-- 10.3.3.15 a depleting `Σ''`-module `⟨Σ', ∆'⟩` of `(Σ, ∆)`: a sub-theory such that
    `∆ \ ∆' ≡_{Σ' ∪ Σ''} ∅`, i.e. `{M|Σ'∪Σ'' | M |= ∆ \ ∆'} = {M|Σ'∪Σ'' | M ∈ Real(Σ)}`. -/
def IsDepletingModule (l : H.Logic) (S : (H.inst l).Sig) (Δ : (H.inst l).Sen S → Prop)
    (S'' S' : (H.inst l).Sig) (Δ' : (H.inst l).Sen S' → Prop) : Prop :=
  ∃ (h' : (H.incl l).incl S' S) (hU : (H.incl l).incl ((H.incl l).union S' S'') S),
    (∀ ψ, Δ' ψ → Δ ((H.inst l).senMap ((H.incl l).inclMor h') ψ)) ∧
    ∀ N : (H.inst l).Real ((H.incl l).union S' S''),
      (∃ M : (H.inst l).Real S, (H.inst l).reduct ((H.incl l).inclMor hU) M = N ∧
        ∀ φ, (Δ φ ∧ ¬ Institution.img ((H.incl l).inclMor h') Δ' φ) → (H.inst l).sat M φ) ↔
      (∃ M : (H.inst l).Real S, (H.inst l).reduct ((H.incl l).inclMor hU) M = N)

/-- 10.3.3.15 "the smallest depleting Σ''-module" (smallest among the depleting modules in the
    sub-theory order). -/
def IsSmallestDepletingModule (l : H.Logic) (S : (H.inst l).Sig) (Δ : (H.inst l).Sen S → Prop)
    (S'' S' : (H.inst l).Sig) (Δ' : (H.inst l).Sen S' → Prop) : Prop :=
  IsDepletingModule l S Δ S'' S' Δ' ∧
  ∀ S2 Δ2, IsDepletingModule l S Δ S'' S2 Δ2 →
    ∃ h : (H.incl l).incl S' S2, ∀ ψ, Δ' ψ → Δ2 ((H.inst l).senMap ((H.incl l).inclMor h) ψ)

/-- The result of `theoryOfCorrespondences(aSem, Σ1, Σ2, clist) = (I, Σ, ∆, φs : Σs → Σ,
    φt : Σt → Σ)` with `Σs ⊆ Σ1`, `Σt ⊆ Σ2` (10.3.4.16-17), within one logic. -/
structure CorrTheory (H : HetLogicEnv) (l : H.Logic) (S1 S2 : (H.inst l).Sig) where
  sigS : (H.inst l).Sig
  sigT : (H.inst l).Sig
  sig : (H.inst l).Sig
  inclS : (H.incl l).incl sigS S1
  inclT : (H.incl l).incl sigT S2
  ax : (H.inst l).Sen sig → Prop
  φs : (H.inst l).Mor sigS sig
  φt : (H.inst l).Mor sigT sig

/-- The selected weakly amalgamable cocone of a graph: apex and the morphisms `µi`. -/
structure ColimitRes (H : HetLogicEnv) where
  sp : SigP H
  μ : List (Σ n : NodeLabel H, CoMor n.sem.sp sp)

/-- 10.3 the logic-specific parameters of the semantics. -/
structure HetParams (H : HetLogicEnv) where
  /-- 10.3 `semBasic(lang,logic,ser)(Σ, O) = (Σ', ∆')`, "required then that Σ ⊆ Σ'" -/
  semBasic : H.Lang → (l : H.Logic) → H.Ser → (S : (H.inst l).Sig) → BasicOMS →
    Option (BasicRes H l S)
  /-- 10.3 `semNative(L,L',S)(D)`, the language-specific semantics of native documents -/
  semNative : H.Lang → H.Logic → H.Ser → NativeDocument → Option (OMSSem H)
  /-- 10.3.1 "lang, logic, ser determined from the extension of the file" -/
  extToCurrent : String → Option (H.Lang × H.Logic × H.Ser)
  /-- the name (IRI) of a logic-specific symbol -/
  symName : (l : H.Logic) → (H.incl l).Sym → String
  /-- 10.3.3.22 "s is a logic-specific symbol with the name sym.iri from |Σ|" -/
  symOf : (l : H.Logic) → (H.inst l).Sig → String → Option (H.incl l).Sym
  symOf_spec : ∀ l S n s, symOf l S n = some s → (H.incl l).syms S s ∧ symName l s = n
  /-- the symbol with a given name, independently of a signature (targets of symbol maps in
      `sem(Γ, Σ, SymbolMap)`, whose target signature is not yet known) -/
  symByName : (l : H.Logic) → String → Option (H.incl l).Sym
  symByName_spec : ∀ l n s, symByName l n = some s → symName l s = n
  /-- 10.3.3.13 the smallest sub-signature containing given symbols -/
  subsigOf : (l : H.Logic) → (H.inst l).Sig → List (H.incl l).Sym → Option (H.inst l).Sig
  subsigOf_spec : ∀ l S syms S', subsigOf l S syms = some S' → IsSmallestSubsig l S syms S'
  /-- 10.3 `makeMorphism_I` "turns symbol maps into signature morphisms" (10.3.3.14) -/
  makeMorphism : (l : H.Logic) → (S : (H.inst l).Sig) → List ((H.incl l).Sym × (H.incl l).Sym) →
    Option (Σ S' : (H.inst l).Sig, (H.inst l).Mor S S')
  makeMorphism_spec : ∀ l S r S' σ, makeMorphism l S r = some ⟨S', σ⟩ →
    SymbolMapProps l σ r ∧ SymbolMapFinal l σ
  /-- 10.3.3.14 the two-signature variant `sem(Γ, Σ, Σ', SymbolMap)` -/
  makeMorphism2 : (l : H.Logic) → (S S' : (H.inst l).Sig) →
    List ((H.incl l).Sym × (H.incl l).Sym) → Option ((H.inst l).Mor S S')
  makeMorphism2_spec : ∀ l S S' r σ, makeMorphism2 l S S' r = some σ →
    ∀ p ∈ r, (H.incl l).symMap σ p.1 = p.2
  /-- 10.3.3.15 the smallest depleting module -/
  depletingModule : (l : H.Logic) → (S : (H.inst l).Sig) → ((H.inst l).Sen S → Prop) →
    (S'' : (H.inst l).Sig) → Option (Σ S' : (H.inst l).Sig, (H.inst l).Sen S' → Prop)
  depletingModule_spec : ∀ l S Δ S'' S' Δ', depletingModule l S Δ S'' = some ⟨S', Δ'⟩ →
    IsSmallestDepletingModule l S Δ S'' S' Δ'
  /-- 10.3 `sameName_I(Σ1, Σ2)`: all pairs of symbols with the same name -/
  sameName : (l : H.Logic) → (H.inst l).Sig → (H.inst l).Sig →
    List ((H.incl l).Sym × (H.incl l).Sym)
  sameName_spec : ∀ l A B p, p ∈ sameName l A B →
    (H.incl l).syms A p.1 ∧ (H.incl l).syms B p.2 ∧ symName l p.1 = symName l p.2
  /-- 10.3 `relativize_I` "taking as argument a theory and giving as result a theory" -/
  relativize : (l : H.Logic) → (H.inst l).Theory → (H.inst l).Theory
  /-- 10.3 `theoryOfCorrespondences` -/
  theoryOfCorrespondences : (l : H.Logic) → AlignmentSemantics → (S1 S2 : (H.inst l).Sig) →
    List (Relation × (H.incl l).Sym × (H.incl l).Sym) → Option (CorrTheory H l S1 S2)
  /-- 10.2 the selected weakly amalgamable cocone of a network -/
  colimit : Graph H → Option (ColimitRes H)
  /-- dereferencing a library IRI (10.3.1.3 `sem(anIRI) = Γ'`) -/
  fetch : String → Option Document

/-! ## 10.3.3.25 Semantics of references; IRIs in the semantics -/

/-- 9.7.2 "For specifying the semantics of DOL, this OMG Specification assumes full IRIs
    everywhere": IRIs are expanded with `Γ.prefix` (an unbound "no prefix" CURIE stands for its
    reference, as the library IRI is discarded by 10.3.1.1). -/
def GEnv.resolve (Γ : GEnv H) (i : IRI) : Option String :=
  match i with
  | .curie none r => some ((Γ.prefix_.lookup none).getD "" ++ r)
  | _ => expandCurie Γ.prefix_ (.structured "") i

/-- 10.3.3.25 `sem(LanguageRef) = L`. -/
def GEnv.langOf (Γ : GEnv H) (i : IRI) : Option H.Lang := (Γ.resolve i).bind H.resolveLang
/-- 10.3.3.25 `sem(LogicRef) = L`. -/
def GEnv.logicOf (Γ : GEnv H) (i : IRI) : Option H.Logic := (Γ.resolve i).bind H.resolveLogic
/-- 10.3.3.25 `sem(SyntaxRef) = S`. -/
def GEnv.serOf (Γ : GEnv H) (i : IRI) : Option H.Ser := (Γ.resolve i).bind H.resolveSer

/-! ## 10.3.1.4-5 Qualifications -/

/-- The unique element of a list satisfying `p`. -/
def uniqueBy {α : Type} (p : α → Bool) (l : List α) : Option α :=
  match l.filter p with
  | [x] => some x
  | _ => none

/-- 10.3.1.5 semantics of qualifications. -/
def semQual (Γ : GEnv H) : Qualification → Option (GEnv H)
  | .language r => do
    let lang ← Γ.langOf r
    let logic' := if H.supportsLogic lang Γ.logic then Γ.logic else H.defaultLogic lang
    let ser' := if H.supportsSer lang Γ.ser then Γ.ser else H.defaultSer lang
    pure (Γ.withCurrent (lang, logic', ser'))
  | .logic r => do
    let l ← Γ.logicOf r
    let lang' ← if H.supportsLogic Γ.lang l then some Γ.lang
                else uniqueBy (fun g => H.supportsLogic g l) H.langs
    let ser' := if H.supportsSer lang' Γ.ser then Γ.ser else H.defaultSer lang'
    pure (Γ.withCurrent (lang', l, ser'))
  | .serialization r => do
    let s ← Γ.serOf r
    if H.supportsSer Γ.lang s then pure (Γ.withCurrent (Γ.lang, Γ.logic, s)) else none

/-- 10.3.1.4 semantics of a list of qualifications: left to right. -/
def semQuals : GEnv H → List Qualification → Option (GEnv H)
  | Γ, [] => some Γ
  | Γ, q :: qs => (semQual Γ q).bind fun Γ' => semQuals Γ' qs

/-! ## 10.3.3.11 OMS language translations -/

/-- A comorphism out of the institution `l`, with its target. -/
abbrev ComorFrom (H : HetLogicEnv) (l : H.Logic) := Σ J : H.Logic, Comorphism (H.inst l) (H.inst J)

/-- Transport a comorphism along an equality of its source. -/
def castComor {a a' b : H.Logic} (h : a = a') (c : Comorphism (H.inst a) (H.inst b)) :
    Comorphism (H.inst a') (H.inst b) := h ▸ c

/-- 10.3.3.11 a single `OMSLanguageTranslation` from the logic `cur`: a named translation (an
    institution comorphism whose domain must be `cur`), or the default translation: "the unique
    default institution comorphism ... running from Γ.logic to t.languageRef (if this is a logic)
    or to some logic supported by t.languageRef (if this is a language)". -/
def semLangTrans (Γ : GEnv H) (cur : H.Logic) : LangTrans → Option (ComorFrom H cur)
  | .named r => do
    let n ← Γ.resolve r
    let ⟨a, b, c⟩ ← H.namedComor n
    if h : a = cur then some ⟨b, castComor h c⟩ else none
  | .default_ r =>
    match Γ.logicOf r with
    | some l => (H.defaultComor cur l).map fun c => ⟨l, c⟩
    | none => do
      let lang ← Γ.langOf r
      let l ← uniqueBy (fun l => H.supportsLogic lang l && (H.defaultComor cur l).isSome) H.logics
      let c ← H.defaultComor cur l
      pure ⟨l, c⟩

/-- 10.3.3.11 `sem(Γ, Sequence{t1, ..., tn}) = ρ1; ρ2; ...; ρn` (the identity for the empty
    sequence, 10.3.3.10 "it defaults to the identity comorphism of the current logic"). -/
def semLangTransSeq (Γ : GEnv H) : (cur : H.Logic) → List LangTrans → Option (ComorFrom H cur)
  | cur, [] => some ⟨cur, Comorphism.id _⟩
  | cur, t :: ts => do
    let ⟨J, c⟩ ← semLangTrans Γ cur t
    let ⟨K, d⟩ ← semLangTransSeq Γ J ts
    pure ⟨K, c.comp d⟩

/-- An institution morphism out of `l` (logic reductions, approximations). -/
abbrev MorphFrom (H : HetLogicEnv) (l : H.Logic) := Σ J : H.Logic, InstMorphism (H.inst l) (H.inst J)

/-- Transport an institution morphism along an equality of its source. -/
def castMorph {a a' b : H.Logic} (h : a = a') (c : InstMorphism (H.inst a) (H.inst b)) :
    InstMorphism (H.inst a') (H.inst b) := h ▸ c

/-- 10.3.3.12 `LogicReduction ::= 'along' OMSLanguageTranslation`: the translation is taken as a
    logic projection (an institution morphism) — named, or the default projection. -/
def semLogicRed (Γ : GEnv H) (cur : H.Logic) : LangTrans → Option (MorphFrom H cur)
  | .named r => do
    let n ← Γ.resolve r
    let ⟨a, b, c⟩ ← H.namedMorph n
    if h : a = cur then some ⟨b, castMorph h c⟩ else none
  | .default_ r =>
    match Γ.logicOf r with
    | some l => (H.defaultProj cur l).map fun c => ⟨l, c⟩
    | none => do
      let lang ← Γ.langOf r
      let l ← uniqueBy (fun l => H.supportsLogic lang l && (H.defaultProj cur l).isSome) H.logics
      let c ← H.defaultProj cur l
      pure ⟨l, c⟩

/-- A sequence of logic reductions, composed. -/
def semLogicRedSeq (Γ : GEnv H) : (cur : H.Logic) → List LangTrans → Option (MorphFrom H cur)
  | cur, [] => some ⟨cur, InstMorphism.id _⟩
  | cur, t :: ts => do
    let ⟨J, c⟩ ← semLogicRed Γ cur t
    let ⟨K, d⟩ ← semLogicRedSeq Γ J ts
    pure ⟨K, c.comp d⟩

/-! ## 10.3.3.13, 10.3.3.19, 10.3.3.22 Symbols -/

variable (P : HetParams H)

/-- 10.3.3.22 `sem(Γ, Σ, Symbol) = s`. -/
def semSymbol (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig) (i : IRI) :
    Option (H.incl l).Sym :=
  (Γ.resolve i).bind (P.symOf l S)

/-- The symbols of a symbol list. -/
def semSymbols (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig) : List IRI →
    Option (List (H.incl l).Sym)
  | [] => some []
  | i :: is => do
    let s ← semSymbol P Γ l S i
    let ss ← semSymbols Γ l S is
    pure (s :: ss)

/-- 10.3.3.13 `sem(Γ, Σ, Set{s1, ..., sn}) = Σ'`, the smallest sub-signature containing them. -/
def semSymbolSet (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig) (is : List IRI) :
    Option (H.inst l).Sig := do
  let ss ← semSymbols P Γ l S is
  P.subsigOf l S ss

/-- 10.3.3.19 `sem(Γ, Σ, r, s) = Σ ∩ sem(Γ, Σ, s.symbolList)` if `r = keep`,
    `Σ \ sem(Γ, Σ, s.symbolList)` if `r = remove`. -/
def semInterface (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig) (r : RemovalKind)
    (is : List IRI) : Option (H.inst l).Sig := do
  let S' ← semSymbolSet P Γ l S is
  match r with
  | .keep => pure ((H.incl l).inter S S')
  | .remove => pure ((H.incl l).diff S S')

/-- The symbol pairs of a symbol map (10.3.3.23-24: `Symbol s` gives `(s, s)`): sources resolved
    in the source signature, targets by `tgt` (in the target signature for
    `sem(Γ, Σ1, Σ2, ...)`, by name for `sem(Γ, Σ, SymbolMap)`). -/
def semSymbolMapItems (Γ : GEnv H) (l : H.Logic) (S1 : (H.inst l).Sig)
    (tgt : String → Option (H.incl l).Sym) :
    List GSymMapItem → Option (List ((H.incl l).Sym × (H.incl l).Sym))
  | [] => some []
  | .sym s :: r => do
    let a ← semSymbol P Γ l S1 s
    let rest ← semSymbolMapItems Γ l S1 tgt r
    pure ((a, a) :: rest)
  | .map s t :: r => do
    let a ← semSymbol P Γ l S1 s
    let b ← (Γ.resolve t).bind tgt
    let rest ← semSymbolMapItems Γ l S1 tgt r
    pure ((a, b) :: rest)

end Owl2Verify.SemWeb.Full.Dol
