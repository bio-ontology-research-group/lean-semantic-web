import Owl2Verify.SemWeb.Full.RifDtb.Syntax

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Semantics
  RIF-DTB Section 3.2 (Semantics of built-ins) and the preamble of Section 4:
  the mappings `Iexternal` and `Itruth ∘ Iexternal`, and the treatment of arguments outside the
  domain ("the value ... is unspecified").

  A built-in function is given by its external schema (IRI and arity) and an executable mapping
  that returns `none` exactly when some argument is outside the domain of the built-in; its
  domain is therefore `{ args | mapping args ≠ none }`.  An interpretation of external terms
  *respects* the built-in if it agrees with the mapping on the domain; outside the domain it is
  unconstrained, which is the formal content of "left unspecified".
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-- Number of arguments accepted by the schemas of one built-in name: `n` for a single schema,
    "..." families as in `func:concat` (n ≥ 2) or `func:make-list` (n ≥ 0). -/
inductive Arity where
  | exactly (n : Nat)
  | between (lo hi : Nat)
  | atLeast (n : Nat)
  deriving DecidableEq, Repr

def Arity.ok : Arity → Nat → Bool
  | .exactly n, k => k == n
  | .between lo hi, k => lo ≤ k && k ≤ hi
  | .atLeast n, k => n ≤ k

/-- A built-in function: IRI of the function symbol, schema arities, and the mapping
    `Iexternal(σ)` on its domain (`none` = outside the domain, value unspecified). -/
structure FuncSpec where
  iri : String
  arity : Arity
  eval : Params → List Obj → Option Obj

/-- A built-in predicate: the mapping `Itruth ∘ Iexternal(σ)` on its domain. -/
structure PredSpec where
  iri : String
  arity : Arity
  eval : Params → List Obj → Option Bool

/-- The arguments are in the domain of the function (Sec. 4: "the domains for the arguments of the
    built-in"). -/
def FuncSpec.inDomain (P : Params) (f : FuncSpec) (args : List Obj) : Bool :=
  f.arity.ok args.length && (f.eval P args).isSome
def PredSpec.inDomain (P : Params) (p : PredSpec) (args : List Obj) : Bool :=
  p.arity.ok args.length && (p.eval P args).isSome

/-- The external schema of the built-in with `n` arguments (Sec. 3.1). -/
def FuncSpec.schema (f : FuncSpec) (n : Nat) : Schema := builtinSchema f.iri n
def PredSpec.schema (p : PredSpec) (n : Nat) : Schema := builtinSchema p.iri n

/-- Part of a semantic structure that Section 3.2 talks about: `Iexternal` (on schemas given by
    IRI and arity) and `Itruth`. -/
structure ExtInterp where
  Iexternal : String → Nat → List Obj → Obj
  Itruth : Obj → Bool

/-- Sec. 3.2: "If σ represents a built-in function, Iexternal(σ) must be that function" -- on its
    domain; outside the domain the value is unspecified. -/
def ExtInterp.RespectsFunc (P : Params) (I : ExtInterp) (f : FuncSpec) : Prop :=
  ∀ args r, f.arity.ok args.length = true → f.eval P args = some r →
    I.Iexternal f.iri args.length args = r

/-- Sec. 3.2: "For a built-in predicate with schema σ, RIF-FLD and RIF-BLD require that the
    truth-valued mapping Itruth ο Iexternal(σ) must agree with the specification". -/
def ExtInterp.RespectsPred (P : Params) (I : ExtInterp) (p : PredSpec) : Prop :=
  ∀ args b, p.arity.ok args.length = true → p.eval P args = some b →
    I.Itruth (I.Iexternal p.iri args.length args) = b

/-- A catalogue (the built-ins of Section 4). -/
structure Catalogue where
  funcs : List FuncSpec
  preds : List PredSpec

/-- `I` interprets every built-in of the catalogue as specified. -/
def ExtInterp.RespectsAll (P : Params) (I : ExtInterp) (C : Catalogue) : Prop :=
  (∀ f ∈ C.funcs, I.RespectsFunc P f) ∧ (∀ p ∈ C.preds, I.RespectsPred P p)

/-- On the domain of a function all respecting interpretations agree (the mapping is a
    specification). -/
theorem respects_func_unique (P : Params) (f : FuncSpec) (I J : ExtInterp)
    (hI : I.RespectsFunc P f) (hJ : J.RespectsFunc P f) (args : List Obj)
    (h : f.inDomain P args = true) :
    I.Iexternal f.iri args.length args = J.Iexternal f.iri args.length args := by
  unfold FuncSpec.inDomain at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hs⟩ := h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  rw [hI args r ha hr, hJ args r ha hr]

/-- Outside the domain nothing is required: for every function, *some* respecting interpretation
    exists (take any default outside the domain), and its value outside the domain can be
    changed arbitrarily (`respects_func_modify`). -/
theorem respects_func_exists (P : Params) (f : FuncSpec) :
    ∃ I : ExtInterp, I.RespectsFunc P f := by
  refine ⟨⟨fun _ _ args => (f.eval P args).getD (Obj.ind 0), fun _ => true⟩, ?_⟩
  intro args r _ h
  simp [h]

open Classical in
/-- Changing the value of `Iexternal` at an argument tuple outside the domain preserves
    respecting the built-in: the value is genuinely unspecified there. -/
theorem respects_func_modify (P : Params) (f : FuncSpec) (I : ExtInterp)
    (hI : I.RespectsFunc P f) (args₀ : List Obj) (v : Obj)
    (h0 : f.inDomain P args₀ = false) :
    ({ I with Iexternal := fun i n a =>
        if i = f.iri ∧ a = args₀ ∧ n = args₀.length then v else I.Iexternal i n a } : ExtInterp
      ).RespectsFunc P f := by
  intro args r hok hev
  by_cases hc : (f.iri = f.iri ∧ args = args₀ ∧ args.length = args₀.length)
  · exfalso
    obtain ⟨_, rfl, _⟩ := hc
    unfold FuncSpec.inDomain at h0
    simp [hok, hev] at h0
  · show (if _ then v else _) = r
    rw [if_neg hc]
    exact hI args r hok hev

end Owl2Verify.SemWeb.Full.RifDtb
