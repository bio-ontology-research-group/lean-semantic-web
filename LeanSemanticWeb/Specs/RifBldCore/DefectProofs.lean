import LeanSemanticWeb.Specs.RifBldCore.SemExamples
import LeanSemanticWeb.Specs.RifBldCore.Core

/-!
# RIF-BLD / Core: defect statements (batch d7)

Defects NRULE-6, 7, 8, 11, 12 of the audit, stated over the existing transcription.
Where a statement needs a reading or a small helper defined here (not in the module), the doc
comment of the theorem says so.
-/

namespace LeanSemanticWeb.Specs.RifBldCore.DefectProofs

open Expr Examples Core

/-! ### NRULE-6: renaming typed on documents, applied to groups -/

/-- HELPER (literal typing of §3.5): "A renaming mapping, ρ, is a function that maps document
formulas to document formulas": the choice of renaming of local constants depends on a
*document*. The module's `Renaming` is typed on all formulas instead. -/
structure DocRenaming where
  ren : Document → Const → Const
  local_to_local : ∀ d c, c.sym = rifLocal → (ren d c).sym = rifLocal
  nonlocal_fixed : ∀ d c, c.sym ≠ rifLocal → ren d c = c

/-- HELPER: a group formula Γ seen as a document formula (the only way to feed it to a
document-typed ρ). -/
def wrapGroup (g : Expr) : Document := { group := some g }

/-- Repair 1 (HELPER): ρ(Γ) is ρ applied to the group wrapped as its own document, so every
group Γ, Γ[1], ..., Γ[n] of a multi-document gets its own renaming. This is what the module's
per-formula `Renaming` models. -/
def renGroupOwn (ρ : DocRenaming) (g : Expr) : Expr := renameE (ρ.ren (wrapGroup g)) g

/-- Repair 2 (HELPER): ρ is applied once to the whole document Δ and the same renaming is used
on Γ and on all imported groups. -/
def renGroupWhole (ρ : DocRenaming) (Δ : Document) (g : Expr) : Expr := renameE (ρ.ren Δ) g

/-- HELPER: a document-typed renaming induces a module `Renaming` by wrapping; its `app` on a
group is `renGroupOwn` (repair 1). -/
def DocRenaming.toRenaming (ρ : DocRenaming) : Renaming where
  ren φ := ρ.ren (wrapGroup φ)
  local_to_local _ c h := ρ.local_to_local _ c h
  nonlocal_fixed _ c h := ρ.nonlocal_fixed _ c h

/-- The module's renaming of a group, for the induced renaming, is repair 1. -/
theorem toRenaming_app (ρ : DocRenaming) (g : Expr) :
    ρ.toRenaming.app g = renGroupOwn ρ g := rfl

/-- A local constant. -/
def locC : Const := ⟨"c", rifLocal⟩
/-- Its renamed form. -/
def locC' : Const := ⟨"c2", rifLocal⟩

/-- The group `Group(p(_c))` with local constant `_c`. -/
def gLoc : Expr := .group [.pos pppC [.const locC]]

/-- A document with an import directive and the group `gLoc`. -/
def docLoc : Document :=
  { directives := [.imp none none "http://example.com/imported" none], group := some gLoc }

/-- A document-typed renaming that renames `_c` only in documents with directives. -/
def ρD : DocRenaming where
  ren d c := if d.directives.isEmpty then c else if c.sym == rifLocal then locC' else c
  local_to_local d c h := by
    by_cases hd : d.directives.isEmpty = true <;> simp [hd, h, locC']
  nonlocal_fixed d c h := by
    by_cases hd : d.directives.isEmpty = true <;> simp [hd, h]

/-- NRULE-6 (BLD §3.5): ρ is typed on documents, but the truth definition needs ρ(Γ) for a group.
Both ways to type it (HELPERS `renGroupOwn`, `renGroupWhole`) respect the stated restriction on
renamings (`ρD` is a lawful document renaming), yet they give different renamed groups for the same
group in the same document, so the definition is ambiguous. -/
theorem nrule_6_renaming_group :
    renGroupOwn ρD gLoc ≠ renGroupWhole ρD docLoc gLoc := by
  intro h
  have : renGroupOwn ρD gLoc = gLoc := by
    simp [renGroupOwn, wrapGroup, ρD, gLoc, renameE, renameL]
  have h2 : renGroupWhole ρD docLoc gLoc =
      .group [.pos pppC [.const locC']] := by
    simp [renGroupWhole, ρD, docLoc, gLoc, renameE, renameL, locC, pppC, iriC, rifIri, rifLocal]
  rw [this, h2] at h
  simp [gLoc, locC, locC', pppC] at h

/-! ### NRULE-7: I[external] may leave D[ind] -/

/-- HELPER: the countermodel's domain minus `ff` is the set of individuals. -/
noncomputable def cmExt (P : DTB) (Lg : Lang) (K : Partition P) : SemStruct P Lg K where
  D := Dom P.Val
  Dind d := d ≠ .ff
  Dfunc _ := True
  ind_ne := ⟨.tt, by simp⟩
  func_ne := ⟨.tt, trivial⟩
  DTS := P.isDT
  DTS_required := P.required_isDT
  DTS_known _ h := h
  emb := .val
  emb_inj a b h := by injection h
  IC c := cite (P.isDT c.sym ∧ P.LS c.sym c.lex) (Dom.val (P.L c.sym c.lex)) (Dom.cst c)
  IV _ := .tt
  IF _ _ := .tt
  INF _ _ := .tt
  Ilist l := .lst l
  Itail l t := match t with
    | .lst m => .lst (l ++ m)
    | _ => .tt
  Iframe _ _ := .ff
  Isub _ _ := .ff
  Iisa _ _ := .ff
  Ieq a b := cite (a = b) Dom.tt Dom.ff
  Iext σ args := match unval args with
    | some vs => match P.builtinFn σ vs with
      | some v => .val v
      | none => match P.builtinPred σ vs with
        | some true => .tt
        | _ => .ff
    | none => .ff
  Itruth := truthD
  IC_ind c _ := by
    by_cases h : P.isDT c.sym ∧ P.LS c.sym c.lex
    · rw [cite_pos h]; simp
    · rw [cite_neg h]; simp
  IC_func _ _ := trivial
  IV_ind _ := by simp
  IF_func _ _ _ _ := by simp
  INF_set _ _ _ _ := rfl
  INF_func _ _ _ _ := by simp
  Ilist_ind _ _ := by simp
  Itail_ind l t _ _ _ := by
    cases t <;> simp
  Ilist_inj _ _ _ _ h := by injection h
  Ilist_disj _ _ _ _ _ _ h := by cases h
  Itail_list _ _ _ _ _ := rfl
  Iframe_bag _ _ _ _ := rfl
  VS_ind _ _ _ _ := by simp
  IC_dt c h1 h2 := cite_pos ⟨h1, h2⟩ _ _
  ext_fn σ _ vs v h := by simp [unval_map, h]
  ext_pred σ _ vs b h := by
    have hf : P.builtinFn σ vs = none := by
      cases hf : P.builtinFn σ vs with
      | none => rfl
      | some v =>
        have := P.fn_pred_disjoint σ vs vs (by simp [hf])
        rw [this] at h; cases h
    cases b <;> simp [unval_map, hf, h, truthD]
  eq_cond a b := by
    by_cases h : a = b
    · rw [cite_pos h]; simp [h, truthD]
    · rw [cite_neg h]; simp [h, truthD]
  sub_trans _ _ _ h _ := by simp [truthD] at h
  isa_sub _ _ _ h _ := by simp [truthD] at h
  frame_conj o l hl := by
    constructor
    · intro h; simp [truthD] at h
    · intro h
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hl
      have := h p hp
      simp [truthD] at this

/-- NRULE-7 (BLD §3.2 items 9 and 11): the conditions of a semantic structure do not force
`I[external](σ)` into `D[ind]`, although `I[=]` (and `I[sub]`, `I[isa]`, `I[frame]`, ...) are only
defined on `D[ind]`. For every parameter set there is a structure satisfying all transcribed
conditions with a schema σ and arguments whose external value is not an individual. (HELPER
`cmExt`, a countermodel built like the module's `SemExamples.cm`.) -/
theorem nrule_7_external_outside_ind (P : DTB) (Lg : Lang) (K : Partition P) :
    ∃ (I : SemStruct P Lg K) (σ : Schema) (args : List I.D), ¬ I.Dind (I.Iext σ args) := by
  refine ⟨cmExt P Lg K, ⟨[], .pos pppC []⟩, [.cst pppC], ?_⟩
  show ¬ (_ ≠ Dom.ff)
  simp [cmExt, unval]

/-! ### NRULE-8: example rule without Forall -/

/-- The rule of §3.6 exactly as printed, a group member without `Forall`. -/
def ruleAsPrinted : Expr := .implies (.pos qqqC [.var "X"]) (.pos pppC [.var "X"])

/-- The document of §3.6 as printed (rule without `Forall`). -/
def dMainAsPrinted : Document :=
  { directives := [.imp none none "http://example.com/imported" none],
    group := some (.group [ruleAsPrinted]) }

/-- NRULE-8 (BLD §3.6): the printed example rule is not a group member (the rule's variable is
free, §2.3 item 6), so the printed example document is not a document formula, while the version
with `Forall ?X` is. -/
theorem nrule_8_example_not_document :
    isDocument Reading.literal ⟨fun _ => true, fun _ => true⟩ dMainAsPrinted = false ∧
    isDocument Reading.literal ⟨fun _ => true, fun _ => true⟩ dMain = true := by
  decide

/-! ### NRULE-11: safeness of queries -/

/-- A closed condition formula (a query): `Exists ?x (p(?x))`. -/
def queryEx : Expr := .exists ["x"] (.pos pppC [.var "x"])

/-- NRULE-11 (Core §5/§6.1, §7): a closed condition formula (a query) is neither a safe group nor
a safe rule under the transcribed definitions of safeness (which only cover rules, groups and
documents), so "all safe formulas" does not say whether such a query is covered. -/
theorem nrule_11_query_not_safe (bp : Const → List (List BP)) (r : Reading) :
    isClosedCondition r queryEx = true ∧ safeGroup r bp queryEx = false ∧
    safeRule r bp queryEx = false := by
  refine ⟨?_, rfl, ?_⟩
  · simp [isClosedCondition, queryEx, isCondition, Expr.freeVars, Expr.freeVarsL, isAtomic, isBase,
      allBase, distinct]
  · simp [safeRule, queryEx, Expr.varFree, Expr.vars, Expr.varsL]


/-! ### NRULE-12: annotation identifiers and contexts -/

mutual
/-- HELPER (second reading of §2.5): annotation identifiers are not symbols "mentioned in φ"
and take no part in the context rule; this removes them from an expression (metadata is kept). -/
def dropIds : Expr → Expr
  | .const c => .const c
  | .var v => .var v
  | .pos f as => .pos f (dropIdsL as)
  | .named f ns vs => .named f ns (dropIdsL vs)
  | .list as => .list (dropIdsL as)
  | .openList as t => .openList (dropIdsL as) (dropIds t)
  | .equal a b => .equal (dropIds a) (dropIds b)
  | .member a b => .member (dropIds a) (dropIds b)
  | .subclass a b => .subclass (dropIds a) (dropIds b)
  | .frame o ks vs => .frame (dropIds o) (dropIdsL ks) (dropIdsL vs)
  | .external t => .external (dropIds t)
  | .and fs => .and (dropIdsL fs)
  | .or fs => .or (dropIdsL fs)
  | .exists vs f => .exists vs (dropIds f)
  | .implies a b => .implies (dropIds a) (dropIds b)
  | .forall vs f => .forall vs (dropIds f)
  | .group fs => .group (dropIdsL fs)
  | .annot _ none e => .annot none none (dropIds e)
  | .annot _ (some m) e => .annot none (some (dropIds m)) (dropIds e)
/-- List version of `dropIds`. -/
def dropIdsL : List Expr → List Expr
  | [] => []
  | e :: es => dropIds e :: dropIdsL es
end

/-- Reading A (the module's choice): an annotation identifier occurs as an individual. Reading B
(HELPER): it occurs in no context. A group whose atom `a(...)` carries the annotation `(* a *)`. -/
def annotGroup : Expr :=
  .group [.annot (some (iriC "http://example.com/a")) none (.pos (iriC "http://example.com/a") [])]

/-- NRULE-12 (BLD §2.5): the context list does not mention annotation ids; reading the id as an
"individual" (module, `occ`) makes `(* <a> *) <a>()` violate "exactly one context", while reading
that ids take no part (HELPER `dropIds`) accepts the same formula. Both are consistent with the
list of contexts in the text. -/
theorem nrule_12_annotation_id_context :
    uniqueCtx (occ true annotGroup) = false ∧ uniqueCtx (occ true (dropIds annotGroup)) = true := by
  decide

end LeanSemanticWeb.Specs.RifBldCore.DefectProofs
