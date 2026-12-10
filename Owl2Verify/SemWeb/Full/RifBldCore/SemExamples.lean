import Owl2Verify.SemWeb.Full.RifBldCore.Examples

/-!
# RIF-BLD and RIF-Core: semantic validation

* Example 1 of RIF-BLD: the document entails `cpt:buy(Mary LeRif John)` in every
  multi-structure (`ex1_entails`).
* §3.6 local constants: with an imported fact `ppp("abc"^^rif:local)` and the rule
  `qqq(?X) :- ppp(?X)`, `qqq("abc"^^rif:local)` is *not* entailed (`local_not_entailed`, by an
  explicit semantic multi-structure satisfying every condition of §3.2), while the rif:iri
  version is (`iri_entailed`).
* The earlier audit's RIF-1 (value-based matching of datatype constants in BLD) is reproduced on
  the full semantics (`rif1_bld_entails`), and RIF-2's rule is safe but not strongly safe
  (`rif2_safe_not_strongly_safe`).
* RIF-Core §6.1's worked safeness example (`safeness_example`).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace Examples

open Expr

variable {P : DTB} {Lg : Lang} {K : Partition P}

/-- A renaming mapping leaves rif:iri constants alone. -/
theorem ren_iri (ρ : Renaming) (φ : Expr) (s : String) : ρ.ren φ ⟨s, rifIri⟩ = ⟨s, rifIri⟩ :=
  ρ.nonlocal_fixed _ _ (show rifIri ≠ rifLocal by decide)

/-- A renaming mapping leaves xs:integer constants alone. -/
theorem ren_int (ρ : Renaming) (φ : Expr) (s : String) :
    ρ.ren φ ⟨s, xsNs ++ "integer"⟩ = ⟨s, xsNs ++ "integer"⟩ :=
  ρ.nonlocal_fixed _ _ (show xsNs ++ "integer" ≠ rifLocal by decide)

/-! ### RIF-BLD Example 1: "the fact Mary buys LeRif from John should be logically derivable" -/

/-- The query `cpt:buy(<Mary> bks:LeRif <John>)`. -/
def ex1query : Expr := .pos (cpt "buy") [ppl "Mary", bks "LeRif", ppl "John"]

/-- RIF-BLD §1 Example 1: "Intuitively, the fact Mary buys LeRif from John should be logically
derivable from the above premises." The three individuals must be individuals of the partition
(they are, by the context rule of §2.5). -/
theorem ex1_entails
    (hK : ∀ s, s ∈ ["http://example.com/people#Mary", "http://example.com/books#LeRif",
                    "http://example.com/people#John"] → K.kind ⟨s, rifIri⟩ = .individual) :
    Entails P Lg K (.doc ex1) (.form ex1query) := by
  intro M hM
  obtain ⟨hg, -⟩ := hM
  simp only [groupTrue, ex1, Renaming.app, ex1rule, ex1fact, ex1query, renameE, renameL, cpt,
    ppl, bks, iri, iriC, ren_iri, SemStruct.TValS, Expr.strip, Expr.stripL] at hg
  simp only [Models, TValM, Renaming.app, ex1query, renameE, renameL, cpt, ppl, bks, iri, iriC,
    ren_iri, SemStruct.TValS, Expr.strip, Expr.stripL]
  simp only [SemStruct.TVal, SemStruct.TValAll] at hg
  obtain ⟨hrule, hfact, -⟩ := hg
  have hMary := M.I.IC_ind _ (hK "http://example.com/people#Mary" (by simp))
  have hLeRif := M.I.IC_ind _ (hK "http://example.com/books#LeRif" (by simp))
  have hJohn := M.I.IC_ind _ (hK "http://example.com/people#John" (by simp))
  let ν' : Var → M.I.D := fun v =>
    if v = "Buyer" then M.I.IC ⟨"http://example.com/people#Mary", rifIri⟩
    else if v = "Item" then M.I.IC ⟨"http://example.com/books#LeRif", rifIri⟩
    else if v = "Seller" then M.I.IC ⟨"http://example.com/people#John", rifIri⟩
    else M.I.IV v
  have h := hrule ν'
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
        simp [ν', hv.1, hv.2.1, hv.2.2])
    (by intro v; simp only [ν']; split
        · exact hMary
        · split
          · exact hLeRif
          · split
            · exact hJohn
            · exact M.I.IV_ind v)
  simp only [SemStruct.TVal, SemStruct.ev, SemStruct.evL, ν'] at h hfact ⊢
  simp only [ite_true, show ("Item" = "Buyer") = False from by decide,
    show ("Seller" = "Buyer") = False from by decide, show ("Seller" = "Item") = False from by decide,
    ite_false] at h
  rcases h with h | h
  · exact h
  · exact absurd hfact h

/-! ### A semantic multi-structure built from scratch -/

/-- The domain of the countermodel: data values, lists, constants (Herbrand-style) and two
truth-carrying elements. -/
inductive Dom (V : Type) where
  | val (v : V)
  | lst (l : List (Dom V))
  | cst (c : Const)
  | tt
  | ff

/-- Recover data values from a list of domain elements. -/
def unval {V : Type} : List (Dom V) → Option (List V)
  | [] => some []
  | .val v :: ds => (unval ds).map (v :: ·)
  | _ => none

theorem unval_map {V : Type} (vs : List V) : unval (vs.map Dom.val) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [unval, ih]

/-- `I[truth]` of the countermodel. -/
def truthD {V : Type} : Dom V → TV
  | .tt => .t
  | _ => .f

/-- `if` on an arbitrary proposition (classical decidability). -/
noncomputable def cite {α : Type} (p : Prop) (a b : α) : α := @ite α p (Classical.propDecidable p) a b

theorem cite_pos {α : Type} {p : Prop} (h : p) (a b : α) : cite p a b = a := by
  unfold cite; split
  · rfl
  · contradiction
theorem cite_neg {α : Type} {p : Prop} (h : ¬ p) (a b : α) : cite p a b = b := by
  unfold cite; split
  · contradiction
  · rfl

/-- A semantic structure (§3.2) satisfying every condition, for any RIF-DTB parameter, language
and partition: positional atoms are true exactly when `T` says so; equality is identity; frames,
membership and subclass atoms are false; lists are syntactic; built-ins follow RIF-DTB. -/
noncomputable def cm (P : DTB) (Lg : Lang) (K : Partition P)
    (T : Dom P.Val → List (Dom P.Val) → Prop) : SemStruct P Lg K where
  D := Dom P.Val
  Dind _ := True
  Dfunc _ := True
  ind_ne := ⟨.tt, trivial⟩
  func_ne := ⟨.tt, trivial⟩
  DTS := P.isDT
  DTS_required := P.required_isDT
  DTS_known _ h := h
  emb := .val
  emb_inj a b h := by injection h
  IC c := cite (P.isDT c.sym ∧ P.LS c.sym c.lex) (Dom.val (P.L c.sym c.lex)) (Dom.cst c)
  IV _ := .ff
  IF d args := cite (T d args) Dom.tt Dom.ff
  INF _ _ := .ff
  Ilist l := .lst l
  Itail l t := match t with
    | .lst m => .lst (l ++ m)
    | _ => .ff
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
  IC_ind _ _ := trivial
  IC_func _ _ := trivial
  IV_ind _ := trivial
  IF_func _ _ _ _ := trivial
  INF_set _ _ _ _ := rfl
  INF_func _ _ _ _ := trivial
  Ilist_ind _ _ := trivial
  Itail_ind _ _ _ _ _ := trivial
  Ilist_inj _ _ _ _ h := by injection h
  Ilist_disj _ _ _ _ _ _ h := by cases h
  Itail_list _ _ _ _ _ := rfl
  Iframe_bag _ _ _ _ := rfl
  VS_ind _ _ _ _ := trivial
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

/-! ### §3.6: local constants cannot be queried from another document -/

/-- `"http://example.com/ppp"^^rif:iri` -/
def pppC : Const := iriC "http://example.com/ppp"
/-- `"http://example.com/qqq"^^rif:iri` -/
def qqqC : Const := iriC "http://example.com/qqq"
/-- `"abc"^^rif:local` -/
def abcC : Const := ⟨"abc", rifLocal⟩
/-- another local constant -/
def abc2C : Const := ⟨"abc2", rifLocal⟩
/-- `"http://cde.example.org"^^rif:iri` -/
def cdeC : Const := iriC "http://cde.example.org"

/-- Δ': "one document, Δ', has the fact "http://example.com/ppp"^^rif:iri("abc"^^rif:local)" and
"also has the fact "http://example.com/ppp"^^rif:iri("http://cde.example.org"^^rif:iri)". -/
def dImported : Document :=
  { group := some (.group [.pos pppC [.const abcC], .pos pppC [.const cdeC]]) }

/-- Δ: imports Δ' and "has the rule "http://example.com/qqq"^^rif:iri(?X) :-
"http://example.com/ppp"^^rif:iri(?X)" (universally closed here; the spec writes it without
`Forall`, which is not a well-formed group member). -/
def dMain : Document :=
  { directives := [.imp none none "http://example.com/imported" none],
    group := some (.group [.forall ["X"] (.implies (.pos qqqC [.var "X"]) (.pos pppC [.var "X"]))]) }

/-- The language: the locator of Δ' resolves to Δ'. -/
def LgLoc : Lang :=
  ⟨[], fun s => if s = "http://example.com/imported" then some dImported else none,
   ⟨fun _ => true, fun _ => true⟩⟩

/-- Δ is a well-formed document whose imports are well-formed too. -/
example : wfDocumentB Reading.literal LgLoc 2 dMain = true := by decide

/-- The query `qqq("abc"^^rif:local)`. -/
def qLocal : Expr := .pos qqqC [.const abcC]
/-- The query `qqq("http://cde.example.org"^^rif:iri)`. -/
def qIri : Expr := .pos qqqC [.const cdeC]

/-- The only document imported into Δ is Δ'. -/
theorem imported_dMain {D : Document} (h : Imported LgLoc.resolve dMain D) : D = dImported := by
  cases h with
  | direct hd =>
    obtain ⟨i, m, l, hmem, hres⟩ := hd
    simp [dMain] at hmem
    obtain ⟨-, -, rfl⟩ := hmem
    simp [LgLoc] at hres
    exact hres.symm
  | step hd h2 =>
    obtain ⟨i, m, l, hmem, hres⟩ := hd
    simp [dMain] at hmem
    obtain ⟨-, -, rfl⟩ := hmem
    simp [LgLoc] at hres
    subst hres
    cases h2 with
    | direct hd' => obtain ⟨_, _, _, hm, _⟩ := hd'; simp [dImported] at hm
    | step hd' _ => obtain ⟨_, _, _, hm, _⟩ := hd'; simp [dImported] at hm

/-- The renaming of the countermodel: it renames `abc` to `abc2` in the query only. -/
def ρq : Renaming where
  ren φ c := if Expr.beq φ qLocal && c.sym == rifLocal then abc2C else c
  local_to_local φ c h := by
    by_cases hb : Expr.beq φ qLocal = true
    · simp [hb, h, abc2C]
    · simp [hb, h]
  nonlocal_fixed φ c h := by simp [h]

/-- The truth set of positional atoms in the countermodel: `ppp` and `qqq` hold of `abc` and of
`cde` (and nothing else holds). -/
def Tloc {V : Type} (d : Dom V) (args : List (Dom V)) : Prop :=
  (d = .cst pppC ∨ d = .cst qqqC) ∧ (args = [.cst abcC] ∨ args = [.cst cdeC])

/-- The countermodel's semantic structure. -/
noncomputable def Iloc (P : DTB) (K : Partition P) : SemStruct P LgLoc K := cm P LgLoc K Tloc

/-- A positional atom is true in the countermodel iff `Tloc` holds. -/
theorem Iloc_atom (d : (Iloc P K).D) (args : List (Iloc P K).D) :
    (Iloc P K).Itruth ((Iloc P K).IF d args) = TV.t ↔ @Tloc P.Val d args := by
  show truthD (cite (Tloc d args) Dom.tt Dom.ff) = TV.t ↔ _
  by_cases h : @Tloc P.Val d args
  · rw [cite_pos h]; simp [h, truthD]
  · rw [cite_neg h]; simp [h, truthD]

theorem ρq_main : ρq.app (Expr.group [.forall ["X"] (.implies (.pos qqqC [.var "X"])
    (.pos pppC [.var "X"]))]) = Expr.group [.forall ["X"] (.implies (.pos qqqC [.var "X"])
    (.pos pppC [.var "X"]))] := rfl

theorem ρq_imp : ρq.app (Expr.group [.pos pppC [.const abcC], .pos pppC [.const cdeC]]) =
    Expr.group [.pos pppC [.const abcC], .pos pppC [.const cdeC]] := rfl

theorem ρq_query : ρq.app qLocal = .pos qqqC [.const abc2C] := rfl

theorem Iloc_IC (hi : ¬ P.isDT rifIri) (hl : ¬ P.isDT rifLocal) (c : Const)
    (hc : c.sym = rifIri ∨ c.sym = rifLocal) : (Iloc P K).IC c = Dom.cst c := by
  show cite (P.isDT c.sym ∧ P.LS c.sym c.lex) _ _ = _
  apply cite_neg
  rcases hc with hc | hc <;> simp [hc, hi, hl]

/-- The countermodel satisfies Δ (and, through the import, Δ'). -/
theorem Iloc_model (hi : ¬ P.isDT rifIri) (hl : ¬ P.isDT rifLocal) :
    Models (⟨ρq, Iloc P K⟩ : MultiStruct P LgLoc K) (.doc dMain) := by
  have hppp := Iloc_IC (K := K) hi hl pppC (.inl rfl)
  have hqqq := Iloc_IC (K := K) hi hl qqqC (.inl rfl)
  have habc := Iloc_IC (K := K) hi hl abcC (.inr rfl)
  have hcde := Iloc_IC (K := K) hi hl cdeC (.inl rfl)
  refine ⟨?_, ?_⟩
  · simp only [groupTrue, dMain, ρq_main, SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal,
      SemStruct.TValAll, SemStruct.ev, SemStruct.evL, and_true]
    intro ν' _ _
    rw [Iloc_atom, Iloc_atom, hqqq, hppp]
    by_cases hX : ν' "X" = Dom.cst abcC
    · left; exact ⟨.inr rfl, .inl (by rw [hX]; exact rfl)⟩
    · by_cases hY : ν' "X" = Dom.cst cdeC
      · left; exact ⟨.inr rfl, .inr (by rw [hY]; exact rfl)⟩
      · right
        rintro ⟨-, h | h⟩
        · exact hX (List.cons.inj h).1
        · exact hY (List.cons.inj h).1
  · intro D hD
    rw [imported_dMain hD]
    simp only [groupTrue, dImported, ρq_imp, SemStruct.TValS, Expr.strip, Expr.stripL,
      SemStruct.TVal, SemStruct.TValAll, SemStruct.ev, SemStruct.evL, and_true]
    rw [Iloc_atom, Iloc_atom, hppp, habc, hcde]
    exact ⟨⟨.inl rfl, .inl rfl⟩, ⟨.inl rfl, .inr rfl⟩⟩

/-- RIF-BLD §3.6: "Δ |= "http://example.com/qqq"^^rif:iri("abc"^^rif:local) does not hold. This is
because the symbol "abc"^^rif:local in Δ' and Δ is treated as different constants by semantic
multi-structures." Proved by exhibiting a multi-structure (for any RIF-DTB parameter in which
rif:iri and rif:local are not datatypes, and any partition). -/
theorem local_not_entailed (hi : ¬ P.isDT rifIri) (hl : ¬ P.isDT rifLocal) :
    ¬ Entails P LgLoc K (.doc dMain) (.form qLocal) := by
  intro hent
  have hq := hent _ (Iloc_model (K := K) hi hl)
  simp only [Models, TValM, ρq_query, SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal,
    SemStruct.ev, SemStruct.evL] at hq
  rw [Iloc_atom, Iloc_IC hi hl qqqC (.inl rfl), Iloc_IC hi hl abc2C (.inr rfl)] at hq
  obtain ⟨-, h | h⟩ := hq
  · have := (List.cons.inj h).1; injection this with h'; exact absurd h' (by decide)
  · have := (List.cons.inj h).1; injection this with h'; exact absurd h' (by decide)

/-- RIF-BLD §3.6: "Then Δ |= "http://example.com/qqq"^^rif:iri("http://cde.example.org"^^rif:iri)
does hold." -/
theorem iri_entailed (hK : K.kind cdeC = .individual) :
    Entails P LgLoc K (.doc dMain) (.form qIri) := by
  intro M hM
  obtain ⟨hmain, himp⟩ := hM
  have hI := himp dImported (.direct ⟨none, none, "http://example.com/imported", by simp [dMain],
    by simp [LgLoc]⟩)
  simp only [groupTrue, dImported, Renaming.app, renameE, renameL, pppC, cdeC, iriC, ren_iri,
    SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal, SemStruct.TValAll, SemStruct.ev,
    SemStruct.evL] at hI
  obtain ⟨-, hfact, -⟩ := hI
  simp only [groupTrue, dMain, Renaming.app, renameE, renameL, pppC, qqqC, iriC, ren_iri,
    SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal, SemStruct.TValAll] at hmain
  obtain ⟨hrule, -⟩ := hmain
  let ν' : Var → M.I.D := fun v => if v = "X" then M.I.IC cdeC else M.I.IV v
  have h := hrule ν' (by intro v hv; simp at hv; simp [ν', hv])
    (by intro v; simp only [ν']; split
        · exact M.I.IC_ind _ hK
        · exact M.I.IV_ind v)
  simp only [SemStruct.TVal, SemStruct.ev, SemStruct.evL, ν', ite_true] at h
  simp only [Models, TValM, Renaming.app, qIri, renameE, renameL, qqqC, cdeC, iriC, ren_iri,
    SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal, SemStruct.ev, SemStruct.evL]
  rcases h with h | h
  · exact h
  · exact absurd hfact h

/-! ### Earlier audit, RIF-1: datatype constants are compared by value in BLD -/

/-- `ex:p` -/
def exP : Const := iriC "http://example.com/p"
/-- `ex:q` -/
def exQ : Const := iriC "http://example.com/q"

/-- The earlier audit's RIF-1 witness: `Document(Group(ex:p("01"^^xs:integer)
ex:q() :- ex:p("1"^^xs:integer)))`. -/
def rif1 : Document :=
  { group := some (.group [.pos exP [int "01"], .implies (.pos exQ []) (.pos exP [int "1"])]) }

/-- The witness is a well-formed, safe, strongly safe RIF-Core document. -/
example : wfDocumentB Reading.literal L0 1 rif1 = true ∧ Core.coreDocument rif1 = true := by decide

/-- RIF-1 reproduced on the full semantics: whenever RIF-DTB makes "01" and "1" two lexical forms
of the same xs:integer value, every model of the document satisfies `ex:q()`, because
"I[C]("lit"^^dt) = L[dt](lit)" (§3.2). -/
theorem rif1_bld_entails (hreq : P.required (xsNs ++ "integer"))
    (h01 : P.LS (xsNs ++ "integer") "01") (h1 : P.LS (xsNs ++ "integer") "1")
    (hval : P.L (xsNs ++ "integer") "01" = P.L (xsNs ++ "integer") "1") :
    Entails P Lg K (.doc rif1) (.form (.pos exQ [])) := by
  intro M hM
  obtain ⟨hg, -⟩ := hM
  simp only [groupTrue, rif1, Renaming.app, renameE, renameL, exP, exQ, iriC, int, ren_iri,
    ren_int, SemStruct.TValS, Expr.strip, Expr.stripL, SemStruct.TVal, SemStruct.TValAll,
    SemStruct.ev, SemStruct.evL] at hg
  obtain ⟨hfact, hrule, -⟩ := hg
  have hdts := M.I.DTS_required _ hreq
  have e01 := M.I.IC_dt ⟨"01", xsNs ++ "integer"⟩ hdts h01
  have e1 := M.I.IC_dt ⟨"1", xsNs ++ "integer"⟩ hdts h1
  simp only [Models, TValM, Renaming.app, renameE, renameL, exQ, iriC, ren_iri, SemStruct.TValS,
    Expr.strip, Expr.stripL, SemStruct.TVal, SemStruct.ev, SemStruct.evL]
  rcases hrule with h | h
  · exact h
  · exfalso; apply h
    rw [e1, ← hval, ← e01]
    exact hfact

/-! ### Earlier audit, RIF-2: a safe rule set that is not strongly safe -/

/-- Arities of the RIF-DTB schemas used here. -/
def arities (f : Const) : List Nat :=
  if f == func "numeric-add" || f == pred "iri-string" || f == pred "list-contains" ||
     f == pred "numeric-greater-than" || f == func "subtract-dateTimes" then [2]
  else if f == func "days-from-duration" then [1] else []

/-- Safety parameters for the examples: RIF-DTB binding patterns; the functions used are RIF-DTB
functions and none of them is a casting function. -/
def sp : Core.SafetyParams :=
  ⟨Core.dtbPatterns arities, fun f => f == func "numeric-add" || f == func "subtract-dateTimes" ||
    f == func "days-from-duration", fun _ => false⟩

/-- `ex:a` -/
def exA : Const := iriC "http://example.com/a"

/-- The earlier audit's RIF-2 rule (the WG test "Chaining strategy numeric-add 1"):
`Forall ?x (ex:a(External(func:numeric-add(?x 1))) :- ex:a(?x))`, with the fact `ex:a(1)`. -/
def rif2 : Expr :=
  .group [.pos exA [int "1"],
          .forall ["x"] (.implies (.pos exA [.external (.pos (func "numeric-add") [.var "x", int "1"])])
                                  (.pos exA [.var "x"]))]

/-- RIF-2 reproduced: the rule set is well-formed RIF-Core and safe (§6.1, both readings) but not
strongly safe (§6.2): its dependency graph has the cycle `(a,1)/1 → (a,1)/1` labelled
`{func:numeric-add}`. -/
theorem rif2_safe_not_strongly_safe :
    Core.wfCore Reading.literal L0 rif2 = true ∧
    Core.safeGroup Reading.literal sp.patterns rif2 = true ∧
    Core.safeGroup Reading.intended sp.patterns rif2 = true ∧
    Core.stronglySafeR Reading.literal sp (Core.implsOf rif2) = false ∧
    Core.stronglySafeR Reading.intended sp (Core.implsOf rif2) = false := by decide

/-- Example 1 of RIF-BLD is safe and strongly safe. -/
example : Core.safeGroup Reading.literal sp.patterns (.group [ex1rule, ex1fact]) = true ∧
    Core.stronglySafeR Reading.literal sp (Core.implsOf (.group [ex1rule, ex1fact])) = true := by
  decide

/-- Example 4a of RIF-BLD is safe (all its variables are bound through atoms and the all-`b`
patterns of the built-ins). -/
example : Core.safeRule Reading.literal sp.patterns ex4a = true := by decide

/-! ### RIF-Core §6.1 worked example -/

/-- `ex:p` / `ex:q` of the safeness example. -/
def sp1 : Const := iriC "http://example.com/p"
/-- `ex:q` -/
def sq1 : Const := iriC "http://example.com/q"

/-- RIF-Core §6.1 Example: `Forall ?x ?y ?z ?u (ex:p(?x) :- Or( And( ex:q(?z)
External(pred:iri-string(?x ?z))) And( ?x=?y ?y=?u ex:q(?u))))`. -/
def safeEx : Expr :=
  .forall ["x", "y", "z", "u"]
    (.implies (.pos sp1 [.var "x"])
      (.or [.and [.pos sq1 [.var "z"], .external (.pos (pred "iri-string") [.var "x", .var "z"])],
            .and [.equal (.var "x") (.var "y"), .equal (.var "y") (.var "u"), .pos sq1 [.var "u"]]]))

/-- The body of the example. -/
def safeExBody : Expr :=
  .or [.and [.pos sq1 [.var "z"], .external (.pos (pred "iri-string") [.var "x", .var "z"])],
       .and [.equal (.var "x") (.var "y"), .equal (.var "y") (.var "u"), .pos sq1 [.var "u"]]]

/-- "One can verify that this formula is safe": ?x is safe in the body; ?x, ?y, ?z and ?u are all
bound in the body; hence the rule is safe (both readings). -/
theorem safeness_example :
    Core.safeIn safeExBody "x" = true ∧
    (["x", "y", "z", "u"].all (Core.boundIn Reading.literal sp.patterns safeExBody)) = true ∧
    Core.safeRule Reading.literal sp.patterns safeEx = true ∧
    Core.safeRule Reading.intended sp.patterns safeEx = true := by decide

/-- Without the pattern (u, b) of `pred:iri-string` (only the all-`b` pattern), ?x would not be bound in the first disjunct:
with only all-`b` patterns the rule is unsafe. -/
example : Core.safeRule Reading.literal (fun _ => [[.b, .b]]) safeEx = false := by
  decide

/-- A head variable that does not occur in the body is not safe. -/
example : Core.safeRule Reading.literal sp.patterns
    (.forall ["x", "y"] (.implies (.pos sp1 [.var "x"]) (.pos sq1 [.var "y"]))) = false := by decide

/-- Observation (constants are never "bound"): `ex:p(?x) :- ?x = 1` is unsafe under the literal
§6.1 definitions (the constant 1 is not bound, so ?x is not bound) and safe under the intended
reading. -/
theorem constant_binding_literal_vs_intended :
    Core.safeRule Reading.literal sp.patterns
      (.forall ["x"] (.implies (.pos sp1 [.var "x"]) (.equal (.var "x") (int "1")))) = false ∧
    Core.safeRule Reading.intended sp.patterns
      (.forall ["x"] (.implies (.pos sp1 [.var "x"]) (.equal (.var "x") (int "1")))) = true := by
  decide

/-- Observation (index slip in §6.2): `ex:p(?y) :- And(ex:p(?x) External(pred:iri-string(?y
External(func:numeric-add(?x 1)))))`. Read literally ("p[i]=u ... such that p[i]=b") the
external atom contributes no variable dependency and the rule set counts as strongly safe;
reading p[j]=b, the cycle `(p,1)/1 → (p,1)/1` labelled `{func:numeric-add}` appears. -/
theorem strong_safeness_index_slip :
    Core.stronglySafeR Reading.literal sp
      [(.pos sp1 [.var "y"], .and [.pos sp1 [.var "x"], .external (.pos (pred "iri-string")
        [.var "y", .external (.pos (func "numeric-add") [.var "x", int "1"])])])] = true ∧
    Core.stronglySafeR Reading.intended sp
      [(.pos sp1 [.var "y"], .and [.pos sp1 [.var "x"], .external (.pos (pred "iri-string")
        [.var "y", .external (.pos (func "numeric-add") [.var "x", int "1"])])])] = false := by
  decide

/-- RIF-Core §2.5: "no symbol in RIF-Core can occur in the context of an (uninterpreted) function
symbol" — checked on Example 4a. -/
example : ((occ true ex4a).all fun p => p.2 != .plainFunc) = true := by decide

/-- RIF-Core EBNF accepts Example 1 and rejects named arguments. -/
example : Core.Ebnf.Group (.group [ex1rule, ex1fact]) = true ∧
    Core.Ebnf.FORMULA (.namedP (cpt "book") [("a", int "1")]) = false := by decide

end Examples
end Owl2Verify.SemWeb.Full.RifBldCore
