import LeanSemanticWeb.Specs.RifFldSwc.FldSyntax

/-!
# RIF Framework for Logic Dialects (Second Edition): semantic framework

Lean translation of Section 3 (Semantic Framework), Section 5 (Conformance) and
Appendix 9 (Herbrand subframework) of <https://www.w3.org/TR/rif-fld/>.

Modelling conventions:

* A semantic structure (§3.4) is split into its raw mappings (`Interp`) and the
  conditions §3.4 and §3.6 impose on them (`StructConds`, `TValConds`, `AggrConds`).
* The term-interpreting mapping `I(·)` is the function `ev`, defined for a whole
  family of structures (a context `Ctx`) so that remote terms `φ@r` (§3.7) can switch
  to the structure adorned with `I(r)`. A single structure is the one-element context
  in which no structure is adorned.
* Where the specification says a value is "indeterminate (i.e., it can be any element
  of the domain D)", the structure carries an arbitrary function `Iindet` giving that
  value; quantifying over structures quantifies over these choices.
* `TVal_I(φ)` for a non-document formula term is `Itruth(I(φ))` (§3.6: every clause of
  the truth valuation has this form); the restrictions of §3.6 are the fields of
  `TValConds`. They are imposed for all terms and all variable assignments (see
  coverage notes).
* The unique external schema that a well-formed external term instantiates (§2.5:
  "it can be an instantiation of at most one external schema") is selected by the
  function `extSchema` of `SemLang`, specified by soundness and completeness fields.
  The argument values `I(s1), ..., I(sn)` are computed by matching the schema pattern
  τ against the term (`coll`).
-/

namespace LeanSemanticWeb.Specs.RifFldSwc.Fld

/-! ## §3.2 Truth values -/

/-- §3.2 Definition (Set of truth values). "Each RIF dialect must define the set of
truth values, denoted by TV. This set must have a partial order, called the truth
order ... TV must be a complete lattice with respect to <t ... TV is required to have
two distinguished elements, f and t, such that f ≤t elt and elt ≤t t ... TV has an
operator of negation, ~: TV → TV, such that ~ is a self-inverse function ... ~ is
anti-monotonic". The clause "~t = f" is derived (`TruthValues.neg_t`), as the text
says ("follows from the earlier ones"). Subsets of TV are predicates. -/
structure TruthValues where
  TV : Type
  le : TV → TV → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  lub : (TV → Prop) → TV
  glb : (TV → Prop) → TV
  lub_upper : ∀ S x, S x → le x (lub S)
  lub_least : ∀ S y, (∀ x, S x → le x y) → le (lub S) y
  glb_lower : ∀ S x, S x → le (glb S) x
  glb_greatest : ∀ S y, (∀ x, S x → le y x) → le y (glb S)
  f : TV
  t : TV
  f_le : ∀ x, le f x
  le_t : ∀ x, le x t
  neg : TV → TV
  neg_neg : ∀ x, neg (neg x) = x
  neg_anti : ∀ x y, le x y → le (neg y) (neg x)

namespace TruthValues
variable (T : TruthValues)

/-- §3.2 "a <t b" as the strict part of ≤t. -/
def lt (a b : T.TV) : Prop := T.le a b ∧ a ≠ b

/-- glb of a finite list of truth values. -/
def glbL (l : List T.TV) : T.TV := T.glb (fun x => x ∈ l)
/-- lub of a finite list of truth values. -/
def lubL (l : List T.TV) : T.TV := T.lub (fun x => x ∈ l)

/-- §3.2 "~t = f (and thus ~f = t). The last condition follows from the earlier ones
and is listed for didactic purposes only." Proved. -/
theorem neg_t : T.neg T.t = T.f := by
  apply T.le_antisymm _ _ _ (T.f_le _)
  have h := T.neg_anti _ _ (T.le_t (T.neg T.f))
  rw [T.neg_neg] at h
  exact h

theorem neg_f : T.neg T.f = T.t := by
  rw [← T.neg_t, T.neg_neg]

/-- The empty glb is t ("TValI(And()) = t" relies on this). -/
theorem glbL_nil : T.glbL [] = T.t :=
  T.le_antisymm _ _ (T.le_t _) (T.glb_greatest _ _ (fun x hx => by cases hx))

/-- The empty lub is f ("TValI(Or()) = f"). -/
theorem lubL_nil : T.lubL [] = T.f :=
  T.le_antisymm _ _ (T.lub_least _ _ (fun x hx => by cases hx)) (T.f_le _)

/-- glb only depends on the set of list members (duplicates do not matter). -/
theorem glbL_congr (l l' : List T.TV) (h : ∀ x, x ∈ l ↔ x ∈ l') : T.glbL l = T.glbL l' := by
  unfold glbL
  have : (fun x => x ∈ l) = (fun x => x ∈ l') := funext (fun x => propext (h x))
  rw [this]

theorem glbL_single (x : T.TV) : T.glbL [x] = x := by
  apply T.le_antisymm
  · exact T.glb_lower _ _ (List.mem_singleton.2 rfl)
  · exact T.glb_greatest _ _ (fun y hy => by rw [List.mem_singleton.1 hy]; exact T.le_refl _)

end TruthValues

open Classical in
/-- The two-valued truth values of RIF-BLD: `false <t true`, negation is `not`. -/
noncomputable def TwoValued : TruthValues where
  TV := Bool
  le a b := a = true → b = true
  le_refl _ h := h
  le_trans _ _ _ h1 h2 h := h2 (h1 h)
  le_antisymm a b h1 h2 := by cases a <;> cases b <;> simp_all
  lub S := if S true then true else false
  glb S := if S false then false else true
  lub_upper S x hx := by
    intro hxt; subst hxt; simp [hx]
  lub_least S y h := by
    intro hl
    by_cases hs : S true
    · exact h true hs rfl
    · simp [hs] at hl
  glb_lower S x hx := by
    intro hg
    by_cases hs : S false
    · simp [hs] at hg
    · cases x
      · exact absurd hx hs
      · rfl
  glb_greatest S y h := by
    intro hy
    by_cases hs : S false
    · exact absurd (h false hs hy) (by simp)
    · simp [hs]
  f := false
  t := true
  f_le _ h := by cases h
  le_t _ _ := rfl
  neg := not
  neg_neg x := by cases x <;> rfl
  neg_anti x y h := by cases x <;> cases y <;> simp_all

/-- §3.2 example: "well-founded negation, requires three truth values: t, f, and u
(undefined), where f <t u <t t ... The negation operator ~ is then defined to be the
identity on the new truth values". -/
inductive TV3 where
  | f | u | t
  deriving DecidableEq

def TV3.rank : TV3 → Nat
  | .f => 0
  | .u => 1
  | .t => 2

theorem TV3.rank_inj (a b : TV3) (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp_all [TV3.rank]

open Classical in
/-- The three-valued truth values f <t u <t t with ~u = u. -/
noncomputable def ThreeValued : TruthValues where
  TV := TV3
  le a b := a.rank ≤ b.rank
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b h1 h2 := TV3.rank_inj a b (Nat.le_antisymm h1 h2)
  lub S := if S .t then .t else if S .u then .u else .f
  glb S := if S .f then .f else if S .u then .u else .t
  lub_upper S x hx := by
    cases x
    · simp [TV3.rank]
    · by_cases ht : S .t
      · simp [ht, TV3.rank]
      · simp [ht, hx, TV3.rank]
    · simp [hx, TV3.rank]
  lub_least S y h := by
    by_cases ht : S .t
    · simp only [ht, if_true]; exact h _ ht
    · by_cases hu : S .u
      · simp only [ht, hu, if_true, if_false]; exact h _ hu
      · simp [ht, hu, TV3.rank]
  glb_lower S x hx := by
    cases x
    · simp [hx, TV3.rank]
    · by_cases hf : S .f
      · simp [hf, TV3.rank]
      · simp [hf, hx, TV3.rank]
    · by_cases hf : S .f
      · simp [hf, TV3.rank]
      · by_cases hu : S .u <;> simp [hf, hu, TV3.rank]
  glb_greatest S y h := by
    by_cases hf : S .f
    · simp only [hf, if_true]; exact h _ hf
    · by_cases hu : S .u
      · simp only [hf, hu, if_true, if_false]; exact h _ hu
      · simp only [hf, hu, if_false]
        cases y with
        | t => exact Nat.le_refl _
        | u => exact Nat.le_succ _
        | f => exact Nat.zero_le _
  f := .f
  t := .t
  f_le x := Nat.zero_le _
  le_t x := by cases x <;> simp [TV3.rank]
  neg := fun | .f => .t | .u => .u | .t => .f
  neg_neg x := by cases x <;> rfl
  neg_anti x y h := by cases x <;> cases y <;> simp_all [TV3.rank]

/-! ## §3.3 Datatypes -/

/-- §3.3 Definition (Datatype). "A datatype is a symbol space that has an associated
set, called the value space, and a mapping from the lexical space of the symbol space
to the value space, called lexical-to-value-space mapping." Value spaces live in a
common universe `Val`; a semantic structure embeds `Val` into its domain
(`Interp.ofVal`), which is how "VSdt ⊆ D" is expressed. -/
structure Datatype (Val : Type) where
  id : String
  LS : String → Prop
  VS : Val → Prop
  L2V : String → Val
  L2V_mem : ∀ s, LS s → VS (L2V s)

/-! ## §3.4 Semantic structures -/

/-- The syntactic parameters the semantics needs: alphabet, symbol spaces, signature
context (with its external schemas), and the selection `extSchema` of the unique
schema an external term instantiates (§2.5 coherence). -/
structure SemLang where
  A : Alphabet
  N : Type
  SS : SymbolSpaces A
  G : SigCtx A N
  extSchema : A.Locator → Term A → Option (Schema A)
  extSchema_sound : ∀ loc t σ, extSchema loc t = some σ → G.E σ ∧ Instantiates t loc σ
  extSchema_complete : ∀ loc t σ, G.E σ → Instantiates t loc σ → ∃ σ', extSchema loc t = some σ'

/-- §3.4 Definition (Semantic structure), the mappings of
`<TV, DTS, D, IC, IV, IF, INF, Ilist, Itail, Iframe, Isub, Iisa, I=, Iexternal,
Iconnective, Itruth>`. `D` is the domain (a type parameter; non-emptiness is
witnessed by any value, e.g. `IC c`). Extra components: `Inew` interprets NEWTERM
kinds ("The dialect might introduce additional terms and their interpretation"),
`Iindet` supplies the "indeterminate" values, `ofVal` embeds the datatype value
universe ("VSdt ⊆ D"), `Dsg` gives the signature domains ("For every signature, sg,
supported by a dialect, there is a subset Dsg ⊆ D"). Bags are lists; permutation
invariance is required in `StructConds`. -/
structure Interp (L : SemLang) (T : TruthValues) (Val : Type) (D : Type) where
  /-- "IC maps Const to elements of D." -/
  IC : L.A.Const → D
  /-- "IV maps Var to elements of D." -/
  IV : L.A.Var → D
  /-- "IF maps D to total functions D* → D" -/
  IF : D → List D → D
  /-- "INF ... is a total mapping from D to the set of total functions of the form
  SetOfFiniteBags(ArgNames × D) → D." -/
  INF : D → List (L.A.ArgName × D) → D
  /-- "Ilist : D* → D" -/
  Ilist : List D → D
  /-- "Itail : D+×D → D" -/
  Itail : List D → D → D
  /-- "Iframe is a total mapping from D to total functions of the form
  SetOfFiniteBags(D × D) → D." -/
  Iframe : D → List (D × D) → D
  /-- "Isub ... is a total function D × D → D." -/
  Isub : D → D → D
  /-- "Iisa ... is a total function D × D → D." -/
  Iisa : D → D → D
  /-- "I= is a total function D × D → D." -/
  Ieq : D → D → D
  /-- "Iexternal is a mapping from the coherent set of schemas for externally defined
  terms to total functions D* → D." -/
  Iexternal : Schema L.A → List D → D
  /-- "Iconnective is a mapping that assigns every connective, quantifier, or aggregate
  symbol a function D* → D." -/
  Iconnective : Sum (LogSym L.A) (AggrSym L.A) → List D → D
  /-- "Itruth is a total mapping D → TV." -/
  Itruth : D → T.TV
  Inew : L.A.NewTermKind → List D → D
  Iindet : Term L.A → D
  ofVal : Val → D
  Dsg : L.N → D → Prop

/-- A family of semantic structures over one domain, with the partial map from
adornments to structures (§3.7). A single structure is the family with one member
and no adornments (`Ctx.single`). -/
structure Ctx (L : SemLang) (T : TruthValues) (Val : Type) (D : Type) where
  M : Type
  str : M → Interp L T Val D
  lookup : D → Option M

def Ctx.single {L : SemLang} {T : TruthValues} {Val D : Type} (I : Interp L T Val D) : Ctx L T Val D :=
  ⟨Unit, fun _ => I, fun _ => none⟩

mutual
/-- Number of constructors in a term (bound for the evaluation fuel). -/
def termSize {A : Alphabet} : Term A → Nat
  | .const _ => 1
  | .var _ => 1
  | .pos t args => termSize t + termSizeL args + 1
  | .named t args => termSize t + termSizeN args + 1
  | .list ts => termSizeL ts + 1
  | .openList ts t => termSizeL ts + termSize t + 1
  | .eq t s => termSize t + termSize s + 1
  | .mem t s => termSize t + termSize s + 1
  | .sub t s => termSize t + termSize s + 1
  | .frame t sl => termSize t + termSizeP sl + 1
  | .ext t _ => termSize t + 1
  | .fml _ args => termSizeL args + 1
  | .aggr _ b => termSize b + 1
  | .remote φ r => termSize φ + termSize r + 1
  | .newT _ args => termSizeL args + 1
  | .annot _ _ t => termSize t + 1
def termSizeL {A : Alphabet} : List (Term A) → Nat
  | [] => 0
  | t :: ts => termSize t + termSizeL ts
def termSizeN {A : Alphabet} : List (A.ArgName × Term A) → Nat
  | [] => 0
  | (_, t) :: ts => termSize t + termSizeN ts
def termSizeP {A : Alphabet} : List (Term A × Term A) → Nat
  | [] => 0
  | (a, b) :: ts => termSize a + termSize b + termSizeP ts
end

/-- Purely syntactic matching of a schema pattern τ against a term t: the subterms of
`t` at the variable positions of τ (§2.5 "t can be obtained from τ by a simultaneous
substitution ?X1/s1 ... ?Xn/sn": these are the `si`). -/
def matchF {A : Alphabet} : Nat → Term A → Term A → List (A.Var × Term A)
  | 0, _, _ => []
  | n + 1, τ, t =>
    let mL := fun (gs ts : List (Term A)) => (gs.zip ts).flatMap (fun p => matchF n p.1 p.2)
    match τ, t with
    | .var x, t => [(x, t)]
    | .pos g gs, .pos f args => matchF n g f ++ mL gs args
    | .named g gs, .named f args => matchF n g f ++ mL (gs.map Prod.snd) (args.map Prod.snd)
    | .list gs, .list ts => mL gs ts
    | .openList gs g, .openList ts u => mL gs ts ++ matchF n g u
    | .eq g h, .eq a b => matchF n g a ++ matchF n h b
    | .mem g h, .mem a b => matchF n g a ++ matchF n h b
    | .sub g h, .sub a b => matchF n g a ++ matchF n h b
    | .frame g gs, .frame o sl =>
        matchF n g o ++ mL (gs.map Prod.fst) (sl.map Prod.fst) ++ mL (gs.map Prod.snd) (sl.map Prod.snd)
    | .ext g _, .ext u _ => matchF n g u
    | .fml _ gs, .fml _ args => mL gs args
    | .aggr _ g, .aggr _ b => matchF n g b
    | .remote g h, .remote φ r => matchF n g φ ++ matchF n h r
    | .newT _ gs, .newT _ args => mL gs args
    | _, _ => []

/-- Matching with fuel `termSize τ`. -/
def matchSchema {A : Alphabet} (τ t : Term A) : List (A.Var × Term A) := matchF (termSize τ) τ t

/-- Look up a variable's value in an association list. -/
def assocFind {V E : Type} [DecidableEq V] : List (V × E) → V → Option E
  | [], _ => none
  | (x, d) :: rest, v => if x = v then some d else assocFind rest v

variable {L : SemLang} {T : TruthValues} {Val D : Type}

/-- §3.4 the term-interpreting mapping `I(·)` ("We also define the following
term-interpreting mapping on well-formed terms, which we denote using the same symbol
I"), and §3.7 `IÎ(·)` for remote terms. `evF n C m IV t` is the value of `t` in
structure `m` of the context under variable assignment `IV`, computed with fuel `n`
(`ev` supplies `termSize t`, which suffices because every recursive call is on a
strictly smaller term; modelling device only).

* `I(k) = IC(k)`, `I(?v) = IV(?v)`, `I(f(t1 ... tn)) = IF(I(f))(I(t1),...,I(tn))`,
  `I(f(s1->v1 ...)) = INF(I(f))({<s1,I(v1)>,...})`, `I(List(t1 ... tn)) = Ilist(...)`,
  `I(List(t1 ... tn | t)) = Itail(I(t1), ..., I(tn), I(t))`,
  `I(o[a1->v1 ...]) = Iframe(I(o))({<I(a1),I(v1)>, ...})`, `I(c1##c2) = Isub(...)`,
  `I(o#c) = Iisa(...)`, `I(x=y) = I=(...)`;
* "I(External(t loc)) = Iexternal(σ)(I(s1), ..., I(sn)), if External(t loc) is an
  instantiation of the external schema σ = (?X1 ... ?Xn; τ; loc) by substitution
  ?X1/s1 ... ?Xn/sn";
* "I(S(t1 ... tn)) = Iconnective(S)(I(t1) ... I(tn))" (aggregates: n = 1);
* remote: "Let I(r) = d. If Îset has no semantic structure adorned with d, the value
  of IÎ(φ) is indeterminate ... Otherwise, let J ∈ Îset be the structure adorned with
  d ... IÎ(φ) to be JÎ(ψ)", evaluated with J's own variable assignment JV;
* annotations are stripped (§3.5). -/
def evF (C : Ctx L T Val D) : Nat → C.M → (L.A.Var → D) → Term L.A → D
  | 0, m, _, t => (C.str m).Iindet t
  | n + 1, m, IV, t =>
    match t with
    | .const c => (C.str m).IC c
    | .var v => IV v
    | .pos f args => (C.str m).IF (evF C n m IV f) (args.map (evF C n m IV))
    | .named f args => (C.str m).INF (evF C n m IV f) (args.map (fun p => (p.1, evF C n m IV p.2)))
    | .list ts => (C.str m).Ilist (ts.map (evF C n m IV))
    | .openList ts u => (C.str m).Itail (ts.map (evF C n m IV)) (evF C n m IV u)
    | .eq a b => (C.str m).Ieq (evF C n m IV a) (evF C n m IV b)
    | .mem a b => (C.str m).Iisa (evF C n m IV a) (evF C n m IV b)
    | .sub a b => (C.str m).Isub (evF C n m IV a) (evF C n m IV b)
    | .frame o sl => (C.str m).Iframe (evF C n m IV o) (sl.map (fun p => (evF C n m IV p.1, evF C n m IV p.2)))
    | .ext u lo =>
      match extLoc L.G.iriOf u lo with
      | none => (C.str m).Iindet t
      | some loc =>
        match L.extSchema loc u with
        | none => (C.str m).Iindet t
        | some σ =>
          let ss := matchSchema σ.τ u
          (C.str m).Iexternal σ (σ.vars.map (fun x =>
            match assocFind ss x with
            | some s => evF C n m IV s
            | none => (C.str m).Iindet (.var x)))
    | .fml S args => (C.str m).Iconnective (.inl S) (args.map (evF C n m IV))
    | .aggr s b => (C.str m).Iconnective (.inr s) [evF C n m IV b]
    | .remote φ r =>
      match C.lookup (evF C n m IV r) with
      | some J => evF C n J (C.str J).IV φ
      | none => (C.str m).Iindet t
    | .newT k args => (C.str m).Inew k (args.map (evF C n m IV))
    | .annot _ _ u => evF C n m IV u

/-- `I(t)` / `IÎ(t)`: evaluation with sufficient fuel. -/
def ev (C : Ctx L T Val D) (m : C.M) (IV : L.A.Var → D) (t : Term L.A) : D :=
  evF C (termSize t) m IV t

/-- `I(t)` in a single structure under assignment `IV`. -/
def Interp.eval (I : Interp L T Val D) (IV : L.A.Var → D) (t : Term L.A) : D :=
  ev (Ctx.single I) () IV t

/-- §3.6 truth valuation of a non-document formula term: `TValI(φ) = Itruth(I(φ))`. -/
def tvWith (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (IV : L.A.Var → D)
    (t : Term L.A) : T.TV :=
  I.Itruth (evf IV t)

/-- The variable assignments `I*V` that "coincide with IV on all variables except,
possibly, on ?v1,... ,?vn" (§3.6 Quantification). -/
def AgreeOff (vs : List L.A.Var) (IV IV' : L.A.Var → D) : Prop := ∀ y, y ∉ vs → IV y = IV' y

/-- §3.4 "The function Ilist is injective", "Ilist(D*) ... is disjoint from the value
spaces of all data types in DTS", "Itail(a1, ..., ak, Ilist(ak+1, ..., ak+m)) =
Ilist(a1, ..., ak, ak+1, ..., ak+m)"; bag semantics of INF and Iframe; "The effect
of signatures" (nine bullets); "The effect of datatypes" ("VSdt ⊆ D", "IC("lit"^^dt)
= Ldt(lit)"); and the built-in requirement of `Iexternal` ("If σ is a schema of a
RIF built-in ... Iexternal(σ) is specified in [RIF-DTB]"), the latter as the
parameter `builtin`. -/
structure StructConds (DTS : List (Datatype Val))
    (builtin : Schema L.A → (List D → D) → (D → T.TV) → Prop) (I : Interp L T Val D) : Prop where
  ofVal_inj : ∀ v w, I.ofVal v = I.ofVal w → v = w
  ilist_inj : ∀ l l', I.Ilist l = I.Ilist l' → l = l'
  ilist_disj : ∀ dt ∈ DTS, ∀ v, dt.VS v → ∀ l, I.Ilist l ≠ I.ofVal v
  itail : ∀ as bs, as ≠ [] → I.Itail as (I.Ilist bs) = I.Ilist (as ++ bs)
  INF_bag : ∀ d l l', l.Perm l' → I.INF d l = I.INF d l'
  Iframe_bag : ∀ d l l', l.Perm l' → I.Iframe d l = I.Iframe d l'
  /-- "If sg < sg' then Dsg⊆Dsg'." -/
  sig_mono : ∀ sg sg', L.G.SN.lt sg sg' → ∀ d, I.Dsg sg d → I.Dsg sg' d
  /-- "If k is a constant that has signature sg then IC(k) ∈ Dsg." -/
  sig_const : ∀ k sg, L.G.constSig k sg → I.Dsg sg (I.IC k)
  /-- "If ?v is a variable that has signature sg then IV(?v) ∈ Dsg." -/
  sig_var : ∀ v, I.Dsg (L.G.varSig v) (I.IV v)
  /-- "If sg has an arrow expression of the form (s1 ... sn)⇒s then, for every d∈Dsg,
  IF(d) must map Ds1× ... ×Dsn to Ds." -/
  sig_pos : ∀ sg ss s, HasArrow L.G.Sg sg (.pos ss s) → ∀ d, I.Dsg sg d →
    ∀ ds : List D, ds.length = ss.length → (∀ p ∈ ds.zip ss, I.Dsg p.2 p.1) → I.Dsg s (I.IF d ds)
  /-- "If sg has an arrow expression of the form (p1->s1 ... pn->sn)⇒s then, for every
  d∈Dsg, INF(d) must map the set {<p1,Ds1>, ..., <pn,Dsn>} to Ds." -/
  sig_named : ∀ sg ps s, HasArrow L.G.Sg sg (.named ps s) → ∀ d, I.Dsg sg d →
    ∀ ds : List D, ds.length = ps.length → (∀ p ∈ ds.zip ps, I.Dsg p.2.2 p.1) →
    I.Dsg s (I.INF d ((ps.map Prod.fst).zip ds))
  /-- "If the signature -> has arrow expressions (sg,s1,r1)⇒k, ..., (sg,sn,rn)⇒k, then,
  for every d∈Dsg, Iframe(d) must map {<Ds1,Dr1>, ..., <Dsn,Drn>} to Dk." -/
  sig_frame : ∀ sg k (prs : List (D × D)), (∀ p ∈ prs, ∃ s r, HasArrow L.G.Sg L.G.SN.frame (.pos [sg, s, r] k) ∧
      I.Dsg s p.1 ∧ I.Dsg r p.2) → ∀ d, I.Dsg sg d → I.Dsg k (I.Iframe d prs)
  /-- "If the signature # has an arrow expression (s r)⇒k then Iisa must map Ds×Dr to Dk." -/
  sig_isa : ∀ s r k, HasArrow L.G.Sg L.G.SN.isa (.pos [s, r] k) → ∀ a b, I.Dsg s a → I.Dsg r b → I.Dsg k (I.Iisa a b)
  /-- "If the signature ## has an arrow expression (s s)⇒k then Isub must map Ds×Ds to Dk." -/
  sig_sub : ∀ s k, HasArrow L.G.Sg L.G.SN.sub (.pos [s, s] k) → ∀ a b, I.Dsg s a → I.Dsg s b → I.Dsg k (I.Isub a b)
  /-- "If the signature = has an arrow expression (s s)⇒k then I= must map Ds×Ds to Dk." -/
  sig_eq : ∀ s k, HasArrow L.G.Sg L.G.SN.eq (.pos [s, s] k) → ∀ a b, I.Dsg s a → I.Dsg s b → I.Dsg k (I.Ieq a b)
  /-- "For each constant "lit"^^dt such that lit ∈ LSdt, IC("lit"^^dt) = Ldt(lit)." -/
  datatype : ∀ dt ∈ DTS, ∀ lit, dt.LS lit → I.IC (L.SS.mkConst lit dt.id) = I.ofVal (dt.L2V lit)
  /-- built-in functions and predicates behave as [RIF-DTB] says (parameter) -/
  builtins : ∀ σ, L.G.E σ → builtin σ (I.Iexternal σ) I.Itruth

/-- §3.6 Definition (Truth valuation): the restrictions "on Itruth and the mapping I,
which are expressed via TValI", for an evaluation function `evf` (the single-structure
`I(·)` or, inside a multi-structure, `IÎ(·)`). -/
structure TValConds (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) : Prop where
  /-- "Itruth(I(x = y)) = t if I(x) = I(y) and Itruth(I(x = y)) = f otherwise." -/
  eq_t : ∀ IV x y, evf IV x = evf IV y → tvWith I evf IV (.eq x y) = T.t
  eq_f : ∀ IV x y, evf IV x ≠ evf IV y → tvWith I evf IV (.eq x y) = T.f
  /-- "glbt(TValI(c1 ## c2), TValI(c2 ## c3)) ≤t TValI(c1 ## c3)." -/
  sub_trans : ∀ IV c1 c2 c3,
    T.le (T.glbL [tvWith I evf IV (.sub c1 c2), tvWith I evf IV (.sub c2 c3)]) (tvWith I evf IV (.sub c1 c3))
  /-- "glbt(TValI(o # cl), TValI(cl ## scl)) ≤t TValI(o # scl)." -/
  isa_sub : ∀ IV o cl scl,
    T.le (T.glbL [tvWith I evf IV (.mem o cl), tvWith I evf IV (.sub cl scl)]) (tvWith I evf IV (.mem o scl))
  /-- "TValI(o[a1->v1 ... ak->vk]) = glbt(TValI(o[a1->v1]), ..., TValI(o[ak->vk]))." -/
  frame : ∀ IV o sl, tvWith I evf IV (.frame o sl) = T.glbL (sl.map (fun p => tvWith I evf IV (.frame o [p])))
  /-- "Conjunction: TValI(And(c1 ... cn)) = glbt(TValI(c1), ..., TValI(cn))." -/
  and_ : ∀ IV cs, tvWith I evf IV (Term.And cs) = T.glbL (cs.map (tvWith I evf IV))
  /-- "Disjunction: TValI(Or(c1 ... cn)) = lubt(TValI(c1), ..., TValI(cn))." -/
  or_ : ∀ IV cs, tvWith I evf IV (Term.Or cs) = T.lubL (cs.map (tvWith I evf IV))
  /-- "Negation: TValI(Neg Neg φ) = TValI(φ)" -/
  negneg : ∀ IV φ, tvWith I evf IV (Term.Neg (Term.Neg φ)) = tvWith I evf IV φ
  /-- "and TValI(Naf φ) = ~TValI(φ)." -/
  naf : ∀ IV φ, tvWith I evf IV (Term.Naf φ) = T.neg (tvWith I evf IV φ)
  /-- "TValI(Exists ?v1 ... ?vn (φ)) = lubt(TValI*(φ))" over all I* differing from I at
  most on IV(?v1..?vn). -/
  exists_ : ∀ IV vs φ, tvWith I evf IV (Term.Exists vs φ) =
    T.lub (fun x => ∃ IV', AgreeOff vs IV IV' ∧ x = tvWith I evf IV' φ)
  /-- "TValI(Forall ?v1 ... ?vn (φ)) = glbt(TValI*(φ))." -/
  forall_ : ∀ IV vs φ, tvWith I evf IV (Term.Forall vs φ) =
    T.glb (fun x => ∃ IV', AgreeOff vs IV IV' ∧ x = tvWith I evf IV' φ)
  /-- "TValI(head :- body) = t, if TValI(head) ≥t TValI(body)." -/
  rule_t : ∀ IV h b, T.le (tvWith I evf IV b) (tvWith I evf IV h) → tvWith I evf IV (Term.Imp h b) = T.t
  /-- "TValI(head :- body) <t t otherwise." -/
  rule_lt : ∀ IV h b, ¬ T.le (tvWith I evf IV b) (tvWith I evf IV h) → T.lt (tvWith I evf IV (Term.Imp h b)) T.t
  /-- "TValI(:- body) = t, if TValI(body) = f." -/
  constraint_t : ∀ IV b, tvWith I evf IV b = T.f → tvWith I evf IV (Term.Constraint b) = T.t
  /-- "TValI(:- body) <t t otherwise." -/
  constraint_lt : ∀ IV b, tvWith I evf IV b ≠ T.f → T.lt (tvWith I evf IV (Term.Constraint b)) T.t

/-- Update of a variable assignment. -/
def updV (IV : L.A.Var → D) (x : L.A.Var) (d : D) : L.A.Var → D := fun y => if y = x then d else IV y

/-- §3.4 aggregates: "S = {(IV*(?X),IV*(?X1), ..., IV*(?Xn)) | for all semantic
structures I* such that I*(τ) = t and I* is exactly like I except that IV*(?X) can be
different from IV(?X)}" (read with `TVal_I*(τ) = t`, see Observations). -/
def AggrS (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (IV : L.A.Var → D)
    (s : AggrSym L.A) (τ : Term L.A) (p : D × List D) : Prop :=
  ∃ IV', AgreeOff [s.comp] IV IV' ∧ tvWith I evf IV' τ = T.t ∧ p = (IV' s.comp, s.group.map IV')

/-- "Sset denote[s] the set of all elements x such that (x,x1, ..., xn) ∈ S". -/
def AggrSset (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (IV : L.A.Var → D)
    (s : AggrSym L.A) (τ : Term L.A) (x : D) : Prop :=
  ∃ xs, AggrS I evf IV s τ (x, xs)

/-- Dialect-supplied aggregate machinery: sorting by the total order of the domain
("well-defined only for semantic structures with totally ordered domains"), and the
partial functions min, max, count, sum, prod, avg on finite bags ("if the function min
is defined for Sbag in the dialect"). Parameters. -/
structure AggrOps (D : Type) where
  le : D → D → Prop
  le_total : ∀ a b, le a b ∨ le b a
  sort : List D → List D
  sort_perm : ∀ l, (sort l).Perm l
  sort_sorted : ∀ l, (sort l).Pairwise le
  min : List D → Option D
  max : List D → Option D
  count : List D → Option D
  sum : List D → Option D
  prod : List D → Option D
  avg : List D → Option D

/-- §3.4 the standard aggregates. When `Sset` is finite (listed by `Ls` without
repetition), setof/bagof denote `Ilist` of the sorted list, and min ... avg denote the
dialect function when it is defined; otherwise (infinite or undefined) "the value of
the aggregate in I is indeterminate", i.e. unconstrained. `Sbag` is represented by
the same list `Ls` (each element of `Sset` arises from exactly one tuple of S; see
`aggrS_first_determines`). -/
def AggrConds (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (ops : AggrOps D) : Prop :=
  ∀ IV s τ (Ls : List D), Ls.Nodup → (∀ x, AggrSset I evf IV s τ x ↔ x ∈ Ls) →
    match s.fn with
    | .set => evf IV (.aggr s τ) = I.Ilist (ops.sort Ls)
    | .bag => evf IV (.aggr s τ) = I.Ilist (ops.sort Ls)
    | .min => ∀ v, ops.min Ls = some v → evf IV (.aggr s τ) = v
    | .max => ∀ v, ops.max Ls = some v → evf IV (.aggr s τ) = v
    | .count => ∀ v, ops.count Ls = some v → evf IV (.aggr s τ) = v
    | .sum => ∀ v, ops.sum Ls = some v → evf IV (.aggr s τ) = v
    | .prod => ∀ v, ops.prod Ls = some v → evf IV (.aggr s τ) = v
    | .avg => ∀ v, ops.avg Ls = some v → evf IV (.aggr s τ) = v
    | .new _ => True

/-- A semantic structure: raw mappings satisfying all conditions of §3.4 and §3.6,
with the single-structure term-interpreting mapping. -/
def IsSemStruct (DTS : List (Datatype Val)) (builtin : Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (ops : AggrOps D) (I : Interp L T Val D) : Prop :=
  StructConds DTS builtin I ∧ TValConds I I.eval ∧ AggrConds I I.eval ops

/-- §3.9/§3.6 models of a non-document formula in a single structure: "I is a model
of a formula, φ, written as I|=φ, iff TValI(φ) = t." -/
def Interp.Models (I : Interp L T Val D) (φ : Term L.A) : Prop := tvWith I I.eval I.IV φ = T.t

/-! ## §3.7 Interpretation of documents -/

/-- The protocol "that associates locators with documents" (left to dialects). -/
structure DocUniverse (A : Alphabet) where
  resolve : A.Locator → Option (Document A)

/-- §3.7 Definition (Imported document): "Let Δ be a document formula and Import(loc)
be one of its import directives, where loc is a locator of another document formula,
Δ'. In this case, we say that Δ' is directly imported into Δ." (only the
one-argument form) -/
def DirectlyImported {A : Alphabet} (U : DocUniverse A) (Δ' Δ : Document A) : Prop :=
  ∃ a loc, Directive.import a loc none ∈ Δ.directives ∧ U.resolve loc = some Δ'

/-- §3.7 "A document formula Δ' is said to be imported into Δ if it is either directly
imported into Δ or it is imported (directly or not) into another document, which
itself is directly imported into Δ." -/
inductive Imported {A : Alphabet} (U : DocUniverse A) : Document A → Document A → Prop
  | direct (Δ' Δ : Document A) : DirectlyImported U Δ' Δ → Imported U Δ' Δ
  | step (Δ' Δ0 Δ : Document A) : Imported U Δ' Δ0 → DirectlyImported U Δ0 Δ → Imported U Δ' Δ

/-- §3.7 Definition (Remote module): "Let Δ be a document formula and let Module(n loc)
be one of its remote module directives, where loc is a locator for another document
formula, Δ'. In this case, we say that Δ' is a directly linked remote module of Δ." -/
def DirectlyLinked {A : Alphabet} (U : DocUniverse A) (Δ' Δ : Document A) : Prop :=
  ∃ a n loc, Directive.module a n loc ∈ Δ.directives ∧ U.resolve loc = some Δ'

/-- §3.7 "A document formula Δ' is said to be a linked remote module for Δ if it is
either directly linked to Δ or it is linked (directly or not) to some other document
that is either imported into or directly linked to Δ." -/
inductive Linked {A : Alphabet} (U : DocUniverse A) : Document A → Document A → Prop
  | direct (Δ' Δ : Document A) : DirectlyLinked U Δ' Δ → Linked U Δ' Δ
  | step (Δ' Δ0 Δ : Document A) : Linked U Δ' Δ0 → (Imported U Δ0 Δ ∨ DirectlyLinked U Δ0 Δ) →
      Linked U Δ' Δ

/-- `rif:local` constants. -/
def isLocalConst {A : Alphabet} (SS : SymbolSpaces A) (c : A.Const) : Prop :=
  SS.space c = "http://www.w3.org/2007/rif#local"

/-- §3.7 Definition (Renaming apart of local constants). "A renaming mapping, ρ, is a
function that maps document formulas to document formulas subject to the following
restriction: If ρ(Δ) = Δ' then Δ' is exactly like Δ except that all occurrences of
some rif:local constants in Δ may be consistently renamed into other rif:local
constants." -/
def IsRenaming {A : Alphabet} (SS : SymbolSpaces A) (ρ : Document A → Document A) : Prop :=
  ∀ Δ, ∃ f : A.Const → A.Const, (∀ c, ¬ isLocalConst SS c → f c = c) ∧
    (∀ c, isLocalConst SS c → isLocalConst SS (f c)) ∧ ρ Δ = Δ.mapConst f

/-- §3.7 Definition (Semantic multi-structure) "(Îren,Îmap,Îset)": `C` holds the
structures of Îset (indexed by `C.M`) with their adornments; `map` is Îmap; `ren` is
Îren. Fields are the restrictions listed in the definition. -/
structure MultiStruct (L : SemLang) (T : TruthValues) (Val D : Type) (U : DocUniverse L.A) where
  C : Ctx L T Val D
  /-- "the adornments m1, m2, ... are elements in the domain of Î" -/
  adorn : C.M → D
  /-- "Îset can have at most one semantic structure with a given adornment" -/
  adorn_inj : ∀ m m', adorn m = adorn m' → m = m'
  lookup_spec : ∀ d m, C.lookup d = some m ↔ adorn m = d
  /-- "All semantic structures in Îset have the same domain and the mappings Im1C,
  Im2C, ... are all the same." (same domain: one type `D`) -/
  IC_common : ∀ m m', (C.str m).IC = (C.str m').IC
  ren : Document L.A → Document L.A
  ren_ok : IsRenaming L.SS ren
  /-- "Îmap is a modularization mapping. It is a function from the set of all documents
  in the language to the powerset of Îset." -/
  map : Document L.A → C.M → Prop
  /-- "If one document, Δ, imports another document, Δ', either directly or indirectly
  then Îmap(Δ) ⊆ Îmap(Δ')." -/
  imports_ok : ∀ Δ Δ', Imported U Δ' Δ → ∀ m, map Δ m → map Δ' m
  /-- "If Module(n loc) appears in some document, where loc is a locator for another
  document, Δ, then IÎ(n) ∈ Îmap(Δ)". `IÎ(n)` is computed in every structure of Îset
  (the specification assumes all agree; see Observations). -/
  module_ok : ∀ (Δ0 : Document L.A) a n loc Δ, Directive.module a n loc ∈ Δ0.directives → U.resolve loc = some Δ →
    ∀ m, ∃ m', adorn m' = ev C m (C.str m).IV n ∧ map Δ m'

/-- Every member of Îset is a semantic structure, with the truth-valuation conditions
read for `TValI/Î` ("The definition of TValI/Î(φ), the truth valuation in the context
of Î, is the same as the definition of TVal for ordinary semantic structures"). -/
def MultiStruct.OK {U : DocUniverse L.A} (DTS : List (Datatype Val))
    (builtin : Schema L.A → (List D → D) → (D → T.TV) → Prop) (ops : AggrOps D)
    (Î : MultiStruct L T Val D U) : Prop :=
  ∀ m, StructConds DTS builtin (Î.C.str m) ∧ TValConds (Î.C.str m) (ev Î.C m) ∧
    AggrConds (Î.C.str m) (ev Î.C m) ops

/-- `TValJ/Î(φ)` for a non-document formula term, with J's own variable assignment. -/
def MultiStruct.tvIn {U : DocUniverse L.A} (Î : MultiStruct L T Val D U) (J : Î.C.M) (φ : Term L.A) : T.TV :=
  (Î.C.str J).Itruth (ev Î.C J (Î.C.str J).IV φ)

mutual
/-- §3.6 "Groups of formulas: If Γ is a group formula of the form Group(φ1 ... φn) then
TValI(Γ) = glbt(TValI(φ1), ..., TValI(φn))." -/
def tvGroup {U : DocUniverse L.A} (Î : MultiStruct L T Val D U) (J : Î.C.M) : Group L.A → T.TV
  | .mk _ items => T.glbL (tvItems Î J items)
def tvItems {U : DocUniverse L.A} (Î : MultiStruct L T Val D U) (J : Î.C.M) :
    List (Sum (Term L.A) (Group L.A)) → List T.TV
  | [] => []
  | .inl φ :: rest => Î.tvIn J φ :: tvItems Î J rest
  | .inr g :: rest => tvGroup Î J g :: tvItems Î J rest
end

/-- The group formula associated with a document (`Group()` if absent). -/
def Document.groupOrEmpty {A : Alphabet} (d : Document A) : Group A := d.group.getD (.mk none [])

/-- §3.7 Definition (Truth valuation of formulas in multi-document structures):
"TValÎ(Δ) = glbt{ glbt{TValJ/Î(Îren(Γ)) | J ∈ Îmap(Δ)}, glbt{TValJ/Î(Îren(Γ1)) | J ∈
Îmap(Δ1)}, ... }" where Δ1, ... are "all the RIF-FLD document formulas that are
imported into Δ or linked to it (directly or indirectly)". -/
def MultiStruct.tvDoc {U : DocUniverse L.A} (Î : MultiStruct L T Val D U) (Δ : Document L.A) : T.TV :=
  T.glb (fun v => ∃ Δ', (Δ' = Δ ∨ Imported U Δ' Δ ∨ Linked U Δ' Δ) ∧
    v = T.glb (fun w => ∃ J, Î.map Δ' J ∧ w = tvGroup Î J (Î.ren Δ').groupOrEmpty))

/-- §3.7 Definition (Models): "I is a model of a formula, φ, written as I|=φ, iff
TValI(φ) = t", for multi-structures and documents. -/
def MultiStruct.Models {U : DocUniverse L.A} (Î : MultiStruct L T Val D U) (Δ : Document L.A) : Prop :=
  Î.tvDoc Δ = T.t

/-! ## §3.8 Intended semantic structures and §3.9 logical entailment -/

/-- §3.8 "RIF-FLD does not fix what these intended multi-structures should be, leaving
the choice to RIF dialects." `Intended φ D Î`: Î is an intended multi-structure of the
formula φ (the premise of the entailment; see Observations). Together with the
semantic conditions this is the dialect's semantic parameter. -/
structure DialectSem (L : SemLang) (T : TruthValues) (Val : Type) (U : DocUniverse L.A) where
  Intended : Formula L.A → (D : Type) → MultiStruct L T Val D U → Prop

/-- §3.9 Definition (Logical entailment), "φ and ψ are both document formulas: for
every intended semantic multi-structure Î it is the case that TValÎ(φ) ≤t TValÎ(ψ)." -/
def EntailsDocDoc {U : DocUniverse L.A} (S : DialectSem L T Val U) (φ ψ : Document L.A) : Prop :=
  ∀ (D : Type) (Î : MultiStruct L T Val D U), S.Intended (.doc φ) D Î → T.le (Î.tvDoc φ) (Î.tvDoc ψ)

/-- §3.9 "φ and ψ are both non-document formulas: for every intended semantic
multi-structure Î and for every J ∈ Î it is the case that TValJ/Î(φ) ≤t TValJ/Î(ψ)." -/
def EntailsTermTerm {U : DocUniverse L.A} (S : DialectSem L T Val U) (φ ψ : Term L.A) : Prop :=
  ∀ (D : Type) (Î : MultiStruct L T Val D U), S.Intended (.term φ) D Î → ∀ J, T.le (Î.tvIn J φ) (Î.tvIn J ψ)

/-- §3.9 "φ is a document formula, but ψ is not: for every intended semantic
multi-structure Î and every J ∈ Îmap(φ) it is the case that TValÎ(φ) ≤t TValJ/Î(ψ)." -/
def EntailsDocTerm {U : DocUniverse L.A} (S : DialectSem L T Val U) (φ : Document L.A) (ψ : Term L.A) : Prop :=
  ∀ (D : Type) (Î : MultiStruct L T Val D U), S.Intended (.doc φ) D Î → ∀ J, Î.map φ J → T.le (Î.tvDoc φ) (Î.tvIn J ψ)

/-- §3.8 "to model the classical first-order notion of entailment, every semantic
structure would be intended": the dialect in which every multi-structure satisfying
the semantic conditions (and, for a premise document, modelling nothing in particular)
is intended. -/
def classicalIntended {U : DocUniverse L.A} (DTS : List (Datatype Val))
    (builtin : ∀ {D : Type}, Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (ops : ∀ (D : Type), AggrOps D) : DialectSem L T Val U :=
  ⟨fun _ D Î => Î.OK DTS builtin (ops D)⟩

/-! ## §5 Conformance -/

/-- §5 "φ is a DΤ,Ε formula iff it is a formula in the dialect D, all datatypes and
symbol spaces used in φ are in Τ, and all externally defined terms used in φ are
instantiations of some external schemas in Ε." The usage predicates are parameters. -/
def IsDTEFormula {A : Alphabet} (inDialect : Formula A → Prop) (usesOnlySpaces : Formula A → Prop)
    (externalsIn : Formula A → Prop) (φ : Formula A) : Prop :=
  inDialect φ ∧ usesOnlySpaces φ ∧ externalsIn φ

/-- §5 semantics-preserving mapping: "for any pair φ, ψ of DΤ,Ε formulas for which φ
|=D ψ is defined, φ |=D ψ iff μ(φ) |=L μ(ψ)." -/
def SemanticsPreserving {F G : Type} (domF : F → Prop) (defined : F → F → Prop)
    (entF : F → F → Prop) (entG : G → G → Prop) (μ : F → G) : Prop :=
  ∀ φ ψ, domF φ → domF ψ → defined φ ψ → (entF φ ψ ↔ entG (μ φ) (μ ψ))

/-- §5 "A RIF processor is a conformant DΤ,Ε consumer iff it implements a
semantics-preserving mapping, μ, from the set of all DΤ,Ε formulas to the language L
of the processor." -/
def ConformantConsumer {F G : Type} (isDTE : F → Prop) (defined : F → F → Prop)
    (entD : F → F → Prop) (entL : G → G → Prop) : Prop :=
  ∃ μ : F → G, SemanticsPreserving isDTE defined entD entL μ

/-- §5 "A RIF processor is a conformant DΤ,Ε producer iff it implements a
semantics-preserving mapping, ν, from the language L of the processor to the set of
all DΤ,Ε formulas." -/
def ConformantProducer {F G : Type} (isDTE : F → Prop) (definedL : G → G → Prop)
    (entD : F → F → Prop) (entL : G → G → Prop) : Prop :=
  ∃ ν : G → F, (∀ g, isDTE (ν g)) ∧ SemanticsPreserving (fun _ => True) definedL entL entD ν

/-! ## Appendix 9: Herbrand semantic structures -/

/-- Appendix 9 "a Herbrand RIF-FLD universe, HU, is a set consisting of all the ground
well-formed terms defined by RIF-FLD except the aggregate terms, external terms, and
remote term references" (read: no such term occurs anywhere inside). -/
def InHU {A : Alphabet} {N : Type} (G : SigCtx A N) (t : Term A) : Prop :=
  t.Ground ∧ WFTerm G t ∧
    t.everySub (fun u => match u with | .aggr _ _ | .ext _ _ | .remote _ _ => false | _ => true) = true

/-- Appendix 9 "the minimal relation that satisfies ... If s,t ∈ HU and TValI(s=t) = t
then (s,t) ∈ E". -/
def HerbrandE (I : Interp L T Val D) (s t : Term L.A) : Prop :=
  InHU L.G s ∧ InHU L.G t ∧ tvWith I I.eval I.IV (.eq s t) = T.t

/-- Appendix 9 Definition (Herbrand Semantic Structure): "It has a Herbrand RIF-FLD
domain HD [= HU/E]. The term-interpreting mapping I is such that it maps every ground
term in HU to its equivalence class in HD." Stated up to isomorphism: every domain
element is the value of a term of HU, and two terms of HU have the same value iff they
are E-related. -/
def IsHerbrand (I : Interp L T Val D) : Prop :=
  (∀ d, ∃ t, InHU L.G t ∧ I.eval I.IV t = d) ∧
  (∀ s t, InHU L.G s → InHU L.G t → (I.eval I.IV s = I.eval I.IV t ↔ HerbrandE I s t))

/-- Under the equality condition of §3.6, E is exactly the kernel of I on HU, so the
second half of `IsHerbrand` holds automatically: the Herbrand condition reduces to
"every element is denoted by a term of HU". -/
theorem herbrandE_iff_same_value (I : Interp L T Val D) (h : TValConds I I.eval) (hft : T.f ≠ T.t)
    (s t : Term L.A) (hs : InHU L.G s) (ht : InHU L.G t) :
    HerbrandE I s t ↔ I.eval I.IV s = I.eval I.IV t := by
  constructor
  · rintro ⟨_, _, he⟩
    by_cases hv : I.eval I.IV s = I.eval I.IV t
    · exact hv
    · exact absurd ((h.eq_f _ _ _ hv).symm.trans he) hft
  · intro hv
    exact ⟨hs, ht, h.eq_t _ _ _ hv⟩

/-- Appendix 9 Definition (Minimal Model with Respect to the Truth Order), stated for
any type `Mod` of (Herbrand multi-)structures with a model predicate and a truth value
for each ground literal: "Î ... is said to be a minimal model in the truth order <t of
Γ if there is no other Herbrand RIF-FLD model Î' of Γ such that: TValÎ'(φ) = t implies
TValÎ(φ) = t and TValÎ(φ) = f implies TValÎ'(φ) = f for every formula φ of the form L
or Neg L". -/
def MinimalModel {Mod Lit : Type} (isModel : Mod → Prop) (tvLit : Mod → Lit → T.TV) (Î : Mod) : Prop :=
  isModel Î ∧ ¬ ∃ Î', Î' ≠ Î ∧ isModel Î' ∧
    ∀ φ, (tvLit Î' φ = T.t → tvLit Î φ = T.t) ∧ (tvLit Î φ = T.f → tvLit Î' φ = T.f)

/-- Observation: the definition has no strictness clause. A model that has a distinct
model with exactly the same literal truth values (e.g. one differing only in the
variable assignment or the renaming) is never minimal. -/
theorem minimal_fails_with_twin {Mod Lit : Type} (isModel : Mod → Prop) (tvLit : Mod → Lit → T.TV)
    (Î Î' : Mod) (hne : Î' ≠ Î) (hm : isModel Î') (hsame : ∀ φ, tvLit Î' φ = tvLit Î φ) :
    ¬ MinimalModel (T := T) isModel tvLit Î := by
  rintro ⟨_, hmin⟩
  exact hmin ⟨Î', hne, hm, fun φ => ⟨fun h => (hsame φ) ▸ h, fun h => (hsame φ).symm ▸ h⟩⟩

/-- Appendix 9 Definition (Least Herbrand Structure with Respect to the Truth Order):
"Itrue maps every element of the Herbrand domain to f except for those elements that
correspond to tautological formula terms (for example, And()) -- these are mapped to
t." Which elements are tautological is a parameter. -/
def IsLeastHerbrand (I : Interp L T Val D) (tautological : D → Prop) : Prop :=
  IsHerbrand I ∧ ∀ d, (tautological d → I.Itruth d = T.t) ∧ (¬ tautological d → I.Itruth d = T.f)

/-- Appendix 9 Definition (Empty Herbrand Structure): "Itrue maps everything to u except
for the elements of the Herbrand domain that correspond to tautological formula terms
... which are mapped to t; and elements of the domain that correspond to unsatisfiable
formulas (e.g., Or()), which are mapped to f." -/
def IsEmptyHerbrand (I : Interp L T Val D) (u : T.TV) (tautological unsat : D → Prop) : Prop :=
  IsHerbrand I ∧ T.lt T.f u ∧ T.lt u T.t ∧
  ∀ d, (tautological d → I.Itruth d = T.t) ∧ (unsat d → I.Itruth d = T.f) ∧
    (¬ tautological d → ¬ unsat d → I.Itruth d = u)

/-- No quantifier occurs in the term. -/
def Term.quantifierFree {A : Alphabet} (t : Term A) : Bool :=
  t.everySub (fun u => match u with | .fml (.quant _) _ => false | _ => true)

/-- Appendix 9 Definition (Universal RIF-FLD Document): "A non-group, non-document
formula is universal if it has the form Forall ?V1 ... ?Vn(η), where η has no
quantifiers and all of its variables are among ?V1 ... ?Vn." -/
def Term.Universal {A : Alphabet} : Term A → Prop
  | .fml (.quant (.forall_ vs)) [η] => η.quantifierFree = true ∧ ∀ v ∈ η.allVars, v ∈ vs
  | _ => False

mutual
/-- "A group formula Group(φ1 ... φn) is universal if either n=0 ... or each φi is
universal." -/
def Group.Universal {A : Alphabet} : Group A → Prop
  | .mk _ items => Group.ItemsUniversal items
def Group.ItemsUniversal {A : Alphabet} : List (Sum (Term A) (Group A)) → Prop
  | [] => True
  | .inl φ :: rest => φ.Universal ∧ Group.ItemsUniversal rest
  | .inr g :: rest => g.Universal ∧ Group.ItemsUniversal rest
end

/-- "A RIF-FLD document is universal if it has the form Document(directive1 ...
directiven Γ) or Document(directive1 ... directiven). In the former case ... Γ must be
a universal formula." -/
def Document.Universal {A : Alphabet} (d : Document A) : Prop :=
  ∀ g, d.group = some g → g.Universal

/-- Appendix 9 "A universal formula φ is said to be a ground instance of another
formula, ψ, if and only if φ is obtained from ψ by a coherent replacement of variables
with ground terms in HU." For `ψ = Forall vs (η)` we take the instance of the matrix
η (see coverage notes). -/
def GroundInstance {A : Alphabet} {N : Type} (G : SigCtx A N) (φ ψ : Term A) : Prop :=
  ∃ θ : A.Var → Term A, (∀ v, InHU G (θ v)) ∧
    match ψ with
    | .fml (.quant (.forall_ _)) [η] => φ = Term.bind .const θ η
    | _ => φ = Term.bind .const θ ψ

/-- Appendix 9 Definition (Consistent Semantic Structure): "TValI(φ) and TValI(Neg φ)
are not both t". -/
def IsConsistent (I : Interp L T Val D) : Prop :=
  ∀ IV φ, ¬ (tvWith I I.eval IV φ = T.t ∧ tvWith I I.eval IV (Term.Neg φ) = T.t)

/-! ## Validation -/

section Validation

/-- §3.6 "Note that ... equality formulas are always two-valued": every equality has
value t or f. -/
theorem eq_two_valued (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (h : TValConds I evf)
    (IV : L.A.Var → D) (x y : Term L.A) :
    tvWith I evf IV (.eq x y) = T.t ∨ tvWith I evf IV (.eq x y) = T.f := by
  by_cases hv : evf IV x = evf IV y
  · exact Or.inl (h.eq_t _ _ _ hv)
  · exact Or.inr (h.eq_f _ _ _ hv)

/-- §3.6 "TValI(And()) = t". -/
theorem and_nil_true (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (h : TValConds I evf)
    (IV : L.A.Var → D) : tvWith I evf IV (Term.And []) = T.t := by
  rw [h.and_]; exact T.glbL_nil

/-- §3.6 "TValI(Or()) = f". -/
theorem or_nil_false (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (h : TValConds I evf)
    (IV : L.A.Var → D) : tvWith I evf IV (Term.Or []) = T.f := by
  rw [h.or_]; exact T.lubL_nil

/-- §3.4 "o[a->b a->b] and o[a->b] always have the same truth value." -/
theorem frame_duplicate (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D) (h : TValConds I evf)
    (IV : L.A.Var → D) (o a b : Term L.A) :
    tvWith I evf IV (.frame o [(a, b), (a, b)]) = tvWith I evf IV (.frame o [(a, b)]) := by
  rw [h.frame, h.frame IV o [(a, b)]]
  apply T.glbL_congr
  intro x; simp

/-- §3.4 "the equalities like t(a->1 b->2 c->3) = t(c->3 a->1 b->2) ... are tautologies
in RIF-FLD" (two-argument instance). -/
theorem named_order_tautology (DTS : List (Datatype Val)) (bi : Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (I : Interp L T Val D) (hs : StructConds DTS bi I) (h : TValConds I I.eval)
    (IV : L.A.Var → D) (f x y : Term L.A) (a b : L.A.ArgName) :
    tvWith I I.eval IV (.eq (.named f [(a, x), (b, y)]) (.named f [(b, y), (a, x)])) = T.t := by
  apply h.eq_t
  simp only [Interp.eval, ev, termSize, termSizeN, evF, List.map]
  have hk : termSize f + (termSize x + (termSize y + 0)) = termSize f + (termSize y + (termSize x + 0)) := by
    omega
  rw [hk]
  exact hs.INF_bag _ _ _ (List.Perm.swap _ _ [])

/-- §3.7 the value of a remote term `ψ@r` depends on the current variable assignment only
through `r`: variables of `ψ` are read in the remote structure's own assignment `JV`,
so a quantifier around `ψ@r` in the calling document does not reach the variables of
`ψ` (see Observations). -/
theorem remote_ignores_outer_vars (C : Ctx L T Val D) (n : Nat) (m : C.M) (IV IV' : L.A.Var → D)
    (ψ r : Term L.A) (hr : evF C n m IV r = evF C n m IV' r) :
    evF C (n + 1) m IV (.remote ψ r) = evF C (n + 1) m IV' (.remote ψ r) := by
  simp only [evF]
  rw [hr]

/-- §3.4 aggregates: each `x ∈ Sset` arises from exactly one tuple of S (the grouping
values are those of IV), so `Sbag` never contains repetitions. -/
theorem aggrS_first_determines (I : Interp L T Val D) (evf : (L.A.Var → D) → Term L.A → D)
    (IV : L.A.Var → D) (s : AggrSym L.A) (τ : Term L.A) (p q : D × List D)
    (hp : AggrS I evf IV s τ p) (hq : AggrS I evf IV s τ q) (h1 : p.1 = q.1) : p = q := by
  obtain ⟨IV1, ha1, -, rfl⟩ := hp
  obtain ⟨IV2, ha2, -, rfl⟩ := hq
  simp only at h1
  have hg : s.group.map IV1 = s.group.map IV2 := by
    apply List.map_congr_left
    intro y hy
    by_cases hyc : y = s.comp
    · rw [hyc]; exact h1
    · have n : y ∉ [s.comp] := by simp [hyc]
      exact (ha1 y n).symm.trans (ha2 y n)
  rw [h1, hg]

end Validation

/-! ### A concrete structure (used to show what the definitions do not force) -/

/-- Domain for the concrete structure: atoms, lists, and datatype values. -/
inductive HD (Val : Type) where
  | atom (n : Nat)
  | lst (l : List (HD Val))
  | val (v : Val)

/-- A structure over `HD` with given `IC`, `IF` choices: lists are `lst`, `Itail`
appends to list tails, named-argument terms and frames all denote `atom 1`, positional
terms denote `pf d ds`, every signature domain is all of `HD`. -/
def exInterp (L : SemLang) (T : TruthValues) (Val : Type) (ic : L.A.Const → HD Val)
    (pf : HD Val → List (HD Val) → HD Val) (tr : HD Val → T.TV) : Interp L T Val (HD Val) where
  IC := ic
  IV := fun _ => .atom 0
  IF := pf
  INF := fun _ _ => .atom 1
  Ilist := .lst
  Itail := fun as x => match x with | .lst bs => .lst (as ++ bs) | _ => .atom 2
  Iframe := fun _ _ => .atom 1
  Isub := fun _ _ => .atom 3
  Iisa := fun _ _ => .atom 3
  Ieq := fun _ _ => .atom 3
  Iexternal := fun _ _ => .atom 4
  Iconnective := fun _ _ => .atom 5
  Itruth := tr
  Inew := fun _ _ => .atom 6
  Iindet := fun _ => .atom 7
  ofVal := .val
  Dsg := fun _ _ => True

/-- The concrete structure satisfies every structural condition of §3.4 (no datatypes,
no built-ins). -/
theorem exInterp_struct (L : SemLang) (T : TruthValues) (Val : Type) (ic : L.A.Const → HD Val)
    (pf : HD Val → List (HD Val) → HD Val) (tr : HD Val → T.TV) :
    StructConds (L := L) [] (fun _ _ _ => True) (exInterp L T Val ic pf tr) where
  ofVal_inj v w h := by cases h; rfl
  ilist_inj l l' h := by cases h; rfl
  ilist_disj dt hdt := by cases hdt
  itail as bs _ := rfl
  INF_bag _ _ _ _ := rfl
  Iframe_bag _ _ _ _ := rfl
  sig_mono _ _ _ _ _ := trivial
  sig_const _ _ _ := trivial
  sig_var _ := trivial
  sig_pos _ _ _ _ _ _ _ _ _ := trivial
  sig_named _ _ _ _ _ _ _ _ _ := trivial
  sig_frame _ _ _ _ _ _ := trivial
  sig_isa _ _ _ _ _ _ _ _ := trivial
  sig_sub _ _ _ _ _ _ _ := trivial
  sig_eq _ _ _ _ _ _ _ := trivial
  datatype dt hdt := by cases hdt
  builtins _ _ := trivial

/-- Observation (§2.4 "a term with no arguments, like f(), is, trivially, both a
positional term and a term with named arguments"): the semantics interprets the
positional reading with IF and the named reading with INF, and nothing ties the two.
In a structure satisfying every structural condition the two readings of `f()`
differ. -/
theorem empty_args_two_readings (L : SemLang) (T : TruthValues) (Val : Type) (f : L.A.Const) :
    let I := exInterp L T Val (fun _ => .atom 0) (fun _ _ => .atom 9) (fun _ => T.t)
    StructConds (L := L) [] (fun _ _ _ => True) I ∧
      I.eval I.IV (.pos (.const f) []) ≠ I.eval I.IV (.named (.const f) []) := by
  refine ⟨exInterp_struct _ _ _ _ _ _, ?_⟩
  intro h
  cases h

/-- Observation (§3.7 "Note that this implies that if t is a ground ... term then
Im1(t) = Im2(t) = ..."): sharing IC does not make ground terms agree, since IF is not
shared. Two structures with the same domain and the same IC give the ground term
`f(a)` different values; the module name `_univ(1)` of Example 4 is such a term. -/
theorem ground_terms_not_common (L : SemLang) (T : TruthValues) (Val : Type) (f a : L.A.Const) :
    let I1 := exInterp L T Val (fun _ => .atom 0) (fun _ _ => .atom 10) (fun _ => T.t)
    let I2 := exInterp L T Val (fun _ => .atom 0) (fun _ _ => .atom 11) (fun _ => T.t)
    let C : Ctx L T Val (HD Val) := ⟨Bool, fun b => if b then I1 else I2, fun _ => none⟩
    (C.str true).IC = (C.str false).IC ∧
      ev C true (C.str true).IV (.pos (.const f) [.const a]) ≠ ev C false (C.str false).IV (.pos (.const f) [.const a]) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-! ### Datatype examples (§3.3) and the earlier audit's RIF-1 headline -/

/-- A toy universe of datatype values for the examples. -/
inductive ExVal where
  | int (n : Nat)
  | dec (s : String)
  | str (s : String)
  deriving DecidableEq

/-- Integer lexical forms: digit strings; value by the usual positional reading. -/
def digitsVal (s : String) : Nat := s.toList.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0

/-- xs:integer restricted to non-negative digit strings. -/
def dtInteger : Datatype ExVal where
  id := "http://www.w3.org/2001/XMLSchema#integer"
  LS := fun s => s ≠ "" ∧ s.toList.all Char.isDigit = true
  VS := fun v => ∃ n, v = .int n
  L2V := fun s => .int (digitsVal s)
  L2V_mem := fun s _ => ⟨_, rfl⟩

/-- Remove trailing zeros after a decimal point (canonical decimal value, toy). -/
def decCanon (s : String) : String :=
  if s.toList.contains '.' then String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse) else s

/-- xs:decimal (toy lexical space: digits with at most one point). -/
def dtDecimal : Datatype ExVal where
  id := "http://www.w3.org/2001/XMLSchema#decimal"
  LS := fun s => s ≠ "" ∧ s.toList.all (fun c => c.isDigit || c == '.') = true
  VS := fun v => ∃ s, v = .dec s
  L2V := fun s => .dec (decCanon s)
  L2V_mem := fun s _ => ⟨_, rfl⟩

/-- xs:string: every string, value the string itself. -/
def dtString : Datatype ExVal where
  id := "http://www.w3.org/2001/XMLSchema#string"
  LS := fun _ => True
  VS := fun v => ∃ s, v = .str s
  L2V := fun s => .str s
  L2V_mem := fun s _ => ⟨_, rfl⟩

/-- §3.3 "1.2^^xs:decimal = 1.20^^xs:decimal is a RIF tautology": in every structure
satisfying the conditions with xs:decimal among its datatypes. -/
theorem decimal_tautology {L : SemLang} {T : TruthValues} {D : Type} (DTS : List (Datatype ExVal))
    (hd : dtDecimal ∈ DTS) (bi : Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (I : Interp L T ExVal D) (hs : StructConds DTS bi I) (h : TValConds I I.eval) (IV : L.A.Var → D) :
    tvWith I I.eval IV (.eq (.const (L.SS.mkConst "1.2" dtDecimal.id)) (.const (L.SS.mkConst "1.20" dtDecimal.id))) = T.t := by
  apply h.eq_t
  simp only [Interp.eval, ev, termSize, evF]
  show I.IC _ = I.IC _
  rw [hs.datatype _ hd "1.2" ⟨by decide, by decide⟩, hs.datatype _ hd "1.20" ⟨by decide, by decide⟩]
  have hv : dtDecimal.L2V "1.2" = dtDecimal.L2V "1.20" := by decide
  rw [hv]

/-- §3.3 "abc^^xs:string ≠ abcd^^xs:string is a tautology": the equality has value f. -/
theorem string_inequality {L : SemLang} {T : TruthValues} {D : Type} (DTS : List (Datatype ExVal))
    (hd : dtString ∈ DTS) (bi : Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (I : Interp L T ExVal D) (hs : StructConds DTS bi I) (h : TValConds I I.eval) (IV : L.A.Var → D) :
    tvWith I I.eval IV (.eq (.const (L.SS.mkConst "abc" dtString.id)) (.const (L.SS.mkConst "abcd" dtString.id))) = T.f := by
  apply h.eq_f
  simp only [Interp.eval, ev, termSize, evF]
  show I.IC _ ≠ I.IC _
  rw [hs.datatype _ hd "abc" trivial, hs.datatype _ hd "abcd" trivial]
  intro he
  have := hs.ofVal_inj _ _ he
  simp [dtString] at this

/-- Earlier audit, finding RIF-1 (`LeanSemanticWeb.Logic.Rif.Lit.model_theory_value_invariant`),
restated against the full FLD model: in every FLD semantic structure with xs:integer,
`p("01"^^xs:integer)` and `p("1"^^xs:integer)` have the same truth value, because a
datatype constant denotes its value (§3.4 "IC("lit"^^dt) = Ldt(lit)"). This is the
model-theoretic side of RIF-1; RIF-PRD's syntactic matching is outside FLD. -/
theorem fld_value_invariant {L : SemLang} {T : TruthValues} {D : Type} (DTS : List (Datatype ExVal))
    (hd : dtInteger ∈ DTS) (bi : Schema L.A → (List D → D) → (D → T.TV) → Prop)
    (I : Interp L T ExVal D) (hs : StructConds DTS bi I) (IV : L.A.Var → D) (p : Term L.A) :
    tvWith I I.eval IV (.pos p [.const (L.SS.mkConst "01" dtInteger.id)]) =
      tvWith I I.eval IV (.pos p [.const (L.SS.mkConst "1" dtInteger.id)]) := by
  have h01 := hs.datatype _ hd "01" ⟨by decide, by decide⟩
  have h1 := hs.datatype _ hd "1" ⟨by decide, by decide⟩
  have hv : dtInteger.L2V "01" = dtInteger.L2V "1" := by decide
  unfold tvWith Interp.eval
  simp only [ev, termSize, termSizeL, evF, List.map]
  show I.Itruth (I.IF _ [I.IC _]) = I.Itruth (I.IF _ [I.IC _])
  rw [h01, h1, hv]

end LeanSemanticWeb.Specs.RifFldSwc.Fld
