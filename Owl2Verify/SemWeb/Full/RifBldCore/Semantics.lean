import Owl2Verify.SemWeb.Full.RifBldCore.Syntax

/-!
# RIF-BLD (Second Edition)
## Part 2: direct semantics (Sections 3.1 to 3.6), conformance (Section 5), FLD view (6.2, 6.4)

Modelling notes.
* Everything that RIF-DTB defines (datatypes, their lexical spaces, value spaces and
  lexical-to-value mappings, the built-in functions and predicates) is the parameter `DTB`.
  Value spaces live in one universe `Val` so that overlapping value spaces (xs:integer inside
  xs:decimal) are expressible; a semantic structure embeds `Val` injectively into its domain
  (`emb`), which is how "VS[dt] ⊆ D[ind]" is read.
* Subsets of the domain (`D[ind]`, `D[func]`) are predicates on a type `D`.
* "SetOfFiniteSets(ArgNames × D[ind])" is read as lists up to membership (`INF_set`), and
  "SetOfFiniteBags(D[ind] × D[ind])" as lists up to permutation (`Iframe_bag`).
* The partition of `Const` into individuals, plain/external function and predicate symbols
  (§2.5) is a parameter `Partition` of the semantics, because the structure conditions of §3.2
  refer to it ("If a constant, c ∈ Const, is an individual then ...").
* Truth valuation `TVal I ν φ` is the proposition "TVal[I](φ) = t", with the variable
  assignment `ν` split off from `I` (the quantifier clause varies only `I[V]`).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore

/-! ### 3.1 Truth values -/

/-- §3.1 "The set TV of truth values in RIF-BLD consists of two values, t and f." -/
inductive TV where
  | t
  | f
  deriving DecidableEq, Repr

/-- §6.2 "such that f <[t] t". -/
def TV.lt : TV → TV → Prop
  | .f, .t => True
  | _, _ => False

/-! ### Parameters delegated to RIF-DTB -/

/-- RIF-DTB as a parameter: "please refer to Section Datatypes of [RIF-DTB] for the semantics of
datatypes"; built-in functions and predicates (§3.2 item 11, "I[external](σ) is specified in
[RIF-DTB]"). Datatypes and symbol spaces are identified by their IRI strings. A built-in returns
`none` where RIF-DTB leaves the value unspecified (errors). -/
structure DTB where
  /-- common universe of data values -/
  Val : Type
  /-- datatype identifiers for which a datatype definition is available -/
  isDT : String → Prop
  /-- "the datatypes described in Section Datatypes of [RIF-DTB]" -/
  required : String → Prop
  required_isDT : ∀ dt, required dt → isDT dt
  /-- LS[dt], the lexical space -/
  LS : String → String → Prop
  /-- VS[dt], the value space -/
  VS : String → Val → Prop
  /-- L[dt]: LS[dt] → VS[dt] -/
  L : String → String → Val
  L_VS : ∀ dt s, LS dt s → VS dt (L dt s)
  /-- built-in functions, by schema -/
  builtinFn : Schema → List Val → Option Val
  /-- built-in predicates, by schema -/
  builtinPred : Schema → List Val → Option Bool
  /-- a schema is not both a built-in function and a built-in predicate -/
  fn_pred_disjoint : ∀ σ vs ws, (builtinFn σ vs).isSome = true → builtinPred σ ws = none

/-- §2.5 "The set of all constant symbols, Const, is partitioned into the following subsets",
with "The symbols in Const that belong to the symbol spaces of Datatypes are required to be
individuals." -/
structure Partition (P : DTB) where
  kind : Const → Ctx
  dt_individual : ∀ c, P.isDT c.sym → kind c = .individual

/-! ### 3.2 Semantic structures -/

/-- §3.2 Definition (Semantic structure) "I = <TV, DTS, D, D[ind], D[func], I[C], I[V], I[F],
I[NF], I[list], I[tail], I[frame], I[sub], I[isa], I[=], I[external], I[truth]>", with every
condition of items 1–11 and of "The effect of datatypes", and the requirements that §3.4 places
on `I[truth]` for equality, subclass, membership and frames. -/
structure SemStruct (P : DTB) (Lg : Lang) (K : Partition P) where
  /-- "D is a non-empty set of elements called the domain of I" -/
  D : Type
  Dind : D → Prop
  Dfunc : D → Prop
  /-- "D[ind], D[func] are nonempty subsets of D" -/
  ind_ne : ∃ d, Dind d
  func_ne : ∃ d, Dfunc d
  /-- "DTS denotes a set of identifiers for datatypes" -/
  DTS : String → Prop
  /-- "The set DTS must include the datatypes described in Section Datatypes of [RIF-DTB]." -/
  DTS_required : ∀ dt, P.required dt → DTS dt
  DTS_known : ∀ dt, DTS dt → P.isDT dt
  /-- the inclusion of value spaces into the domain -/
  emb : P.Val → D
  emb_inj : ∀ a b, emb a = emb b → a = b
  /-- item 1 "I[C] maps Const to D." -/
  IC : Const → D
  /-- item 2 "I[V] maps Var to D[ind]." -/
  IV : Var → D
  /-- item 3 "I[F] maps D to total functions D*[ind] → D" -/
  IF : D → List D → D
  /-- item 4 "I[NF] maps D to the set of total functions of the form
  SetOfFiniteSets(ArgNames × D[ind]) → D" -/
  INF : D → List (ArgName × D) → D
  /-- item 5 "I[list] : D[ind]^* → D[ind]" -/
  Ilist : List D → D
  /-- item 5 "I[tail] : D[ind]^+× D[ind] → D[ind]" -/
  Itail : List D → D → D
  /-- item 6 "I[frame] maps D[ind] to total functions of the form SetOfFiniteBags(D[ind] ×
  D[ind]) → D" -/
  Iframe : D → List (D × D) → D
  /-- item 7 "I[sub] ... is a mapping of the form D[ind] × D[ind] → D" -/
  Isub : D → D → D
  /-- item 8 "I[isa] ... D[ind] × D[ind] → D" -/
  Iisa : D → D → D
  /-- item 9 "I[=] is a mapping of the form D[ind] × D[ind] → D" -/
  Ieq : D → D → D
  /-- item 11 "I[external] is a mapping from the coherent set of schemas for externally defined
  functions to total functions D* → D" -/
  Iext : Schema → List D → D
  /-- item 10 "I[truth] is a mapping of the form D → TV" -/
  Itruth : D → TV
  /-- item 1 "If a constant, c ∈ Const, is an individual then it is required that I[C](c) ∈
  D[ind]." -/
  IC_ind : ∀ c, K.kind c = .individual → Dind (IC c)
  /-- item 1 "If c ∈ Const, is a function symbol (positional or with named arguments) then it is
  required that I[C](c) ∈ D[func]." (plain function symbols; external ones are interpreted by
  `Iext`) -/
  IC_func : ∀ c, K.kind c = .plainFunc → Dfunc (IC c)
  /-- item 2 -/
  IV_ind : ∀ v, Dind (IV v)
  /-- item 3 "If d ∈ D[func] then I[F](d) must be a function D*[ind] → D[ind]." -/
  IF_func : ∀ d args, Dfunc d → (∀ a ∈ args, Dind a) → Dind (IF d args)
  /-- item 4: the argument is a finite *set*: lists with the same members give the same value -/
  INF_set : ∀ d l1 l2, (∀ p, p ∈ l1 ↔ p ∈ l2) → INF d l1 = INF d l2
  /-- item 4 "If d ∈ D[func] then I[NF](d) must be a function SetOfFiniteSets(ArgNames ×
  D[ind]) → D[ind]." -/
  INF_func : ∀ d l, Dfunc d → (∀ p ∈ l, Dind p.2) → Dind (INF d l)
  /-- item 5, codomain of I[list] -/
  Ilist_ind : ∀ l, (∀ a ∈ l, Dind a) → Dind (Ilist l)
  /-- item 5, codomain of I[tail] -/
  Itail_ind : ∀ l t, l ≠ [] → (∀ a ∈ l, Dind a) → Dind t → Dind (Itail l t)
  /-- item 5 "The function I[list] is injective (one-to-one)." -/
  Ilist_inj : ∀ l1 l2, (∀ a ∈ l1, Dind a) → (∀ a ∈ l2, Dind a) → Ilist l1 = Ilist l2 → l1 = l2
  /-- item 5 "The set I[list](D[ind]^*), henceforth denoted D[list], is disjoint from the value
  spaces of all data types in DTS." -/
  Ilist_disj : ∀ l, (∀ a ∈ l, Dind a) → ∀ dt v, DTS dt → P.VS dt v → Ilist l ≠ emb v
  /-- item 5 "I[tail](a[1], ..., a[k], I[list](a[k+1], ..., a[k+m])) = I[list](a[1], ..., a[k],
  a[k+1], ..., a[k+m])." -/
  Itail_list : ∀ l m, l ≠ [] → (∀ a ∈ l, Dind a) → (∀ a ∈ m, Dind a) →
    Itail l (Ilist m) = Ilist (l ++ m)
  /-- item 6: the argument is a finite *bag* -/
  Iframe_bag : ∀ o l1 l2, l1.Perm l2 → Iframe o l1 = Iframe o l2
  /-- "The effect of datatypes": "VS[dt] ⊆ D[ind]" -/
  VS_ind : ∀ dt v, DTS dt → P.VS dt v → Dind (emb v)
  /-- "For each constant "lit"^^dt such that lit ∈ LS[dt], I[C]("lit"^^dt) = L[dt](lit)." -/
  IC_dt : ∀ c, DTS c.sym → P.LS c.sym c.lex → IC c = emb (P.L c.sym c.lex)
  /-- item 11 "If σ is a schema of a built-in function then I[external](σ) must be the function
  defined in [RIF-DTB]." -/
  ext_fn : ∀ σ ∈ Lg.schemas, ∀ vs v, P.builtinFn σ vs = some v → Iext σ (vs.map emb) = emb v
  /-- item 11 "If σ is a schema of a built-in predicate then I[truth] ο (I[external](σ)) ... must
  be as specified in [RIF-DTB]." -/
  ext_pred : ∀ σ ∈ Lg.schemas, ∀ vs b, P.builtinPred σ vs = some b →
    Itruth (Iext σ (vs.map emb)) = (if b then .t else .f)
  /-- §3.4 item 3 "I[truth](I(x = y)) = t if I(x) = I(y) and I[truth](I(x = y)) = f
  otherwise." (stated for all domain elements) -/
  eq_cond : ∀ a b, Itruth (Ieq a b) = .t ↔ a = b
  /-- §3.4 item 4 "if TVal[I](c1 ## c2) = TVal[I](c2 ## c3) = t then TVal[I](c1 ## c3) = t." -/
  sub_trans : ∀ a b c, Itruth (Isub a b) = .t → Itruth (Isub b c) = .t → Itruth (Isub a c) = .t
  /-- §3.4 item 5 "if TVal[I](o # cl) = TVal[I](cl ## scl) = t then TVal[I](o # scl) = t." -/
  isa_sub : ∀ o c s, Itruth (Iisa o c) = .t → Itruth (Isub c s) = .t → Itruth (Iisa o s) = .t
  /-- §3.4 item 6 "TVal[I](o[a[1]->v[1] ... a[k]->v[k]]) = t if and only if
  TVal[I](o[a[1]->v[1]]) = ... = TVal[I](o[a[k]->v[k]]) = t" (k > 0). -/
  frame_conj : ∀ o l, l ≠ [] →
    (Itruth (Iframe o l) = .t ↔ ∀ p ∈ l, Itruth (Iframe o [p]) = .t)

variable {P : DTB} {Lg : Lang} {K : Partition P}

namespace SemStruct

/-- A fixed element used as the value of ill-formed expressions (never reached on well-formed
formulas). -/
def junk (I : SemStruct P Lg K) : I.D := I.IC ⟨"", ""⟩

mutual
/-- §3.2 "We also define the following mapping from terms to D, which we denote using the same
symbol I". `ν` plays the role of `I[V]`.
* "I(k) = I[C](k)", "I(?v) = I[V](?v)";
* "I(f(t[1] ... t[n])) = I[F](I(f))(I(t[1]),...,I(t[n]))";
* "I(f(s[1]->v[1] ... s[n]->v[n])) = I[NF](I(f))({<s[1],I(v[1])>,...,<s[n],I(v[n])>})";
* "I(List()) = I[list](<>)", "I(List(t[1] ... t[n])) = I[list](I(t[1]), ..., I(t[n]))",
  "I(List(t[1] ... t[n] | t)) = I[tail](I(t[1]), ..., I(t[n]), I(t))";
* "I(o[a[1]->v[1] ... a[k]->v[k]]) = I[frame](I(o))({<I(a[1]),I(v[1])>, ...})";
* "I(c1##c2) = I[sub](I(c1), I(c2))", "I(o#c) = I[isa](I(o), I(c))", "I(x=y) = I[=](I(x),
  I(y))";
* "I(External(t)) = I[external](σ)(I(s[1]), ..., I(s[n])), if t is an instantiation of the
  external schema σ = (?X[1] ... ?X[n]; τ) by substitution ?X[1]/s[1] ... ?X[n]/s[n]" — the
  schema is found by `findInst`; the values I(s[i]) are computed by walking τ against t
  (`evPat`), which keeps the recursion structural.
Annotations are transparent (§3.3). -/
def ev (I : SemStruct P Lg K) (ν : Var → I.D) : Expr → I.D
  | .const c => I.IC c
  | .var v => ν v
  | .pos f as => I.IF (I.IC f) (evL I ν as)
  | .named f ns vs => I.INF (I.IC f) (ns.zip (evL I ν vs))
  | .list as => I.Ilist (evL I ν as)
  | .openList as t => I.Itail (evL I ν as) (ev I ν t)
  | .equal a b => I.Ieq (ev I ν a) (ev I ν b)
  | .member a b => I.Iisa (ev I ν a) (ev I ν b)
  | .subclass a b => I.Isub (ev I ν a) (ev I ν b)
  | .frame o ks vs => I.Iframe (ev I ν o) ((evL I ν ks).zip (evL I ν vs))
  | .external (.pos f as) =>
      match findInst Lg.schemas (.pos f as) with
      | some (σ, _) =>
          let bs := (match σ.body with
            | .pos _ ps => evPat I ν ps as
            | .named _ _ ps => evPat I ν ps as
            | _ => [])
          I.Iext σ (σ.vars.map fun x => (bs.lookup x).getD I.junk)
      | none => I.junk
  | .external (.named f ns vs) =>
      match findInst Lg.schemas (.named f ns vs) with
      | some (σ, _) =>
          let bs := (match σ.body with
            | .pos _ ps => evPat I ν ps vs
            | .named _ _ ps => evPat I ν ps vs
            | _ => [])
          I.Iext σ (σ.vars.map fun x => (bs.lookup x).getD I.junk)
      | none => I.junk
  | .annot _ _ e => ev I ν e
  | _ => I.junk
/-- List version of `ev`. -/
def evL (I : SemStruct P Lg K) (ν : Var → I.D) : List Expr → List I.D
  | [] => []
  | e :: es => ev I ν e :: evL I ν es
/-- Values of the schema variables: walk the argument patterns of τ against the arguments of t;
a pattern variable `?X` facing a subterm `s` records `(X, I(s))`. -/
def evPat (I : SemStruct P Lg K) (ν : Var → I.D) : List Expr → List Expr → List (Var × I.D)
  | p :: ps, a :: as =>
      (match p, a with
        | .var x, a => [(x, ev I ν a)]
        | .pos _ qs, .pos _ bs => evPat I ν qs bs
        | .named _ _ qs, .named _ _ bs => evPat I ν qs bs
        | .list qs, .list bs => evPat I ν qs bs
        | .external (.pos _ qs), .external (.pos _ bs) => evPat I ν qs bs
        | _, _ => []) ++ evPat I ν ps as
  | _, _ => []
end

end SemStruct

/-! ### 3.3 Annotations in the semantics, 3.4 Interpretation of non-document formulas -/

namespace SemStruct

mutual
/-- §3.4 Definition (Truth valuation): `TVal I ν φ` is "TVal[I](φ) = t".
1. "TVal[I](r(t[1] ... t[n])) = I[truth](I(r(t[1] ... t[n])))";
2. named arguments likewise;
3. "TVal[I](x = y) = I[truth](I(x = y))";
4. "TVal[I](sc ## cl) = I[truth](I(sc ## cl))";
5. "TVal[I](o # cl) = I[truth](I(o # cl))";
6. "TVal[I](o[a[1]->v[1] ... a[k]->v[k]]) = I[truth](I(o[a[1]->v[1] ... a[k]->v[k]]))";
7. "TVal[I](External(t)) = I[truth](I[external](σ)(I(s[1]), ..., I(s[n])))";
8. "TVal[I](And(c[1] ... c[n])) = t if and only if TVal[I](c[1]) = ... = TVal[I](c[n]) = t";
9. "TVal[I](Or(c[1] ... c[n])) = f if and only if TVal[I](c[1]) = ... = TVal[I](c[n]) = f";
10. "TVal[I](Exists ?v[1] ... ?v[n] (φ)) = t if and only if for some I* ... TVal[I*](φ) = t",
    "TVal[I](Forall ?v[1] ... ?v[n] (φ)) = t if and only if for every I* ...", where I* differs
    from I only in "I*[V], ... defined to coincide with I[V] on all variables except, possibly,
    on ?v[1],...,?v[n]" (and, being a semantic structure, maps variables into D[ind]);
11. "TVal[I](conclusion :- condition) = t, if either TVal[I](conclusion)=t or
    TVal[I](condition)=f";
12. "TVal[I](Γ) = t if and only if TVal[I](φ[1]) = t, ..., TVal[I](φ[n]) = t."
Simple terms and lists are not formulas ("simple terms (constants and variables) are not
formulas") and get `False`. -/
def TVal (I : SemStruct P Lg K) (ν : Var → I.D) : Expr → Prop
  | e@(.pos _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.named _ _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.equal _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.subclass _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.member _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.frame _ _ _) => I.Itruth (I.ev ν e) = .t
  | e@(.external _) => I.Itruth (I.ev ν e) = .t
  | .and fs => TValAll I ν fs
  | .or fs => TValAny I ν fs
  | .exists vs φ => ∃ ν' : Var → I.D, (∀ v, v ∉ vs → ν' v = ν v) ∧ (∀ v, I.Dind (ν' v)) ∧
      TVal I ν' φ
  | .forall vs φ => ∀ ν' : Var → I.D, (∀ v, v ∉ vs → ν' v = ν v) → (∀ v, I.Dind (ν' v)) →
      TVal I ν' φ
  | .implies c b => TVal I ν c ∨ ¬ TVal I ν b
  | .group fs => TValAll I ν fs
  | .annot _ _ e => TVal I ν e
  | _ => False
/-- Conjunction over a list. -/
def TValAll (I : SemStruct P Lg K) (ν : Var → I.D) : List Expr → Prop
  | [] => True
  | e :: es => TVal I ν e ∧ TValAll I ν es
/-- Disjunction over a list. -/
def TValAny (I : SemStruct P Lg K) (ν : Var → I.D) : List Expr → Prop
  | [] => False
  | e :: es => TVal I ν e ∨ TValAny I ν es
end

/-- §3.3 "RIF-BLD annotations are stripped before the mappings that constitute RIF-BLD semantic
structures are applied. Likewise, they are stripped before applying the truth valuation". -/
def TValS (I : SemStruct P Lg K) (ν : Var → I.D) (φ : Expr) : Prop := I.TVal ν φ.strip

end SemStruct

/-! ### 3.5 Interpretation of documents -/

mutual
/-- Apply a renaming of constants everywhere in an expression. -/
def renameE (ρ : Const → Const) : Expr → Expr
  | .const c => .const (ρ c)
  | .var v => .var v
  | .pos f as => .pos (ρ f) (renameL ρ as)
  | .named f ns vs => .named (ρ f) ns (renameL ρ vs)
  | .list as => .list (renameL ρ as)
  | .openList as t => .openList (renameL ρ as) (renameE ρ t)
  | .equal a b => .equal (renameE ρ a) (renameE ρ b)
  | .member a b => .member (renameE ρ a) (renameE ρ b)
  | .subclass a b => .subclass (renameE ρ a) (renameE ρ b)
  | .frame o ks vs => .frame (renameE ρ o) (renameL ρ ks) (renameL ρ vs)
  | .external t => .external (renameE ρ t)
  | .and fs => .and (renameL ρ fs)
  | .or fs => .or (renameL ρ fs)
  | .exists vs f => .exists vs (renameE ρ f)
  | .implies a b => .implies (renameE ρ a) (renameE ρ b)
  | .forall vs f => .forall vs (renameE ρ f)
  | .group fs => .group (renameL ρ fs)
  | .annot i none e => .annot (i.map ρ) none (renameE ρ e)
  | .annot i (some m) e => .annot (i.map ρ) (some (renameE ρ m)) (renameE ρ e)
/-- List version of `renameE`. -/
def renameL (ρ : Const → Const) : List Expr → List Expr
  | [] => []
  | e :: es => renameE ρ e :: renameL ρ es
end

/-- §3.5 Definition (Renaming of local constants): "A renaming mapping, ρ, is a function that maps
document formulas to document formulas ... Δ' is exactly like Δ except that all occurrences of
some rif:local constants in Δ may be consistently renamed into other rif:local constants",
"different occurrences of the same rif:local constant in Δ are renamed identically".
The spec applies ρ to the *group* formulas Γ, Γ[i] and to non-document formulas
("TVal[I](Î[ren](Γ))", "TVal[Î](φ) = TVal[I](Î[ren](φ))"), so ρ is modelled on all formulas:
for each formula a consistent renaming of its local constants. -/
structure Renaming where
  ren : Expr → Const → Const
  local_to_local : ∀ φ c, c.sym = rifLocal → (ren φ c).sym = rifLocal
  nonlocal_fixed : ∀ φ c, c.sym ≠ rifLocal → ren φ c = c

/-- The formula `ρ(φ)`. -/
def Renaming.app (ρ : Renaming) (φ : Expr) : Expr := renameE (ρ.ren φ) φ

/-- §3.5 Definition (Semantic multi-structure): "A semantic multi-structure Î is a pair
(Î[ren],I), where Î[ren] is a renaming mapping; and I is a semantic structure." -/
structure MultiStruct (P : DTB) (Lg : Lang) (K : Partition P) where
  ren : Renaming
  I : SemStruct P Lg K

/-- A document or a non-document formula ("Here φ can be a document or a non-document formula"). -/
inductive AnyFormula where
  | doc (Δ : Document)
  | form (φ : Expr)

/-- The truth of an optional group formula: "some of the Γ[i] above may be missing ... In this
case, we assume that Γ[i] is a tautology". -/
def groupTrue (M : MultiStruct P Lg K) : Option Expr → Prop
  | none => True
  | some g => M.I.TValS M.I.IV (M.ren.app g)

/-- §3.5 Definition (Truth valuation of document formulas): "TVal[Î](Δ) = t if and only if
TVal[I](Î[ren](Γ)) = TVal[I](Î[ren](Γ[1])) = ... = TVal[I](Î[ren](Γ[n])) = t", where Δ[1], ...,
Δ[n] are "all the RIF-BLD document formulas that are imported into Δ (directly or indirectly)";
"For non-document formulas, we define TVal[Î](φ) = TVal[I](Î[ren](φ))." -/
def TValM (M : MultiStruct P Lg K) : AnyFormula → Prop
  | .doc Δ => groupTrue M Δ.group ∧ ∀ Δ', Imported Lg.resolve Δ Δ' → groupTrue M Δ'.group
  | .form φ => M.I.TValS M.I.IV (M.ren.app φ)

/-! ### 3.6 Logical entailment -/

/-- §3.6 Definition (Models): "A multi-structure Î is a model of a formula, φ, written as Î |= φ,
iff TVal[Î](φ) = t." -/
def Models (M : MultiStruct P Lg K) (φ : AnyFormula) : Prop := TValM M φ

/-- §3.6 Definition (Logical entailment): "φ entails ψ, written as φ |= ψ, if and only if for every
multi-structure, Î, Î |= φ implies Î |= ψ." -/
def Entails (P : DTB) (Lg : Lang) (K : Partition P) (φ ψ : AnyFormula) : Prop :=
  ∀ M : MultiStruct P Lg K, Models M φ → Models M ψ

/-! ### Cheap facts the text states -/

namespace SemStruct

variable (I : SemStruct P Lg K) (ν : Var → I.D)

/-- §3.4 item 8 "The empty conjunction is treated as a tautology, so TVal[I](And()) = t." -/
theorem tval_and_nil : I.TVal ν (.and []) := by simp [TVal, TValAll]

/-- §3.4 item 9 "The empty disjunction is treated as a contradiction, so TVal[I](Or()) = f." -/
theorem tval_or_nil : ¬ I.TVal ν (.or []) := by simp [TVal, TValAny]

/-- §3.4 item 12 "the empty group is treated as a tautology, so TVal[I](Group()) = t." -/
theorem tval_group_nil : I.TVal ν (.group []) := by simp [TVal, TValAll]

/-- §3.4 item 3 "This is tantamount to saying that TVal[I](x = y) = t if and only if
I(x) = I(y)." -/
theorem tval_equal (x y : Expr) : I.TVal ν (.equal x y) ↔ I.ev ν x = I.ev ν y := by
  simp only [TVal, ev]; exact I.eq_cond _ _

/-- §3.4 item 4: "c1 ## c2 and c2 ## c3 imply c1 ## c3", at the level of formulas. -/
theorem tval_subclass_trans (a b c : Expr) :
    I.TVal ν (.subclass a b) → I.TVal ν (.subclass b c) → I.TVal ν (.subclass a c) := by
  simp only [TVal, ev]; exact I.sub_trans _ _ _

/-- §3.4 item 5: "o # cl and cl ## scl imply o # scl", at the level of formulas. -/
theorem tval_member_sub (o c s : Expr) :
    I.TVal ν (.member o c) → I.TVal ν (.subclass c s) → I.TVal ν (.member o s) := by
  simp only [TVal, ev]; exact I.isa_sub _ _ _

/-- §3.2 "the equalities like t(a->1 b->2 c->3) = t(c->3 a->1 b->2) are tautologies in RIF-BLD"
(for arbitrary argument terms x, y, z). -/
theorem named_order_tautology (t : Const) (a b c : ArgName) (x y z : Expr) :
    I.TVal ν (.equal (.named t [a, b, c] [x, y, z]) (.named t [c, a, b] [z, x, y])) := by
  rw [tval_equal]
  simp only [ev, evL, List.zip_cons_cons, List.zip_nil_left]
  apply I.INF_set
  intro p
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro (h | h | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

/-- §3.2 "o[a->b a->b] and o[a->b] always have the same truth value." -/
theorem frame_duplicate (o a b : Expr) :
    I.TVal ν (.frame o [a, a] [b, b]) ↔ I.TVal ν (.frame o [a] [b]) := by
  simp only [TVal, ev, evL, List.zip_cons_cons, List.zip_nil_left]
  rw [I.frame_conj _ [_, _] (by simp)]
  simp

/-- §3.4 item 6 for k = 2: a two-slot frame is the conjunction of its slots. -/
theorem frame_two (o a b c d : Expr) :
    I.TVal ν (.frame o [a, c] [b, d]) ↔ I.TVal ν (.frame o [a] [b]) ∧ I.TVal ν (.frame o [c] [d]) := by
  simp only [TVal, ev, evL, List.zip_cons_cons, List.zip_nil_left]
  rw [I.frame_conj _ [_, _] (by simp)]
  simp

end SemStruct

/-! ### 5 Conformance clauses -/

/-- Constants of an expression. -/
def constsOf (e : Expr) : List Const := (occ true e).map (·.1)

mutual
/-- The bodies `t` of all `External(t)` subterms and subformulas. -/
def externalsOf : Expr → List Expr
  | .const _ => []
  | .var _ => []
  | .pos _ as => externalsOfL as
  | .named _ _ vs => externalsOfL vs
  | .list as => externalsOfL as
  | .openList as t => externalsOfL as ++ externalsOf t
  | .equal a b => externalsOf a ++ externalsOf b
  | .member a b => externalsOf a ++ externalsOf b
  | .subclass a b => externalsOf a ++ externalsOf b
  | .frame o ks vs => externalsOf o ++ externalsOfL ks ++ externalsOfL vs
  | .external t => t :: externalsOf t
  | .and fs => externalsOfL fs
  | .or fs => externalsOfL fs
  | .exists _ f => externalsOf f
  | .implies a b => externalsOf a ++ externalsOf b
  | .forall _ f => externalsOf f
  | .group fs => externalsOfL fs
  | .annot _ none e => externalsOf e
  | .annot _ (some m) e => externalsOf m ++ externalsOf e
/-- List version of `externalsOf`. -/
def externalsOfL : List Expr → List Expr
  | [] => []
  | e :: es => externalsOf e ++ externalsOfL es
end

/-- §5: "We say that a formula φ is a BLD[Τ,Ε] formula iff it is a well-formed BLD formula, all
datatypes and symbol spaces used in φ are in Τ, and all externally defined terms used in φ are
instantiations of external schemas from Ε." (Non-document formulas; for documents see
`IsBLDTEDoc`.) -/
def IsBLDTE (r : Reading) (Lg : Lang) (T : String → Prop) (E : List Schema) (φ : Expr) : Prop :=
  wfFormula r Lg φ = true ∧ (∀ c ∈ constsOf φ, T c.sym) ∧
  (∀ t ∈ externalsOf φ, ∃ σ ∈ E, ∃ s, Instantiation σ s t)

/-- §5 BLD[Τ,Ε] for document formulas (the group and the imported documents). -/
def IsBLDTEDoc (r : Reading) (Lg : Lang) (T : String → Prop) (E : List Schema) (Δ : Document) :
    Prop :=
  WFDocument r Lg Δ ∧
  (∀ D', (D' = Δ ∨ Imported Lg.resolve Δ D') → ∀ p ∈ occDoc D', T p.1.sym) ∧
  (∀ g, Δ.group = some g → ∀ t ∈ externalsOf g, ∃ σ ∈ E, ∃ s, Instantiation σ s t)

/-- BLD[Τ,Ε] for either kind of formula. -/
def IsBLDTEAny (r : Reading) (Lg : Lang) (T : String → Prop) (E : List Schema) :
    AnyFormula → Prop
  | .doc Δ => IsBLDTEDoc r Lg T E Δ
  | .form φ => IsBLDTE r Lg T E φ

/-- §5 "Let Τ be a set of datatypes and symbol spaces that includes the datatypes specified in
[RIF-DTB], and the symbol spaces rif:iri, and rif:local. Suppose Ε is a coherent set of external
schemas that includes the built-ins listed in [RIF-DTB]." `dtbSchemas` lists the built-in
schemas of RIF-DTB (a parameter). -/
def AdmissibleTE (P : DTB) (dtbSchemas : List Schema) (T : String → Prop) (E : List Schema) :
    Prop :=
  (∀ dt, P.required dt → T dt) ∧ T rifIri ∧ T rifLocal ∧ Coherent E ∧ (∀ σ ∈ dtbSchemas, σ ∈ E)

/-- §5 "A RIF processor is a conformant BLD[Τ,Ε] consumer iff it implements a
semantics-preserving mapping, μ, from the set of all BLD[Τ,Ε] formulas to the language L of the
processor", i.e. "for any pair φ, ψ of BLD[Τ,Ε] formulas for which φ |=[BLD] ψ is defined,
φ |=[BLD] ψ iff μ(φ) |=[L] μ(ψ)". The target logic (`Lp`, `entL`) is a parameter. -/
def ConformantConsumer {Lp : Type} (isBLD : AnyFormula → Prop)
    (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop) (μ : AnyFormula → Lp) :
    Prop :=
  ∀ φ ψ, isBLD φ → isBLD ψ → (entB φ ψ ↔ entL (μ φ) (μ ψ))

/-- §5 "A RIF processor is a conformant BLD[Τ,Ε] producer iff it implements a
semantics-preserving mapping, ν, from the language L of the processor to the set of all
BLD[Τ,Ε] formulas", i.e. "φ |=[L] ψ iff ν(φ) |=[BLD] ν(ψ)". -/
def ConformantProducer {Lp : Type} (isBLD : AnyFormula → Prop)
    (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop) (ν : Lp → AnyFormula) :
    Prop :=
  (∀ φ, isBLD (ν φ)) ∧ ∀ φ ψ, (entL φ ψ ↔ entB (ν φ) (ν ψ))

/-- §5 "a closed RIF condition formula, i.e., a RIF condition in which every variable, ?V, is in
the scope of a quantifier of the form Exists ?V". -/
def isClosedCondition (r : Reading) (ψ : Expr) : Bool := isCondition r ψ && ψ.freeVars.isEmpty

/-- §5 RIF-BLD specific clause 1: "Conformant BLD producers and consumers are required to support
only the entailments of the form φ |=[BLD] ψ, where ψ is a closed RIF condition formula". The
consumer condition restricted accordingly. -/
def ConformantConsumerBLD {Lp : Type} (r : Reading) (isBLD : AnyFormula → Prop)
    (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop) (μ : AnyFormula → Lp) :
    Prop :=
  ∀ φ ψ, isBLD φ → isBLD (.form ψ) → isClosedCondition r ψ = true →
    (entB φ (.form ψ) ↔ entL (μ φ) (μ (.form ψ)))

/-- §5 RIF-BLD specific clause 2: "A conformant BLD consumer must reject any document containing
features it does not support." Modelled with a partial translation (`none` = reject) and the
set of supported formulas as a parameter. -/
def RejectsUnsupported {Lp : Type} (supported : AnyFormula → Prop) (μ : AnyFormula → Option Lp) :
    Prop :=
  ∀ φ, ¬ supported φ → μ φ = none

/-- §5 RIF-BLD specific clause 3 and §6.4 strictness: "A conformant BLD producer is a conformant
BLD[Τ,Ε] producer, which produces documents that include only the datatypes and externals that
are required by BLD", i.e. Τ and Ε are exactly those of RIF-DTB. -/
def StrictProducer {Lp : Type} (r : Reading) (Lg : Lang) (P : DTB) (dtbSchemas : List Schema)
    (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop) (ν : Lp → AnyFormula) :
    Prop :=
  ConformantProducer
    (IsBLDTEAny r Lg (fun s => P.required s ∨ s = rifIri ∨ s = rifLocal) dtbSchemas)
    entB entL ν

end Owl2Verify.SemWeb.Full.RifBldCore
