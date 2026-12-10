import Owl2Verify.SemWeb.Full.RifPrd.Conditions

/-!
# RIF-PRD Part 7: Appendix 12, model-theoretic semantics of condition formulas

* `SemStruct`: §12.1 Definition (Semantic structure) with its total mappings; the restrictions of
  §12.1 and §12.2 ("it is required that ...") are the fields of `SemStruct.Wf`, the datatype
  restrictions of §12.1 "The effect of datatypes" are `SemStruct.DatatypeOK` (datatypes as a
  PARAMETER: a value type and a lexical-to-value map), and the agreement of `I[external]` with the
  built-ins is `SemStruct.BuiltinsOK`.
* `TVal`: §12.2 Definition (Truth valuation), with TV = {t, f} read as `Prop`.
* §12.3: models, Herbrand interpretations, the state w[I], condition satisfaction.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false

/-- §12.1 Definition (Semantic structure) "<TV, DTS, D, D[ind], D[func], I[C], I[V], I[list], I[P],
I[frame], I[sub], I[isa], I[=], I[external], I[truth]>". TV = {t, f} is `Bool`; DTS is given with
the datatype parameter (`DatatypeOK`); D[ind], D[func] are predicates on D; I[frame] takes the bag
of attribute/value pairs as a list (bag-ness is the condition `frameBag`); I[external] is indexed by
the operator constant of the schema (a coherent set of schemas has one schema per instance). -/
structure SemStruct (C : Type) where
  D : Type
  Dind : D → Prop
  Dfunc : D → Prop
  IC : C → D
  IV : Var → D
  Ilist : List D → D
  IP : D → List D → D
  Iframe : D → List (D × D) → D
  Isub : D → D → D
  Iisa : D → D → D
  Ieq : D → D → D
  Iext : C → List D → D
  Itruth : D → Bool

section Struct
variable {C : Type}

/-- §12.1 "I[V] is defined to coincide with I[V] on all variables except, possibly, on ?v[1],...,
?v[n]": structure I* with another variable valuation. -/
def SemStruct.withV (S : SemStruct C) (V : Var → S.D) : SemStruct C := { S with IV := V }

mutual
/-- §12.1 the mapping I from terms to D: "I(k) = I[C](k)"; "I(?v) = I[V](?v)"; "I(List(t[1] ...
t[n])) = I[list](I(t[1]), ..., I(t[n]))"; "I(External(t)) = I[external](σ)(I(s[1]), ..., I(s[n]))"
(positional terms are external in RIF-PRD). -/
def SemStruct.term (S : SemStruct C) : Term C → S.D
  | .const c => S.IC c
  | .var x => S.IV x
  | .list ts => S.Ilist (SemStruct.termL S ts)
  | .pos f args => S.Iext f (SemStruct.termL S args)
/-- Over a list. -/
def SemStruct.termL (S : SemStruct C) : List (Term C) → List S.D
  | [] => []
  | t :: ts => S.term t :: SemStruct.termL S ts
end

/-- §12.1 the mapping I on atomic formulas: I(p(t...)) = I[P](I(p))(...), I(o[a->v ...]) =
I[frame](I(o))({<I(a),I(v)>, ...}), I(c1##c2) = I[sub](...), I(o#c) = I[isa](...), I(x=y) =
I[=](...), I(External(t)) = I[external](σ)(...). -/
def SemStruct.atomic (S : SemStruct C) : Atomic C → S.D
  | .atom p args => S.IP (S.IC p) (S.termL args)
  | .equal a b => S.Ieq (S.term a) (S.term b)
  | .member a b => S.Iisa (S.term a) (S.term b)
  | .subclass a b => S.Isub (S.term a) (S.term b)
  | .frame o s => S.Iframe (S.term o) (s.map fun kv => (S.term kv.1, S.term kv.2))
  | .external p args => S.Iext p (S.termL args)

/-- The restrictions that §12.1 and §12.2 impose on a semantic structure:
* "I[V] maps Var to D[ind]";
* "I[list] : D[ind]* → D[ind] ... is an injective one-to-one function";
* "I[frame] ... SetOfFiniteBags": the value does not depend on the order of the pairs;
* "I[truth](I(x = y)) = t if I(x) = I(y) and ... f otherwise";
* "For all c1, c2, c3 ∈ D, if TVal[I](c1 ## c2) = TVal[I](c2 ## c3) = t then TVal[I](c1 ## c3) = t";
* "For all o, cl, scl ∈ D, if TVal[I](o # cl) = TVal[I](cl ## scl) = t then TVal[I](o # scl) = t";
* frames: "TVal[I](o[a[1]->v[1] ... a[k]->v[k]]) = t if and only if TVal[I](o[a[1]->v[1]]) = ... =
  TVal[I](o[a[k]->v[k]]) = t", for k > 0. -/
structure SemStruct.Wf (S : SemStruct C) : Prop where
  ivInd : ∀ x, S.Dind (S.IV x)
  listInd : ∀ l, (∀ d ∈ l, S.Dind d) → S.Dind (S.Ilist l)
  listInj : ∀ l1 l2, S.Ilist l1 = S.Ilist l2 → l1 = l2
  frameBag : ∀ o l1 l2, l1.Perm l2 → S.Iframe o l1 = S.Iframe o l2
  eq : ∀ x y, S.Itruth (S.Ieq x y) = true ↔ x = y
  subTrans : ∀ c1 c2 c3, S.Itruth (S.Isub c1 c2) = true → S.Itruth (S.Isub c2 c3) = true →
    S.Itruth (S.Isub c1 c3) = true
  isaSub : ∀ o cl scl, S.Itruth (S.Iisa o cl) = true → S.Itruth (S.Isub cl scl) = true →
    S.Itruth (S.Iisa o scl) = true
  frameConj : ∀ o (s : List (S.D × S.D)), s ≠ [] →
    (S.Itruth (S.Iframe o s) = true ↔ ∀ kv ∈ s, S.Itruth (S.Iframe o [kv]) = true)

/-- §12.1 "If a constant, c ∈ Const, is an individual then it is required that I[C](c) ∈ D[ind]. If
c ∈ Const, is a function symbol then it is required that I[C](c) ∈ D[func]." (`ctx` gives the
context of each constant, §2.1.4.) -/
def SemStruct.ConstsOK (S : SemStruct C) (ctx : C → Ctx) : Prop :=
  (∀ c, ctx c = .individual → S.Dind (S.IC c)) ∧ (∀ c, ctx c = .func → S.Dfunc (S.IC c))

/-- PARAMETER: datatypes of DTS: a value type, and for each constant "lit"^^dt with lit ∈ LS[dt]
its value L[dt](lit). -/
structure Datatypes (C : Type) where
  Val : Type
  lexVal : C → Option Val

/-- §12.1 "The effect of datatypes": "VS[dt] ⊆ D[ind]; and For each constant "lit"^^dt such that
lit ∈ LS[dt], I[C]("lit"^^dt) = L[dt](lit)"; and "I[list](D[ind]) is disjoint from the value spaces
of all data types in DTS". The inclusion VS ⊆ D[ind] is an injection `ofVal`. -/
def SemStruct.DatatypeOK (S : SemStruct C) (DT : Datatypes C) : Prop :=
  ∃ ofVal : DT.Val → S.D,
    (∀ v, S.Dind (ofVal v)) ∧
    (∀ v w, ofVal v = ofVal w → v = w) ∧
    (∀ c v, DT.lexVal c = some v → S.IC c = ofVal v) ∧
    (∀ l v, S.Ilist l ≠ ofVal v)

/-- §12.1 item 10: "If σ is a schema of a built-in function then I[external](σ) must be the
function defined in [RIF-DTB]; If σ is a schema of a built-in predicate then I[truth] ο
(I[external](σ)) ... must be as specified in [RIF-DTB]", with RIF-DTB given by the `Builtins`
parameter (ground terms are interpreted through I). -/
def SemStruct.BuiltinsOK (S : SemStruct C) (B : Builtins C) : Prop :=
  (∀ f (gs : List (GTerm C)) g, B.evalFun f gs = some g →
    S.Iext f (S.termL (gs.map GTerm.toTerm)) = S.term g.toTerm) ∧
  (∀ p (gs : List (GTerm C)), S.Itruth (S.Iext p (S.termL (gs.map GTerm.toTerm))) = B.evalPred p gs)

/-- §6.1.1 act:print: "When s belongs to its domain, I[truth] ο I[external]( ?arg; act:print(?arg)
)(s) = t" ("action built-ins behave like predicates that are always true"). -/
def SemStruct.ActionsOK (S : SemStruct C) (isAction : C → Bool) : Prop :=
  ∀ p args, isAction p = true → S.Itruth (S.Iext p args) = true

mutual
/-- §12.2 Definition (Truth valuation) TVal[I], with t read as `True`:
positional atoms, equality, subclass, membership, frames, external atoms: "I[truth](I(...))";
"TVal[I](And(c[1] ... c[n])) = t if and only if TVal[I](c[1]) = ... = TVal[I](c[n]) = t";
"TVal[I](Or(c[1] ... c[n])) = f if and only if TVal[I](c[1]) = ... = TVal[I](c[n]) = f";
"TVal[I](Not(c)) = f if and only if TVal[I](c) = t";
"TVal[I](Exists ?v[1] ... ?v[n] (φ)) = t if and only if for some I* ... TVal[I*](φ) = t", I*
differing from I at most on the I[V] values of ?v[1], ..., ?v[n]. -/
def TVal (S : SemStruct C) : (Var → S.D) → Formula C → Prop
  | V, .atomic a => (S.withV V).Itruth ((S.withV V).atomic a) = true
  | V, .and fs => TValAll S V fs
  | V, .or fs => TValAny S V fs
  | V, .not f => ¬ TVal S V f
  | V, .ex vs f => ∃ V' : Var → S.D, (∀ x, x ∉ vs → V' x = V x) ∧ TVal S V' f
/-- Conjunction. -/
def TValAll (S : SemStruct C) : (Var → S.D) → List (Formula C) → Prop
  | _, [] => True
  | V, f :: fs => TVal S V f ∧ TValAll S V fs
/-- Disjunction. -/
def TValAny (S : SemStruct C) : (Var → S.D) → List (Formula C) → Prop
  | _, [] => False
  | V, f :: fs => TVal S V f ∨ TValAny S V fs
end

/-- §12.3 Definition (Models): "I is a model of a condition formula, φ, written as I |= φ, iff
TVal[I](φ) = t". -/
def Models (S : SemStruct C) (φ : Formula C) : Prop := TVal S S.IV φ

/-- §12.3 Definition (Herbrand interpretation), as used: "the domain, D is the Herbrand domain
that is determined by the set of all the constants" (D = ground terms, constants and lists
interpreted by themselves). -/
structure IsHerbrand (S : SemStruct C) : Prop where
  dom : S.D = GTerm C
  constSelf : ∀ c, S.IC c = cast dom.symm (GTerm.const c)
  listSelf : ∀ l, S.Ilist l = cast dom.symm (GTerm.list (l.map (cast dom)))

/-- §12.3 Definition (State of the fact base): "To every Herbrand interpretation I, we associate
a state of the fact base, w[I], that is represented by the subset of the Herbrand base that
contains exactly the ground atomic formulas of which I is a model". Ground atoms are mapped back to
atomic formulas with `GAtom.toAtomic`. -/
def GAtom.toAtomic : GAtom C → Atomic C
  | .atom p args => .atom p (args.map GTerm.toTerm)
  | .external p args => .external p (args.map GTerm.toTerm)
  | .equal a b => .equal a.toTerm b.toTerm
  | .member a b => .member a.toTerm b.toTerm
  | .subclass a b => .subclass a.toTerm b.toTerm
  | .frame o s => .frame o.toTerm (s.map fun kv => (kv.1.toTerm, kv.2.toTerm))

/-- w[I] (as a predicate on ground atomic formulas). -/
def stateOf (S : SemStruct C) (g : GAtom C) : Prop := Models S (.atomic g.toAtomic)

/-- §12.3 Definition (Condition satisfaction): "φ is satisfied in a state of the fact base, w[I],
if and only if I is a model of φ". -/
def SatisfiedMT (S : SemStruct C) (φ : Formula C) : Prop := Models S φ

end Struct

/-! ### Basic facts of the model theory -/

section Facts
variable {C : Type}

/-- And() is a tautology, Or() a contradiction (§2.1.3 and §12.2). -/
theorem TVal_and_nil (S : SemStruct C) (V : Var → S.D) : TVal S V (.and []) := by
  simp [TVal, TValAll]

theorem TVal_or_nil (S : SemStruct C) (V : Var → S.D) : ¬ TVal S V (.or []) := by
  simp [TVal, TValAny]

/-- In a well-formed structure, an equality between two terms holds iff they denote the same
element (§12.2 "This is tantamount to saying that TVal[I](x = y) = t iff I(x) = I(y)"). -/
theorem TVal_eq (S : SemStruct C) (hS : S.Wf) (V : Var → S.D) (a b : Term C) :
    TVal S V (.atomic (.equal a b)) ↔ (S.withV V).term a = (S.withV V).term b := by
  simp only [TVal, SemStruct.atomic]
  exact hS.eq _ _

/-- §12.1: membership propagates along subclass in every well-formed structure. -/
theorem TVal_isa_sub (S : SemStruct C) (hS : S.Wf) (V : Var → S.D) (o c d : Term C) :
    TVal S V (.atomic (.member o c)) → TVal S V (.atomic (.subclass c d)) →
      TVal S V (.atomic (.member o d)) := by
  simp only [TVal, SemStruct.atomic]
  exact hS.isaSub _ _ _

end Facts

end Owl2Verify.SemWeb.Full.RifPrd
