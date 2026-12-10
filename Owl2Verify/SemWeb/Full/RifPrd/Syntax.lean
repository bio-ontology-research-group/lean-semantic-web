/-!
# RIF Production Rule Dialect (Second Edition), W3C REC 5 February 2013
## Part 1: abstract syntax (Sections 2.1, 3.1, 4.1.1, 4.1.2, 4.1.4, 5.1)

Source: https://www.w3.org/TR/rif-prd/ (saved copy:
`semweb-audit-scratch/full/rif-prd/src/rif-prd.txt`).

Modelling notes.
* `Const` is an arbitrary type `C` with decidable equality (the spec: "a countably infinite set
  of constant symbols Const"). Symbol spaces, datatypes and values are parameters (see
  `Conditions.lean`, structure `Builtins`).
* `Var` is `Nat` (countably infinite, disjoint from `C` by construction).
* Sets in the spec (Var(e), the set of facts, ...) are modelled as lists read up to membership.
* Functions on the nested inductive types are written as mutual structural recursions so that
  the kernel can evaluate them (`decide`).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

/-- §2.1 "a countably infinite set of variable symbols Var (disjoint from Const)". -/
abbrev Var := Nat

/-! ### 2.1.1 Terms -/

/-- §2.1.1 Definition (Term).
1. "If t ∈ Const or t ∈ Var then t is a simple term" (`const`, `var`);
2. "A list has the form List(t[1] ... t[m]), where m≥0 and t[1], ..., t[m] are ground terms"
   (`list`; groundness of the elements is a well-formedness check, `Term.listsGround`);
3. "If t ∈ Const and t[1], ..., t[n], n≥0, are terms then t(t[1] ... t[n]) is a positional
   term" (`pos`). In RIF-PRD every positional term is externally defined ("positional terms may
   also be written: External(t(t[1]...t[n]))"), so `pos` also serialises `External(t(...))`. -/
inductive Term (C : Type) where
  | const : C → Term C
  | var : Var → Term C
  | list : List (Term C) → Term C
  | pos : C → List (Term C) → Term C

/-- Ground terms in the sense used from §2.2.1 on: "it will always be assumed that a ground
condition formula never contains any positional term". A ground term is a constant or a list of
ground terms. -/
inductive GTerm (C : Type) where
  | const : C → GTerm C
  | list : List (GTerm C) → GTerm C

section DecEq
variable {C : Type} [DecidableEq C]

mutual
/-- Boolean equality on ground terms (used to build `DecidableEq`). -/
def GTerm.beq : GTerm C → GTerm C → Bool
  | .const a, .const b => decide (a = b)
  | .list as, .list bs => GTerm.beqL as bs
  | _, _ => false
/-- Pointwise equality of lists of ground terms. -/
def GTerm.beqL : List (GTerm C) → List (GTerm C) → Bool
  | [], [] => true
  | a :: as, b :: bs => GTerm.beq a b && GTerm.beqL as bs
  | _, _ => false
end

mutual
theorem GTerm.beq_iff : ∀ a b : GTerm C, GTerm.beq a b = true ↔ a = b
  | .const a, .const b => by simp [GTerm.beq]
  | .const _, .list _ => by simp [GTerm.beq]
  | .list _, .const _ => by simp [GTerm.beq]
  | .list as, .list bs => by simp [GTerm.beq, GTerm.beqL_iff as bs]
theorem GTerm.beqL_iff : ∀ as bs : List (GTerm C), GTerm.beqL as bs = true ↔ as = bs
  | [], [] => by simp [GTerm.beqL]
  | [], _ :: _ => by simp [GTerm.beqL]
  | _ :: _, [] => by simp [GTerm.beqL]
  | a :: as, b :: bs => by simp [GTerm.beqL, GTerm.beq_iff a b, GTerm.beqL_iff as bs]
end

instance : DecidableEq (GTerm C) := fun a b =>
  if h : GTerm.beq a b = true then isTrue ((GTerm.beq_iff a b).1 h)
  else isFalse (fun e => h ((GTerm.beq_iff a b).2 e))

mutual
/-- Boolean equality on terms. -/
def Term.beq : Term C → Term C → Bool
  | .const a, .const b => decide (a = b)
  | .var x, .var y => decide (x = y)
  | .list as, .list bs => Term.beqL as bs
  | .pos f as, .pos g bs => decide (f = g) && Term.beqL as bs
  | _, _ => false
/-- Pointwise equality of lists of terms. -/
def Term.beqL : List (Term C) → List (Term C) → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.beq a b && Term.beqL as bs
  | _, _ => false
end

mutual
theorem Term.beq_iff : ∀ a b : Term C, Term.beq a b = true ↔ a = b
  | .const a, .const b => by simp [Term.beq]
  | .var a, .var b => by simp [Term.beq]
  | .list as, .list bs => by simp [Term.beq, Term.beqL_iff as bs]
  | .pos f as, .pos g bs => by simp [Term.beq, Term.beqL_iff as bs]
  | .const _, .var _ | .const _, .list _ | .const _, .pos _ _ => by simp [Term.beq]
  | .var _, .const _ | .var _, .list _ | .var _, .pos _ _ => by simp [Term.beq]
  | .list _, .const _ | .list _, .var _ | .list _, .pos _ _ => by simp [Term.beq]
  | .pos _ _, .const _ | .pos _ _, .var _ | .pos _ _, .list _ => by simp [Term.beq]
theorem Term.beqL_iff : ∀ as bs : List (Term C), Term.beqL as bs = true ↔ as = bs
  | [], [] => by simp [Term.beqL]
  | [], _ :: _ => by simp [Term.beqL]
  | _ :: _, [] => by simp [Term.beqL]
  | a :: as, b :: bs => by simp [Term.beqL, Term.beq_iff a b, Term.beqL_iff as bs]
end

instance : DecidableEq (Term C) := fun a b =>
  if h : Term.beq a b = true then isTrue ((Term.beq_iff a b).1 h)
  else isFalse (fun e => h ((Term.beq_iff a b).2 e))

end DecEq

/-- Embedding of ground terms into terms. -/
def GTerm.toTerm {C : Type} : GTerm C → Term C
  | .const c => .const c
  | .list ts => .list (ts.attach.map fun ⟨t, _⟩ => t.toTerm)

/-! ### 2.1.2 Atomic formulas -/

/-- §2.1.2 Definition (Atomic formula).
1. positional atom `t(t[1] ... t[n])` (`atom`);
2. equality `t = s` (`equal`);
3. membership `t#s` (`member`; t is the object, s the class);
4. subclass `t##s` (`subclass`);
5. frame `t[p[1]->v[1] ... p[n]->v[n]]`, n ≥ 0 (`frame`; a slot is a pair (p, v));
6. externally defined atomic formula `External(t)` for a positional atomic formula t
   (`external`). -/
inductive Atomic (C : Type) where
  | atom : C → List (Term C) → Atomic C
  | equal : Term C → Term C → Atomic C
  | member : Term C → Term C → Atomic C
  | subclass : Term C → Term C → Atomic C
  | frame : Term C → List (Term C × Term C) → Atomic C
  | external : C → List (Term C) → Atomic C
  deriving DecidableEq

/-- Ground atomic formulas (no variables, no positional terms): the elements of a set of facts
Φ (§2.2.2). -/
inductive GAtom (C : Type) where
  | atom : C → List (GTerm C) → GAtom C
  | equal : GTerm C → GTerm C → GAtom C
  | member : GTerm C → GTerm C → GAtom C
  | subclass : GTerm C → GTerm C → GAtom C
  | frame : GTerm C → List (GTerm C × GTerm C) → GAtom C
  | external : C → List (GTerm C) → GAtom C
  deriving DecidableEq

/-! ### 2.1.3 Formulas -/

/-- §2.1.3 Definition (Condition formula).
1. atomic formula; 2. `And(φ[1] ... φ[n])`, n ≥ 0 ("And() ... is treated as a tautology");
3. `Or(φ[1] ... φ[n])`, n ≥ 0 ("Or() ... is treated as a contradiction"); 4. `Not(φ)`;
5. `Exists ?V[1] ... ?V[n](φ)`, n > 0 (n > 0 is checked by `Formula.wfArity`). -/
inductive Formula (C : Type) where
  | atomic : Atomic C → Formula C
  | and : List (Formula C) → Formula C
  | or : List (Formula C) → Formula C
  | not : Formula C → Formula C
  | ex : List Var → Formula C → Formula C

/-! ### The function Var (§2.1.3) -/

section Vars
variable {C : Type}

mutual
/-- §2.1.3 "The function Var ... maps a term ... to the set of its free variables":
Var(c) = ∅; Var(?x) = {?x}; "if e is a list term, then Var(e) = ∅";
Var(f(arg[1]...arg[n])) = ∪ Var(arg[i]). -/
def Term.vars : Term C → List Var
  | .const _ => []
  | .var x => [x]
  | .list _ => []
  | .pos _ args => Term.varsL args
/-- Union of `Term.vars` over a list. -/
def Term.varsL : List (Term C) → List Var
  | [] => []
  | t :: ts => t.vars ++ Term.varsL ts
end

/-- Variables of a list of slots. -/
def slotVars : List (Term C × Term C) → List Var
  | [] => []
  | (k, v) :: s => k.vars ++ v.vars ++ slotVars s

/-- §2.1.3 Var on atomic formulas: Var(p(args)) = Var(External(p(args))) = ∪ Var(arg[i]);
Var(t[1] [=|#|##] t[2]) = Var(t[1]) ∪ Var(t[2]);
Var(o[k[1]->v[1] ...]) = Var(o) ∪ ∪Var(k[i]) ∪ ∪Var(v[i]). -/
def Atomic.vars : Atomic C → List Var
  | .atom _ args => Term.varsL args
  | .external _ args => Term.varsL args
  | .equal a b => a.vars ++ b.vars
  | .member a b => a.vars ++ b.vars
  | .subclass a b => a.vars ++ b.vars
  | .frame o s => o.vars ++ slotVars s

mutual
/-- §2.1.3 Var on condition formulas: Var(And/Or(f[1]...f[n])) = ∪ Var(f[i]);
Var(Not(f)) = Var(f); Var(Exists x[1]...x[n] (f)) = Var(f) - {x[1]...x[n]}. -/
def Formula.vars : Formula C → List Var
  | .atomic a => a.vars
  | .and fs => Formula.varsL fs
  | .or fs => Formula.varsL fs
  | .not f => f.vars
  | .ex xs f => f.vars.filter (fun x => !xs.contains x)
/-- Union of `Formula.vars` over a list. -/
def Formula.varsL : List (Formula C) → List Var
  | [] => []
  | f :: fs => f.vars ++ Formula.varsL fs
end

mutual
/-- All variables occurring in a formula, free or bound (used by the executable matcher and by
the renaming step of §4.1.3). Not a spec function. -/
def Formula.occVars : Formula C → List Var
  | .atomic a => a.vars
  | .and fs => Formula.occVarsL fs
  | .or fs => Formula.occVarsL fs
  | .not f => f.occVars
  | .ex xs f => xs ++ f.occVars
/-- `occVars` over a list. -/
def Formula.occVarsL : List (Formula C) → List Var
  | [] => []
  | f :: fs => f.occVars ++ Formula.occVarsL fs
end

mutual
/-- Whether a formula contains an existential sub-formula. -/
def Formula.hasEx : Formula C → Bool
  | .atomic _ => false
  | .and fs => Formula.hasExL fs
  | .or fs => Formula.hasExL fs
  | .not f => f.hasEx
  | .ex _ _ => true
/-- `hasEx` over a list. -/
def Formula.hasExL : List (Formula C) → Bool
  | [] => false
  | f :: fs => f.hasEx || Formula.hasExL fs
end

/-- §2.1.3 Definition (Ground formula). "A condition formula φ is a ground formula if and only if
Var(φ) = ∅ and φ does not contain any existential subformula." -/
def Formula.isGround (φ : Formula C) : Bool := φ.vars.isEmpty && !φ.hasEx

mutual
/-- Whether a formula contains a negation (used in §7.3). -/
def Formula.hasNot : Formula C → Bool
  | .atomic _ => false
  | .and fs => Formula.hasNotL fs
  | .or fs => Formula.hasNotL fs
  | .not _ => true
  | .ex _ f => f.hasNot
/-- `hasNot` over a list. -/
def Formula.hasNotL : List (Formula C) → Bool
  | [] => false
  | f :: fs => f.hasNot || Formula.hasNotL fs
end

end Vars

/-! ### 2.1.4 Well-formed formulas -/

/-- §2.1.4 the four contexts: "individuals", "external function symbols", "plain predicate
symbols", "external predicate symbols". -/
inductive Ctx where
  | individual | func | pred | extPred
  deriving DecidableEq, Repr

/-- §2.1.4 "the coherent set of external schemas (Section Schemas for Externally Defined Terms in
[RIF-DTB]) associated with the language of RIF-PRD". PARAMETER: a schema instance is identified
by its operator constant and arity (`isFun`, `isPred` for functions/predicates of RIF-DTB and
user externals, `isAct` for action built-ins, §6). -/
structure ExtSchemas (C : Type) where
  isFun : C → Nat → Bool
  isPred : C → Nat → Bool
  isAct : C → Nat → Bool

section Contexts
variable {C : Type}

mutual
/-- §2.1.4 Definition (Context of a symbol), for terms: "If s occurs as a function in a term
s(...) (or External(s(...))) then s occurs in the context of an (external) function symbol";
"If s occurs in any other context ... it is said to occur as an individual". -/
def Term.occ : Term C → List (C × Ctx)
  | .const c => [(c, .individual)]
  | .var _ => []
  | .list ts => Term.occL ts
  | .pos f args => (f, .func) :: Term.occL args
/-- `Term.occ` over a list. -/
def Term.occL : List (Term C) → List (C × Ctx)
  | [] => []
  | t :: ts => t.occ ++ Term.occL ts
end

/-- Occurrences in slots. -/
def slotOcc : List (Term C × Term C) → List (C × Ctx)
  | [] => []
  | (k, v) :: s => k.occ ++ v.occ ++ slotOcc s

/-- §2.1.4 contexts in atomic formulas: "If s occurs as a predicate in an atomic subformula of
the form s(...) then s occurs in the context of a (plain) predicate symbol"; "... External(s(...))
then ... external predicate symbol". -/
def Atomic.occ : Atomic C → List (C × Ctx)
  | .atom p args => (p, .pred) :: Term.occL args
  | .external p args => (p, .extPred) :: Term.occL args
  | .equal a b => a.occ ++ b.occ
  | .member a b => a.occ ++ b.occ
  | .subclass a b => a.occ ++ b.occ
  | .frame o s => o.occ ++ slotOcc s

mutual
/-- Context occurrences in a condition formula. -/
def Formula.occ : Formula C → List (C × Ctx)
  | .atomic a => a.occ
  | .and fs => Formula.occL fs
  | .or fs => Formula.occL fs
  | .not f => f.occ
  | .ex _ f => f.occ
/-- `Formula.occ` over a list. -/
def Formula.occL : List (Formula C) → List (C × Ctx)
  | [] => []
  | f :: fs => f.occ ++ Formula.occL fs
end

/-- §2.1.4 first bullet: "every constant symbol mentioned in φ occurs in exactly one context". -/
def uniqueContexts [DecidableEq C] (o : List (C × Ctx)) : Bool :=
  o.all fun p => o.all fun q => !(p.1 == q.1) || p.2 == q.2

mutual
/-- §2.1.4 second bullet for terms: every positional term t(...) "must be an instance of a schema
in the coherent set of external schemas"; also checks §2.1.1 "t[1], ..., t[m] are ground terms"
for list terms. -/
def Term.wfExt (E : ExtSchemas C) : Term C → Bool
  | .const _ => true
  | .var _ => true
  | .list ts => Term.wfExtL E ts && (Term.varsL ts).isEmpty && Term.groundL ts
  | .pos f args => E.isFun f args.length && Term.wfExtL E args
/-- `Term.wfExt` over a list. -/
def Term.wfExtL (E : ExtSchemas C) : List (Term C) → Bool
  | [] => true
  | t :: ts => Term.wfExt E t && Term.wfExtL E ts
/-- A term contains no variable at any depth (list elements must be ground, §2.1.1). -/
def Term.ground : Term C → Bool
  | .const _ => true
  | .var _ => false
  | .list ts => Term.groundL ts
  | .pos _ args => Term.groundL args
/-- `Term.ground` over a list. -/
def Term.groundL : List (Term C) → Bool
  | [] => true
  | t :: ts => Term.ground t && Term.groundL ts
end

/-- Slots well-formed w.r.t. external schemas. -/
def slotWfExt (E : ExtSchemas C) : List (Term C × Term C) → Bool
  | [] => true
  | (k, v) :: s => k.wfExt E && v.wfExt E && slotWfExt E s

/-- §2.1.4 second and third bullets for atomic formulas: an external atomic formula must be an
instance of a schema; "if t is an instance of a schema ... then t can occur only as an external
term or atomic formula" (so a plain atom whose predicate/arity is a schema is ill-formed). -/
def Atomic.wfExt (E : ExtSchemas C) : Atomic C → Bool
  | .atom p args => !(E.isPred p args.length) && !(E.isFun p args.length)
      && Term.wfExtL E args
  | .external p args => E.isPred p args.length && Term.wfExtL E args
  | .equal a b => a.wfExt E && b.wfExt E
  | .member a b => a.wfExt E && b.wfExt E
  | .subclass a b => a.wfExt E && b.wfExt E
  | .frame o s => o.wfExt E && slotWfExt E s

mutual
/-- Schema conditions and the arity side conditions of §2.1.3 (Exists has n > 0 variables). -/
def Formula.wfExt (E : ExtSchemas C) : Formula C → Bool
  | .atomic a => a.wfExt E
  | .and fs => Formula.wfExtL E fs
  | .or fs => Formula.wfExtL E fs
  | .not f => f.wfExt E
  | .ex xs f => !xs.isEmpty && f.wfExt E
/-- `Formula.wfExt` over a list. -/
def Formula.wfExtL (E : ExtSchemas C) : List (Formula C) → Bool
  | [] => true
  | f :: fs => Formula.wfExt E f && Formula.wfExtL E fs
end

/-- §2.1.4 Definition (Well-formed formula): unique contexts and the schema conditions. -/
def Formula.wellFormed [DecidableEq C] (E : ExtSchemas C) (φ : Formula C) : Bool :=
  uniqueContexts φ.occ && φ.wfExt E

/-- §2.1.4 Definition (RIF-PRD condition language): "the set of all well-formed formulas". -/
def ConditionLanguage [DecidableEq C] (E : ExtSchemas C) : Formula C → Prop :=
  fun φ => φ.wellFormed E = true

end Contexts

/-! ### 3.1 Actions -/

/-- §3.1.1 Definitions (Atomic action) and (Compound action), as one syntax type; which
constructs are atomic and which compound is decided by `Action.isAtomic`.
* `assert φ`: "Assert(φ)" (φ a positional atom, a frame or a membership formula; a frame with
  multiple slots makes it compound);
* `retract φ`: "Retract(φ)" with φ a positional atom or a frame (compound if multi-slot);
* `retractSlot o s`: "Retract(o s)" (retract all slot values);
* `retractObj t`: "Retract(t)" (retract object);
* `modify φ`: "Modify(φ)", φ a frame (always compound);
* `execute p args`: "Execute(φ)" with φ = p(args) a positional atom. -/
inductive Action (C : Type) where
  | assert : Atomic C → Action C
  | retract : Atomic C → Action C
  | retractSlot : Term C → Term C → Action C
  | retractObj : Term C → Action C
  | modify : Atomic C → Action C
  | execute : C → List (Term C) → Action C
  deriving DecidableEq

section Actions
variable {C : Type}

/-- Whether a target is a positional atom, a single-slot frame or a membership formula. -/
def Atomic.isAssertSimple : Atomic C → Bool
  | .atom _ _ => true
  | .member _ _ => true
  | .frame _ [_] => true
  | _ => false

/-- §3.1.1 Definition (Atomic action) 1–5 (vs. compound, Definition (Compound action) 1–3). -/
def Action.isAtomic : Action C → Bool
  | .assert φ => φ.isAssertSimple
  | .retract (.atom _ _) => true
  | .retract (.frame _ [_]) => true
  | .retract _ => false
  | .retractSlot _ _ => true
  | .retractObj _ => true
  | .modify _ => false
  | .execute _ _ => true

/-- §3.1.2 Definition (Action variable declaration): the binding is either `New()` ("frame object
declaration") or a frame o[s->v] ("frame slot value"; §3.1.3 allows several slots). -/
inductive Binding (C : Type) where
  | new : Binding C
  | frame : Term C → List (Term C × Term C) → Binding C
  deriving DecidableEq

/-- §3.1.2 Definition (Action block): "Do((v[1] p[1]) ... (v[n] p[n]) a[1] ... a[m])", n ≥ 0,
m ≥ 1 (m ≥ 1 is checked by `ActionBlock.wellFormed`). -/
structure ActionBlock (C : Type) where
  decls : List (Var × Binding C)
  actions : List (Action C)
  deriving DecidableEq

/-- §3.1.1 Definition (Ground action): the target has no variables (an atomic formula with
Var(t) = ∅, or a pair with Var(o) = Var(s) = ∅). -/
def Action.targetVars : Action C → List Var
  | .assert φ => φ.vars
  | .retract φ => φ.vars
  | .retractSlot o s => o.vars ++ s.vars
  | .retractObj t => t.vars
  | .modify φ => φ.vars
  | .execute _ args => Term.varsL args

/-- §3.1.1 Definition (Ground action). -/
def Action.isGround (a : Action C) : Bool := a.targetVars.isEmpty

/-- §3.1.3 extension of Var to actions: "if f is an action with target t and t is an atomic
formula, then Var(f) = Var(t); if ... t is a pair (o, s) of terms, then Var(f) = Var(o) ∪ Var(s)".
For Execute the target is the positional atom p(args). -/
def Action.vars (a : Action C) : List Var := a.targetVars

/-- §3.1.3 "if f is a frame object declaration, New(), then Var(f) = ∅"; for a frame binding,
the Var of the frame. -/
def Binding.vars : Binding C → List Var
  | .new => []
  | .frame o s => o.vars ++ slotVars s

/-- Union of `Action.vars`. -/
def actionsVars : List (Action C) → List Var
  | [] => []
  | a :: as => a.vars ++ actionsVars as

/-- §4.1.1 extension of Var to action blocks: "Var(f) = ∪[1 ≤ i ≤ m] Var(a[i]) \ {?v[1] ... ?v[n]}".
(Literal: the variables of the bindings p[i] are not included; see Observations.) -/
def ActionBlock.vars (b : ActionBlock C) : List Var :=
  (actionsVars b.actions).filter fun x => !(b.decls.map Prod.fst).contains x

/-- Whether a term is the variable `v`. -/
def Term.isVar (v : Var) : Term C → Bool
  | .var x => x == v
  | _ => false

/-- §3.1.3 Definition (Well-formed action). The "well-formed atom/frame/term" conditions are the
formula conditions of §2.1.4 applied to the target. -/
def Action.wellFormed [DecidableEq C] (E : ExtSchemas C) : Action C → Bool
  | .assert φ => (match φ with
      | .atom _ _ | .frame _ _ | .member _ _ => true
      | _ => false) && (Formula.atomic φ).wellFormed E
  | .retract φ => (match φ with
      | .atom _ _ | .frame _ _ => true
      | _ => false) && (Formula.atomic φ).wellFormed E
  | .retractObj t => uniqueContexts t.occ && t.wfExt E
  | .retractSlot o s => uniqueContexts (o.occ ++ s.occ) && o.wfExt E && s.wfExt E
  | .modify φ => (match φ with
      | .frame _ _ => true
      | _ => false) && (Formula.atomic φ).wellFormed E
  | .execute p args => E.isAct p args.length && Term.wfExtL E args

/-- §3.1.3 Definition (Well-formed action variable declaration): "p = New(), or ... p is a well
formed frame atomic formula, p = o[a[1]->t[1]...a[n]->t[n]], n ≥ 1, and ... v ∈ {t[1] ... t[n]}
and v ∉ Var(o) ∪ Var(a[1]) ∪ ... ∪ Var(a[n]) and ∀ t[i], either v = t[i] or v ∉ Var(t[i])". -/
def declWellFormed [DecidableEq C] (E : ExtSchemas C) : Var × Binding C → Bool
  | (_, .new) => true
  | (v, .frame o s) =>
      (Formula.atomic (.frame o s)).wellFormed E && !s.isEmpty
      && s.any (fun kv => kv.2.isVar v)
      && !(o.vars.contains v) && !((s.map fun kv => kv.1.vars).flatten.contains v)
      && s.all (fun kv => kv.2.isVar v || !(kv.2.vars.contains v))

/-- §3.1.3 the relation "b[1] < b[2] if and only if v[1] ∈ Var(p[2])" on declarations. -/
def declLt (b1 b2 : Var × Binding C) : Bool := b2.2.vars.contains b1.1

/-- Reachability in `declLt` with at most `k` steps (fuel = number of declarations). -/
def declReach (ds : List (Var × Binding C)) : Nat → Var × Binding C → Var × Binding C → Bool
  | 0, _, _ => false
  | k + 1, a, b => declLt a b || ds.any (fun c => declLt a c && declReach ds k c b)

/-- §3.1.3 "the action variable declarations, if any, are partially ordered by the ordering ...
b[1] < b[2] iff v[1] ∈ Var(p[2])". Read as: the transitive closure of `<` relates no two
distinct declarations both ways (antisymmetry; the relation is reflexive on every frame binding,
since v ∈ Var(o[s->v]), see Observations). -/
def declsPartiallyOrdered [DecidableEq C] (ds : List (Var × Binding C)) : Bool :=
  ds.all fun a => ds.all fun b =>
    a == b || !(declReach ds ds.length a b && declReach ds ds.length b a)

/-- §3.1.3 Definition (Well-formed action block). -/
def ActionBlock.wellFormed [DecidableEq C] (E : ExtSchemas C) (b : ActionBlock C) : Bool :=
  -- "all the action variable declarations, if any, are well-formed"
  b.decls.all (declWellFormed E)
  -- "each action variable ... is assigned a value by one and only one action variable binding"
  && b.decls.all (fun d1 => b.decls.all fun d2 => d1.2 == d2.2 || d1.1 != d2.1)
  -- "partially ordered"
  && declsPartiallyOrdered b.decls
  -- "all the actions in the action block are well-formed actions"
  && b.actions.all (Action.wellFormed E)
  -- m ≥ 1 (§3.1.2)
  && !b.actions.isEmpty
  -- "if an action ... asserts a membership atomic formula, Assert(t[1] # t[2]), then ... t[1], is
  -- an action variable that is declared in the action block and the action variable binding is
  -- a frame object declaration"
  && b.actions.all (fun a => match a with
      | .assert (.member (.var x) _) => b.decls.contains (x, .new)
      | .assert (.member _ _) => false
      | _ => true)

/-- §3.1.3 Definition (RIF-PRD action language): "the set of all the well-formed action blocks". -/
def ActionLanguage [DecidableEq C] (E : ExtSchemas C) : ActionBlock C → Prop :=
  fun b => b.wellFormed E = true

end Actions

/-! ### 4.1.1 Rules -/

/-- §4.1.1 Definition (Rule): an unconditional action block (`uncond`); a conditional action
block "If condition, Then action" (`cond`); a rule with variable declaration
"Forall ?v[1]...?v[n] such that (p[1]...p[m]) (rule)" (`forallR`, the patterns may be empty, as
in §4.1.4 "with or without patterns" and the XML syntax `pattern*`). -/
inductive Rule (C : Type) where
  | uncond : ActionBlock C → Rule C
  | cond : Formula C → ActionBlock C → Rule C
  | forallR : List Var → List (Formula C) → Rule C → Rule C

section Rules
variable {C : Type}

/-- §4.1.1 extension of Var to rules: "if f is a conditional action block ... Var(f) = Var(c) ∪
Var(a)"; "if f is a quantified rule ... Var(f) = (Var(r) ∪ Var(p[1]) ∪ ... ∪ Var(p[m])) \
{?v[1] ... ?v[n]}". -/
def Rule.vars : Rule C → List Var
  | .uncond a => a.vars
  | .cond c a => c.vars ++ a.vars
  | .forallR vs ps r => (r.vars ++ Formula.varsL ps).filter fun x => !vs.contains x

/-- §4.1.4 "The function CVar, that maps a rule to the set of its rule variables": CVar of an
action block is ∅; "CVar(r) = CVar(r') ∪ {?v[1]...?v[n]}". -/
def Rule.cvars : Rule C → List Var
  | .uncond _ => []
  | .cond _ _ => []
  | .forallR vs _ r => r.cvars ++ vs

/-- The action block of a rule. -/
def Rule.block : Rule C → ActionBlock C
  | .uncond a => a
  | .cond _ a => a
  | .forallR _ _ r => r.block

/-- §4.1.4 Definition (Well-formed rule). The Forall arity n ≥ 1 of §4.1.1 is also checked. -/
def Rule.wellFormed [DecidableEq C] (E : ExtSchemas C) : Rule C → Bool
  | .uncond a => a.wellFormed E
  | .cond c a => c.wellFormed E && a.wellFormed E
  | .forallR vs ps r => !vs.isEmpty && ps.all (Formula.wellFormed E) && r.wellFormed E

end Rules

/-! ### 4.1.2 Groups -/

/-- §4.1.2 Definition (Group): "A group consists of a, possibly empty, set of rules and groups,
associated with a conflict resolution strategy and, a priority". `Sentence.group strategy
priority members` is "Group strategy priority (rg[0] ... rg[n])" with optional strategy and
priority. -/
inductive Sentence (C : Type) where
  | rule : Rule C → Sentence C
  | group : Option C → Option Int → List (Sentence C) → Sentence C

/-- A group (the payload of a document). -/
structure Group (C : Type) where
  strategy : Option C
  priority : Option Int
  sentences : List (Sentence C)

/-- The group as a sentence. -/
def Group.toSentence {C : Type} (g : Group C) : Sentence C := .group g.strategy g.priority g.sentences

/-- §4.1.2 "If a conflict resolution strategy is not explicitly attached to a group, the strategy
defaults to rif:forwardChaining". `fc` is the constant rif:forwardChaining. -/
def Group.strategyOrDefault {C : Type} (fc : C) (g : Group C) : C := g.strategy.getD fc

/-! ### 5.1 Documents and imports -/

/-- §5.1.1 Definition (Import directive): "an IRI, the locator, ... and an optional second IRI
that identifies the profile of the import". IRIs are constants of type rif:iri. -/
structure Import (C : Type) where
  locator : C
  profile : Option C

/-- §5.1.2 Definition (RIF-PRD document): "zero or more import directives, and zero or one group". -/
structure Document (C : Type) where
  imports : List (Import C)
  group : Option (Group C)

end Owl2Verify.SemWeb.Full.RifPrd
