/-
OWL 2 RL in RIF -- Lean translation, part 3: the fragment of RIF Core the Note uses, with
* abstract syntax of the rules of Sections 4, 7 and 8 (frames s[p->o ...], positional atoms
  rif:error() and the helper predicates _checkChain, _sameKey, _allTypes, _needCheckChain,
  equality, External predicates and the External function func:index-of; Forall, :-, And);
* the well-formedness conditions of RIF-BLD 2.? (cited by RIF Core) on universal rules and facts:
  "?V1, ..., ?Vn ... distinct variables", "all the free variables in φ occur among ?V1 ... ?Vn";
* boundedness and safeness of RIF Core Section 6.1 (for conjunctions), with the binding patterns
  stated there ((b, ..., b) for every RIF-DTB built-in, and (b, u) for pred:list-contains);
* a model-theoretic semantics over generalized triples (frames as triples, the RIF-RDF
  combination reading of RIF RDF and OWL Compatibility; RDF lists correspond to RIF lists,
  Section 3.2.1.2; literals denote data values), as `Prop`;
* an executable bottom-up evaluator with fuel.

Built-ins are interpreted from RIF-DTB (saved copy): pred:list-contains (4.11.3.2),
func:index-of (4.11.4.10: returns "the ordered list of positions"), pred:numeric-not-equal
(4.5.2.4: same domains as numeric-equal, i.e. numbers), the guards pred:is-literal-T (4.2) and
pred:is-literal-not-T (4.3: "s1 is in the value space of one of the datatypes in DTS but not in
the value space of the datatype"), pred:literal-not-identical (4.1.1.1).
"If an argument value is outside of its domain, the truth value ... is left unspecified": an
atom whose truth is unspecified is true in some models and false in others, so it never
contributes to entailment; the semantics below models it as false (`Reading.literal`). The
reading `Reading.intended` compares the position lists returned by func:index-of instead (what
the rules evidently intend; Observation 7).
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Basic

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## Syntax -/

/-- A RIF variable: name and index (index 0 for the variables written in the document; the
templates of Appendix 8 produce ?u0, ?u1, ... as ("u", i)). -/
abbrev RVar := String × Nat

/-- The RIF-DTB built-in predicates the rule sets call. -/
inductive BPred where
  | listContains
  | numericNotEqual
  /-- pred:is-literal-T -/
  | isLiteral (d : Dt)
  /-- pred:is-literal-not-T -/
  | isLiteralNot (d : Dt)
  | literalNotIdentical
deriving DecidableEq, Repr

/-- The RIF-DTB built-in functions the rule sets call. -/
inductive BFun where
  | indexOf
deriving DecidableEq, Repr

/-- A simple term: variable or constant. -/
inductive Arg where
  | var (x : RVar)
  | const (t : Term)
deriving DecidableEq, Repr

/-- A term: simple, or an external function term External(f(args)). -/
inductive RT where
  | arg (a : Arg)
  | ext (f : BFun) (args : List Arg)
deriving DecidableEq, Repr

/-- Predicate symbols of positional atoms: rif:error (Section 4.2) and the helper predicates of
Section 4.3. -/
inductive PName where
  | error
  | checkChain
  | needCheckChain
  | sameKey
  | allTypes
deriving DecidableEq, Repr

/-- Atomic formulas. -/
inductive Atom where
  /-- frame o[k1->v1 ... kn->vn] -/
  | frame (o : Arg) (slots : List (Arg × Arg))
  /-- positional atom p(args) -/
  | pred (p : PName) (args : List Arg)
  /-- equality l = r -/
  | eq (l r : RT)
  /-- External(p(args)) -/
  | ext (p : BPred) (args : List Arg)
deriving DecidableEq, Repr

/-- A RIF Core clause: `Forall vars (head :- And(body))`; `vars = []` is a clause without
quantifier; `body = []` and `impl = false` is a fact. `label` is the comment (* <#name> *). -/
structure Rule where
  label : Option String := none
  vars : List RVar := []
  head : Atom
  body : List Atom := []
  impl : Bool := true
deriving DecidableEq, Repr

/-! ## Variables -/

/-- Variables of a simple term. -/
def Arg.vars : Arg → List RVar
  | .var x => [x]
  | .const _ => []

/-- Variables of a term. -/
def RT.vars : RT → List RVar
  | .arg a => a.vars
  | .ext _ as => as.flatMap Arg.vars

/-- Variables of an atom. -/
def Atom.vars : Atom → List RVar
  | .frame o sl => o.vars ++ sl.flatMap (fun kv => kv.1.vars ++ kv.2.vars)
  | .pred _ as => as.flatMap Arg.vars
  | .eq l r => l.vars ++ r.vars
  | .ext _ as => as.flatMap Arg.vars

/-- Variables occurring in a clause (head and body). -/
def Rule.allVars (r : Rule) : List RVar := (r.head.vars ++ r.body.flatMap Atom.vars).eraseDups

/-! ## Well-formedness (RIF-BLD Section 2, cited by RIF Core) -/

/-- "?V1, ..., ?Vn, n>0, are distinct variables ... It is required that all the free variables in
φ occur among the variables ?V1 ... ?Vn in the quantification part"; a clause without Forall
must be variable-free; heads are frames or positional atoms. -/
def Rule.wellFormed (r : Rule) : Bool :=
  r.vars.eraseDups.length == r.vars.length &&
  r.allVars.all (fun x => r.vars.contains x) &&
  (match r.head with | .frame _ _ | .pred _ _ => true | _ => false)

/-- Variables used but not quantified. -/
def Rule.unquantified (r : Rule) : List RVar := r.allVars.filter (fun x => !r.vars.contains x)

/-! ## Boundedness and safeness (RIF Core 6.1) -/

/-- "Each external function or predicate has an associated list of valid binding patterns":
(b, ..., b) for all RIF-DTB built-ins, plus (b, u) for pred:list-contains. Returned as the list
of argument positions that must be bound, for each valid pattern. -/
def BPred.patterns : BPred → Nat → List (List Bool)
  | .listContains, _ => [[true, true], [true, false]]
  | _, n => [List.replicate n true]

/-- Is a simple term bound, given the set of bound variables? -/
def Arg.boundIn (B : List RVar) : Arg → Bool
  | .var x => B.contains x
  | .const _ => true

/-- "An external function term External(f(t1,...,tn)) is bound ... if and only if f has a valid
binding pattern ... t_j is bound" (only pattern (b, ..., b) for func:index-of). -/
def RT.boundIn (B : List RVar) : RT → Bool
  | .arg a => a.boundIn B
  | .ext _ as => as.all (Arg.boundIn B)

/-- One round of the definition of boundedness in a conjunction: atoms that are neither
equalities nor external predicates bind their variables; an external predicate binds its
arguments in u-positions once the b-positions are bound; an equality binds a variable side
once the other side is bound. -/
def boundStep (body : List Atom) (B : List RVar) : List RVar :=
  body.foldl (fun B a => match a with
    | .frame _ _ | .pred _ _ => (B ++ a.vars).eraseDups
    | .ext p as =>
      let ok := (p.patterns as.length).filter (fun pat =>
        (as.zip pat).all (fun ap => !ap.2 || ap.1.boundIn B))
      if ok.isEmpty then B
      else (B ++ as.flatMap Arg.vars).eraseDups
    | .eq l r =>
      let B := match l with
        | .arg (.var x) => if r.boundIn B then (B ++ [x]).eraseDups else B
        | _ => B
      match r with
        | .arg (.var x) => if l.boundIn B then (B ++ [x]).eraseDups else B
        | _ => B) B

/-- The variables bound in a conjunction (least fixed point of `boundStep`; fuel: one round per
variable). Modelling note: the definition excludes the conjunct c_i itself when deciding whether
c_i binds; the fixed point includes it, which differs only for self-referential atoms such as
?x = ?x, which do not occur in the rule sets. -/
def boundVars (body : List Atom) : List RVar :=
  let n := (body.flatMap Atom.vars).eraseDups.length
  (List.range (n + 1)).foldl (fun B _ => boundStep body B) []

/-- Safe variables in a conjunction: those occurring in an atomic formula that is not an equality
between two variables, closed under equalities between two variables. -/
def safeVars (body : List Atom) : List RVar :=
  let base := (body.flatMap (fun a => match a with
    | .eq (.arg (.var _)) (.arg (.var _)) => []
    | a => a.vars)).eraseDups
  let n := (body.flatMap Atom.vars).eraseDups.length
  (List.range (n + 1)).foldl (fun S _ => body.foldl (fun S a => match a with
    | .eq (.arg (.var x)) (.arg (.var y)) =>
      let S := if S.contains y then (S ++ [x]).eraseDups else S
      if S.contains x then (S ++ [y]).eraseDups else S
    | _ => S) S) base

/-- RIF Core 6.1, "A RIF-Core rule r is safe if and only if r is a variable free atomic formula,
or a universal fact Forall v1..vn (f) with f variable free, or φ :- ψ where all the variables
that occur in φ are safe in ψ and all the variables that occur in ψ are bound in ψ, or Forall
v1..vn (r') with r' safe". -/
def Rule.safe (r : Rule) : Bool :=
  if !r.impl then r.head.vars.isEmpty
  else
    r.head.vars.all (fun x => (safeVars r.body).contains x) &&
    (r.body.flatMap Atom.vars).all (fun x => (boundVars r.body).contains x)

/-! ## Values -/

/-- Semantic objects: an RDF term (an individual or data value), or a RIF list of positions
(the result of func:index-of). -/
inductive Val where
  | t (x : Term)
  | idx (ns : List Nat)
deriving DecidableEq, Repr

/-- How to read pred:numeric-not-equal applied to the lists returned by func:index-of. -/
inductive Reading where
  /-- RIF-DTB as written: lists are outside the numeric domain, truth unspecified, no
  contribution to entailment. -/
  | literal
  /-- the evident intent: the two position lists differ. -/
  | intended
deriving DecidableEq, Repr

/-- Positions (0-based, RIF-DTB "Position Numbering") at which `x` occurs in `L`. -/
def positions (eqv : Term → Term → Bool) (L : List Term) (x : Term) : List Nat :=
  ((L.zip (List.range L.length)).filter (fun p => eqv p.1 x)).map Prod.snd

/-! ## Model-theoretic semantics -/

/-- RIF RDF and OWL Compatibility 3.2.1.2: an element l refers to an RDF list. -/
inductive RefersTo (T : Triple → Prop) : Term → List Term → Prop where
  | nil : RefersTo T (.v .rdf_nil) []
  | cons {l l' : Term} {y : Term} {L : List Term} :
      T (l, .v .rdf_first, y) → T (l, .v .rdf_rest, l') → RefersTo T l' L → RefersTo T l (y :: L)

/-- A structure for the RIF-RDF combination: the generalized triples that hold (frames) and the
extension of every positional predicate. -/
structure RStruct where
  T : Triple → Prop
  P : PName → List Term → Prop

/-- "Literals denote data values": the structure cannot distinguish terms the datatype map
identifies. -/
def RStruct.Respects (dm : DtMap) (M : RStruct) : Prop :=
  (∀ s p o s' p' o', dm.teq s s' = true → dm.teq p p' = true → dm.teq o o' = true →
    M.T (s, p, o) → M.T (s', p', o')) ∧
  (∀ q ts ts', ts.length = ts'.length → (∀ ab ∈ ts.zip ts', dm.teq ab.1 ab.2 = true) →
    M.P q ts → M.P q ts')

/-- Value of a simple term under an assignment. -/
def Arg.val (σ : RVar → Val) : Arg → Val
  | .var x => σ x
  | .const c => .t c

/-- Equality of values (literals by data value). -/
def Val.eqv (dm : DtMap) : Val → Val → Bool
  | .t a, .t b => dm.teq a b
  | .idx a, .idx b => decide (a = b)
  | _, _ => false

/-- A term denotes a value (relational: func:index-of is defined from the list the term refers
to). -/
def RT.Denotes (dm : DtMap) (M : RStruct) (σ : RVar → Val) : RT → Val → Prop
  | .arg a, v => a.val σ = v
  | .ext .indexOf [l, x], v => ∃ ll xx L, l.val σ = .t ll ∧ x.val σ = .t xx ∧
      RefersTo M.T ll L ∧ v = .idx (positions dm.teq L xx)
  | .ext _ _, _ => False

/-- Values of a list of simple terms as RDF terms, if they all are terms. -/
def argsTerms (σ : RVar → Val) (as : List Arg) : Option (List Term) :=
  as.foldr (fun a acc => match a.val σ, acc with
    | .t x, some l => some (x :: l)
    | _, _ => none) (some [])

/-- Truth of a built-in predicate on values. -/
def BPred.holds (dm : DtMap) (rd : Reading) (M : RStruct) : BPred → List Val → Prop
  | .listContains, [.t l, .t x] => ∃ L, RefersTo M.T l L ∧ ∃ y ∈ L, dm.teq y x = true
  | .numericNotEqual, [.t (.lit l d), .t (.lit l' d')] =>
      dm.wellTyped l d = true ∧ dm.wellTyped l' d' = true ∧ dm.sameVal l d l' d' = false
  | .numericNotEqual, [.idx a, .idx b] => rd = .intended ∧ a ≠ b
  | .isLiteral t, [.t (.lit l d)] => dm.wellTyped l d = true ∧ dm.inVS l d t = true
  | .isLiteralNot t, [.t (.lit l d)] => dm.wellTyped l d = true ∧ dm.inVS l d t = false
  | .literalNotIdentical, [.t (.lit l d), .t (.lit l' d')] =>
      dm.wellTyped l d = true ∧ dm.wellTyped l' d' = true ∧ dm.sameVal l d l' d' = false
  | _, _ => False

/-- Truth of an atomic formula. -/
def Atom.Holds (dm : DtMap) (rd : Reading) (M : RStruct) (σ : RVar → Val) : Atom → Prop
  | .frame o sl => ∀ kv ∈ sl, match o.val σ, kv.1.val σ, kv.2.val σ with
      | .t a, .t b, .t c => M.T (a, b, c)
      | _, _, _ => False
  | .pred p as => ∃ ts, argsTerms σ as = some ts ∧ M.P p ts
  | .eq l r => ∃ v w, l.Denotes dm M σ v ∧ r.Denotes dm M σ w ∧ v.eqv dm w = true
  | .ext p as => p.holds dm rd M (as.map (Arg.val σ))

/-- A structure satisfies a clause (universal closure). -/
def Rule.Sat (dm : DtMap) (rd : Reading) (M : RStruct) (r : Rule) : Prop :=
  ∀ σ : RVar → Val, (∀ a ∈ r.body, a.Holds dm rd M σ) → r.head.Holds dm rd M σ

/-- A model of a RIF document combined with a graph: respects data values, contains the graph,
satisfies every clause, and does not make rif:error() true (Section 4.2: "If this predicate is
derived then the original RDF graph is inconsistent"). -/
def RModel (dm : DtMap) (rd : Reading) (R : List Rule) (G : Graph) (M : RStruct) : Prop :=
  M.Respects dm ∧ (∀ x ∈ G, M.T x) ∧ (∀ r ∈ R, r.Sat dm rd M) ∧ ¬ M.P .error []

/-- Entailment of a generalized triple by the combination (simple entailment, restricted to
generalized triples; see the coverage file). -/
def REntails (dm : DtMap) (rd : Reading) (R : List Rule) (G : Graph) (t : Triple) : Prop :=
  ∀ M, RModel dm rd R G M → M.T t

/-- The combination derives rif:error(): it has no model. -/
def RInconsistent (dm : DtMap) (rd : Reading) (R : List Rule) (G : Graph) : Prop :=
  ∀ M, ¬ RModel dm rd R G M

/-! ## Executable evaluator -/

/-- A finite fact base: triples (frames), positional facts, and the rif:error() flag. -/
structure Facts where
  tr : Graph
  pr : List (PName × List Term) := []
  err : Bool := false
deriving Repr

/-- A finite assignment. -/
abbrev RSubst := List (RVar × Val)

/-- Look up a variable. -/
def RSubst.get (σ : RSubst) (x : RVar) : Option Val := (σ.find? (fun p => p.1 = x)).map Prod.snd

/-- Match a simple term against an RDF term (literals compared by data value). -/
def Arg.matchT (dm : DtMap) (σ : RSubst) : Arg → Term → Option RSubst
  | .const c, u => if dm.teq c u then some σ else none
  | .var x, u => match σ.get x with
    | some (.t v) => if dm.teq v u then some σ else none
    | some (.idx _) => none
    | none => some ((x, .t u) :: σ)

/-- Value of a bound simple term. -/
def Arg.eval (σ : RSubst) : Arg → Option Val
  | .const c => some (.t c)
  | .var x => σ.get x

/-- Value of a term; func:index-of uses the first list the node refers to (RIF-DTB functions are
single-valued; a node referring to several lists is outside list-safe graphs). -/
def RT.eval (dm : DtMap) (F : Facts) (σ : RSubst) : RT → Option Val
  | .arg a => a.eval σ
  | .ext .indexOf [l, x] => match l.eval σ, x.eval σ with
    | some (.t ll), some (.t xx) => match lists F.tr ll with
      | L :: _ => some (.idx (positions dm.teq L xx))
      | [] => none
    | _, _ => none
  | .ext _ _ => none

/-- Evaluate a built-in predicate on bound values. -/
def BPred.eval (dm : DtMap) (rd : Reading) (F : Facts) : BPred → List Val → Bool
  | .listContains, [.t l, .t x] => (lists F.tr l).any (fun L => L.any (fun y => dm.teq y x))
  | .numericNotEqual, [.t (.lit l d), .t (.lit l' d')] =>
      dm.wellTyped l d && dm.wellTyped l' d' && !dm.sameVal l d l' d'
  | .numericNotEqual, [.idx a, .idx b] => rd == .intended && a != b
  | .isLiteral t, [.t (.lit l d)] => dm.wellTyped l d && dm.inVS l d t
  | .isLiteralNot t, [.t (.lit l d)] => dm.wellTyped l d && !dm.inVS l d t
  | .literalNotIdentical, [.t (.lit l d), .t (.lit l' d')] =>
      dm.wellTyped l d && dm.wellTyped l' d' && !dm.sameVal l d l' d'
  | _, _ => false

/-- Match a list of simple terms against a list of terms. -/
def matchArgs (dm : DtMap) : RSubst → List Arg → List Term → Option RSubst
  | σ, [], [] => some σ
  | σ, a :: as, t :: ts => (a.matchT dm σ t).bind (fun σ => matchArgs dm σ as ts)
  | _, _, _ => none

/-- All extensions of an assignment that satisfy an atom in the fact base. pred:list-contains
with an unbound item enumerates the members (binding pattern (b, u)); an equality with an
unbound variable side binds it. -/
def Atom.eval (dm : DtMap) (rd : Reading) (F : Facts) (σ : RSubst) : Atom → List RSubst
  | .frame o sl => sl.foldl (fun ss kv => ss.flatMap (fun σ =>
      F.tr.filterMap (fun t => (o.matchT dm σ t.1).bind (fun σ =>
        (kv.1.matchT dm σ t.2.1).bind (fun σ => kv.2.matchT dm σ t.2.2))))) [σ]
  | .pred p as => F.pr.filterMap (fun f => if f.1 = p then matchArgs dm σ as f.2 else none)
  | .eq l r => match l.eval dm F σ, r.eval dm F σ with
    | some v, some w => if v.eqv dm w then [σ] else []
    | none, some w => match l with
      | .arg (.var x) => [(x, w) :: σ]
      | _ => []
    | some v, none => match r with
      | .arg (.var x) => [(x, v) :: σ]
      | _ => []
    | none, none => []
  | .ext .listContains [l, .var x] => match l.eval σ, σ.get x with
    | some (.t ll), none =>
      ((lists F.tr ll).flatMap id).eraseDups.map (fun y => (x, .t y) :: σ)
    | some lv, some xv => if BPred.listContains.eval dm rd F [lv, xv] then [σ] else []
    | _, _ => []
  | .ext p as => match as.mapM (Arg.eval σ) with
    | some vs => if p.eval dm rd F vs then [σ] else []
    | none => []

/-- All assignments satisfying a conjunction, left to right. -/
def evalAtoms (dm : DtMap) (rd : Reading) (F : Facts) : List Atom → RSubst → List RSubst
  | [], σ => [σ]
  | a :: rest, σ => (a.eval dm rd F σ).flatMap (evalAtoms dm rd F rest)

/-- Ground value of a simple term as an RDF term. -/
def Arg.term (σ : RSubst) (a : Arg) : Option Term :=
  match a.eval σ with
  | some (.t x) => some x
  | _ => none

/-- Add the consequences of one clause to a fact base. -/
def Rule.fire (dm : DtMap) (rd : Reading) (F : Facts) (r : Rule) : Facts :=
  let ss := evalAtoms dm rd F r.body []
  ss.foldl (fun F σ => match r.head with
    | .frame o sl =>
      let ts := sl.filterMap (fun kv => match o.term σ, kv.1.term σ, kv.2.term σ with
        | some a, some b, some c => some (a, b, c)
        | _, _, _ => none)
      { F with tr := F.tr.addAll ts }
    | .pred .error [] => { F with err := true }
    | .pred p as => match as.mapM (Arg.term σ) with
      | some ts => if F.pr.contains (p, ts) then F else { F with pr := F.pr ++ [(p, ts)] }
      | none => F
    | _ => F) F

/-- Forward chaining: `fuel` rounds over all clauses. -/
def rifClosure (dm : DtMap) (rd : Reading) (R : List Rule) (fuel : Nat) (G : Graph) : Facts :=
  (List.range fuel).foldl (fun F _ => R.foldl (Rule.fire dm rd) F) { tr := G }

/-! ## Shorthands for transcribing presentation syntax -/

/-- ?x -/
abbrev q (x : String) : Arg := .var (x, 0)
/-- a vocabulary constant -/
abbrev k (x : V) : Arg := .const (.v x)
/-- a datatype IRI constant -/
abbrev kd (d : Dt) : Arg := .const (.dt d)
/-- s[p->o] -/
abbrev fr (s p o : Arg) : Atom := .frame s [(p, o)]
/-- rif:error() -/
abbrev err : Atom := .pred .error []
/-- External(pred:list-contains(l x)) -/
abbrev lc (l x : Arg) : Atom := .ext .listContains [l, x]
/-- ?i = External(func:index-of(l x)) -/
abbrev ixo (i l x : Arg) : Atom := .eq (.arg i) (.ext .indexOf [l, x])
/-- External(pred:numeric-not-equal(a b)) -/
abbrev nne (a b : Arg) : Atom := .ext .numericNotEqual [a, b]
/-- Forall vars (head :- And(body)) with document variables -/
def rule (label : String) (vs : List String) (head : Atom) (body : List Atom) : Rule :=
  { label := some label, vars := vs.map (fun x => (x, 0)), head := head, body := body }
/-- an unlabelled clause -/
def rule' (vs : List String) (head : Atom) (body : List Atom) : Rule :=
  { vars := vs.map (fun x => (x, 0)), head := head, body := body }
/-- a ground fact -/
def fact (label : String) (a : Atom) : Rule := { label := some label, head := a, impl := false }

/-! ## Facts about the semantics -/

/-- Entailment is monotone in the graph. -/
theorem REntails.mono_graph {dm : DtMap} {rd : Reading} {R : List Rule} {G G' : Graph}
    {t : Triple} (h : ∀ x ∈ G, x ∈ G') (e : REntails dm rd R G t) : REntails dm rd R G' t :=
  fun M ⟨h1, h2, h3, h4⟩ => e M ⟨h1, fun x hx => h2 x (h x hx), h3, h4⟩

/-- Entailment is monotone in the rule set. -/
theorem REntails.mono_rules {dm : DtMap} {rd : Reading} {R R' : List Rule} {G : Graph}
    {t : Triple} (h : ∀ r ∈ R, r ∈ R') (e : REntails dm rd R G t) : REntails dm rd R' G t :=
  fun M ⟨h1, h2, h3, h4⟩ => e M ⟨h1, h2, fun r hr => h3 r (h r hr), h4⟩

/-- Under the literal reading, an atom pred:numeric-not-equal(?i ?j) whose arguments are the
position lists of func:index-of is never true: the rules of Section 4.3.1 that rely on it never
fire (Observation 7). -/
theorem numericNotEqual_idx_literal (dm : DtMap) (M : RStruct) (a b : List Nat) :
    ¬ BPred.numericNotEqual.holds dm .literal M [.idx a, .idx b] := by
  simp [BPred.holds]

end Owl2Verify.SemWeb.Full.OwlRlRif
