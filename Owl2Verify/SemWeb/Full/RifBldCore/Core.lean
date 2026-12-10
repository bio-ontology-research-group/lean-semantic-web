import Owl2Verify.SemWeb.Full.RifBldCore.Semantics
import Owl2Verify.SemWeb.Full.RifBldCore.Ebnf

/-!
# RIF Core Dialect (Second Edition), W3C REC 5 February 2013

Source: https://www.w3.org/TR/rif-core/ (saved copy:
`semweb-audit-scratch/full/rif-bld-core/src/rif-core.txt`).

RIF-Core is defined as a syntactic restriction of RIF-BLD (§2), with the semantics of RIF-BLD
(§4, §6), plus the safeness criteria of §6.1, the informative strong safeness of §6.2, and the
conformance clauses of §7. Section 3 (RIF-Core as a specialization of RIF-PRD) and the claim
that the PRD semantics coincides are not transcribed here (they depend on RIF-PRD).

Modelling notes.
* Safeness and boundedness are defined in the spec "for condition formulas in disjunctive normal
  form"; the two transforms (pulling existentials out with renaming, then DNF) are implemented
  (`pullEx`, `dnf`), and the mutually recursive definitions run with a fuel argument that is
  larger than the natural recursion depth (each step removes a conjunct or descends into a
  subterm); the fuel is computed from the size of the conjunction.
* Binding patterns of RIF-DTB built-ins are generated from the schema arities, which are a
  parameter (RIF-DTB is another module).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace Core

/-! ### 2.1–2.4 The syntactic restrictions -/

mutual
/-- §2.3 "Subterms that occur inside atomic formulas can be variables, constants, ground list, or
external positional terms." Recursively, so no uninterpreted function term and no
named-argument term occurs anywhere (§2.1 removes ArgNames, §2.2 removes named-argument terms;
§2.5 "no symbol in RIF-Core can occur in the context of an (uninterpreted) function symbol"). -/
def coreTerm : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .list as => coreGroundL as
  | .external (.pos _ as) => coreTermL as
  | .annot _ m e => coreMeta m && coreTerm e
  | _ => false
/-- List version of `coreTerm`. -/
def coreTermL : List Expr → Bool
  | [] => true
  | e :: es => coreTerm e && coreTermL es
/-- §2.2 "In RIF-Core there are only closed ground lists." Definition (List Term): "A closed ground
list has the form List(t[1] ... [m]), where m≥0 and t[1], ..., t[m] are ground terms (no tail and
no variables are allowed)". Ground Core terms: constants, ground lists, ground external
positional terms. -/
def coreGround : Expr → Bool
  | .const _ => true
  | .list as => coreGroundL as
  | .external (.pos _ as) => coreGroundL as
  | .annot _ m e => coreMeta m && coreGround e
  | _ => false
/-- List version of `coreGround`. -/
def coreGroundL : List Expr → Bool
  | [] => true
  | e :: es => coreGround e && coreGroundL es
/-- §2.4 "The frame formulas that are allowed as part of an annotation must be syntactically
correct for RIF-Core. In particular, no function symbols are allowed in such a formula." -/
def coreMeta : Option Expr → Bool
  | none => true
  | some (.frame o ks vs) => coreTerm o && coreTermL ks && coreTermL vs
  | some (.and fs) => coreFrames fs
  | some _ => false
/-- List of Core frames. -/
def coreFrames : List Expr → Bool
  | [] => true
  | .frame o ks vs :: fs => coreTerm o && coreTermL ks && coreTermL vs && coreFrames fs
  | _ => false
end

/-- §2.3 Core atomic formulas: positional atoms, equality, membership, frames and external
positional atoms whose subterms satisfy `coreTerm`; "Terms with named arguments and subclass
terms are excluded from RIF-Core." -/
def coreAtomic : Expr → Bool
  | .pos _ as => coreTermL as
  | .equal a b => coreTerm a && coreTerm b
  | .member a b => coreTerm a && coreTerm b
  | .frame o ks vs => coreTerm o && coreTermL ks && coreTermL vs
  | .external (.pos _ as) => coreTermL as
  | .annot _ m e => coreMeta m && coreAtomic e
  | _ => false

/-- §2.3 "Equality terms and class membership terms cannot occur in rule conclusions -- they are
allowed only in rule premises." (External atoms are already excluded by RIF-BLD.) -/
def coreConclAtom : Expr → Bool
  | e@(.pos _ _) => coreAtomic e
  | e@(.frame _ _ _) => coreAtomic e
  | .annot _ m e => coreMeta m && coreConclAtom e
  | _ => false

/-- A Core rule conclusion: an allowed atom or a conjunction of them. -/
def coreConcl : Expr → Bool
  | .and fs => fs.all coreConclAtom
  | .annot _ m e => coreMeta m && coreConcl e
  | e => coreConclAtom e

mutual
/-- §2.3 "The Formulas of RIF-Core are the formulas of RIF-BLD with the following restrictions",
applied throughout a formula. -/
def coreFormula : Expr → Bool
  | .and fs => coreFormulaL fs
  | .or fs => coreFormulaL fs
  | .exists _ f => coreFormula f
  | .implies c b => coreConcl c && coreFormula b
  | .forall _ f => coreFormula f
  | .group fs => coreFormulaL fs
  | .annot _ m e => coreMeta m && coreFormula e
  | e => coreAtomic e
/-- List version of `coreFormula`. -/
def coreFormulaL : List Expr → Bool
  | [] => true
  | e :: es => coreFormula e && coreFormulaL es
end

/-- §2.5 "A syntactically correct RIF-Core formula that passes the well-formedness test for
RIF-BLD is also a well-formed RIF-Core formula." -/
def wfCore (r : Reading) (L : Lang) (φ : Expr) : Bool := wfFormula r L φ && coreFormula φ

/-- A RIF-Core document: a RIF-BLD document whose annotations and group are within Core. -/
def coreDocument (d : Document) : Bool :=
  coreMeta d.annMeta &&
  d.directives.all (fun | .imp _ m _ _ => coreMeta m | _ => true) &&
  (match d.group with | none => true | some g => coreFormula g)

/-! ### 2.6 EBNF for RIF-Core (informative) -/

namespace Ebnf

mutual
/-- `TERM ::= IRIMETA? (Const | Var | List | 'External' '(' Expr ')')`, `Expr ::= UNITERM`,
`UNITERM ::= Const '(' (TERM* ')'` (the spec's production has an unbalanced parenthesis; read as
`Const '(' TERM* ')'`), `List ::= 'List' '(' GROUNDTERM* ')'`. -/
def TERM : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .list as => GROUNDTERMs as
  | .external (.pos _ as) => TERMs as
  | .annot i m e => RifBldCore.Ebnf.iriConstOK i && META m && RifBldCore.Ebnf.notAnnot e && TERM e
  | _ => false
/-- `TERM*`. -/
def TERMs : List Expr → Bool
  | [] => true
  | e :: es => TERM e && TERMs es
/-- `GROUNDTERM ::= IRIMETA? (Const | List | 'External' '(' GROUNDUNITERM ')')`,
`GROUNDUNITERM ::= Const '(' GROUNDTERM* ')'`. -/
def GROUNDTERM : Expr → Bool
  | .const _ => true
  | .list as => GROUNDTERMs as
  | .external (.pos _ as) => GROUNDTERMs as
  | .annot i m e => RifBldCore.Ebnf.iriConstOK i && META m && RifBldCore.Ebnf.notAnnot e &&
      GROUNDTERM e
  | _ => false
/-- `GROUNDTERM*`. -/
def GROUNDTERMs : List Expr → Bool
  | [] => true
  | e :: es => GROUNDTERM e && GROUNDTERMs es
/-- `IRIMETA ::= '(*' IRICONST? (Frame | 'And' '(' Frame* ')')? '*)'` (metadata part). -/
def META : Option Expr → Bool
  | none => true
  | some (.frame o ks vs) => ks.length == vs.length && TERM o && TERMs ks && TERMs vs
  | some (.and fs) => Frames fs
  | some _ => false
/-- `Frame*`. -/
def Frames : List Expr → Bool
  | [] => true
  | .frame o ks vs :: fs => ks.length == vs.length && TERM o && TERMs ks && TERMs vs && Frames fs
  | _ => false
end

/-- `ATOMIC ::= IRIMETA? (Atom | Frame)`. -/
def ATOMIC : Expr → Bool
  | .pos _ as => TERMs as
  | .frame o ks vs => ks.length == vs.length && TERM o && TERMs ks && TERMs vs
  | .annot i m (.pos _ as) => RifBldCore.Ebnf.iriConstOK i && META m && TERMs as
  | .annot i m (.frame o ks vs) => RifBldCore.Ebnf.iriConstOK i && META m &&
      ks.length == vs.length && TERM o && TERMs ks && TERMs vs
  | _ => false

mutual
/-- `FORMULA ::= IRIMETA? 'And' '(' FORMULA* ')' | IRIMETA? 'Or' '(' FORMULA* ')' |
IRIMETA? 'Exists' Var+ '(' FORMULA ')' | ATOMIC | IRIMETA? Equal | IRIMETA? Member |
IRIMETA? 'External' '(' Atom ')'`. -/
def FORMULA : Expr → Bool
  | .and fs => FORMULAs fs
  | .or fs => FORMULAs fs
  | .exists vs f => !vs.isEmpty && FORMULA f
  | .equal a b => TERM a && TERM b
  | .member a b => TERM a && TERM b
  | .external (.pos _ as) => TERMs as
  | .annot i m e => RifBldCore.Ebnf.iriConstOK i && META m && RifBldCore.Ebnf.notAnnot e &&
      FORMULA e
  | e => ATOMIC e
/-- `FORMULA*`. -/
def FORMULAs : List Expr → Bool
  | [] => true
  | e :: es => FORMULA e && FORMULAs es
end

/-- `Implies ::= IRIMETA? (ATOMIC | 'And' '(' ATOMIC* ')') ':-' FORMULA`. -/
def Implies : Expr → Bool
  | .implies (.and hs) b => hs.all ATOMIC && FORMULA b
  | .implies h b => ATOMIC h && FORMULA b
  | .annot i m (.implies (.and hs) b) => RifBldCore.Ebnf.iriConstOK i && META m &&
      hs.all ATOMIC && FORMULA b
  | .annot i m (.implies h b) => RifBldCore.Ebnf.iriConstOK i && META m && ATOMIC h && FORMULA b
  | _ => false

/-- `CLAUSE ::= Implies | ATOMIC`. -/
def CLAUSE (e : Expr) : Bool := Implies e || ATOMIC e

/-- `RULE ::= (IRIMETA? 'Forall' Var+ '(' CLAUSE ')') | CLAUSE`. -/
def RULE : Expr → Bool
  | .forall vs c => !vs.isEmpty && CLAUSE c
  | .annot i m (.forall vs c) => RifBldCore.Ebnf.iriConstOK i && META m && !vs.isEmpty && CLAUSE c
  | e => CLAUSE e

mutual
/-- `Group ::= IRIMETA? 'Group' '(' (RULE | Group)* ')'`. -/
def Group : Expr → Bool
  | .group fs => Members fs
  | .annot i m (.group fs) => RifBldCore.Ebnf.iriConstOK i && META m && Members fs
  | _ => false
/-- `(RULE | Group)*`. -/
def Members : List Expr → Bool
  | [] => true
  | e :: es => (RULE e || Group e) && Members es
end

end Ebnf

/-! ### 4 Semantics -/

/-- §4 "the semantics of RIF-Core is identical to the semantics of RIF-BLD for that subset";
§6 "The semantics of a RIF-Core formula is the same as the semantics given to it by RIF-BLD." -/
def Entails (P : DTB) (Lg : Lang) (K : Partition P) (φ ψ : AnyFormula) : Prop :=
  RifBldCore.Entails P Lg K φ ψ

/-! ### 6.1 Safeness -/

/-- §6.1 Definition (Binding pattern): "lists of the form (p[1], ..., p[n]), such that p[i]=b or
p[i]=u ... b stands for a "bound" and u stands for an "unbound" argument." -/
inductive BP where
  | b
  | u
  deriving DecidableEq, Repr

/-- `pred:iri-string`. -/
def iriStringC : Const := ⟨"http://www.w3.org/2007/rif-builtin-predicate#iri-string", rifIri⟩
/-- `pred:list-contains`. -/
def listContainsC : Const := ⟨"http://www.w3.org/2007/rif-builtin-predicate#list-contains", rifIri⟩

/-- §6.1 "Every function or predicate f defined in [RIF-DTB] has a valid binding pattern for each
of its schemas with only the symbol b such that its length is the number of arguments in the
schema. In addition, the external predicate pred:iri-string has the valid binding patterns (b, u)
and (u, b) and the external predicate pred:list-contains has the valid binding pattern (b, u).
The functions and predicates defined in [RIF-DTB] have no other valid binding patterns."
`arities f` lists the argument counts of the RIF-DTB schemas of `f` (a parameter). -/
def dtbPatterns (arities : Const → List Nat) (f : Const) : List (List BP) :=
  (arities f).map (fun n => List.replicate n .b) ++
  (if f == iriStringC then [[.b, .u], [.u, .b]] else []) ++
  (if f == listContainsC then [[.b, .u]] else [])

/-- Parameters of the safeness criteria: "Each external function or predicate has an associated
list of valid binding patterns" (for RIF-DTB built-ins: `dtbPatterns`), and, for strong
safeness, which symbols are RIF-DTB functions and which of those are casting functions. -/
structure SafetyParams where
  patterns : Const → List (List BP)
  isDTBFun : Const → Bool
  isCasting : Const → Bool

mutual
/-- Rename every occurrence of a variable (used on binder-free formulas). -/
def renVar (x y : Var) : Expr → Expr
  | .var v => .var (if v == x then y else v)
  | .const c => .const c
  | .pos f as => .pos f (renVarL x y as)
  | .named f ns vs => .named f ns (renVarL x y vs)
  | .list as => .list (renVarL x y as)
  | .openList as t => .openList (renVarL x y as) (renVar x y t)
  | .equal a b => .equal (renVar x y a) (renVar x y b)
  | .member a b => .member (renVar x y a) (renVar x y b)
  | .subclass a b => .subclass (renVar x y a) (renVar x y b)
  | .frame o ks vs => .frame (renVar x y o) (renVarL x y ks) (renVarL x y vs)
  | .external t => .external (renVar x y t)
  | .and fs => .and (renVarL x y fs)
  | .or fs => .or (renVarL x y fs)
  | .exists vs f => .exists (vs.map fun v => if v == x then y else v) (renVar x y f)
  | .implies a b => .implies (renVar x y a) (renVar x y b)
  | .forall vs f => .forall (vs.map fun v => if v == x then y else v) (renVar x y f)
  | .group fs => .group (renVarL x y fs)
  | .annot i m e => .annot i m (renVar x y e)
/-- List version of `renVar`. -/
def renVarL (x y : Var) : List Expr → List Expr
  | [] => []
  | e :: es => renVar x y e :: renVarL x y es
end

/-- A variable name `v#k` (smallest `k ≥ k0`) not in `avoid`; returns the next counter. -/
def freshVar (avoid : List Var) (v : Var) : Nat → Nat → Var × Nat
  | 0, k => (v ++ "#" ++ toString k, k + 1)
  | n + 1, k => let c := v ++ "#" ++ toString k
      if avoid.contains c then freshVar avoid v n (k + 1) else (c, k + 1)

/-- Rename each of `vs` in `b` to a fresh name. -/
def renameApart (avoid : List Var) : List Var → Expr → Nat → List Var × Expr × Nat
  | [], b, k => ([], b, k)
  | v :: vs, b, k =>
      let (w, k1) := freshVar avoid v (avoid.length + 1) k
      let (ws, b', k2) := renameApart avoid vs (renVar v w b) k1
      (w :: ws, b', k2)

mutual
/-- §6.1 transform 1: "if f contains existential sub-formulas, all the quantified variables are
renamed, if necessary, and given a name that is unique in f, and the scope of the quantifiers
is extended to f." Returns the quantified variables and the quantifier-free matrix.
Annotations are dropped (they have no semantics). -/
def pullEx (avoid : List Var) : Nat → Expr → List Var × Expr × Nat
  | k, .exists vs f =>
      let (ws, b, k1) := pullEx avoid k f
      let (fresh, b', k2) := renameApart avoid vs b k1
      (fresh ++ ws, b', k2)
  | k, .and fs => let (ws, bs, k1) := pullExL avoid k fs; (ws, .and bs, k1)
  | k, .or fs => let (ws, bs, k1) := pullExL avoid k fs; (ws, .or bs, k1)
  | k, .annot _ _ e => pullEx avoid k e
  | k, e => ([], e, k)
/-- List version of `pullEx`. -/
def pullExL (avoid : List Var) : Nat → List Expr → List Var × List Expr × Nat
  | k, [] => ([], [], k)
  | k, f :: fs =>
      let (ws, b, k1) := pullEx avoid k f
      let (ws', bs, k2) := pullExL avoid k1 fs
      (ws ++ ws', b :: bs, k2)
end

mutual
/-- §6.1 transform 2: "the (possibly existentially quantified) resulting formula is rewritten in
disjunctive normal form" — as a list of conjunctions, each a list of atomic formulas. -/
def dnf : Expr → List (List Expr)
  | .and fs => dnfAnd fs
  | .or fs => dnfOr fs
  | .exists _ f => dnf f
  | .annot _ _ e => dnf e
  | e => [[e]]
/-- DNF of a conjunction. -/
def dnfAnd : List Expr → List (List Expr)
  | [] => [[]]
  | f :: fs => (dnf f).flatMap fun c => (dnfAnd fs).map fun d => c ++ d
/-- DNF of a disjunction. -/
def dnfOr : List Expr → List (List Expr)
  | [] => []
  | f :: fs => dnf f ++ dnfOr fs
end

/-- The normal form used by §6.1: existential variables and the DNF of the matrix. -/
def normalize (ψ : Expr) : List Var × List (List Expr) :=
  let (vs, b, _) := pullEx ψ.vars 0 ψ
  (vs, dnf b)

/-- Is `t` (up to annotations) the variable `v`? -/
def isVarT (v : Var) (t : Expr) : Bool :=
  match t.peel with
  | .var w => w == v
  | _ => false

/-- An equality atom. -/
def isEqA (a : Expr) : Bool := match a.peel with | .equal _ _ => true | _ => false
/-- An externally defined atom. -/
def isExtA (a : Expr) : Bool := match a.peel with | .external _ => true | _ => false

/-- The argument positions of an atomic formula ("v occurs as an argument in a"): the arguments of
a positional/named atom, both sides of `#`, `##`, `=`, and object, keys and values of a frame. -/
def argsOf (a : Expr) : List Expr :=
  match a.peel with
  | .pos _ as => as
  | .named _ _ vs => vs
  | .member x y => [x, y]
  | .subclass x y => [x, y]
  | .equal x y => [x, y]
  | .frame o ks vs => o :: ks ++ vs
  | .external (.pos _ as) => as
  | .external (.named _ _ vs) => vs
  | _ => []

mutual
/-- Size of an expression (used to size the fuel). -/
def esize : Expr → Nat
  | .pos _ as => 1 + esizeL as
  | .named _ _ vs => 1 + esizeL vs
  | .list as => 1 + esizeL as
  | .openList as t => 1 + esizeL as + esize t
  | .equal a b => 1 + esize a + esize b
  | .member a b => 1 + esize a + esize b
  | .subclass a b => 1 + esize a + esize b
  | .frame o ks vs => 1 + esize o + esizeL ks + esizeL vs
  | .external t => 1 + esize t
  | .and fs => 1 + esizeL fs
  | .or fs => 1 + esizeL fs
  | .exists _ f => 1 + esize f
  | .implies a b => 1 + esize a + esize b
  | .forall _ f => 1 + esize f
  | .group fs => 1 + esizeL fs
  | .annot _ _ e => 1 + esize e
  | _ => 1
/-- List version of `Expr.size`. -/
def esizeL : List Expr → Nat
  | [] => 0
  | e :: es => esize e + esizeL es
end

/-- Fuel for the boundedness/safeness recursions on a conjunction. -/
def fuelOf (cs : List Expr) : Nat := 2 * (cs.length + 2) * (esizeL cs + 2)

mutual
/-- §6.1 Definition (Boundedness), for a variable in a conjunction `cs` of atomic formulas:
"A variable, v, is bound in a conjunction formula, f = And(c[1]...c[n]), n ≥ 1, if and only if,
either v is bound in at least one of the conjuncts; or v occurs as the j-th argument in a
conjunct, c[i], that is an externally defined predicate, and the j-th position in a binding
pattern that is associated with c[i] is u, and all the arguments that occur, in c[i], in
positions with value b in the same binding pattern are bound in f' = And(c[1]...c[i-1]
c[i+1]...c[n]); or v occurs in a conjunct, c[i], that is an equality formula, and v occurs as the
term on one side of the equality, and the term on the other side of the equality is bound in f'".
For a single atomic formula a: "v is bound in an atomic formula, a, if and only if a is neither
an equality nor an external predicate, and v occurs as an argument in a; or v is bound in the
conjunction formula f = And(a)" — the circular first alternative of the conjunction case adds
nothing (least fixed point), which the `cs.length != 1` guard implements. -/
def boundConj (r : Reading) (bp : Const → List (List BP)) : Nat → Var → List Expr → Bool
  | 0, _, _ => false
  | n + 1, v, cs =>
      !cs.isEmpty &&
      (cs.any (fun a => (!isEqA a && !isExtA a && (argsOf a).any (isVarT v)) ||
          (cs.length != 1 && boundConj r bp n v [a])) ||
       (List.range cs.length).any fun i =>
          let rest := cs.eraseIdx i
          match cs[i]?.map Expr.peel with
          | some (.external (.pos f ts)) =>
              (bp f).any fun p => p.length == ts.length &&
                (ts.zip p).any (fun q => q.2 == .u && isVarT v q.1) &&
                (ts.zip p).all (fun q => q.2 == .u || boundTerm r bp n q.1 rest)
          | some (.equal l rt) =>
              (isVarT v l && boundTerm r bp n rt rest) || (isVarT v rt && boundTerm r bp n l rest)
          | _ => false)
/-- §6.1 boundedness of a term in a conjunction: a variable as above; "An external function term
External(f(t[1],...,t[n])) is bound in a condition formula, if and only if f has a valid binding
pattern (p[1], ..., p[n]) and, for all j, 1 ≤ j ≤ n, such that p[j]=b, t[j] is bound in the
formula." Constants and ground lists: not covered by the text; bound iff `r.groundBound`. -/
def boundTerm (r : Reading) (bp : Const → List (List BP)) : Nat → Expr → List Expr → Bool
  | 0, _, _ => false
  | n + 1, t, cs =>
      match t.peel with
      | .var w => boundConj r bp n w cs
      | .external (.pos f ts) => (bp f).any fun p => p.length == ts.length &&
          (ts.zip p).all (fun q => q.2 == .u || boundTerm r bp n q.1 cs)
      | .const _ => r.groundBound
      | e@(.list _) => r.groundBound && e.vars.isEmpty
      | _ => false
end

/-- §6.1 "A variable, v, is bound in a disjunction formula, if and only if v is bound in every
disjunct where it occurs; A variable, v, is bound in an existential formula, Exists
v[1],...,v[n] (f'), n ≥ 1, if and only if v is bound in f'." On the normal form. -/
def boundIn (r : Reading) (bp : Const → List (List BP)) (ψ : Expr) (v : Var) : Bool :=
  (normalize ψ).2.all fun d => !(Expr.varsL d).contains v || boundConj r bp (fuelOf d) v d

/-- An equality between two variables. -/
def isVarVarEq (a : Expr) : Bool :=
  match a.peel with
  | .equal l rt => (match l.peel with | .var _ => true | _ => false) &&
                   (match rt.peel with | .var _ => true | _ => false)
  | _ => false

/-- §6.1 Definition (Safeness) on a conjunction: "f is an atomic formula and f is not an equality
formula in which both terms are variables, and v occurs in f; or f is a conjunction, f =
And(c[1]...c[n]), n ≥ 1, and v is safe in at least one conjunct in f, or v occurs in a conjunct,
c[i], that is an equality formula in which both terms are variables, and v occurs as the term on
one side of the equality, and the variable on the other side of the equality is safe in f' =
And(c[1]...c[i-1] c[i+1]...c[n])". -/
def safeConj : Nat → Var → List Expr → Bool
  | 0, _, _ => false
  | n + 1, v, cs =>
      cs.any (fun a => !isVarVarEq a && a.vars.contains v) ||
      (List.range cs.length).any fun i =>
        let rest := cs.eraseIdx i
        match cs[i]?.map Expr.peel with
        | some (.equal l rt) =>
            match l.peel, rt.peel with
            | .var x, .var y => (x == v && safeConj n y rest) || (y == v && safeConj n x rest)
            | _, _ => false
        | _ => false

/-- §6.1 "or f is a disjunction, and v is safe in every disjunct; or f is an existential formula
... and v is safe in f'." On the normal form. -/
def safeIn (ψ : Expr) (v : Var) : Bool :=
  (normalize ψ).2.all fun d => safeConj (d.length + 1) v d

/-- Variables of the normal form of ψ ("all the variables that occur in ψ"). -/
def normVars (ψ : Expr) : List Var := ((normalize ψ).2.flatMap Expr.varsL).eraseDups

/-- §6.1 "A RIF-Core rule, r is safe if and only if r is a variable free atomic formula, or r is a
universal fact, Forall v[1],...,v[n] (f), n ≥ 1, and f is variable free, or r is a rule
implication, φ :- ψ, and all the variables that occur in φ are safe in ψ, and all the variables
that occur in ψ are bound in ψ; or r is a universal rule, Forall v[1],...,v[n] (r'), n ≥ 1, and
r' is safe." -/
def safeRule (r : Reading) (bp : Const → List (List BP)) : Expr → Bool
  | .annot _ _ e => safeRule r bp e
  | .forall vs f => !vs.isEmpty &&
      (match f.peel with
        | .implies _ _ => safeRule r bp f
        | g => g.varFree)
  | .implies φ ψ => φ.vars.all (safeIn ψ) && (normVars ψ).all (boundIn r bp ψ)
  | e => e.varFree

mutual
/-- §6.1 "A group, Group (s[1]...s[n]), n ≥ 0, is safe if and only if it is empty, that is, n = 0;
or s[1] and ... and s[n] are safe." -/
def safeGroup (r : Reading) (bp : Const → List (List BP)) : Expr → Bool
  | .group fs => safeMembers r bp fs
  | .annot _ _ e => safeGroup r bp e
  | _ => false
/-- Every member of a group is safe (a nested group as a group, otherwise as a rule). -/
def safeMembers (r : Reading) (bp : Const → List (List BP)) : List Expr → Bool
  | [] => true
  | e :: es =>
      (match e.peel with
        | .group _ => safeGroup r bp e
        | _ => safeRule r bp e) && safeMembers r bp es
end

/-- The local part of document safeness: "it contains a safe group, or no group at all". -/
def safeDocLocal (r : Reading) (bp : Const → List (List BP)) (d : Document) : Bool :=
  match d.group with
  | none => true
  | some g => safeGroup r bp g

/-- §6.1 "A document is safe if and only if it contains a safe group, or no group at all, and all
the documents that it imports are safe." The recursion through imports is unfolded to the
transitive closure (this also gives a meaning on cyclic imports). -/
def SafeDocument (r : Reading) (bp : Const → List (List BP)) (res : Resolver) (d : Document) :
    Prop :=
  safeDocLocal r bp d = true ∧ ∀ d', Imported res d d' → safeDocLocal r bp d' = true

/-- Computable version of `SafeDocument` with bounded import exploration. -/
def safeDocumentB (r : Reading) (bp : Const → List (List BP)) (res : Resolver) (fuel : Nat)
    (d : Document) : Bool :=
  safeDocLocal r bp d && (importsUpTo res fuel [d]).all (safeDocLocal r bp)

/-! ### 6.2 Strong safeness (informative) -/

mutual
/-- "the function symbols of the terms in t (including t itself) in which ?V' appears". -/
def funSyms (v : Var) : Expr → List Const
  | e@(.pos f as) => if e.vars.contains v then f :: funSymsL v as else []
  | e@(.external (.pos f as)) => if e.vars.contains v then f :: funSymsL v as else []
  | .list as => funSymsL v as
  | .annot _ _ e => funSyms v e
  | _ => []
/-- List version of `funSyms`. -/
def funSymsL (v : Var) : List Expr → List Const
  | [] => []
  | e :: es => funSyms v e ++ funSymsL v es
end

/-- Labelled edges `(?V, ?V', label)` of the graph of variable dependencies. -/
abbrev VEdge := Var × Var × List Const

/-- §6.2, candidate edges of the graph of variable dependencies of a set A of atomic formulas:
"for every atomic formula ?V=t or t=?V in A and every variable ?V'≠?V appearing in t ...
(?V,?V') ∈ E and {f[1], ..., f[n]} ∈ L'((?V,?V'))", and "for every external atomic formula
External(f(t[1],...,t[n])) in A, every i ∈ {1,...,n} such that t[i]=?V, every valid binding
pattern (p[1], ..., p[n]) of f such that p[i]=u, and every variable ?V' appearing in some t[j]
such that p[i]=b [`r.strongSafeIndexFix`: p[j]=b] ... (?V,?V') ∈ E and {f[1], ..., f[m]} ∈
L'((?V,?V'))". -/
def vdgCandidates (r : Reading) (bp : Const → List (List BP)) (A : List Expr) : List VEdge :=
  A.flatMap fun a =>
    match a.peel with
    | .equal l rt =>
        let side := fun (x t : Expr) => match x.peel with
          | .var V => (t.vars.eraseDups.filter (· != V)).map fun V' => (V, V', funSyms V' t)
          | _ => []
        side l rt ++ side rt l
    | .external (.pos f ts) =>
        (List.range ts.length).flatMap fun i =>
          match (ts[i]?).map Expr.peel with
          | some (.var V) =>
              (bp f).flatMap fun p =>
                if p.length == ts.length && p[i]? == some .u then
                  (List.range ts.length).flatMap fun j =>
                    let tj := (ts[j]?).getD (.var V)
                    if (if r.strongSafeIndexFix then p[j]? == some .b else p[i]? == some .b) then
                      tj.vars.eraseDups.map fun V' => (V, V', funSyms V' tj)
                    else []
                else []
          | _ => []
    | _ => []

/-- `a ⊆ b` for label sets. -/
def subsetC (a b : List Const) : Bool := a.all b.contains

/-- §6.2 "Finally, L is defined as: for every (e,e') ∈ E, L((e,e')) is the union of the minimal
sets in L'((e,e'))." -/
def vdgEdges (cands : List VEdge) : List VEdge :=
  let keys := (cands.map fun c => (c.1, c.2.1)).eraseDups
  keys.map fun k =>
    let sets := (cands.filter fun c => c.1 == k.1 && c.2.1 == k.2).map (·.2.2)
    let mins := sets.filter fun s => !sets.any fun s' => subsetC s' s && !subsetC s s'
    (k.1, k.2, mins.flatten.eraseDups)

/-- Breadth-first search for a shortest path to `dst`, returning the union of the labels along
the first shortest path found (`fuel` = number of levels; a zero-length path has label ∅). -/
def bfs (E : List VEdge) (dst : Var) : Nat → List (Var × List Const) → List Var →
    Option (List Const)
  | 0, _, _ => none
  | n + 1, fr, vis =>
      match fr.find? (·.1 == dst) with
      | some (_, l) => some l
      | none =>
          let nxt := fr.flatMap fun p =>
            (E.filter fun e => e.1 == p.1 && !vis.contains e.2.1).map fun e =>
              (e.2.1, (p.2 ++ e.2.2).eraseDups)
          if nxt.isEmpty then none else bfs E dst n nxt (vis ++ nxt.map (·.1))

/-- A node `(p,n)/i` of the dependency graph: predicate key, arity, argument position. -/
abbrev PNode := String × Nat × Nat

/-- §6.2 "we view frames a[b -> c] and membership formulas a#b, respectively, as ternary and
binary predicate symbols, and so (->,3), (#,2) ∈ P. Note that equality = does not appear in P."
A frame with several slots is read as one ternary atom per slot. -/
def predArgs (a : Expr) : List (String × Nat × List Expr) :=
  match a.peel with
  | .pos p as => [(p.sym ++ " " ++ p.lex, as.length, as)]
  | .member o c => [("#", 2, [o, c])]
  | .frame o ks vs => (ks.zip vs).map fun kv => ("->", 3, [o, kv.1, kv.2])
  | _ => []

/-- Atomic formulas of a rule conclusion. -/
def conclAtoms (φ : Expr) : List Expr :=
  match φ.peel with
  | .and fs => fs
  | e => [e]

/-- Labelled edges of the dependency graph. -/
abbrev PEdge := PNode × PNode × List Const

/-- §6.2 "The dependency graph of a set of implications R is a labelled directed graph
G[R]=(V, E) ... E is the smallest set such that for every (p,n)/i ∈ V and every φ :- ψ in R such
that there is an atomic subformula p(t[1],...,t[i],...,t[n]) of φ, then for every variable ?V
appearing in t[i]: for every non-external and non-equality atomic formula with predicate symbol
p' and m arguments in any A ∈ B[ψ] and every j ∈ {1,...,m} such that a variable ?V' is the jth
argument and there is a path from ?V to ?V' in the graph of variable dependencies of A and F is
the union of the labels of the shortest path, ((p,n)/i,(p',m)/j, F ∪ {f[1],...,f[l]}) ∈ E, where
f[1], ..., f[l], 0 ≤ l, are the function symbols of the terms in t[i] in which ?V appears."
`B[ψ]` is the DNF of ψ (`normalize`). A zero-length path (?V = ?V') counts, with F = ∅. -/
def depEdges (r : Reading) (bp : Const → List (List BP)) (R : List (Expr × Expr)) : List PEdge :=
  R.flatMap fun ⟨φ, ψ⟩ =>
    let Bs := (normalize ψ).2
    (conclAtoms φ).flatMap fun h => (predArgs h).flatMap fun ⟨p, n, ts⟩ =>
      (List.range n).flatMap fun i =>
        let ti := (ts[i]?).getD (.const ⟨"", ""⟩)
        ti.vars.eraseDups.flatMap fun V =>
          Bs.flatMap fun A =>
            let E := vdgEdges (vdgCandidates r bp A)
            let nv := (Expr.varsL A).eraseDups.length + 1
            A.flatMap fun a =>
              if isExtA a || isEqA a then [] else
              (predArgs a).flatMap fun ⟨p', m, ss⟩ =>
                (List.range m).flatMap fun j =>
                  match (ss[j]?).map Expr.peel with
                  | some (.var V') =>
                      match bfs E V' nv [(V, [])] [V] with
                      | some F => [((p, n, i + 1), (p', m, j + 1), (F ++ funSyms V ti).eraseDups)]
                      | none => []
                  | _ => []

/-- Reachability in the dependency graph (paths of length ≥ 0), bounded by `fuel` steps. -/
def reach (E : List PEdge) (dst : PNode) : Nat → List PNode → Bool
  | 0, fr => fr.contains dst
  | n + 1, fr => fr.contains dst ||
      (let nxt := (fr.flatMap fun x => (E.filter (·.1 == x)).map (·.2.1)).eraseDups
       !nxt.all fr.contains && reach E dst n (fr ++ nxt).eraseDups)

/-- §6.2 Definition (Strong safeness): "A set of rule implications R is strongly safe if its
dependency graph does not contain cycles involving edges labelled with sets involving a function
defined in [RIF-DTB] that is not a casting function." -/
def stronglySafeR (r : Reading) (sp : SafetyParams) (R : List (Expr × Expr)) : Bool :=
  let E := depEdges r sp.patterns R
  E.all fun e => !(e.2.2.any fun f => sp.isDTBFun f && !sp.isCasting f) ||
                 !reach E e.1 (E.length + 1) [e.2.1]

mutual
/-- "the set R of rule implications that are subformulas of D". -/
def implsOf : Expr → List (Expr × Expr)
  | .implies φ ψ => [(φ, ψ)]
  | .forall _ f => implsOf f
  | .group fs => implsOfL fs
  | .annot _ _ e => implsOf e
  | _ => []
/-- List version of `implsOf`. -/
def implsOfL : List Expr → List (Expr × Expr)
  | [] => []
  | e :: es => implsOf e ++ implsOfL es
end

/-- §6.2 "A RIF document D is strongly safe if the set R of rule implications that are
subformulas of D is strongly safe." -/
def stronglySafeDoc (r : Reading) (sp : SafetyParams) (d : Document) : Bool :=
  stronglySafeR r sp ((d.group.map implsOf).getD [])

/-! ### 7 Conformance clauses -/

/-- The function or predicate symbol of an external term body. -/
def headSym : Expr → Option Const
  | .pos f _ => some f
  | .named f _ _ => some f
  | .annot _ _ e => headSym e
  | _ => none

/-- §7 "We say that a formula φ is a Core[Τ,Ε] formula iff φ is a well-formed Core formula, all
the datatypes and symbol spaces used in φ are in Τ, and all the externally defined functions and
predicates used in φ are in Ε." -/
def IsCoreTE (r : Reading) (Lg : Lang) (T : String → Prop) (E : Const → Prop) (φ : Expr) : Prop :=
  wfCore r Lg φ = true ∧ (∀ c ∈ constsOf φ, T c.sym) ∧
  (∀ t ∈ externalsOf φ, ∃ f, headSym t = some f ∧ E f)

/-- §7 "A RIF processor is a conformant Core[Τ,Ε] consumer iff it implements a semantics-preserving
mapping from the set of all safe Core[Τ,Ε] formulas to the language L of the processor", with the
additional clause "Conformant Core producers and consumers are required to support only the
entailments of the form φ |=[CORE] ψ, where ψ is a closed RIF-Core condition formulas". Safeness
is defined for rules, groups and documents, so it is required of φ only. -/
def ConformantCoreConsumer {Lp : Type} (r : Reading) (bp : Const → List (List BP)) (Lg : Lang)
    (T : String → Prop) (E : Const → Prop) (entC : AnyFormula → AnyFormula → Prop)
    (entL : Lp → Lp → Prop) (μ : AnyFormula → Lp) : Prop :=
  ∀ φ ψ, IsCoreTE r Lg T E φ → safeGroup r bp φ = true → IsCoreTE r Lg T E ψ →
    isClosedCondition r ψ = true → (entC (.form φ) (.form ψ) ↔ entL (μ (.form φ)) (μ (.form ψ)))

/-- §7 "A RIF processor is a conformant Core[Τ,Ε] producer iff it implements a semantics-preserving
mapping from the language L of the processor to a set of safe Core[Τ,Ε] formulas." -/
def ConformantCoreProducer {Lp : Type} (r : Reading) (bp : Const → List (List BP)) (Lg : Lang)
    (T : String → Prop) (E : Const → Prop) (entC : AnyFormula → AnyFormula → Prop)
    (entL : Lp → Lp → Prop) (ν : Lp → Expr) : Prop :=
  (∀ φ, IsCoreTE r Lg T E (ν φ) ∧ safeGroup r bp (ν φ) = true) ∧
  ∀ φ ψ, (entL φ ψ ↔ entC (.form (ν φ)) (.form (ν ψ)))

end Core
end Owl2Verify.SemWeb.Full.RifBldCore
