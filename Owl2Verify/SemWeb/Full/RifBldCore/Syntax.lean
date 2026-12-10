/-!
# RIF Basic Logic Dialect (Second Edition), W3C REC 5 February 2013
## Part 1: presentation syntax (Sections 2.1 to 2.5)

Source: https://www.w3.org/TR/rif-bld/ (saved copy:
`semweb-audit-scratch/full/rif-bld-core/src/rif-bld.txt`).

Modelling notes.
* The alphabet (§2.1) is realised by three distinct Lean types, which makes the required
  disjointness of `Const`, `Var` and `ArgNames` hold by construction: a constant is a pair
  (literal, symbol-space IRI) as in `"literal"^^symspace`; variables and argument names are
  Unicode strings (`String`), a variable `?x` being represented by the string `x`.
* One raw abstract-syntax type `Expr` carries every construct of §2.2 and §2.3 (terms,
  atomic formulas, connectives, quantifiers, implications, groups) plus annotations (§2.4).
  The definitions of §2.2 and §2.3 ("t is a positional term if ...") are then *predicates* on
  `Expr` (`isBase`, `isTerm`, `isAtomic`, `isCondition`, ...), decidable, so that the spec's
  inductive definitions can be checked on examples by `decide`.
* Named-argument terms and frames carry two parallel lists (names/keys and values); the equal
  length is part of the well-formedness predicates. (A list of pairs would make the nested
  inductive type unusable for kernel evaluation.)
* Shortcuts (CURIEs, `<iri>`, numbers, `_local`) and the Base/Prefix expansion are delegated to
  RIF-DTB and RFC 3987 (§3: "we assume that all shortcuts have already been expanded"): all
  constants here are in full form.
* Where the text admits two readings, a `Reading` flag selects one; `Reading.literal` follows the
  words, `Reading.intended` the evident intent (see the coverage file, "Observations").
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore

/-! ### 2.1 Alphabet -/

/-- §2.1 "Constants are written as "literal"^^symspace, where literal is a sequence of Unicode
characters and symspace is an identifier for a symbol space." -/
structure Const where
  lex : String
  sym : String
  deriving DecidableEq, Repr

/-- §2.1 "a countably infinite set of variable symbols Var (disjoint from Const)";
"Variables are written as Unicode strings preceded with the symbol "?"" (we store the string
after `?`). -/
abbrev Var := String

/-- §2.1 "a countably infinite set of argument names, ArgNames (disjoint from Const and Var)";
"The argument names in ArgNames are written as Unicode strings that must not start with a
question mark". -/
abbrev ArgName := String

/-- §2.1 side condition on argument names: "must not start with a question mark, "?"". -/
def argNameOK (s : ArgName) : Bool := s.toList.head? != some '?'

/-- Symbol space `rif:iri` (RIF-DTB). -/
def rifIri : String := "http://www.w3.org/2007/rif#iri"
/-- Symbol space `rif:local` (RIF-DTB). -/
def rifLocal : String := "http://www.w3.org/2007/rif#local"
/-- XML Schema namespace, used for datatype symbol spaces in examples. -/
def xsNs : String := "http://www.w3.org/2001/XMLSchema#"

/-! ### 2.2 Terms, 2.3 Formulas, 2.4 Annotations: raw abstract syntax -/

/-- Raw abstract syntax of §2.2–§2.4 (a superset of the language; the definitions of the spec
are the predicates below).
* `const c`, `var v` — §2.2 item 1, simple terms;
* `pos t args` — item 2, positional term `t(t[1] ... t[n])`, `t ∈ Const`;
* `named t names vals` — item 3, `t(s[1]->v[1] ... s[n]->v[n])`;
* `list items` — item 4, closed list `List(t[1] ... t[m])`;
* `openList items tail` — item 4, `OpenList(t[1] ... t[m] t)`, also written `List(... | t)`;
* `equal`, `member`, `subclass` — items 5–7: `t = s`, `t#s`, `t##s`;
* `frame o keys vals` — item 8, `t[p[1]->v[1] ... p[n]->v[n]]`;
* `external t` — item 9, `External(t)`;
* `and`, `or`, `exists` — §2.3 condition formulas;
* `implies concl cond` — §2.3 item 3, rule implication `φ :- ψ`;
* `forall vs φ` — §2.3 items 4–5, universal rule / universal fact;
* `group` — §2.3 item 6;
* `annot id md e` — §2.4, `(* id φ *) e`. -/
inductive Expr where
  | const (c : Const)
  | var (v : Var)
  | pos (f : Const) (args : List Expr)
  | named (f : Const) (names : List ArgName) (vals : List Expr)
  | list (items : List Expr)
  | openList (items : List Expr) (tail : Expr)
  | equal (l r : Expr)
  | member (o c : Expr)
  | subclass (s c : Expr)
  | frame (o : Expr) (keys vals : List Expr)
  | external (t : Expr)
  | and (fs : List Expr)
  | or (fs : List Expr)
  | exists (vs : List Var) (f : Expr)
  | implies (concl cond : Expr)
  | forall (vs : List Var) (f : Expr)
  | group (fs : List Expr)
  | annot (id : Option Const) (md : Option Expr) (e : Expr)
  deriving Repr

/-- §2.3 item 7: directives. "A base directive has the form Base(<iri>)", "A prefix directive
has the form Prefix(p <v>)", "An import directive can have one of these two forms:
Import(<loc>) or Import(<loc> <p>)". The EBNF (§2.6) allows an annotation on `Import`. -/
inductive Directive where
  | base (iri : String)
  | pfx (name : String) (iri : String)
  | imp (annId : Option Const) (annMeta : Option Expr) (loc : String) (profile : Option String)

/-- §2.3 item 7: "Document(directive[1] ... directive[n] Γ)"; `group` is the optional group
formula Γ, `annId`/`annMeta` the optional annotation (§2.4, EBNF `IRIMETA? 'Document'`). -/
structure Document where
  annId : Option Const := none
  annMeta : Option Expr := none
  directives : List Directive := []
  group : Option Expr := none

namespace Expr

/-- Shorthand: a `rif:iri` constant. -/
def iri (s : String) : Expr := .const ⟨s, rifIri⟩
/-- Shorthand: a `rif:local` constant. -/
def loc (s : String) : Expr := .const ⟨s, rifLocal⟩
/-- Shorthand: an `xs:integer` constant. -/
def int (s : String) : Expr := .const ⟨s, xsNs ++ "integer"⟩
/-- Shorthand: an `xs:string` constant. -/
def str (s : String) : Expr := .const ⟨s, xsNs ++ "string"⟩
/-- Shorthand for a named-argument term from a list of pairs. -/
def namedP (f : Const) (ps : List (ArgName × Expr)) : Expr := .named f (ps.map (·.1)) (ps.map (·.2))
/-- Shorthand for a frame from a list of pairs. -/
def frameP (o : Expr) (ps : List (Expr × Expr)) : Expr := .frame o (ps.map (·.1)) (ps.map (·.2))

end Expr

/-- A `rif:iri` constant. -/
def iriC (s : String) : Const := ⟨s, rifIri⟩

/-! ### Generic syntactic helpers -/

/-- Pairwise distinctness of a list of strings ("pairwise distinct", "distinct variables"). -/
def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

mutual
/-- Boolean syntactic equality on `Expr` (used by the schema matcher). -/
def Expr.beq : Expr → Expr → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .pos f as, .pos g bs => f == g && Expr.beqL as bs
  | .named f ns vs, .named g ms ws => f == g && ns == ms && Expr.beqL vs ws
  | .list as, .list bs => Expr.beqL as bs
  | .openList as t, .openList bs u => Expr.beqL as bs && Expr.beq t u
  | .equal a b, .equal c d => Expr.beq a c && Expr.beq b d
  | .member a b, .member c d => Expr.beq a c && Expr.beq b d
  | .subclass a b, .subclass c d => Expr.beq a c && Expr.beq b d
  | .frame o ks vs, .frame p ls ws => Expr.beq o p && Expr.beqL ks ls && Expr.beqL vs ws
  | .external t, .external u => Expr.beq t u
  | .and as, .and bs => Expr.beqL as bs
  | .or as, .or bs => Expr.beqL as bs
  | .exists vs f, .exists ws g => vs == ws && Expr.beq f g
  | .implies a b, .implies c d => Expr.beq a c && Expr.beq b d
  | .forall vs f, .forall ws g => vs == ws && Expr.beq f g
  | .group as, .group bs => Expr.beqL as bs
  | .annot i none e, .annot j none f => i == j && Expr.beq e f
  | .annot i (some m) e, .annot j (some n) f => i == j && Expr.beq m n && Expr.beq e f
  | _, _ => false
/-- List version of `Expr.beq`. -/
def Expr.beqL : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => Expr.beq a b && Expr.beqL as bs
  | _, _ => false
end

instance : BEq Expr := ⟨Expr.beq⟩

mutual
/-- All variable occurrences of an expression (used for "variable-free"). -/
def Expr.vars : Expr → List Var
  | .const _ => []
  | .var v => [v]
  | .pos _ as => Expr.varsL as
  | .named _ _ vs => Expr.varsL vs
  | .list as => Expr.varsL as
  | .openList as t => Expr.varsL as ++ t.vars
  | .equal a b => a.vars ++ b.vars
  | .member a b => a.vars ++ b.vars
  | .subclass a b => a.vars ++ b.vars
  | .frame o ks vs => o.vars ++ Expr.varsL ks ++ Expr.varsL vs
  | .external t => t.vars
  | .and fs => Expr.varsL fs
  | .or fs => Expr.varsL fs
  | .exists vs f => vs ++ f.vars
  | .implies a b => a.vars ++ b.vars
  | .forall vs f => vs ++ f.vars
  | .group fs => Expr.varsL fs
  | .annot _ none e => e.vars
  | .annot _ (some m) e => m.vars ++ e.vars
/-- List version of `Expr.vars`. -/
def Expr.varsL : List Expr → List Var
  | [] => []
  | e :: es => e.vars ++ Expr.varsL es
end

mutual
/-- §2.3 item 4: "An occurrence of a variable ?v is free in φ if it is not inside a subformula
of φ of the form Exists ?v (ψ) and ψ is a formula." `Forall` is treated as a binder in the same
way (the definition is only applied to rule implications, which contain no `Forall`).
Annotations are not part of the formula proper (§3.3) and contribute no free variables. -/
def Expr.freeVars : Expr → List Var
  | .const _ => []
  | .var v => [v]
  | .pos _ as => Expr.freeVarsL as
  | .named _ _ vs => Expr.freeVarsL vs
  | .list as => Expr.freeVarsL as
  | .openList as t => Expr.freeVarsL as ++ t.freeVars
  | .equal a b => a.freeVars ++ b.freeVars
  | .member a b => a.freeVars ++ b.freeVars
  | .subclass a b => a.freeVars ++ b.freeVars
  | .frame o ks vs => o.freeVars ++ Expr.freeVarsL ks ++ Expr.freeVarsL vs
  | .external t => t.freeVars
  | .and fs => Expr.freeVarsL fs
  | .or fs => Expr.freeVarsL fs
  | .exists vs f => f.freeVars.filter (fun v => !vs.contains v)
  | .implies a b => a.freeVars ++ b.freeVars
  | .forall vs f => f.freeVars.filter (fun v => !vs.contains v)
  | .group fs => Expr.freeVarsL fs
  | .annot _ _ e => e.freeVars
/-- List version of `Expr.freeVars`. -/
def Expr.freeVarsL : List Expr → List Var
  | [] => []
  | e :: es => e.freeVars ++ Expr.freeVarsL es
end

/-- "variable-free" (§2.3 item 6: "variable-free rule implications, variable-free atomic
formulas"): no variable occurs at all. -/
def Expr.varFree (e : Expr) : Bool := e.vars.isEmpty

/-- Peel off annotations at the top of an expression (§2.4: an annotation precedes a term or
formula; §3.3: annotations are stripped). -/
def Expr.peel : Expr → Expr
  | .annot _ _ e => e.peel
  | e => e

mutual
/-- §3.3 "RIF-BLD annotations are stripped before the mappings ... are applied": remove every
annotation. -/
def Expr.strip : Expr → Expr
  | .const c => .const c
  | .var v => .var v
  | .pos f as => .pos f (Expr.stripL as)
  | .named f ns vs => .named f ns (Expr.stripL vs)
  | .list as => .list (Expr.stripL as)
  | .openList as t => .openList (Expr.stripL as) t.strip
  | .equal a b => .equal a.strip b.strip
  | .member a b => .member a.strip b.strip
  | .subclass a b => .subclass a.strip b.strip
  | .frame o ks vs => .frame o.strip (Expr.stripL ks) (Expr.stripL vs)
  | .external t => .external t.strip
  | .and fs => .and (Expr.stripL fs)
  | .or fs => .or (Expr.stripL fs)
  | .exists vs f => .exists vs f.strip
  | .implies a b => .implies a.strip b.strip
  | .forall vs f => .forall vs f.strip
  | .group fs => .group (Expr.stripL fs)
  | .annot _ _ e => e.strip
/-- List version of `Expr.strip`. -/
def Expr.stripL : List Expr → List Expr
  | [] => []
  | e :: es => e.strip :: Expr.stripL es
end

/-! ### 2.2 Definition (Term) and base terms -/

/-- Choices between readings of ambiguous or defective passages. -/
structure Reading where
  /-- §2.2: "base term" literally covers simple, positional, named-argument and
  `External(...)` terms only, so list terms cannot be arguments or sides of `=` although
  Example 2d (`List(Head | Tail) = List(...)`), RIF-DTB list built-ins and the EBNF (`TERM ::=
  ... | List | ...`) use them so. `true`: lists count as base terms (and list items must then
  be base terms, as the signatures of §6.1 require). -/
  listsAreBase : Bool
  /-- RIF-Core §6.1 defines "bound" for variables and external function terms only, so a
  constant (or ground list) is literally never bound. `true`: ground terms are bound. -/
  groundBound : Bool
  /-- RIF-Core §6.2 (informative) writes "every variable ?V' appearing in some t[j] such that
  p[i]=b" right after requiring p[i]=u. `true`: read p[j]=b. -/
  strongSafeIndexFix : Bool

/-- The words of the specification. -/
def Reading.literal : Reading := ⟨false, false, false⟩
/-- The evident intent. -/
def Reading.intended : Reading := ⟨true, true, true⟩

mutual
/-- §2.2: "we will use the phrase base term to refer to simple, positional, or named-argument
terms, or to terms of the form External(t), where t is a positional or a named-argument term".
Items 1–3 and 9 of Definition (Term). With `r.listsAreBase`, list terms (item 4) are base terms
too. An annotation (§2.4) may precede any term. -/
def isBase (r : Reading) : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .pos _ as => allBase r as
  | .named _ ns vs => ns.length == vs.length && distinct ns && ns.all argNameOK && allBase r vs
  | .external (.pos _ as) => allBase r as
  | .external (.named _ ns vs) => ns.length == vs.length && distinct ns && ns.all argNameOK && allBase r vs
  | .list as => r.listsAreBase && allBase r as
  | .openList as t => r.listsAreBase && !as.isEmpty && allBase r as && isBase r t
  | .annot _ _ e => isBase r e
  | _ => false
/-- All elements are base terms. -/
def allBase (r : Reading) : List Expr → Bool
  | [] => true
  | e :: es => isBase r e && allBase r es
end

mutual
/-- §2.2 Definition (Term), items 1–9. Items 1–3, 9: base terms; item 4: "A closed list has the
form List(t[1] ... t[m]), where m≥0 and t[1], ..., t[m] are terms", "An open list ... has the form
OpenList(t[1] ... t[m] t), where m>0 and t[1], ..., t[m], t are terms" (under `r.listsAreBase`
the items must be base terms, §6.1 signature `list`); item 5: "t = s is an equality term, if t
and s are base terms"; items 6, 7 likewise for `#`, `##`; item 8: "t[p[1]->v[1] ...
p[n]->v[n]] is a frame term ... if t, p[1], ..., p[n], v[1], ..., v[n], n ≥ 0, are base terms". -/
def isTerm (r : Reading) : Expr → Bool
  | .list as => if r.listsAreBase then allBase r as else allTerm r as
  | .openList as t => !as.isEmpty && (if r.listsAreBase then allBase r as && isBase r t
                                     else allTerm r as && isTerm r t)
  | .equal a b => isBase r a && isBase r b
  | .member a b => isBase r a && isBase r b
  | .subclass a b => isBase r a && isBase r b
  | .frame o ks vs => ks.length == vs.length && isBase r o && allBase r ks && allBase r vs
  | .annot _ _ e => isTerm r e
  | e => isBase r e
/-- All elements are terms. -/
def allTerm (r : Reading) : List Expr → Bool
  | [] => true
  | e :: es => isTerm r e && allTerm r es
end

/-! ### 2.3 Formulas -/

/-- §2.3 Definition (Atomic Formula): "Any term (positional or with named arguments) of the form
p(...), where p is a predicate symbol, is also an atomic formula. Equality, membership,
subclass, and frame terms are also atomic formulas. An externally defined term of the form
External(φ), where φ is an atomic formula, is also an atomic formula". Whether `p` is a
predicate symbol is fixed by the position (formula position), see `occ` below. -/
def isAtomic (r : Reading) : Expr → Bool
  | .pos _ as => allBase r as
  | .named _ ns vs => ns.length == vs.length && distinct ns && ns.all argNameOK && allBase r vs
  | e@(.equal _ _) => isTerm r e
  | e@(.member _ _) => isTerm r e
  | e@(.subclass _ _) => isTerm r e
  | e@(.frame _ _ _) => isTerm r e
  | e@(.external (.pos _ _)) => isBase r e
  | e@(.external (.named _ _ _)) => isBase r e
  | .annot _ _ e => isAtomic r e
  | _ => false

/-- "externally defined atomic formula" (§2.3), seen through annotations. -/
def isExternalAtom : Expr → Bool
  | .external _ => true
  | .annot _ _ e => isExternalAtom e
  | _ => false

mutual
/-- §2.3 item 2, condition formulas: atomic; "And(φ[1] ... φ[n]), n ≥ 0"; "Or(φ[1] ... φ[n]),
n ≥ 0"; "Exists ?V[1] ... ?V[n](φ)" with "n>0, ... distinct variables". -/
def isCondition (r : Reading) : Expr → Bool
  | .and fs => allCondition r fs
  | .or fs => allCondition r fs
  | .exists vs f => !vs.isEmpty && distinct vs && isCondition r f
  | .annot _ _ e => isCondition r e
  | e => isAtomic r e
/-- All elements are condition formulas. -/
def allCondition (r : Reading) : List Expr → Bool
  | [] => true
  | e :: es => isCondition r e && allCondition r es
end

/-- §2.3 item 3: the conclusion φ of a rule implication "is an atomic formula or a conjunction of
atomic formulas" and "none of the atomic formulas in φ is an externally defined term". -/
def isConclusion (r : Reading) : Expr → Bool
  | .and fs => fs.all (fun f => isAtomic r f && !isExternalAtom f)
  | .annot _ _ e => isConclusion r e
  | e => isAtomic r e && !isExternalAtom e

/-- §2.3 item 3: "φ :- ψ is a formula, called rule implication, if: φ is an atomic formula or a
conjunction of atomic formulas, ψ is a condition formula, and none of the atomic formulas in φ
is an externally defined term". -/
def isRuleImpl (r : Reading) : Expr → Bool
  | .implies φ ψ => isConclusion r φ && isCondition r ψ
  | .annot _ _ e => isRuleImpl r e
  | _ => false

/-- §2.3 item 4: "If φ is a rule implication and ?V[1], ..., ?V[n], n>0, are distinct variables
then Forall ?V[1] ... ?V[n](φ) is a formula, called a universal rule. It is required that all
the free variables in φ occur among the variables ?V[1] ... ?V[n]". -/
def isUniversalRule (r : Reading) : Expr → Bool
  | .forall vs φ => !vs.isEmpty && distinct vs && isRuleImpl r φ && φ.freeVars.all vs.contains
  | .annot _ _ e => isUniversalRule r e
  | _ => false

/-- §2.3 item 5: "If φ is an atomic formula and ?V[1], ..., ?V[n], n>0, are distinct variables
then Forall ?V[1] ... ?V[n](φ) is a formula, called a universal fact, provided that all the free
variables in φ occur among the variables". (The English admits an externally defined atomic
formula here; the EBNF does not, see `Ebnf.lean`.) -/
def isUniversalFact (r : Reading) : Expr → Bool
  | .forall vs φ => !vs.isEmpty && distinct vs && isAtomic r φ && φ.freeVars.all vs.contains
  | .annot _ _ e => isUniversalFact r e
  | _ => false

mutual
/-- §2.3 item 6: "If φ[1], ..., φ[n] are RIF-BLD rules, universal facts, variable-free rule
implications, variable-free atomic formulas, or group formulas then Group(φ[1] ... φ[n]) is a
group formula." -/
def isGroup (r : Reading) : Expr → Bool
  | .group fs => allGroupMember r fs
  | .annot _ _ e => isGroup r e
  | _ => false
/-- Every element is an admissible group member. -/
def allGroupMember (r : Reading) : List Expr → Bool
  | [] => true
  | e :: es =>
      (isUniversalRule r e || isUniversalFact r e || (isRuleImpl r e && e.varFree) ||
        (isAtomic r e && e.varFree) || isGroup r e) && allGroupMember r es
end

/-- §2.3 Definition (Formula), items 1–6 (documents, item 7, are a separate type). -/
def isFormula (r : Reading) (e : Expr) : Bool :=
  isCondition r e || isRuleImpl r e || isUniversalRule r e || isUniversalFact r e || isGroup r e

/-- §2.3 item 7: "p is an alphanumeric string ... a sequence of ASCII characters, where each
character is a letter, a digit, or an underscore "_", and the first character is a letter." -/
def isAlnumName (p : String) : Bool :=
  match p.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun d => d.isAlphanum || d == '_')

/-- §2.3 item 7: "A document formula can contain at most one Base directive. The Base
directive, if present, must be first, followed by any number of Prefix directives, followed by
any number of Import directives." Implemented as a three-state automaton (0: nothing seen yet,
1: in the Prefix block, 2: in the Import block). -/
def directiveOrderOK : Nat → List Directive → Bool
  | _, [] => true
  | 0, .base _ :: ds => directiveOrderOK 1 ds
  | n, .pfx _ _ :: ds => n ≤ 1 && directiveOrderOK 1 ds
  | _, .imp _ _ _ _ :: ds => directiveOrderOK 2 ds
  | _, _ => false

/-- IRI-syntax checks that RFC 3987 defines; a parameter (not implemented in core Lean). -/
structure IriSyntax where
  /-- "a Unicode sequence of characters that forms an IRI" -/
  isIRI : String → Bool
  /-- "a Unicode string in the form of an absolute IRI" -/
  isAbsIRI : String → Bool

/-- §2.3 item 7, document formulas: directive order, `Base(<iri>)` with an absolute IRI,
`Prefix(p <v>)` with an alphanumeric `p` and an IRI `v`, `Import(<loc>)`/`Import(<loc> <p>)`
with IRIs, and "Γ is an optional group formula". -/
def isDocument (r : Reading) (ir : IriSyntax) (d : Document) : Bool :=
  directiveOrderOK 0 d.directives &&
  d.directives.all (fun
    | .base i => ir.isAbsIRI i
    | .pfx p v => isAlnumName p && ir.isIRI v
    | .imp _ _ l none => ir.isIRI l
    | .imp _ _ l (some p) => ir.isIRI l && ir.isIRI p) &&
  (match d.group with | none => true | some g => isGroup r g)

/-! ### 2.4 Annotations -/

/-- §2.4: the metadata part φ of `(* id φ *)` "is a frame formula or a conjunction of frame
formulas". -/
def isMetaOK (r : Reading) : Expr → Bool
  | e@(.frame _ _ _) => isTerm r e
  | .and fs => fs.all (fun
      | e@(.frame _ _ _) => isTerm r e
      | _ => false)
  | _ => false

mutual
/-- §2.4: every annotation is "(* id φ *), where id is a rif:iri constant and φ is a frame formula
or a conjunction of frame formulas"; a term or formula is preceded by "one annotation" (so an
annotation may not directly wrap another). Checked everywhere in an expression. -/
def annotsOK (r : Reading) : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .pos _ as => annotsOKL r as
  | .named _ _ vs => annotsOKL r vs
  | .list as => annotsOKL r as
  | .openList as t => annotsOKL r as && annotsOK r t
  | .equal a b => annotsOK r a && annotsOK r b
  | .member a b => annotsOK r a && annotsOK r b
  | .subclass a b => annotsOK r a && annotsOK r b
  | .frame o ks vs => annotsOK r o && annotsOKL r ks && annotsOKL r vs
  | .external t => annotsOK r t
  | .and fs => annotsOKL r fs
  | .or fs => annotsOKL r fs
  | .exists _ f => annotsOK r f
  | .implies a b => annotsOK r a && annotsOK r b
  | .forall _ f => annotsOK r f
  | .group fs => annotsOKL r fs
  | .annot i m e =>
      (match i with | none => true | some c => c.sym == rifIri) &&
      (match m with | none => true | some φ => isMetaOK r φ) &&
      (match e with | .annot _ _ _ => false | _ => true) && annotsOK r e
/-- List version of `annotsOK`. -/
def annotsOKL (r : Reading) : List Expr → Bool
  | [] => true
  | e :: es => annotsOK r e && annotsOKL r es
end

/-! ### 2.5 Well-formed formulas: contexts -/

/-- §2.5: "The set of all constant symbols, Const, is partitioned into the following subsets: A
subset of individuals. ... plain (i.e., non-external) function symbols. ... external function
symbols. ... plain predicate symbols. ... external predicate symbols." -/
inductive Ctx where
  | individual
  | plainFunc
  | extFunc
  | plainPred
  | extPred
  deriving DecidableEq, Repr

mutual
/-- §2.5 Definition (Context of a symbol). The flag `fpos` says whether the expression stands
in formula position (an atomic subformula) or in term position.
* "If s occurs as a predicate of the form s(...) (positional or named-argument) in an atomic
  subformula of φ then s occurs in the context of a (plain) predicate symbol."
* "If s occurs as a function symbol in a non-subformula term of the form s(...) then s occurs in
  the context of a (plain) function symbol."
* "If s occurs as a predicate in an atomic subformula External(s(...)) then ... external predicate
  symbol." / "... as a function in a non-subformula term External(s(...)) ... external function
  symbol."
* "If s occurs in any other context ... it is said to occur as an individual."
Constants in annotations count as "mentioned in φ": the identifier and the metadata frames
(the latter in formula position). -/
def occ (fpos : Bool) : Expr → List (Const × Ctx)
  | .const c => [(c, .individual)]
  | .var _ => []
  | .pos f as => (f, if fpos then .plainPred else .plainFunc) :: occL false as
  | .named f _ vs => (f, if fpos then .plainPred else .plainFunc) :: occL false vs
  | .list as => occL false as
  | .openList as t => occL false as ++ occ false t
  | .equal a b => occ false a ++ occ false b
  | .member a b => occ false a ++ occ false b
  | .subclass a b => occ false a ++ occ false b
  | .frame o ks vs => occ false o ++ occL false ks ++ occL false vs
  | .external (.pos f as) => (f, if fpos then .extPred else .extFunc) :: occL false as
  | .external (.named f _ vs) => (f, if fpos then .extPred else .extFunc) :: occL false vs
  | .external t => occ fpos t
  | .and fs => occL true fs
  | .or fs => occL true fs
  | .exists _ f => occ true f
  | .implies a b => occ true a ++ occ true b
  | .forall _ f => occ true f
  | .group fs => occL true fs
  | .annot i none e => (i.map (fun c => [(c, Ctx.individual)])).getD [] ++ occ fpos e
  | .annot i (some m) e =>
      (i.map (fun c => [(c, Ctx.individual)])).getD [] ++ occ true m ++ occ fpos e
/-- List version of `occ`. -/
def occL (fpos : Bool) : List Expr → List (Const × Ctx)
  | [] => []
  | e :: es => occ fpos e ++ occL fpos es
end

/-- Constants mentioned in a document formula (its annotations, the annotations of its import
directives, and its group). -/
def occDoc (d : Document) : List (Const × Ctx) :=
  (d.annId.map (fun c => [(c, Ctx.individual)])).getD [] ++
  (match d.annMeta with | none => [] | some m => occ true m) ++
  (d.directives.flatMap fun
    | .imp i m _ _ => (i.map (fun c => [(c, Ctx.individual)])).getD [] ++
        (match m with | none => [] | some m => occ true m)
    | _ => []) ++
  (match d.group with | none => [] | some g => occ true g)

/-- "every constant symbol ... occurs in exactly one context": all recorded occurrences of the
same constant have the same context. -/
def uniqueCtx (os : List (Const × Ctx)) : Bool :=
  os.all fun p => os.all fun q => p.1 != q.1 || p.2 == q.2

/-! ### 2.5 Imported documents -/

/-- Resolution of locators to documents ("loc is a locator of another document formula");
retrieval is outside the specification, so this is a parameter. -/
abbrev Resolver := String → Option Document

/-- §2.5 Definition (Imported document): "Let Δ be a document formula and Import(loc) be one of
its import directives, where loc is a locator of another document formula, Δ'. We say that Δ' is
directly imported into Δ." Only one-argument imports count ("The above definition deals only
with one-argument import directives"). -/
def DirectlyImported (res : Resolver) (Δ Δ' : Document) : Prop :=
  ∃ i m loc, Directive.imp i m loc none ∈ Δ.directives ∧ res loc = some Δ'

/-- §2.5: "A document formula Δ' is said to be imported into Δ if it is either directly imported
into Δ or it is imported (directly or not) into some other formula that is directly imported
into Δ." -/
inductive Imported (res : Resolver) : Document → Document → Prop
  | direct {Δ Δ'} : DirectlyImported res Δ Δ' → Imported res Δ Δ'
  | step {Δ Δ' Δ''} : DirectlyImported res Δ Δ' → Imported res Δ' Δ'' → Imported res Δ Δ''

/-- Computable direct imports. -/
def directImports (res : Resolver) (Δ : Document) : List Document :=
  Δ.directives.filterMap fun
    | .imp _ _ l none => res l
    | _ => none

/-- Documents reachable by at most `fuel` import steps from the frontier (breadth first).
Modelling note: the spec's closure is unbounded; for an import graph with `k` documents, fuel
`k` reaches all of it. -/
def importsUpTo (res : Resolver) : Nat → List Document → List Document
  | 0, _ => []
  | n + 1, fr => let nx := fr.flatMap (directImports res); nx ++ importsUpTo res n nx

theorem mem_directImports {res : Resolver} {Δ Δ' : Document} (h : Δ' ∈ directImports res Δ) :
    DirectlyImported res Δ Δ' := by
  unfold directImports at h
  rw [List.mem_filterMap] at h
  obtain ⟨d, hd, hr⟩ := h
  cases d with
  | base _ => simp at hr
  | pfx _ _ => simp at hr
  | imp i m l p =>
    cases p with
    | none => exact ⟨i, m, l, hd, hr⟩
    | some _ => simp at hr

/-- Soundness of the computable closure: everything it returns is imported (Definition
(Imported document)) into some document of the frontier. -/
theorem importsUpTo_sound (res : Resolver) :
    ∀ n fr Δ', Δ' ∈ importsUpTo res n fr → ∃ Δ ∈ fr, Imported res Δ Δ' := by
  intro n
  induction n with
  | zero => intro fr Δ' h; simp [importsUpTo] at h
  | succ n ih =>
    intro fr Δ' h
    simp only [importsUpTo, List.mem_append] at h
    rcases h with h | h
    · rw [List.mem_flatMap] at h
      obtain ⟨Δ, hΔ, h⟩ := h
      exact ⟨Δ, hΔ, .direct (mem_directImports h)⟩
    · obtain ⟨Δ1, h1, h2⟩ := ih _ _ h
      rw [List.mem_flatMap] at h1
      obtain ⟨Δ, hΔ, h1⟩ := h1
      exact ⟨Δ, hΔ, .step (mem_directImports h1) h2⟩

/-! ### 2.5 External schemas (from RIF-DTB, Appendix "Schemas for Externally Defined Terms") -/

/-- RIF-DTB: "An external schema is a statement of the form (?X[1] ... ?X[n]; τ) where τ is a
positional or a named-argument term [and] ?X[1] ... ?X[n] is a list of all distinct variables
that occur in τ". (Defined in RIF-DTB; needed here because BLD's well-formedness and semantics
refer to it.) -/
structure Schema where
  vars : List Var
  body : Expr
  deriving Repr

/-- RIF-DTB side conditions of an external schema. -/
def Schema.wf (σ : Schema) : Bool :=
  (match σ.body with | .pos _ _ => true | .named _ _ _ => true | _ => false) &&
  distinct σ.vars && σ.body.vars.all σ.vars.contains && σ.vars.all σ.body.vars.contains

mutual
/-- Simultaneous substitution of variables by terms ("simultaneous substitution ?X[1]/s[1] ...
?X[n]/s[n]"). Binders are ignored: it is only applied to schema bodies, which have none. -/
def substE (s : List (Var × Expr)) : Expr → Expr
  | .const c => .const c
  | .var v => (s.lookup v).getD (.var v)
  | .pos f as => .pos f (substL s as)
  | .named f ns vs => .named f ns (substL s vs)
  | .list as => .list (substL s as)
  | .openList as t => .openList (substL s as) (substE s t)
  | .equal a b => .equal (substE s a) (substE s b)
  | .member a b => .member (substE s a) (substE s b)
  | .subclass a b => .subclass (substE s a) (substE s b)
  | .frame o ks vs => .frame (substE s o) (substL s ks) (substL s vs)
  | .external t => .external (substE s t)
  | e => e
/-- List version of `substE`. -/
def substL (s : List (Var × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => substE s e :: substL s es
end

/-- RIF-DTB: "A term t is an instantiation of an external schema (?X[1] ... ?X[n]; τ) iff t can be
obtained from τ by a simultaneous substitution ?X[1]/s[1] ... ?X[n]/s[n] of the variables
?X[1] ... ?X[n] with terms s[1] ... s[n], respectively." -/
def Instantiation (σ : Schema) (s : List Expr) (t : Expr) : Prop :=
  s.length = σ.vars.length ∧ substE (σ.vars.zip s) σ.body = t

/-- RIF-DTB Definition (Coherent set of external schemas): "A set of external schemas is coherent
if there is no term, t, that is an instantiation of two distinct schemas in the set."
(Schemas are compared syntactically; the spec calls schemas that differ only by a renaming of
their variables "indistinguishable".) -/
def Coherent (E : List Schema) : Prop :=
  ∀ σ1 ∈ E, ∀ σ2 ∈ E, ∀ s1 s2 t, Instantiation σ1 s1 t → Instantiation σ2 s2 t →
    σ1.vars = σ2.vars ∧ Expr.beq σ1.body σ2.body = true

mutual
/-- First-order matching of a schema body (pattern) against a term, extending the binding list.
Computable counterpart of `Instantiation`, used for decidable well-formedness checks and for
evaluating external terms. Its agreement with `Instantiation` is checked on examples only. -/
def matchE (acc : List (Var × Expr)) : Expr → Expr → Option (List (Var × Expr))
  | .var x, t => match acc.lookup x with
      | none => some ((x, t) :: acc)
      | some u => if Expr.beq u t then some acc else none
  | .const c, .const d => if c == d then some acc else none
  | .pos f ps, .pos g ts => if f == g then matchL acc ps ts else none
  | .named f ns ps, .named g ms ts => if f == g && ns == ms then matchL acc ps ts else none
  | .list ps, .list ts => matchL acc ps ts
  | .openList ps p, .openList ts t => (matchL acc ps ts).bind (fun a => matchE a p t)
  | .external p, .external t => matchE acc p t
  | .frame po pk pv, .frame o k v =>
      (matchE acc po o).bind (fun a => (matchL a pk k).bind (fun b => matchL b pv v))
  | .equal p q, .equal a b => (matchE acc p a).bind (fun x => matchE x q b)
  | .member p q, .member a b => (matchE acc p a).bind (fun x => matchE x q b)
  | .subclass p q, .subclass a b => (matchE acc p a).bind (fun x => matchE x q b)
  | _, _ => none
/-- List version of `matchE`. -/
def matchL (acc : List (Var × Expr)) : List Expr → List Expr → Option (List (Var × Expr))
  | [], [] => some acc
  | p :: ps, t :: ts => (matchE acc p t).bind (fun a => matchL a ps ts)
  | _, _ => none
end

/-- The (unique, by coherence) schema of which `t` is an instantiation, with the substituted
terms `s[1] ... s[n]` in the order of the schema's variables. -/
def findInst (E : List Schema) (t : Expr) : Option (Schema × List Expr) :=
  E.findSome? fun σ =>
    (matchE [] σ.body t).map fun b => (σ, σ.vars.map fun x => (b.lookup x).getD (.var x))

mutual
/-- §2.5 third and fourth bullets: "whenever a formula contains a term or a subformula of the
form External(t), t must be an instantiation of a schema in the coherent set of external
schemas", and "if t is an instantiation of a schema in the coherent set of external schemas
associated with the language then t can occur only as External(t)". -/
def externalsOK (E : List Schema) : Expr → Bool
  | .const _ => true
  | .var _ => true
  | e@(.pos _ as) => (findInst E e).isNone && externalsOKL E as
  | e@(.named _ _ vs) => (findInst E e).isNone && externalsOKL E vs
  | .list as => externalsOKL E as
  | .openList as t => externalsOKL E as && externalsOK E t
  | .equal a b => externalsOK E a && externalsOK E b
  | .member a b => externalsOK E a && externalsOK E b
  | .subclass a b => externalsOK E a && externalsOK E b
  | .frame o ks vs => externalsOK E o && externalsOKL E ks && externalsOKL E vs
  | .external t@(.pos _ as) => (findInst E t).isSome && externalsOKL E as
  | .external t@(.named _ _ vs) => (findInst E t).isSome && externalsOKL E vs
  | .external _ => false
  | .and fs => externalsOKL E fs
  | .or fs => externalsOKL E fs
  | .exists _ f => externalsOK E f
  | .implies a b => externalsOK E a && externalsOK E b
  | .forall _ f => externalsOK E f
  | .group fs => externalsOKL E fs
  | .annot _ none e => externalsOK E e
  | .annot _ (some m) e => externalsOK E m && externalsOK E e
/-- List version of `externalsOK`. -/
def externalsOKL (E : List Schema) : List Expr → Bool
  | [] => true
  | e :: es => externalsOK E e && externalsOKL E es
end

/-! ### 2.5 Definition (Well-formed formula), Definition (Language of RIF-BLD) -/

/-- §2.5 Definition (Language of RIF-BLD): the language "is determined by: the alphabet of the
language and a set of coherent external schemas". The alphabet is fixed by the types above; the
schemas are a parameter (they come from RIF-DTB and from other sources of external terms).
Import resolution and IRI syntax are parameters too. -/
structure Lang where
  schemas : List Schema
  resolve : Resolver
  iri : IriSyntax

/-- §2.5 Definition (Well-formed formula) for a non-document formula: it is a formula (§2.3),
"every constant symbol (whether coming from the symbol space rif:local or not) mentioned in φ
occurs in exactly one context", and the two `External` conditions hold. Annotations must be
well-formed (§2.4). -/
def wfFormula (r : Reading) (L : Lang) (φ : Expr) : Bool :=
  isFormula r φ && uniqueCtx (occ true φ) && externalsOK L.schemas φ && annotsOK r φ

/-- Annotation checks of a document's own annotations and import annotations. -/
def docAnnotsOK (r : Reading) (d : Document) : Bool :=
  (match d.annId with | none => true | some c => c.sym == rifIri) &&
  (match d.annMeta with | none => true | some m => isMetaOK r m) &&
  d.directives.all (fun
    | .imp i m _ _ => (match i with | none => true | some c => c.sym == rifIri) &&
        (match m with | none => true | some m => isMetaOK r m)
    | _ => true)

/-- §2.5 Definition (Well-formed formula) for a document formula Δ, with all four bullets; the
second one: "if φ is a document formula and Δ'[1], ..., Δ'[k] are all of its imported documents,
then every non-rif:local constant symbol mentioned in φ or any of the imported Δ'[i]s must occur
in exactly one context (in all of the Δ'[i]s)". -/
def WFDocument (r : Reading) (L : Lang) (Δ : Document) : Prop :=
  isDocument r L.iri Δ = true ∧
  uniqueCtx (occDoc Δ) = true ∧
  (∀ g, Δ.group = some g → externalsOK L.schemas g = true ∧ annotsOK r g = true) ∧
  docAnnotsOK r Δ = true ∧
  (∀ D1 D2 : Document, (D1 = Δ ∨ Imported L.resolve Δ D1) → (D2 = Δ ∨ Imported L.resolve Δ D2) →
    ∀ p ∈ occDoc D1, ∀ q ∈ occDoc D2, p.1.sym ≠ rifLocal → p.1 = q.1 → p.2 = q.2)

/-- Computable check of `WFDocument`, exploring imports up to `fuel` steps (see `importsUpTo`). -/
def wfDocumentB (r : Reading) (L : Lang) (fuel : Nat) (Δ : Document) : Bool :=
  isDocument r L.iri Δ && uniqueCtx (occDoc Δ) &&
  (match Δ.group with | none => true | some g => externalsOK L.schemas g && annotsOK r g) &&
  docAnnotsOK r Δ &&
  uniqueCtx (((Δ :: importsUpTo L.resolve fuel [Δ]).flatMap occDoc).filter
    (fun p => p.1.sym != rifLocal))

/-- §2.5 Definition (Language of RIF-BLD): "The language of RIF-BLD consists of the set of all
well-formed formulas". -/
def Language (r : Reading) (L : Lang) : Expr → Prop := fun φ => wfFormula r L φ = true

end Owl2Verify.SemWeb.Full.RifBldCore
