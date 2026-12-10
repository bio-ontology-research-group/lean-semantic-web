/-!
# RIF Framework for Logic Dialects (Second Edition): syntactic framework

Lean translation of W3C Recommendation "RIF Framework for Logic Dialects (Second
Edition)", 5 February 2013, <https://www.w3.org/TR/rif-fld/>, Section 2
(Syntactic Framework). Every declaration carries the section number and a short
quotation or the name the specification uses.

Modelling conventions (see the coverage file `audit/semweb/coverage/rif-fld-swc.md`):

* The alphabet (§2.2) is a record of types. Extension points (NEWCONNECTIVE,
  NEWQUANTIFIER, NEWAGGRFUNC, NEWSYMBOL, NEWTERM) are type parameters that a
  dialect actualises; actualising with `Empty` drops the extension point.
* Bags (§3.4 uses them for named arguments and frames) are lists; functions on
  bags are functions on lists that are invariant under permutation.
* Sets of arrow expressions and signature sets (§2.6) are predicates, so
  infinite sets are allowed.
* The non-normative EBNF grammar (§2.10) and the XML serialisation (§4, §8) are
  not translated.

Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.RifFldSwc.Fld

/-! ## §2.2 Alphabet -/

/-- §2.2 Definition (Alphabet). "The alphabet of the presentation syntax of
RIF-FLD consists of the following disjoint subsets of symbols". Disjointness of
`Const`, `Var` and `ArgNames` is by construction (different types). The extension
points are the types `NewConn`, `NewQuant`, `NewAggr`, `NewSym` and `NewTermKind`
("Dialects cannot keep the extension point": the dialect chooses these types).
`Locator` is the dialect-specified form of locators (§2.4, §2.8); `iriLoc` is the
form `<IRI>` that "all dialects must support". -/
structure Alphabet where
  Const : Type
  Var : Type
  ArgName : Type
  NewConn : Type
  NewQuant : Type
  NewAggr : Type
  NewSym : Type
  NewTermKind : Type
  Locator : Type
  /-- "Every quantifier symbol has an associated list of variables that are bound by
  that quantifier" (§2.2); for the dialect's new quantifiers this list is given here. -/
  newQuantVars : NewQuant → List Var
  /-- §2.4 / §2.8: "all dialects must support the form <IRI>". -/
  iriLoc : String → Locator
  decConst : DecidableEq Const
  decVar : DecidableEq Var
  decArg : DecidableEq ArgName

instance (A : Alphabet) : DecidableEq A.Const := A.decConst
instance (A : Alphabet) : DecidableEq A.Var := A.decVar
instance (A : Alphabet) : DecidableEq A.ArgName := A.decArg

/-- §2.2 "A countably infinite set of constant symbols Const", "A countably
infinite set of variable symbols Var", "A countably infinite set of argument names
ArgNames"; "A finite set of connective symbols". Stated as a property a dialect
alphabet must have. -/
def Alphabet.CountablyInfinite (A : Alphabet) : Prop :=
  (∃ f : Nat → A.Const, ∀ m n, f m = f n → m = n) ∧ (∃ g : A.Const → Nat, ∀ a b, g a = g b → a = b) ∧
  (∃ f : Nat → A.Var, ∀ m n, f m = f n → m = n) ∧ (∃ g : A.Var → Nat, ∀ a b, g a = g b → a = b) ∧
  (∃ f : Nat → A.ArgName, ∀ m n, f m = f n → m = n) ∧ (∃ g : A.ArgName → Nat, ∀ a b, g a = g b → a = b) ∧
  (∃ l : List A.NewConn, ∀ c, c ∈ l)

/-- §2.2 connective symbols: "And, Or, Naf, Neg, :-, and NEWCONNECTIVE". -/
inductive Connective (A : Alphabet) where
  | and_
  | or_
  | naf
  | neg
  /-- the rule implication `:-` -/
  | imp
  | new (c : A.NewConn)

/-- §2.2 quantifiers: "Exists?X1,...,?Xn and Forall?X1,...,?Xn ... plus the
extension point NEWQUANTIFIER". -/
inductive Quantifier (A : Alphabet) where
  | exists_ (vs : List A.Var)
  | forall_ (vs : List A.Var)
  | new (q : A.NewQuant)

/-- §2.2 "where ?X1, ..., ?Xn, n ≥ 0, are distinct variable symbols". -/
def Quantifier.WF {A : Alphabet} : Quantifier A → Prop
  | .exists_ vs => vs.Nodup
  | .forall_ vs => vs.Nodup
  | .new _ => True

/-- §2.2 "associated list of variables that are bound by that quantifier. For the
standard quantifiers ... the associated list of variables is ?X1,...,?Xn." -/
def Quantifier.boundVars {A : Alphabet} : Quantifier A → List A.Var
  | .exists_ vs => vs
  | .forall_ vs => vs
  | .new q => A.newQuantVars q

/-- §2.2 aggregate functions: "Min, Max, Count, Avg, Sum, Prod, Set, and Bag",
plus NEWAGGRFUNC. -/
inductive AggrFunc (A : Alphabet) where
  | min | max | count | avg | sum | prod | set | bag
  | new (a : A.NewAggr)

/-- §2.2 aggregate symbol `sym ?V[?X1 ... ?Xn]`: "?V is called the comprehension
variable ... ?X1, ..., ?Xn are grouping variables". -/
structure AggrSym (A : Alphabet) where
  fn : AggrFunc A
  comp : A.Var
  group : List A.Var

/-- Connective or quantifier symbol (the `S` of a formula term, §2.4). -/
inductive LogSym (A : Alphabet) where
  | conn (c : Connective A)
  | quant (q : Quantifier A)

/-- Variables bound by a connective or quantifier symbol (§2.4 "Formula term"). -/
def LogSym.boundVars {A : Alphabet} : LogSym A → List A.Var
  | .conn _ => []
  | .quant q => q.boundVars

/-! ## §2.3 Symbol spaces -/

/-- §2.3 Definition (Symbol space). "A symbol space is a named subset of the set of
all constants, Const ... Each symbol in Const belongs to exactly one symbol space.
Each symbol space has an associated lexical space and a unique identifier." A
constant is written `"literal"^^symspace`; `space` and `lexical` read these parts
back, `mk` writes them. `isAbsIRI` (IRI syntax, RFC 3987) is a parameter. -/
structure SymbolSpaces (A : Alphabet) where
  /-- identifier of the symbol space a constant belongs to ("exactly one") -/
  space : A.Const → String
  /-- the lexical part `literal` of `"literal"^^symspace` -/
  lexical : A.Const → String
  /-- the constant `"literal"^^symspace` -/
  mkConst : String → String → A.Const
  /-- which identifiers name symbol spaces of the language -/
  isSpace : String → Prop
  /-- "The lexical space of a symbol space is a non-empty set of Unicode character strings." -/
  lexSpace : String → String → Prop
  /-- parameter: absolute-IRI syntax of RFC 3987 -/
  isAbsIRI : String → Prop
  mk_space : ∀ l s, space (mkConst l s) = s
  mk_lexical : ∀ l s, lexical (mkConst l s) = l
  mk_eta : ∀ c, mkConst (lexical c) (space c) = c
  /-- every constant's space is a symbol space of the language -/
  space_isSpace : ∀ c, isSpace (space c)
  /-- "literal ... must be an element in the lexical space of the symbol space" -/
  lexical_mem : ∀ c, lexSpace (space c) (lexical c)
  lexSpace_nonempty : ∀ s, isSpace s → ∃ l, lexSpace s l
  /-- "The identifier of a symbol space is a sequence of Unicode characters that form
  an absolute IRI". (Uniqueness of identifiers holds by construction: a symbol
  space is identified with its identifier.) -/
  id_absIRI : ∀ s, isSpace s → isAbsIRI s

/-! ## §2.4 Terms and §2.9 annotations -/

/-- §2.4 Definition (Term), with the annotation form of §2.9. Constructors:
constants and variables; positional terms `t(t1 ... tn)`; terms with named arguments
`t(s1->v1 ... sn->vn)`; closed lists `List(t1 ... tm)`; open lists
`OpenList(t1 ... tm t)` = `List(t1 ... tm | t)`; equality `t = s`; membership `t#s`;
subclass `t##s`; frames `t[p1->v1 ... pn->vn]`; externally defined terms
`External(t loc)` (`loc = none` is the one-argument shorthand `External(t)`);
formula terms `S(t1 ... tn)` with `S` a connective or quantifier; aggregate terms
`sym ?V[?X1 ... ?Xn](τ)`; remote terms `φ@r`; NEWTERM (dialect-defined kinds of
terms with argument terms); and annotated terms `(* id φ *) t` (§2.9). -/
inductive Term (A : Alphabet) where
  | const (c : A.Const)
  | var (v : A.Var)
  | pos (t : Term A) (args : List (Term A))
  | named (t : Term A) (args : List (A.ArgName × Term A))
  | list (ts : List (Term A))
  | openList (ts : List (Term A)) (tail : Term A)
  | eq (t s : Term A)
  | mem (t s : Term A)
  | sub (t s : Term A)
  | frame (t : Term A) (slots : List (Term A × Term A))
  | ext (t : Term A) (loc : Option A.Locator)
  | fml (S : LogSym A) (args : List (Term A))
  | aggr (s : AggrSym A) (body : Term A)
  | remote (φ : Term A) (r : Term A)
  | newT (k : A.NewTermKind) (args : List (Term A))
  | annot (id : Option A.Const) (md : Option (Term A)) (t : Term A)

instance {A : Alphabet} : Inhabited (Term A) := ⟨.list []⟩

namespace Term
variable {A : Alphabet}

/-- Convenience: connective application. -/
abbrev conn (c : Connective A) (args : List (Term A)) : Term A := .fml (.conn c) args
/-- `And(φ1 ... φn)` -/
abbrev And (args : List (Term A)) : Term A := conn .and_ args
/-- `Or(φ1 ... φn)` -/
abbrev Or (args : List (Term A)) : Term A := conn .or_ args
/-- `Naf φ` -/
abbrev Naf (φ : Term A) : Term A := conn .naf [φ]
/-- `Neg φ` -/
abbrev Neg (φ : Term A) : Term A := conn .neg [φ]
/-- `φ :- ψ`, canonical form `:-(φ ψ)` (§2.4) -/
abbrev Imp (φ ψ : Term A) : Term A := conn .imp [φ, ψ]
/-- Constraint `:- ψ` (§2.8 "Constraint"); written here as `:-(ψ)`. -/
abbrev Constraint (ψ : Term A) : Term A := conn .imp [ψ]
/-- `Exists ?V1 ... ?Vn (φ)` -/
abbrev Exists (vs : List A.Var) (φ : Term A) : Term A := .fml (.quant (.exists_ vs)) [φ]
/-- `Forall ?V1 ... ?Vn (φ)` -/
abbrev Forall (vs : List A.Var) (φ : Term A) : Term A := .fml (.quant (.forall_ vs)) [φ]

/-! ### Simultaneous replacement of variables and constants

Used for: instantiation of external schemas (§2.5: "simultaneous substitution
?X1/s1 ... ?Xn/sn"), renaming of `rif:local` constants (§3.7), and ground instances
(Appendix 9). As in the specification, replacement is plain textual replacement of
variable occurrences (no capture avoidance; the specification uses it only where
no capture can arise). -/

mutual
/-- Replace each variable `v` by `fv v` and each constant `c` by `fc c`. -/
def bind (fc : A.Const → Term A) (fv : A.Var → Term A) : Term A → Term A
  | .const c => fc c
  | .var v => fv v
  | .pos t args => .pos (bind fc fv t) (bindL fc fv args)
  | .named t args => .named (bind fc fv t) (bindN fc fv args)
  | .list ts => .list (bindL fc fv ts)
  | .openList ts t => .openList (bindL fc fv ts) (bind fc fv t)
  | .eq t s => .eq (bind fc fv t) (bind fc fv s)
  | .mem t s => .mem (bind fc fv t) (bind fc fv s)
  | .sub t s => .sub (bind fc fv t) (bind fc fv s)
  | .frame t sl => .frame (bind fc fv t) (bindP fc fv sl)
  | .ext t loc => .ext (bind fc fv t) loc
  | .fml S args => .fml S (bindL fc fv args)
  | .aggr s b => .aggr s (bind fc fv b)
  | .remote φ r => .remote (bind fc fv φ) (bind fc fv r)
  | .newT k args => .newT k (bindL fc fv args)
  | .annot id m t => .annot id (bindO fc fv m) (bind fc fv t)
def bindL (fc : A.Const → Term A) (fv : A.Var → Term A) : List (Term A) → List (Term A)
  | [] => []
  | t :: ts => bind fc fv t :: bindL fc fv ts
def bindN (fc : A.Const → Term A) (fv : A.Var → Term A) :
    List (A.ArgName × Term A) → List (A.ArgName × Term A)
  | [] => []
  | (n, t) :: ts => (n, bind fc fv t) :: bindN fc fv ts
def bindP (fc : A.Const → Term A) (fv : A.Var → Term A) :
    List (Term A × Term A) → List (Term A × Term A)
  | [] => []
  | (a, b) :: ts => (bind fc fv a, bind fc fv b) :: bindP fc fv ts
def bindO (fc : A.Const → Term A) (fv : A.Var → Term A) : Option (Term A) → Option (Term A)
  | none => none
  | some t => some (bind fc fv t)
end

/-- Look up a variable in a substitution given as a list of pairs. -/
def lookupSub (σ : List (A.Var × Term A)) (v : A.Var) : Term A :=
  match σ.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => .var v

/-- §2.5 "simultaneous substitution ?X1/s1 ... ?Xn/sn". -/
def subst (σ : List (A.Var × Term A)) (t : Term A) : Term A := bind .const (lookupSub σ) t

mutual
/-- All variable occurrences (as `var` terms) in a term, in order. -/
def allVars : Term A → List A.Var
  | .const _ => []
  | .var v => [v]
  | .pos t args => allVars t ++ allVarsL args
  | .named t args => allVars t ++ allVarsN args
  | .list ts => allVarsL ts
  | .openList ts t => allVarsL ts ++ allVars t
  | .eq t s => allVars t ++ allVars s
  | .mem t s => allVars t ++ allVars s
  | .sub t s => allVars t ++ allVars s
  | .frame t sl => allVars t ++ allVarsP sl
  | .ext t _ => allVars t
  | .fml _ args => allVarsL args
  | .aggr _ b => allVars b
  | .remote φ r => allVars φ ++ allVars r
  | .newT _ args => allVarsL args
  | .annot _ m t => allVarsO m ++ allVars t
def allVarsL : List (Term A) → List A.Var
  | [] => []
  | t :: ts => allVars t ++ allVarsL ts
def allVarsN : List (A.ArgName × Term A) → List A.Var
  | [] => []
  | (_, t) :: ts => allVars t ++ allVarsN ts
def allVarsP : List (Term A × Term A) → List A.Var
  | [] => []
  | (a, b) :: ts => allVars a ++ allVars b ++ allVarsP ts
def allVarsO : Option (Term A) → List A.Var
  | none => []
  | some t => allVars t
end

mutual
/-- §2.4 free variables: "Let φ be a formula term of the form S(t1 ... tn), where S
is a quantifier, and let ?X1,...,?Xn be a list of variables bound by S. We say that
all occurrences of these variables are bound in the formula term φ ... The
occurrences of variables in a term that are not bound are said to be free." For
aggregates: "The comprehension variable ?V is considered bound by the aggregation
term, but the grouping variables ?X1, ..., ?Xn remain free." Annotation metadata is
not counted (annotations have no semantics, §3.5). -/
def freeVars : Term A → List A.Var
  | .const _ => []
  | .var v => [v]
  | .pos t args => freeVars t ++ freeVarsL args
  | .named t args => freeVars t ++ freeVarsN args
  | .list ts => freeVarsL ts
  | .openList ts t => freeVarsL ts ++ freeVars t
  | .eq t s => freeVars t ++ freeVars s
  | .mem t s => freeVars t ++ freeVars s
  | .sub t s => freeVars t ++ freeVars s
  | .frame t sl => freeVars t ++ freeVarsP sl
  | .ext t _ => freeVars t
  | .fml S args => (freeVarsL args).filter (fun v => !(S.boundVars.contains v))
  | .aggr s b => (freeVars b).filter (fun v => v != s.comp)
  | .remote φ r => freeVars φ ++ freeVars r
  | .newT _ args => freeVarsL args
  | .annot _ _ t => freeVars t
def freeVarsL : List (Term A) → List A.Var
  | [] => []
  | t :: ts => freeVars t ++ freeVarsL ts
def freeVarsN : List (A.ArgName × Term A) → List A.Var
  | [] => []
  | (_, t) :: ts => freeVars t ++ freeVarsN ts
def freeVarsP : List (Term A × Term A) → List A.Var
  | [] => []
  | (a, b) :: ts => freeVars a ++ freeVars b ++ freeVarsP ts
end

/-- §2.4 "A term that has no free occurrences of variables is closed." -/
def Closed (t : Term A) : Prop := freeVars t = []

/-- Appendix 9 "we will be calling any variable-free term a ground term". -/
def Ground (t : Term A) : Prop := allVars t = []

mutual
/-- §3.5 "RIF-FLD annotations are stripped before the mappings that constitute
RIF-FLD semantic structures are applied." -/
def strip : Term A → Term A
  | .const c => .const c
  | .var v => .var v
  | .pos t args => .pos (strip t) (stripL args)
  | .named t args => .named (strip t) (stripN args)
  | .list ts => .list (stripL ts)
  | .openList ts t => .openList (stripL ts) (strip t)
  | .eq t s => .eq (strip t) (strip s)
  | .mem t s => .mem (strip t) (strip s)
  | .sub t s => .sub (strip t) (strip s)
  | .frame t sl => .frame (strip t) (stripP sl)
  | .ext t loc => .ext (strip t) loc
  | .fml S args => .fml S (stripL args)
  | .aggr s b => .aggr s (strip b)
  | .remote φ r => .remote (strip φ) (strip r)
  | .newT k args => .newT k (stripL args)
  | .annot _ _ t => strip t
def stripL : List (Term A) → List (Term A)
  | [] => []
  | t :: ts => strip t :: stripL ts
def stripN : List (A.ArgName × Term A) → List (A.ArgName × Term A)
  | [] => []
  | (n, t) :: ts => (n, strip t) :: stripN ts
def stripP : List (Term A × Term A) → List (Term A × Term A)
  | [] => []
  | (a, b) :: ts => (strip a, strip b) :: stripP ts
end

mutual
/-- `everySub p t`: `p` holds of `t` and of every subterm (annotation metadata
included). Used for syntactic restrictions such as the DL-conditions of
RIF-RDF-OWL §4.1. -/
def everySub (p : Term A → Bool) : Term A → Bool
  | .const c => p (.const c)
  | .var v => p (.var v)
  | t@(.pos f args) => p t && everySub p f && everySubL p args
  | t@(.named f args) => p t && everySub p f && everySubN p args
  | t@(.list ts) => p t && everySubL p ts
  | t@(.openList ts u) => p t && everySubL p ts && everySub p u
  | t@(.eq a b) => p t && everySub p a && everySub p b
  | t@(.mem a b) => p t && everySub p a && everySub p b
  | t@(.sub a b) => p t && everySub p a && everySub p b
  | t@(.frame o sl) => p t && everySub p o && everySubP p sl
  | t@(.ext u _) => p t && everySub p u
  | t@(.fml _ args) => p t && everySubL p args
  | t@(.aggr _ b) => p t && everySub p b
  | t@(.remote φ r) => p t && everySub p φ && everySub p r
  | t@(.newT _ args) => p t && everySubL p args
  | t@(.annot _ m u) => p t && everySubO p m && everySub p u
def everySubL (p : Term A → Bool) : List (Term A) → Bool
  | [] => true
  | t :: ts => everySub p t && everySubL p ts
def everySubN (p : Term A → Bool) : List (A.ArgName × Term A) → Bool
  | [] => true
  | (_, t) :: ts => everySub p t && everySubN p ts
def everySubP (p : Term A → Bool) : List (Term A × Term A) → Bool
  | [] => true
  | (a, b) :: ts => everySub p a && everySub p b && everySubP p ts
def everySubO (p : Term A → Bool) : Option (Term A) → Bool
  | none => true
  | some t => everySub p t
end

end Term

/-! ## §2.5 Schemas for externally defined terms -/

/-- §2.5 Definition (Schema for external term). "An external schema has the form
(?X1 ... ?Xn; τ; loc)". -/
structure Schema (A : Alphabet) where
  vars : List A.Var
  τ : Term A
  loc : A.Locator

/-- §2.5 "τ is a term of one of these kinds: constant, positional, named-argument,
equality, classification, frame." -/
def Term.isSchemaKind {A : Alphabet} : Term A → Bool
  | .const _ | .pos _ _ | .named _ _ | .eq _ _ | .mem _ _ | .sub _ _ | .frame _ _ => true
  | _ => false

/-- §2.5 well-formed schema: τ of an allowed kind; "?X1 ... ?Xn is a list of all
distinct variables that occur in τ". -/
def Schema.WF {A : Alphabet} (σ : Schema A) : Prop :=
  σ.τ.isSchemaKind = true ∧ σ.vars.Nodup ∧ ∀ v, v ∈ σ.vars ↔ v ∈ σ.τ.allVars

/-- §2.5 "An external term External(t loc1) is an instantiation of an external schema
(?X1 ... ?Xn; τ; loc) iff loc1=loc and t can be obtained from τ by a simultaneous
substitution ?X1/s1 ... ?Xn/sn". -/
def Instantiates {A : Alphabet} (t : Term A) (loc1 : A.Locator) (σ : Schema A) : Prop :=
  loc1 = σ.loc ∧ ∃ ss : List (Term A), ss.length = σ.vars.length ∧ t = Term.subst (σ.vars.zip ss) σ.τ

/-- §2.5 "The names of the variables in an external schema are immaterial, but their
order is important": two schemas are the same schema iff one is the other with its
variable list consistently renamed (position by position) into distinct variables. -/
def SchemaEquiv {A : Alphabet} (σ σ' : Schema A) : Prop :=
  σ.loc = σ'.loc ∧ σ.vars.length = σ'.vars.length ∧ σ'.vars.Nodup ∧
    σ'.τ = Term.subst (σ.vars.zip (σ'.vars.map Term.var)) σ.τ

/-- §2.5 Definition (Coherent set of external schemas). "A set Ε of external schemas
is coherent if there is no term, t, that is an instantiation of two distinct
schemas in Ε." Distinctness is taken modulo `SchemaEquiv`. -/
def CoherentSchemas {A : Alphabet} (E : Schema A → Prop) : Prop :=
  ∀ σ σ' t loc, E σ → E σ' → Instantiates t loc σ → Instantiates t loc σ' → SchemaEquiv σ σ'

/-- §2.4 one-argument shorthand: "External(t) is considered to be a shorthand for
External(t <p*>), where p* is the IRI corresponding to p". `iriOf` gives `p*` for a
constant (`none` if the constant is not an IRI constant). -/
def extLoc {A : Alphabet} (iriOf : A.Const → Option String) (t : Term A) :
    Option A.Locator → Option A.Locator
  | some l => some l
  | none =>
    match t with
    | .pos (.const p) _ => (iriOf p).map A.iriLoc
    | .named (.const p) _ => (iriOf p).map A.iriLoc
    | _ => none

/-! ## §2.6 Signatures -/

/-- §2.6 arrow expressions: positional `(κ1 ... κn) ⇒ κ` and with named arguments
`(p1->κ1 ... pn->κn) ⇒ κ` ("The order of the arguments in arrow expressions with
named arguments is immaterial": handled by matching up to permutation, see
`HasSig`). -/
inductive Arrow (N ArgName : Type) where
  | pos (args : List N) (res : N)
  | named (args : List (ArgName × N)) (res : N)

/-- §2.6 Definition (Signature). "A signature has the form η{e1, ..., en, ...}
where η ∈ SigNames is the name of the signature and {e1, ..., en, ...} is a
countable set of arrow expressions." -/
structure Signature (N ArgName : Type) where
  name : N
  arrows : Arrow N ArgName → Prop

/-- §2.6 Definition (Signature name). "Let SigNames be a non-empty,
partially-ordered finite or countably infinite set of symbols ... We require that
this set includes at least the following reserved signature names". The order `<`
is a strict partial order. -/
structure SigNames (N : Type) where
  lt : N → N → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  atomic : N
  formula : N
  infConn : N
  conn2 : N
  conn1 : N
  eq : N
  isa : N
  sub : N
  frame : N
  aggregate : N
  remote : N
  list : N
  openlist : N

/-- §2.6 "We will write α ≤ β if either α = β or α < β." -/
def SigNames.le {N : Type} (SN : SigNames N) (a b : N) : Prop := a = b ∨ SN.lt a b

/-- The arrow expressions of the signature named `η` in Sg. -/
def HasArrow {N AN : Type} (Sg : Signature N AN → Prop) (η : N) (e : Arrow N AN) : Prop :=
  ∃ s, Sg s ∧ s.name = η ∧ s.arrows e

/-- §2.6 Definition (Coherent signature set), one field per bullet. -/
structure CoherentSigSet {N AN : Type} (SN : SigNames N) (Sg : Signature N AN → Prop) : Prop where
  /-- "Sg contains the special signatures atomic{ } and formula{ }" -/
  atomic_mem : ∃ s, Sg s ∧ s.name = SN.atomic ∧ ∀ e, ¬ s.arrows e
  formula_mem : ∃ s, Sg s ∧ s.name = SN.formula ∧ ∀ e, ¬ s.arrows e
  /-- "Furthermore, it is required that atomic < formula." -/
  atomic_lt_formula : SN.lt SN.atomic SN.formula
  /-- "∞-connective{e1, ..., en, ...}, where each en has the form (formula ... formula) ⇒ formula" -/
  infConn_mem : ∃ s, Sg s ∧ s.name = SN.infConn ∧
    ∀ e, s.arrows e ↔ ∃ n, e = .pos (List.replicate n SN.formula) SN.formula
  /-- "2-connective{(formula formula) ⇒ formula}" -/
  conn2_mem : ∃ s, Sg s ∧ s.name = SN.conn2 ∧ ∀ e, s.arrows e ↔ e = .pos [SN.formula, SN.formula] SN.formula
  /-- "1-connective{(formula) ⇒ formula}" -/
  conn1_mem : ∃ s, Sg s ∧ s.name = SN.conn1 ∧ ∀ e, s.arrows e ↔ e = .pos [SN.formula] SN.formula
  /-- "= ... All arrow expressions ei here have the form (κ κ) ⇒ γ ... and at least one
  of these expressions must have the form (κ κ) ⇒ atomic" -/
  eq_mem : ∃ s, Sg s ∧ s.name = SN.eq ∧ (∀ e, s.arrows e → ∃ κ γ, e = .pos [κ, κ] γ) ∧
    ∃ κ, s.arrows (.pos [κ, κ] SN.atomic)
  /-- "# ... all arrow expressions ei are binary ... and at least one has the form (κ γ) ⇒ atomic" -/
  isa_mem : ∃ s, Sg s ∧ s.name = SN.isa ∧ (∀ e, s.arrows e → ∃ κ γ ρ, e = .pos [κ, γ] ρ) ∧
    ∃ κ γ, s.arrows (.pos [κ, γ] SN.atomic)
  /-- "## ... (κ κ) ⇒ γ ... at least one ... (κ κ) ⇒ atomic" -/
  sub_mem : ∃ s, Sg s ∧ s.name = SN.sub ∧ (∀ e, s.arrows e → ∃ κ γ, e = .pos [κ, κ] γ) ∧
    ∃ κ, s.arrows (.pos [κ, κ] SN.atomic)
  /-- "-> ... all arrow expressions ei are ternary ... at least one of them is of the
  form (κ1 κ2 κ3) ⇒ atomic" -/
  frame_mem : ∃ s, Sg s ∧ s.name = SN.frame ∧ (∀ e, s.arrows e → ∃ κ1 κ2 κ3 γ, e = .pos [κ1, κ2, κ3] γ) ∧
    ∃ κ1 κ2 κ3, s.arrows (.pos [κ1, κ2, κ3] SN.atomic)
  /-- "The signature list, for closed lists, has arrow expressions of the form () ⇒ κ,
  (κ) ⇒ κ, (κ κ) ⇒ κ, and so on" -/
  list_mem : ∃ s, Sg s ∧ s.name = SN.list ∧ ∀ e, s.arrows e → ∃ n κ, e = .pos (List.replicate n κ) κ
  /-- "The signature openlist ... (κ κ) ⇒ κ, (κ κ κ) ⇒ κ, and so on" -/
  openlist_mem : ∃ s, Sg s ∧ s.name = SN.openlist ∧
    ∀ e, s.arrows e → ∃ n κ, 2 ≤ n ∧ e = .pos (List.replicate n κ) κ
  /-- "aggregate{e1, e2, ...} ... each arrow expression ei has the form (formula) ⇒ κi" -/
  aggregate_mem : ∃ s, Sg s ∧ s.name = SN.aggregate ∧ ∀ e, s.arrows e → ∃ κ, e = .pos [SN.formula] κ
  /-- "remote{e1, e2, ...}, where at least one of the ei is ... (formula κ) ⇒ formula" -/
  remote_mem : ∃ s, Sg s ∧ s.name = SN.remote ∧ ∃ κ, s.arrows (.pos [SN.formula, κ] SN.formula)
  /-- "Sg has at most one signature for any given signature name." -/
  unique : ∀ s s', Sg s → Sg s' → s.name = s'.name → s = s'
  /-- "Whenever Sg contains a pair of signatures, ηA and κB, such that η<κ then B⊆A." -/
  inherit : ∀ s s', Sg s → Sg s' → SN.lt s.name s'.name → ∀ e, s'.arrows e → s.arrows e

/-! ## §2.7 Presentation syntax of a dialect: signature assignment -/

/-- §2.7 "An assignment of signatures from a coherent set of signatures to the
symbols in Var, Const, connectives, and quantifiers", together with the signature
of the aggregate symbols (§2.8 "is assigned signature aggregate") and the
dialect's well-formedness rule for NEWTERM kinds (`newSig k σs σ`: a term of kind
`k` whose arguments have signatures below `σs` has signature `σ`). Proof
obligations are kept apart in `SigAssignOK` so that small examples can use the
data without proving coherence. -/
structure SigCtx (A : Alphabet) (N : Type) where
  SN : SigNames N
  Sg : Signature N A.ArgName → Prop
  /-- "Each variable symbol is associated with exactly one signature" -/
  varSig : A.Var → N
  /-- "A constant symbol can have one or more signatures" -/
  constSig : A.Const → N → Prop
  /-- signatures of connectives and quantifiers (several allowed, §2.7) -/
  symSig : LogSym A → N → Prop
  /-- signatures of aggregate symbols -/
  aggrSig : AggrSym A → N → Prop
  /-- dialect-defined well-formedness of NEWTERM kinds -/
  newSig : A.NewTermKind → List N → N → Prop
  /-- which constants are IRI constants, with their IRI (for `External(t)`, §2.4) -/
  iriOf : A.Const → Option String
  /-- the coherent set of external schemas of the language (§2.7) -/
  E : Schema A → Prop

/-- The obligations §2.6–§2.7 place on a signature assignment. -/
structure SigAssignOK {A : Alphabet} {N : Type} (G : SigCtx A N) : Prop where
  coherent : CoherentSigSet G.SN G.Sg
  /-- assigned signatures come from Sg -/
  varSig_in : ∀ v, ∃ s, G.Sg s ∧ s.name = G.varSig v
  constSig_in : ∀ c η, G.constSig c η → ∃ s, G.Sg s ∧ s.name = η
  constSig_nonempty : ∀ c, ∃ η, G.constSig c η
  /-- §2.6 "This signature is assigned to the connectives And and Or" etc.; §2.7 "the
  signatures for RIF-FLD connectives are fixed" (further signatures may be added). -/
  and_sig : G.symSig (.conn .and_) G.SN.infConn
  or_sig : G.symSig (.conn .or_) G.SN.infConn
  imp_sig : G.symSig (.conn .imp) G.SN.conn2
  naf_sig : G.symSig (.conn .naf) G.SN.conn1
  neg_sig : G.symSig (.conn .neg) G.SN.conn1
  exists_sig : ∀ vs, G.symSig (.quant (.exists_ vs)) G.SN.conn1
  forall_sig : ∀ vs, G.symSig (.quant (.forall_ vs)) G.SN.conn1
  /-- §2.8 "the aggregate symbol ... is assigned signature aggregate" -/
  aggr_sig : ∀ s, G.aggrSig s G.SN.aggregate
  /-- §2.7 "A coherent set of external schemas." -/
  E_coherent : CoherentSchemas G.E
  E_wf : ∀ σ, G.E σ → σ.WF

/-! ## §2.8 Well-formed terms and formulas -/

/-- `t` is a reserved connective or quantifier symbol (§2.8 "In the special case of
our reserved connectives and quantifiers"). -/
def LogSym.isReserved {A : Alphabet} : LogSym A → Bool
  | .conn (.new _) => false
  | .quant (.new _) => false
  | _ => true

/-- §2.8 "if S is :- then n must be equal 2 and if S is Neg, Naf, Forall, or Exists
then n=1". -/
def LogSym.arityOK {A : Alphabet} : LogSym A → Nat → Bool
  | .conn .imp, n => n == 2
  | .conn .neg, n => n == 1
  | .conn .naf, n => n == 1
  | .quant (.exists_ _), n => n == 1
  | .quant (.forall_ _), n => n == 1
  | _, _ => true

/-- Remote module reference shapes allowed by §2.4: constant, variable, positional or
named-argument term. -/
def Term.isRemoteRef {A : Alphabet} : Term A → Bool
  | .const _ | .var _ | .pos _ _ | .named _ _ => true
  | _ => false

mutual
/-- §2.8 Definition (Well-formed term): `HasSig G t σ` reads "t is a well-formed term
with signature σ". One constructor per bullet. List and open-list terms, which the
bullet list does not mention, are treated as positional terms of the symbols List /
OpenList with the signatures `list` and `openlist` of §2.6 (see Observations).
NEWTERM kinds follow the dialect rule `newSig`. Annotations (§2.9) do not change the
signature of the annotated term; the metadata must be a formula. The auxiliary
relations `SigsBelow` ("each ti is a well-formed term whose signature is γi such
that γi ≤ σi") and `FrameSlots` (the slot clause of frames) are defined jointly. -/
inductive HasSig {A : Alphabet} {N : Type} (G : SigCtx A N) : Term A → N → Prop
  /-- "A constant or variable symbol with signature η is a well-formed term with signature η." -/
  | const (c : A.Const) (η : N) : G.constSig c η → HasSig G (.const c) η
  | var (v : A.Var) : HasSig G (.var v) (G.varSig v)
  /-- positional term: "t is a well-formed term that has a signature that contains an
  arrow expression of the form (σ1 ... σn) ⇒ σ; and Each ti is a well-formed term
  whose signature is γi such that γi ≤ σi." -/
  | pos (t : Term A) (args : List (Term A)) (η σ : N) (σs : List N) :
      HasSig G t η → HasArrow G.Sg η (.pos σs σ) → SigsBelow G args σs →
      HasSig G (.pos t args) σ
  /-- term with named arguments, arrow `(p1->σ1 ... pn->σn) ⇒ σ` matched up to the
  order of the arguments. -/
  | named (t : Term A) (args : List (A.ArgName × Term A)) (η σ : N) (pσs : List (A.ArgName × N))
      (σs : List N) :
      HasSig G t η → HasArrow G.Sg η (.named pσs σ) →
      pσs.Perm ((args.map Prod.fst).zip σs) → SigsBelow G (args.map Prod.snd) σs →
      HasSig G (.named t args) σ
  /-- "As a special case, when n=0 we obtain that t() is a well-formed term with
  signature σ, if t's signature contains the arrow expression () ⇒ σ" (named form). -/
  | named0 (t : Term A) (η σ : N) :
      HasSig G t η → HasArrow G.Sg η (.pos [] σ) → HasSig G (.named t []) σ
  /-- closed list, via the signature `list` -/
  | list (ts : List (Term A)) (σ : N) (σs : List N) :
      HasArrow G.Sg G.SN.list (.pos σs σ) → SigsBelow G ts σs → HasSig G (.list ts) σ
  /-- open list, via the signature `openlist`; "m>0" -/
  | openList (ts : List (Term A)) (tl : Term A) (σ : N) (σs : List N) :
      ts ≠ [] → HasArrow G.Sg G.SN.openlist (.pos σs σ) → SigsBelow G (ts ++ [tl]) σs →
      HasSig G (.openList ts tl) σ
  /-- "An equality term of the form t1=t2 is well-formed and has a signature κ iff The
  signature = has an arrow expression (σ σ) ⇒ κ; ti and t2 are well-formed terms with
  signatures γ1 and γ2, respectively, such that γi ≤ σ" -/
  | eq (t1 t2 : Term A) (σ κ γ1 γ2 : N) :
      HasArrow G.Sg G.SN.eq (.pos [σ, σ] κ) → HasSig G t1 γ1 → HasSig G t2 γ2 →
      G.SN.le γ1 σ → G.SN.le γ2 σ → HasSig G (.eq t1 t2) κ
  /-- membership `t1#t2`: arrow `(σ1 σ2) ⇒ κ` of `#` -/
  | mem (t1 t2 : Term A) (σ1 σ2 κ γ1 γ2 : N) :
      HasArrow G.Sg G.SN.isa (.pos [σ1, σ2] κ) → HasSig G t1 γ1 → HasSig G t2 γ2 →
      G.SN.le γ1 σ1 → G.SN.le γ2 σ2 → HasSig G (.mem t1 t2) κ
  /-- subclass `t1##t2`: arrow `(σ σ) ⇒ κ` of `##` -/
  | sub (t1 t2 : Term A) (σ κ γ1 γ2 : N) :
      HasArrow G.Sg G.SN.sub (.pos [σ, σ] κ) → HasSig G t1 γ1 → HasSig G t2 γ2 →
      G.SN.le γ1 σ → G.SN.le γ2 σ → HasSig G (.sub t1 t2) κ
  /-- frame: "The signature -> has arrow expressions (σ σ11 σ12) ⇒ κ, ..., (σ σn1 σn2) ⇒ κ
  ... t, sj, and vj are well-formed terms with signatures γ, γj1, and γj2,
  respectively, such that γ ≤ σ and γji ≤ σji" -/
  | frame (t : Term A) (slots : List (Term A × Term A)) (σ γ κ : N) :
      HasSig G t γ → G.SN.le γ σ → FrameSlots G σ κ slots → HasSig G (.frame t slots) κ
  /-- "An externally defined term, External(t loc), is well-formed and has signature κ
  iff t is well-formed and has signature κ. External(t loc) is an instantiation of an
  external schema that belongs to a coherent set of external schemas of the language." -/
  | ext (t : Term A) (lo : Option A.Locator) (loc : A.Locator) (κ : N) (s : Schema A) :
      HasSig G t κ → extLoc G.iriOf t lo = some loc → G.E s → Instantiates t loc s →
      HasSig G (.ext t lo) κ
  /-- formula term: "S(t1 ... tn), 0≤n is well-formed if S is a connective or a
  quantifier whose signature has an arrow expression (σ1 ... σn) ⇒ formula and each ti
  is a well-formed term whose signature is ≤ σi. In the special case of our reserved
  connectives and quantifiers, t1, ..., tn must have signatures that are below
  formula ... if S is :- then n must be equal 2 and if S is Neg, Naf, Forall, or
  Exists then n=1." The result signature is the arrow's result (see Observations:
  §2.7 allows e.g. `(formula formula) ⇒ individual` for reified rules). -/
  | fml (S : LogSym A) (args : List (Term A)) (η κ : N) (σs : List N) :
      G.symSig S η → HasArrow G.Sg η (.pos σs κ) → SigsBelow G args σs →
      (S.isReserved = true → (∀ σ ∈ σs, G.SN.le σ G.SN.formula) ∧ S.arityOK args.length = true) →
      HasSig G (.fml S args) κ
  /-- aggregate: "well formed if the aggregate symbol sym ?V[?X1 ... ?Xn] is assigned
  signature aggregate and the term sym ?V[?X1 ... ?Xn](τ) is well-formed (as a
  positional term)", and (§2.4) "the variables ?V, ?X1, ..., ?Xn have free
  occurrences in τ, and all occurrences of other variables in τ are bound". -/
  | aggr (s : AggrSym A) (τ : Term A) (σ κ γ : N) :
      G.aggrSig s G.SN.aggregate → HasArrow G.Sg G.SN.aggregate (.pos [σ] κ) →
      HasSig G τ γ → G.SN.le γ σ →
      (∀ v ∈ s.comp :: s.group, v ∈ τ.freeVars) → (∀ v ∈ τ.freeVars, v ∈ s.comp :: s.group) →
      HasSig G (.aggr s τ) κ
  /-- remote: "φ@r is well-formed if the positional term @(φ r) is well-formed";
  (§2.4) "r can be a constant, variable, a positional, or a named-argument term". -/
  | remote (φ r : Term A) (σ1 σ2 κ γ1 γ2 : N) :
      r.isRemoteRef = true →
      HasArrow G.Sg G.SN.remote (.pos [σ1, σ2] κ) →
      HasSig G φ γ1 → G.SN.le γ1 σ1 → HasSig G r γ2 → G.SN.le γ2 σ2 →
      HasSig G (.remote φ r) κ
  /-- NEWTERM kinds: dialect rule -/
  | newT (k : A.NewTermKind) (args : List (Term A)) (σ : N) (σs : List N) :
      G.newSig k σs σ → SigsBelow G args σs → HasSig G (.newT k args) σ
  /-- §2.9 "(* id φ *) where id is a constant and φ is a RIF formula that is not a
  document-formula. Both items inside the annotation are optional." (no metadata) -/
  | annot0 (id : Option A.Const) (t : Term A) (σ : N) :
      HasSig G t σ → HasSig G (.annot id none t) σ
  /-- §2.9 annotation with metadata φ, a formula. -/
  | annot1 (id : Option A.Const) (φ t : Term A) (σ γ : N) :
      HasSig G t σ → HasSig G φ γ → G.SN.le γ G.SN.formula → HasSig G (.annot id (some φ) t) σ

/-- "each ti is a well-formed term whose signature is γi such that γi ≤ σi" -/
inductive SigsBelow {A : Alphabet} {N : Type} (G : SigCtx A N) : List (Term A) → List N → Prop
  | nil : SigsBelow G [] []
  | cons (t : Term A) (ts : List (Term A)) (γ σ : N) (σs : List N) :
      HasSig G t γ → G.SN.le γ σ → SigsBelow G ts σs → SigsBelow G (t :: ts) (σ :: σs)

/-- Frame slots `s1->v1 ... sn->vn` with arrows `(σ σj1 σj2) ⇒ κ` of `->`. -/
inductive FrameSlots {A : Alphabet} {N : Type} (G : SigCtx A N) :
    N → N → List (Term A × Term A) → Prop
  | nil (σ κ : N) : FrameSlots G σ κ []
  | cons (σ κ : N) (s v : Term A) (rest : List (Term A × Term A)) (σ1 σ2 γ1 γ2 : N) :
      HasArrow G.Sg G.SN.frame (.pos [σ, σ1, σ2] κ) →
      HasSig G s γ1 → G.SN.le γ1 σ1 → HasSig G v γ2 → G.SN.le γ2 σ2 →
      FrameSlots G σ κ rest → FrameSlots G σ κ ((s, v) :: rest)
end

/-- §2.8 well-formed term (with some signature). -/
def WFTerm {A : Alphabet} {N : Type} (G : SigCtx A N) (t : Term A) : Prop := ∃ σ, HasSig G t σ

/-- §2.8 Definition (Well-formed formula). "A well-formed atomic formula is a
well-formed term one of whose signatures is atomic or < atomic". -/
def WFAtomic {A : Alphabet} {N : Type} (G : SigCtx A N) (t : Term A) : Prop :=
  ∃ σ, HasSig G t σ ∧ G.SN.le σ G.SN.atomic

/-- §2.8 "A well-formed term whose signature is formula or < formula". -/
def WFFormulaTerm {A : Alphabet} {N : Type} (G : SigCtx A N) (t : Term A) : Prop :=
  ∃ σ, HasSig G t σ ∧ G.SN.le σ G.SN.formula

/-! ### Groups and documents (§2.8, with annotations §2.9) -/

/-- Annotation `(* id φ *)` (§2.9): optional identifier, optional metadata formula. -/
abbrev Annot (A : Alphabet) := Option A.Const × Option (Term A)

/-- §2.8 "Group: If φ1, ..., φn are well-formed formula terms or Group-formulas then
Group(φ1 ... φn) is a well-formed group formula." Items are formula terms (`inl`) or
nested groups (`inr`). -/
inductive Group (A : Alphabet) where
  | mk (ann : Option (Annot A)) (items : List (Sum (Term A) (Group A)))

/-- §2.8 directives: "A directive can be a dialect directive, a base directive, a
prefix directive, an import directive, or a remote module directive." -/
inductive Directive (A : Alphabet) where
  /-- `Dialect(D)` -/
  | dialect (name : String)
  /-- `Base(<iri>)` -/
  | base (iri : String)
  /-- `Prefix(p <v>)` -/
  | prefix (p : String) (v : String)
  /-- `Import(loc)` or `Import(loc p)` -/
  | import (ann : Option (Annot A)) (loc : A.Locator) (profile : Option String)
  /-- `Module(n loc)` -/
  | module (ann : Option (Annot A)) (n : Term A) (loc : A.Locator)

/-- §2.8 "Document: An expression of the form Document(directive1 ... directiven Γ)";
Γ is optional. -/
structure Document (A : Alphabet) where
  ann : Option (Annot A)
  directives : List (Directive A)
  group : Option (Group A)

mutual
/-- §2.8 Group well-formedness: items are well-formed formula terms or well-formed
groups; annotation metadata is a formula. -/
inductive GroupWF {A : Alphabet} {N : Type} (G : SigCtx A N) : Group A → Prop
  | mk (ann : Option (Annot A)) (items : List (Sum (Term A) (Group A))) :
      ItemsWF G items →
      (∀ a, ann = some a → ∀ φ, a.2 = some φ → WFFormulaTerm G φ) →
      GroupWF G (.mk ann items)
inductive ItemsWF {A : Alphabet} {N : Type} (G : SigCtx A N) : List (Sum (Term A) (Group A)) → Prop
  | nil : ItemsWF G []
  | fml (φ : Term A) (rest : List (Sum (Term A) (Group A))) :
      WFFormulaTerm G φ → ItemsWF G rest → ItemsWF G (.inl φ :: rest)
  | grp (g : Group A) (rest : List (Sum (Term A) (Group A))) :
      GroupWF G g → ItemsWF G rest → ItemsWF G (.inr g :: rest)
end

/-- Position of a directive in the mandated order (§2.8: "The Dialect directive, if
present, must be first, followed by an optional Base directive, followed by any
number of Prefix directives, followed by any number of Import directives, followed by
any number of Module directives"). -/
def Directive.rank {A : Alphabet} : Directive A → Nat
  | .dialect _ => 0
  | .base _ => 1
  | .prefix _ _ => 2
  | .import _ _ _ => 3
  | .module _ _ _ => 4

/-- Ranks are non-decreasing. -/
def ranksSorted : List Nat → Bool
  | a :: b :: rest => a ≤ b && ranksSorted (b :: rest)
  | _ => true

/-- §2.8 "A document formula can contain at most one Dialect and at most one Base
directive" plus the ordering requirement: executable check. -/
def directivesOrderOK {A : Alphabet} (ds : List (Directive A)) : Bool :=
  ranksSorted (ds.map Directive.rank) &&
  (ds.filter (fun d => d.rank == 0)).length ≤ 1 &&
  (ds.filter (fun d => d.rank == 1)).length ≤ 1

/-- §2.8 "An alphanumeric string is a sequence of ASCII characters, where each
character is a letter, a digit, or an underscore "_", and the first character is a
letter." -/
def isAlphanumericName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha) && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- §2.8 well-formed document formula. `isAbsIRI` is the IRI-syntax parameter. -/
structure DocumentWF {A : Alphabet} {N : Type} (G : SigCtx A N) (isAbsIRI : String → Prop)
    (d : Document A) : Prop where
  order : directivesOrderOK d.directives = true
  /-- "Base(<iri>), where iri is a Unicode string in the form of an absolute IRI" -/
  base_abs : ∀ i, Directive.base i ∈ d.directives → isAbsIRI i
  /-- "p is an alphanumeric string that serves as the prefix name" -/
  prefix_alnum : ∀ p v, Directive.prefix p v ∈ d.directives → isAlphanumericName p = true
  /-- "Module(n loc). Here n is a variable-free term" -/
  module_ground : ∀ a n loc, Directive.module a n loc ∈ d.directives → n.Ground
  /-- "Γ is an optional well-formed group formula" -/
  group_wf : ∀ g, d.group = some g → GroupWF G g

/-- §2.8 "A well-formed formula is: A well-formed term whose signature is formula or <
formula; or A group formula; or A document formula." -/
inductive Formula (A : Alphabet) where
  | term (t : Term A)
  | group (g : Group A)
  | doc (d : Document A)

def WFFormula {A : Alphabet} {N : Type} (G : SigCtx A N) (isAbsIRI : String → Prop) :
    Formula A → Prop
  | .term t => WFFormulaTerm G t
  | .group g => GroupWF G g
  | .doc d => DocumentWF G isAbsIRI d

/-! ### Constant renaming on groups and documents (used by §3.7) -/

mutual
def Group.mapConst {A : Alphabet} (f : A.Const → A.Const) : Group A → Group A
  | .mk ann items => .mk (ann.map (fun a => (a.1.map f, a.2.map (Term.bind (fun c => .const (f c)) .var))))
      (Group.mapItems f items)
def Group.mapItems {A : Alphabet} (f : A.Const → A.Const) :
    List (Sum (Term A) (Group A)) → List (Sum (Term A) (Group A))
  | [] => []
  | .inl t :: rest => .inl (Term.bind (fun c => .const (f c)) .var t) :: Group.mapItems f rest
  | .inr g :: rest => .inr (Group.mapConst f g) :: Group.mapItems f rest
end

def Annot.mapConst {A : Alphabet} (f : A.Const → A.Const) (a : Annot A) : Annot A :=
  (a.1.map f, a.2.map (Term.bind (fun c => .const (f c)) .var))

def Directive.mapConst {A : Alphabet} (f : A.Const → A.Const) : Directive A → Directive A
  | .module a n loc => .module (a.map (Annot.mapConst f)) (Term.bind (fun c => .const (f c)) .var n) loc
  | .import a loc p => .import (a.map (Annot.mapConst f)) loc p
  | d => d

/-- Apply a constant mapping to every constant occurrence of a document. -/
def Document.mapConst {A : Alphabet} (f : A.Const → A.Const) (d : Document A) : Document A :=
  { ann := d.ann.map (Annot.mapConst f)
    directives := d.directives.map (Directive.mapConst f)
    group := d.group.map (Group.mapConst f) }

/-! ## §2.1 / §2.7 Dialect specialisation -/

/-- §2.1 / §2.7 The parameters a dialect fixes: alphabet (with actualised extension
points), symbol spaces, signature assignment with its coherence obligations, the
coherent set of external schemas (inside `SigCtx`), and "Restrictions on the classes
of terms allowed" / "of formulas allowed" (`allowedTerm`, `allowedFormula`). The
dialect's dropped connectives, quantifiers and aggregate functions are expressed by
`allowedTerm`. -/
structure DialectSyntax where
  A : Alphabet
  N : Type
  SS : SymbolSpaces A
  G : SigCtx A N
  G_ok : SigAssignOK G
  allowedTerm : Term A → Prop
  allowedFormula : Formula A → Prop

/-- The presentation syntax of the dialect (§2.7): "a set of well-formed formulas". -/
def DialectSyntax.InLanguage (L : DialectSyntax) (φ : Formula L.A) : Prop :=
  WFFormula L.G L.SS.isAbsIRI φ ∧ L.allowedFormula φ

/-! ## A standard alphabet with `"literal"^^symspace` constants -/

/-- Constants written `"literal"^^symspace` (§2.3). -/
structure RConst where
  lit : String
  space : String
  deriving DecidableEq, Repr

/-- An alphabet with string variables, string argument names, string locators and
no extension-point symbols (all extension points actualised to nothing). -/
abbrev StdAlph : Alphabet where
  Const := RConst
  Var := String
  ArgName := String
  NewConn := Empty
  NewQuant := Empty
  NewAggr := Empty
  NewSym := Empty
  NewTermKind := Empty
  Locator := String
  newQuantVars := fun e => nomatch e
  iriLoc := id
  decConst := inferInstance
  decVar := inferInstance
  decArg := inferInstance

namespace RS
/-- `"http://..."^^rif:iri` -/
def iri (s : String) : Term StdAlph := .const (A := StdAlph) ⟨s, "http://www.w3.org/2007/rif#iri"⟩
/-- `"s"^^rif:local` -/
def loc (s : String) : Term StdAlph := .const (A := StdAlph) ⟨s, "http://www.w3.org/2007/rif#local"⟩
/-- `"s"^^xs:string` -/
def str (s : String) : Term StdAlph := .const (A := StdAlph) ⟨s, "http://www.w3.org/2001/XMLSchema#string"⟩
/-- `"s"^^xs:integer` -/
def int (s : String) : Term StdAlph := .const (A := StdAlph) ⟨s, "http://www.w3.org/2001/XMLSchema#integer"⟩
/-- `?x` -/
def v (s : String) : Term StdAlph := .var (A := StdAlph) s
end RS

/-! ## Validation: examples of §2.4–§2.8 -/

section Examples
open RS

/-- Example 1 (Terms), positional term:
`"http://example.com/ex1"^^rif:iri(1 "http://example.com/ex2"^^rif:iri(?X 5) "abc")`. -/
def ex1_positional : Term StdAlph :=
  .pos (iri "http://example.com/ex1") [int "1", .pos (iri "http://example.com/ex2") [v "X", int "5"], str "abc"]

/-- Example 1, open list with variables `List("a"^^rif:local ?Y "c"^^xs:string | ?Z)`. -/
def ex1_openList : Term StdAlph := .openList [loc "a", v "Y", str "c"] (v "Z")

/-- Example 1, aggregate term `avg{?Sal [?Dept] | Exists ?Empl salary(?Empl ?Dept ?Sal)}`. -/
def ex1_aggr : Term StdAlph :=
  .aggr ⟨.avg, "Sal", ["Dept"]⟩
    (Term.Exists ["Empl"] (.pos (loc "http://example.com/salary") [v "Empl", v "Dept", v "Sal"]))

/-- §2.4: in the aggregate of Example 1 the grouping variable stays free and the
comprehension variable is bound. -/
theorem ex1_aggr_freeVars : ex1_aggr.freeVars = ["Dept"] := by rfl

/-- §2.4 the comprehension and grouping variables "have free occurrences in τ, and all
occurrences of other variables in τ are bound" holds for Example 1's aggregate. -/
theorem ex1_aggr_vars_ok :
    (Term.freeVars (A := StdAlph) (Term.Exists ["Empl"]
        (.pos (loc "http://example.com/salary") [v "Empl", v "Dept", v "Sal"]))) = ["Dept", "Sal"] := by
  rfl

/-- §2.5 example schema `(?X ?Y; ?X["foo"^^xs:string->?Y]; loc)`. -/
def schemaXY : Schema StdAlph := ⟨["X", "Y"], .frame (v "X") [(str "foo", v "Y")], "loc"⟩
/-- §2.5 same pattern, variables in the other order: `(?Y ?X; ...)`. -/
def schemaYX : Schema StdAlph := ⟨["Y", "X"], .frame (v "X") [(str "foo", v "Y")], "loc"⟩

/-- §2.5 "External(?Z["foo"^^xs:string->f("a"^^rif:local ?P)] loc) is an instantiation
of (?X ?Y; ?X["foo"^^xs:string->?Y]; loc) by the substitution ?X/?Z ?Y/f("a"^^rif:local ?P)." -/
theorem schema_instantiation_example :
    Instantiates (.frame (v "Z") [(str "foo", .pos (loc "f") [loc "a", v "P"])]) "loc" schemaXY :=
  ⟨rfl, [v "Z", .pos (loc "f") [loc "a", v "P"]], rfl, rfl⟩

/-- §2.5 the example schema is well-formed. -/
theorem schemaXY_wf : schemaXY.WF := by
  refine ⟨rfl, by decide, ?_⟩
  intro x; simp [schemaXY, Term.allVars, Term.allVarsP, v, str]

/-- §2.5 "schemas like (?X ?Y; ?X["foo"^^xs:string->?Y]; loc) and (?Y ?X; ...), which
differ only in the order of their variables, cannot be in the same coherent set." -/
theorem schemas_order_incoherent :
    ¬ CoherentSchemas (fun σ => σ = schemaXY ∨ σ = schemaYX) := by
  intro h
  have hx : Instantiates (A := StdAlph) (.frame (v "a") [(str "foo", v "b")]) "loc" schemaXY :=
    ⟨rfl, [v "a", v "b"], rfl, rfl⟩
  have hy : Instantiates (A := StdAlph) (.frame (v "a") [(str "foo", v "b")]) "loc" schemaYX :=
    ⟨rfl, [v "b", v "a"], rfl, rfl⟩
  have e := h _ _ _ _ (Or.inl rfl) (Or.inr rfl) hx hy
  obtain ⟨_, _, _, h4⟩ := e
  simp [schemaXY, schemaYX, Term.subst, Term.bind, Term.bindP, Term.lookupSub, v, str,
    List.find?, List.zip, List.zipWith] at h4

/-- §2.8 document-directive order: Example 4's directives (Prefix, Prefix, Import,
Module, Module) are in the mandated order. -/
theorem ex4_directive_order :
    directivesOrderOK (A := StdAlph)
      [.prefix "u" "http://example.org/universityontology#",
       .prefix "pred" "http://www.w3.org/2007/rif-builtin-predicate#",
       .import none "http://example.org/universityontology" none,
       .module none (.pos (loc "univ") [int "1"]) "http://example.org/university#1",
       .module none (.pos (loc "univ") [int "2"]) "http://example.org/university#2"] = true := by
  decide

/-- §2.8 a Base directive before a Dialect directive is not allowed, nor are two
Base directives. -/
theorem directive_order_rejects :
    directivesOrderOK (A := StdAlph) [.base "http://a/", .dialect "BLD"] = false ∧
    directivesOrderOK (A := StdAlph) [.base "http://a/", .base "http://b/"] = false := by
  decide

/-- §2.8 prefix names: `ex` is alphanumeric, `1ex` and `e-x` are not. -/
theorem prefix_names : isAlphanumericName "ex" = true ∧ isAlphanumericName "1ex" = false ∧
    isAlphanumericName "e-x" = false := by decide

end Examples

/-! ### Example 2 (Signatures, well-formed terms and formulas) -/

namespace Example2

/-- Signature names used in Example 2, plus the reserved ones. -/
inductive SN where
  | individual | atomic | formula | infConn | conn2 | conn1 | eq | isa | sub | frame
  | aggregate | remote | list | openlist
  | mysig | mysig2 | mysig3 | mysig4 | h2 | hh1 | p2
  deriving DecidableEq

/-- Only `atomic < formula` (and nothing else) in this example. -/
def lt : SN → SN → Prop := fun a b => a = .atomic ∧ b = .formula

def names : SigNames SN where
  lt := lt
  lt_irrefl := by intro a h; cases h with | intro h1 h2 => subst h1; cases h2
  lt_trans := by intro a b c h1 h2; cases h1 with | intro _ hb => cases h2 with | intro hb' _ => subst hb; cases hb'
  atomic := .atomic
  formula := .formula
  infConn := .infConn
  conn2 := .conn2
  conn1 := .conn1
  eq := .eq
  isa := .isa
  sub := .sub
  frame := .frame
  aggregate := .aggregate
  remote := .remote
  list := .list
  openlist := .openlist

open SN in
/-- The arrow expressions of each signature name in Example 2. -/
def arrowsOf : SN → Arrow SN String → Prop
  | .mysig => fun e => e = .pos [individual] individual ∨ e = .pos [individual, individual] individual ∨
      e = .pos [individual, individual, individual] individual
  | .mysig2 => fun e => e = .pos [individual, individual] individual ∨
      e = .pos [individual, individual, individual] individual
  | .mysig3 => fun e => e = .pos [individual] atomic ∨ e = .pos [atomic, individual] individual ∨
      e = .pos [individual, individual, individual] individual
  | .mysig4 => fun e => e = .pos [individual] atomic ∨ e = .pos [atomic, individual] atomic ∨
      e = .pos [individual, individual, individual] individual
  | .h2 => fun e => e = .pos [individual, individual] atomic
  | .hh1 => fun e => e = .pos [h2] p2
  | .p2 => fun e => e = .pos [individual, individual] atomic
  | .infConn => fun e => ∃ n, e = .pos (List.replicate n formula) formula
  | .conn2 => fun e => e = .pos [formula, formula] formula
  | .conn1 => fun e => e = .pos [formula] formula
  | _ => fun _ => False

/-- Sg: one signature per name. -/
def Sg : Signature SN String → Prop := fun s => s.arrows = arrowsOf s.name

theorem hasArrow_iff (η : SN) (e : Arrow SN String) : HasArrow Sg η e ↔ arrowsOf η e := by
  constructor
  · rintro ⟨s, hs, rfl, he⟩; unfold Sg at hs; rw [hs] at he; exact he
  · intro h; exact ⟨⟨η, arrowsOf η⟩, rfl, rfl, h⟩

/-- Symbols of Example 2 as rif:local constants. -/
def c (s : String) : Term StdAlph := RS.loc s

/-- Signature assignment: which constant has which signature (the variant `p` with
`mysig`, `q` used for `mysig2`, `r` for `mysig3`, `r4` for `mysig4`). -/
def constSig (k : RConst) (η : SN) : Prop :=
  (k.lit ∈ ["a", "b", "c", "John", "Mary", "NewYork", "Boston"] ∧ η = .individual) ∨
  (k.lit = "p" ∧ η = .mysig) ∨ (k.lit = "q" ∧ η = .mysig2) ∨ (k.lit = "r" ∧ η = .mysig3) ∨
  (k.lit = "r4" ∧ η = .mysig4) ∨ (k.lit ∈ ["flight", "parent"] ∧ η = .h2) ∨
  (k.lit = "closure" ∧ η = .hh1)

def G : SigCtx StdAlph SN where
  SN := names
  Sg := Sg
  varSig := fun _ => .individual
  constSig := constSig
  symSig := fun _ _ => False
  aggrSig := fun _ _ => False
  newSig := fun k _ _ => nomatch k
  iriOf := fun _ => none
  E := fun _ => False

theorem cs (s : String) (η : SN) (h : constSig ⟨s, "http://www.w3.org/2007/rif#local"⟩ η) :
    HasSig G (c s) η := HasSig.const _ _ h

theorem le_refl' (a : SN) : G.SN.le a a := Or.inl rfl

/-- shorthand: one argument below one signature -/
theorem sb1 {t : Term StdAlph} {γ : SN} (h : HasSig G t γ) : SigsBelow G [t] [γ] :=
  .cons _ _ _ _ _ h (le_refl' _) .nil

theorem sb2 {t u : Term StdAlph} {γ δ : SN} (h : HasSig G t γ) (h' : HasSig G u δ) :
    SigsBelow G [t, u] [γ, δ] :=
  .cons _ _ _ _ _ h (le_refl' _) (sb1 h')

theorem indiv (s : String) (h : s ∈ ["a", "b", "c", "John", "Mary", "NewYork", "Boston"]) :
    HasSig G (c s) .individual := cs _ _ (Or.inl ⟨h, rfl⟩)

/-- "If p has the (polymorphic) signature mysig{...} and a, b, c each has the signature
individual{ } then p(p(a) p(a b c)) is a well-formed term with signature individual{ }." -/
theorem p_wf : HasSig G (.pos (c "p") [.pos (c "p") [c "a"], .pos (c "p") [c "a", c "b", c "c"]]) .individual := by
  have ha := indiv "a" (by decide)
  have hb := indiv "b" (by decide)
  have hc := indiv "c" (by decide)
  have hp : HasSig G (c "p") .mysig := cs _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h1 : HasSig G (.pos (c "p") [c "a"]) .individual :=
    HasSig.pos _ _ .mysig .individual [.individual] hp ((hasArrow_iff _ _).2 (by simp [arrowsOf])) (sb1 ha)
  have h3 : HasSig G (.pos (c "p") [c "a", c "b", c "c"]) .individual :=
    HasSig.pos _ _ .mysig .individual [.individual, .individual, .individual] hp
      ((hasArrow_iff _ _).2 (by simp [arrowsOf])) (.cons _ _ _ _ _ ha (le_refl' _) (sb2 hb hc))
  exact HasSig.pos _ _ .mysig .individual [.individual, .individual] hp
    ((hasArrow_iff _ _).2 (by simp [arrowsOf])) (sb2 h1 h3)

/-- "If instead p had the signature mysig2{...} then p(p(a) p(a b c)) would not be a
well-formed term since then p(a) would not be well-formed": with `q` carrying
`mysig2`, `q(a)` has no signature at all. -/
theorem q_a_not_wf : ∀ σ, ¬ HasSig G (.pos (c "q") [c "a"]) σ := by
  intro σ h
  cases h with
  | pos _ _ η _ σs hq harr hargs =>
    cases hq with
    | const _ _ hk =>
      have hη : η = .mysig2 := by
        change constSig _ _ at hk
        unfold constSig at hk
        rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact h | exact absurd h (by decide)
      subst hη
      have := (hasArrow_iff _ _).1 harr
      simp only [arrowsOf] at this
      rcases this with h | h <;> (cases h; cases hargs with | cons _ _ _ _ _ _ _ r => cases r)

/-- "flight and parent have signature h2{(individual individual)⇒atomic}; and closure
has signature hh1{(h2)⇒p2} ... Then ... closure(flight)(NewYork Boston) ... would be
well-formed formulas": it is a well-formed atomic formula. -/
theorem closure_flight_atomic :
    WFAtomic G (.pos (.pos (c "closure") [c "flight"]) [c "NewYork", c "Boston"]) := by
  have hNY := indiv "NewYork" (by decide)
  have hB := indiv "Boston" (by decide)
  have hfl : HasSig G (c "flight") .h2 :=
    cs _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))))))
  have hcl : HasSig G (c "closure") .hh1 :=
    cs _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  have hcf : HasSig G (.pos (c "closure") [c "flight"]) .p2 :=
    HasSig.pos _ _ .hh1 .p2 [.h2] hcl ((hasArrow_iff _ _).2 (by simp [arrowsOf])) (sb1 hfl)
  exact ⟨.atomic, HasSig.pos _ _ .p2 .atomic [.individual, .individual] hcf
    ((hasArrow_iff _ _).2 (by simp [arrowsOf])) (sb2 hNY hB), le_refl' _⟩

end Example2

/-! ### Observation: error-producing constraints `:- ψ` are not well-formed formula terms

§2.8 lists "Constraint: If ψ is a well-formed formula term then so is :- ψ", but the
formula-term clause demands "if S is :- then n must be equal 2", and the fixed
signature 2-connective has only `(formula formula) ⇒ formula`. -/

/-- In any signature context, `:-(ψ)` (the constraint) violates the arity requirement
that §2.8 places on the reserved connective `:-`, so it has no signature. -/
theorem constraint_not_wf {N : Type} (G : SigCtx StdAlph N) (ψ : Term StdAlph) (σ : N) :
    ¬ HasSig G (Term.Constraint ψ) σ := by
  intro h
  cases h with
  | fml _ _ _ _ _ _ _ _ hres =>
    have := (hres rfl).2
    simp [LogSym.arityOK] at this

end Owl2Verify.SemWeb.Full.RifFldSwc.Fld
