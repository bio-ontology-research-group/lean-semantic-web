import Owl2Verify.SemWeb.Full.RifBldCore.Examples

/-!
# RIF-BLD (Second Edition)
## Part 5: RIF-BLD as a specialization of RIF-FLD (Section 6), the parts with formal content

RIF-FLD itself is not transcribed (another specification). What Section 6 states in its own
words is recorded here: the signature set of §6.1 item 3 (as data with the arrow-expression
families as decidable predicates), the assignment of signatures to constants and variables,
the excluded symbols, and a check that the §6.1 signature discipline and the §2.5 context
discipline differ on one formula (see `contexts_vs_signatures`).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace Fld

/-- §6.1 item 2: "The alphabet of the RIF-BLD presentation syntax is the alphabet of RIF-FLD with
the symbols Dialect, Neg, and Naf excluded." -/
def excludedSymbols : List String := ["Dialect", "Neg", "Naf"]

/-- §6.1 item 3: the signatures of RIF-BLD: `individual{ }`, `atomic{ }`, `list`, `openlist`,
`f`, `p`, and those of `=`, `->`, `#`, `##`. -/
inductive Sig where
  | individual
  | atomic
  | list
  | openlist
  | f
  | p
  | equal
  | frame
  | member
  | subclass
  deriving DecidableEq, Repr

/-- An arrow expression `(s1 ... sn) ⇒ r` (positional, `names = none`) or
`(s1->σ1 ... sk->σk) ⇒ r` (named, `names = some [s1, ..., sk]`). -/
structure Arrow where
  args : List Sig
  names : Option (List ArgName)
  res : Sig
  deriving Repr

/-- All argument signatures are `individual`. -/
def allInd (l : List Sig) : Bool := l.all (· == .individual)

/-- §6.1 item 3, the arrow expressions of each signature:
* `individual{ }`, `atomic{ }`: none;
* `list`: "() ⇒ individual, (individual) ⇒ individual, (individual individual) ⇒ individual, ...";
* `openlist`: "(individual individual) ⇒ individual, (individual individual individual) ⇒
  individual, ...";
* `f`: positional "() ⇒ individual, (individual) ⇒ individual, ..." plus named
  "(s1->individual ... sk->individual) ⇒ individual, for all k>0 and all s1, ..., sk ∈ ArgNames",
  "the argument names s1, ..., sk must be pairwise distinct";
* `p`: likewise with result `atomic`;
* "={(individual individual) ⇒ atomic}", "->{(individual individual individual) ⇒ atomic}",
  "#{(individual individual) ⇒ atomic}", "##{(individual individual) ⇒ atomic}". -/
def hasArrow : Sig → Arrow → Bool
  | .individual, _ => false
  | .atomic, _ => false
  | .list, a => a.names.isNone && allInd a.args && a.res == .individual
  | .openlist, a => a.names.isNone && a.args.length ≥ 2 && allInd a.args && a.res == .individual
  | .f, a => allInd a.args && a.res == .individual &&
      (match a.names with
        | none => true
        | some ns => ns.length == a.args.length && !ns.isEmpty && distinct ns)
  | .p, a => allInd a.args && a.res == .atomic &&
      (match a.names with
        | none => true
        | some ns => ns.length == a.args.length && !ns.isEmpty && distinct ns)
  | .equal, a => a.names.isNone && a.args == [.individual, .individual] && a.res == .atomic
  | .frame, a => a.names.isNone && a.args == [.individual, .individual, .individual] &&
      a.res == .atomic
  | .member, a => a.names.isNone && a.args == [.individual, .individual] && a.res == .atomic
  | .subclass, a => a.names.isNone && a.args == [.individual, .individual] && a.res == .atomic

/-- §6.1 item 3.4: "Every symbol in Const has exactly one signature: individual, f, or p." The
signature of a §2.5 context (plain and external symbols share `f`, resp. `p`). -/
def sigOfCtx : Ctx → Sig
  | .individual => .individual
  | .plainFunc => .f
  | .extFunc => .f
  | .plainPred => .p
  | .extPred => .p

/-- §6.1 item 3.7: "All variables are associated with signature individual". -/
def sigOfVar (_ : Var) : Sig := .individual

/-- §6.1 item 3.5: "The constant symbols that correspond to RIF datatypes ... all have the
signature individual in RIF-BLD" — holds for every partition (`Partition.dt_individual`). -/
theorem datatype_constants_individual {P : DTB} (K : Partition P) (c : Const) (h : P.isDT c.sym) :
    sigOfCtx (K.kind c) = .individual := by
  rw [K.dt_individual c h]; rfl

/-- §6.1 item 3, the signature discipline of BLD-as-FLD for constants: "each symbol is associated
with a unique signature" (contexts merged as in `sigOfCtx`), together with the External rule of
item 4 ("A term, t, may appear as an external term ... if and only if t is an instantiation of an
externally defined schema"). -/
def fldWellSigned (L : Lang) (φ : Expr) : Bool :=
  (let os := occ true φ
   os.all fun a => os.all fun b => a.1 != b.1 || sigOfCtx a.2 == sigOfCtx b.2) &&
  externalsOK L.schemas φ

/-- Observation: §6.1 claims "the additional restrictions spelled out below ensure that the same
symbol cannot represent both an externally defined predicate or function and a regular predicate
or function", and "It thus follows that a predicate or a function symbol, s, that occurs in an
external term External(s(...)) cannot also occur as a non-external symbol". With a schema of
arity 2 for `func:numeric-add`, the group below uses `func:numeric-add` externally with two
arguments and as a plain function with three (not an instantiation of the schema). The §2.5
definition rejects it (two contexts); the §6.1 discipline accepts it. -/
theorem contexts_vs_signatures :
    let φ : Expr := .group
      [.pos (Examples.cpt "p") [.external (.pos (Examples.func "numeric-add") [.int "1", .int "2"])],
       .pos (Examples.cpt "p") [.pos (Examples.func "numeric-add") [.int "1", .int "2", .int "3"]]]
    wfFormula Reading.literal Examples.L0 φ = false ∧ fldWellSigned Examples.L0 φ = true := by
  decide

/-- §6.1 item 3 examples: `p` has `(individual individual) ⇒ atomic`; `f` has the named arrow
`(a->individual b->individual) ⇒ individual`; repeated names are excluded; `openlist` needs at
least two arguments; equality compares individuals only. -/
example : hasArrow .p ⟨[.individual, .individual], none, .atomic⟩ = true ∧
    hasArrow .f ⟨[.individual, .individual], some ["a", "b"], .individual⟩ = true ∧
    hasArrow .f ⟨[.individual, .individual], some ["a", "a"], .individual⟩ = false ∧
    hasArrow .openlist ⟨[.individual], none, .individual⟩ = false ∧
    hasArrow .equal ⟨[.individual, .atomic], none, .atomic⟩ = false := by decide

end Fld
end Owl2Verify.SemWeb.Full.RifBldCore
