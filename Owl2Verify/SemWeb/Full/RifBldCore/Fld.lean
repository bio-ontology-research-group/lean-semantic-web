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


/-! ### 6.2 to 6.4: the specialisation statements; RIF-FLD's side is an argument

RIF-FLD is another specification and is not transcribed.  What §6.2, §6.3 and §6.4 say about
the relation of BLD to it is stated as a predicate on the FLD notion (an argument): the FLD
semantic framework's entailment, its XML mapping χ[fld] and its general conformance.  The BLD
side of each statement is translated in the rows of §3, §4.3 and §5. -/

/-- §6.2 "Truth values. The set TV of truth values in RIF-BLD consists of two values, t and f".
"Semantic multi-structures. ... a semantic multi-structure has the form (Î[ren], {I}), i.e. ...
has only one semantic structure": a `MultiStruct` is a renaming and a single structure. -/
theorem tv_two_values (v : TV) : v = .t ∨ v = .f := by cases v <;> simp

theorem multistructure_single {P : DTB} {Lg : Lang} {K : Partition P} (M : MultiStruct P Lg K) :
    ∃ ren I, M = ⟨ren, I⟩ := ⟨M.ren, M.I, rfl⟩

/-- §6.2 "Logical entailment. ... For RIF-BLD, this set [of intended semantic structures] is
defined as the set of all models": the entailment of the FLD framework (`fldEntails`, for the
set of all models) is the BLD entailment, on every pair of formulas. -/
def FldEntailmentIsBLD (P : DTB) (Lg : Lang) (K : Partition P)
    (fldEntails : AnyFormula → AnyFormula → Prop) : Prop :=
  ∀ φ ψ, fldEntails φ ψ ↔ RifBldCore.Entails P Lg K φ ψ

/-- §6.3 "When restricted to well-formed RIF-BLD formulas, χ[fld] coincides with the BLD-to-XML
mapping χ[bld]." `chiFld` is FLD's mapping (an argument). -/
def FldXmlCoincides (r : Reading) (L : Lang) (chiFld : Bool → Expr → XNode) : Prop :=
  ∀ pred φ, wfFormula r L φ = true → chiFld pred φ = chi pred φ

/-- §6.4 "the general definition of conformance in RIF-FLD yields the notion of conformant
BLD[T,E] producers and consumers": FLD's consumer and producer conformance (arguments) instantiate
to those of §5 for the BLD[T,E] formulas. -/
def FldConformanceIsBLD {Lp : Type} (r : Reading) (Lg : Lang) (T : String → Prop) (E : List Schema)
    (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop)
    (fldConsumer : (AnyFormula → Lp) → Prop) (fldProducer : (Lp → AnyFormula) → Prop) : Prop :=
  (∀ μ, fldConsumer μ ↔ ConformantConsumer (IsBLDTEAny r Lg T E) entB entL μ) ∧
  (∀ ν, fldProducer ν ↔ ConformantProducer (IsBLDTEAny r Lg T E) entB entL ν)

/-- §6.4 "BLD further requires strictness, i.e., that ... T are precisely the datatypes/symbol
spaces and E are the external schemas specified in [RIF-DTB]". -/
def StrictTE (P : DTB) (dtbSchemas : List Schema) (T : String → Prop) (E : List Schema) : Prop :=
  (∀ s, T s ↔ (P.required s ∨ s = rifIri ∨ s = rifLocal)) ∧ E = dtbSchemas

/-- A strict BLD producer is a conformant BLD[T,E] producer for the DTB sets (`StrictProducer`). -/
theorem strict_producer_is_conformant {Lp : Type} (r : Reading) (Lg : Lang) (P : DTB)
    (dtbSchemas : List Schema) (entB : AnyFormula → AnyFormula → Prop) (entL : Lp → Lp → Prop)
    (ν : Lp → AnyFormula) :
    StrictProducer r Lg P dtbSchemas entB entL ν ↔
      ConformantProducer (IsBLDTEAny r Lg (fun s => P.required s ∨ s = rifIri ∨ s = rifLocal)
        dtbSchemas) entB entL ν := Iff.rfl

/-! ### Core §3 and §4: the relation to RIF-PRD; PRD's side is an argument -/

/-- Core §3 "RIF-Core is a syntactic subset of RIF-PRD": every well-formed Core formula is a
formula of PRD (`prdFormula`, an argument). -/
def CoreSubsetOfPrd (r : Reading) (L : Lang) (prdFormula : Expr → Prop) : Prop :=
  ∀ φ, Core.wfCore r L φ = true → prdFormula φ

/-- Core §4 "the semantics of RIF-Core is also identical to the semantics of RIF-PRD for that
subset": PRD's entailment (`prdEntails`, an argument) agrees with the Core (= BLD) entailment on
well-formed Core formulas.  The earlier audit's findings RIF-1 and RIF-2 say that PRD's
operational semantics does not satisfy this (see the observations). -/
def CoreSemanticsIsPrd (r : Reading) (L : Lang) (P : DTB) (K : Partition P)
    (prdEntails : Expr → Expr → Prop) : Prop :=
  ∀ φ ψ, Core.wfCore r L φ = true → Core.wfCore r L ψ = true →
    (prdEntails φ ψ ↔ Core.Entails P L K (.form φ) (.form ψ))

end Fld
end Owl2Verify.SemWeb.Full.RifBldCore
