import Owl2Verify.SemWeb.Full.N3.Abstract

/-!
# Notation3 Semantics (W3C N3 CG): basic interpretations, entailment, log semantics

Sections "Base Semantics", "Ground graphs", "Graphs with variables", "Basic entailment", "Log
Semantics", "Constraints for log:implies", "Log entailment" of the Notation3 Semantics report.

Modelling notes:
* An interpretation has a domain type `Δ`; the report's "the images of Q_I are syntactic
  elements (graph terms), but they can (and most likely will) also be elements of the domain"
  is modelled by a function `gt : Term → Δ` (graph terms as domain elements, injective), and
  "(I(x1), ..., I(xn))" for lists by `lst : List Δ → Δ`.  Requiring every graph term to have an
  image in `Δ` is a simplification (the report only says they most likely will).
* `D_I` is total on IRIs (`DR`) and partial on literals (`DL`); `Q_I` and the term evaluation
  are partial (`Option`), as the report allows ("Q_I is allowed to be the empty mapping").
* Log satisfaction refers to log satisfaction of graphs that are values of terms (images of
  `Q_I`, or values of variables), which are not syntactically smaller; the report gives no
  well-founded order (Observation 8).  `logSatN` is defined by recursion on a fuel argument;
  `LogSat` uses the nesting depth of the graph as fuel, and at fuel 0 only the basic conditions
  are checked.
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.N3

/-- The term is a graph term. -/
def Term.isGraph : Term → Bool
  | .graph .. => true
  | _ => false

/-- The graph of a graph term (the empty graph for other terms). -/
def Term.toGraph : Term → Graph
  | .graph U E F => ⟨U, E, F⟩
  | _ => ⟨[], [], []⟩

/-- "A basic interpretation I is defined by: a set Δ_I (domain), a mapping D_I (denotation)
from R ∪ L to Δ_I, such that its restriction to R is a total mapping, a mapping Q_I from ground
graph terms to ground graph terms, such that for any graph term <G> if Q_I(<G>)=<H> ⇒ H ≃ G ...
for two graph terms <G1> and <G2>: G1 ≃ G2 ⇒ Q_I(G1)=Q_I(G2) ..., A subset EXT_I (extension)
of Δ_I^3." -/
structure BasicInterp where
  Δ : Type
  DR : String → Δ
  DL : Literal → Option Δ
  Q : Term → Option Term
  Q_dom : ∀ t h, Q t = some h → t.isGraph = true ∧ t.ground = true ∧ h.isGraph = true ∧ h.ground = true
  Q_iso : ∀ t h, Q t = some h → TermIso h t
  Q_resp : ∀ t1 t2, TermIso t1 t2 → Q t1 = Q t2
  ext : Δ → Δ → Δ → Prop
  lst : List Δ → Δ
  gt : Term → Δ
  gt_inj : ∀ a b, gt a = gt b → a = b

/-- The interpretation exists (so the definitions below are not vacuous): one domain element,
`Q_I` the empty mapping, everything in the extension. -/
def trivialInterp : BasicInterp where
  Δ := Option Term
  DR := fun _ => none
  DL := fun _ => some none
  Q := fun _ => none
  Q_dom := by intro t h e; cases e
  Q_iso := by intro t h e; cases e
  Q_resp := by intro _ _ _; rfl
  ext := fun _ _ _ => True
  lst := fun _ => none
  gt := some
  gt_inj := by intro a b h; cases h; rfl

/-- "IEXT can be derived from EXT_I; formally: IEXT(p) = {(s,o) | (s,p,o) ∈ EXT_I}". -/
def BasicInterp.IEXT (I : BasicInterp) (p : I.Δ) : I.Δ → I.Δ → Prop := fun s o => I.ext s p o

namespace BasicInterp

variable (I : BasicInterp)

mutual
/-- "Ground graphs": `I(x) = D_I(x)` for IRIs and literals, `(I(x1), ..., I(xn))` for a list if
all `I(xi)` are defined, `Q_I(x)` for a ground graph term. -/
def evalG : Term → Option I.Δ
  | .iri i => some (I.DR i)
  | .lit l => I.DL l
  | .var _ => none
  | .list xs => (evalGL xs).map I.lst
  | .graph U E F => (I.Q (.graph U E F)).map I.gt
def evalGL : List Term → Option (List I.Δ)
  | [] => some []
  | x :: xs => match evalG x, evalGL xs with
    | some d, some ds => some (d :: ds)
    | _, _ => none
end

/-- "I(x)=true if x=(s, p, o) is a ground triple and (I(s), I(p), I(o)) ∈ EXT_I, otherwise
I(x)=false". -/
def tripleTrueG (t : Triple) : Prop :=
  ∃ a b c, I.evalG t.1 = some a ∧ I.evalG t.2.1 = some b ∧ I.evalG t.2.2 = some c ∧ I.ext a b c

/-- "I(x)=false if x=F is a set of ground triples and I(t)=false for some triple t ∈ F,
otherwise I(x)=true"; "I(F) if x=(∅, ∅, F) is a ground graph". -/
def groundGraphTrue (G : Graph) : Prop := ∀ t ∈ G.F, I.tripleTrueG t

/-- "The definition implies that the empty graph is always true". -/
theorem empty_graph_true : I.groundGraphTrue ⟨[], [], []⟩ := by
  intro t ht; cases ht

/-- "... and that the empty list is always mapped to itself" (to the empty tuple). -/
theorem empty_list : I.evalG (.list []) = some (I.lst []) := by
  simp [evalG, evalGL]

/-! ## Assignments -/

/-- Partial assignments of variables to (domain element, ground term) pairs. -/
abbrev Asg := Var → Option (I.Δ × Term)

/-- "a mapping A from V1 to Δ_I × T_G such that A(v)=(A1(v),A2(v)) and I(A2(v))=A1(v) an
assignment for V1". -/
def IsAsg (V1 : List Var) (A : I.Asg) : Prop :=
  (∀ v, (A v).isSome = true ↔ v ∈ V1) ∧
  ∀ v d t, A v = some (d, t) → t.ground = true ∧ I.evalG t = some d

/-- The empty assignment. -/
def emptyAsg : I.Asg := fun _ => none

/-- "Note that given an interpretation I and two assignments A for a set V1, and B for a set V2
of variables, the combination A•B is again an assignment for V1 ∪ V2." -/
theorem comb_isAsg (V1 V2 : List Var) (A B : I.Asg) (hA : I.IsAsg V1 A) (hB : I.IsAsg V2 B) :
    I.IsAsg (V1 ++ V2) (comb A B) := by
  constructor
  · intro v
    unfold comb
    cases hb : B v with
    | some p =>
        have := (hB.1 v).mp (by simp [hb])
        simp [this]
    | none =>
        have h2 : v ∉ V2 := fun h => by have := (hB.1 v).mpr h; simp [hb] at this
        simp only [List.mem_append, h2, or_false]
        exact hA.1 v
  · intro v d t h
    unfold comb at h
    cases hb : B v with
    | some p =>
        rw [hb] at h
        simp only [Option.some.injEq] at h
        exact hB.2 v d t (by rw [hb, h])
    | none =>
        rw [hb] at h
        exact hA.2 v d t (by simpa using h)

/-- The `A2` component, used for total application. -/
def asgTerm (A : I.Asg) : Var → Option Term := fun v => (A v).map Prod.snd

mutual
/-- "For a closed graph G=(U,E,F), a basic interpretation I and an assignment A on the set of
variables U ∪ E, we define I[A](x) as: A1(x) if x ∈ dom(A) and x is a direct constituent of G,
(I[A](x1) ... I[A](xn)) if x is a list, Q_I(A2^t(x)) if x is a graph term, I(x) otherwise." -/
def evalA (A : I.Asg) : Term → Option I.Δ
  | .var v => (A v).map Prod.fst
  | .list xs => (evalAL A xs).map I.lst
  | .graph U E F => (I.Q (Term.totalApp (I.asgTerm A) (.graph U E F))).map I.gt
  | t => I.evalG t
def evalAL (A : I.Asg) : List Term → Option (List I.Δ)
  | [] => some []
  | x :: xs => match evalA A x, evalAL A xs with
    | some d, some ds => some (d :: ds)
    | _, _ => none
end

/-- `I[A](t)` for a triple. -/
def tripleTrueA (A : I.Asg) (t : Triple) : Prop :=
  ∃ a b c, I.evalA A t.1 = some a ∧ I.evalA A t.2.1 = some b ∧ I.evalA A t.2.2 = some c ∧ I.ext a b c

/-- `I[A](F) = true`. -/
def triplesTrueA (A : I.Asg) (F : List Triple) : Prop := ∀ t ∈ F, I.tripleTrueA A t

/-- "We say that G is true under the interpretation I and the assignment A if I[A] ⊨ G. That
is, for each assignment A1 for the variables in U there exists an assignment B1 for the
variables in E such that I[A•A1•B1](F)=true." -/
def satUnder (A : I.Asg) (G : Graph) : Prop :=
  ∀ A1, I.IsAsg G.U A1 → ∃ B1, I.IsAsg G.E B1 ∧ I.triplesTrueA (comb (comb A A1) B1) G.F

/-- "For a closed graph G=(U, E, F) and a basic interpretation I, we say I(G)=true or
interpretation I satisfies G, if for all assignments A for U ... there exist an assignment B for
E ... such that I[A•B](F)=true"; free variables are handled "as universally quantified", so a
graph that is not closed is satisfied if it is true under every assignment of its free
variables. -/
def Sat (G : Graph) : Prop := ∀ A0, I.IsAsg G.FV A0 → I.satUnder A0 G

end BasicInterp

/-- "G b-entails H, noted G ⊨ H, if and only if every interpretation I that satisfies G also
satisfies H". -/
def BEntails (G H : Graph) : Prop := ∀ I : BasicInterp, I.Sat G → I.Sat H

/-! ## Log semantics -/

/-- "The set of logical predicates LP contains the predicate log:implies." -/
def LP : List Term := [logImplies]

/-- "We call a graph G=(U, E, F) log-free, if p ∉ LP for all triples (s,p,o) ∈ F". -/
def Graph.logFree (G : Graph) : Prop := ∀ t ∈ G.F, t.2.1 ∉ LP

namespace BasicInterp

variable (I : BasicInterp)

/-- "Constraints for log:implies": with `S` the log satisfaction of a graph,
`I[A•B] ⊨log (s, log:implies, o)` if
"I[A•B](s)=<G1> and I[A•B](o)=<G2> are graph terms and I[A•B] ⊨log G2 holds if I[A•B] ⊨log G1,
or I[A•B](s)=<G1> is a graph term and I[A•B](o)=I(false) and I[A•B] ⊭log G1, or I[A•B](s) is not
a graph term or I[A•B](o) is neither a graph term nor I(false)." -/
def impliesHolds (S : Term → Prop) (A : I.Asg) (s o : Term) : Prop :=
  (∃ G1 G2, I.evalA A s = some (I.gt G1) ∧ G1.isGraph = true ∧
     I.evalA A o = some (I.gt G2) ∧ G2.isGraph = true ∧ (S G1 → S G2)) ∨
  (∃ G1, I.evalA A s = some (I.gt G1) ∧ G1.isGraph = true ∧
     I.evalA A o ≠ none ∧ I.evalA A o = I.evalG litFalse ∧ ¬ S G1) ∨
  ((¬ ∃ G1, I.evalA A s = some (I.gt G1) ∧ G1.isGraph = true) ∨
   ((¬ ∃ G2, I.evalA A o = some (I.gt G2) ∧ G2.isGraph = true) ∧ I.evalA A o ≠ I.evalG litFalse))

/-- "G is true under log-interpretation or I log satisfies G (I ⊨log G) if for each assignment A
for U there exists an assignment B for E such that: I[A•B](F)=true, and for all triples (s,p,o)
∈ F with p ∈ LP, I[A•B] ⊨log (s,p,o)", with an outer assignment `A0` for free variables and
fuel `n` (see the module note). -/
def logSatN : Nat → I.Asg → Graph → Prop
  | 0, A0, G => I.satUnder A0 G
  | n + 1, A0, G =>
      ∀ A1, I.IsAsg G.U A1 → ∃ B1, I.IsAsg G.E B1 ∧
        I.triplesTrueA (comb (comb A0 A1) B1) G.F ∧
        ∀ t ∈ G.F, t.2.1 = logImplies →
          I.impliesHolds (fun g => logSatN n (comb (comb A0 A1) B1) g.toGraph)
            (comb (comb A0 A1) B1) t.1 t.2.2

end BasicInterp

mutual
/-- Nesting depth of graph terms. -/
def Term.depth : Term → Nat
  | .list xs => Term.depthL xs
  | .graph _ _ F => Term.depthF F + 1
  | _ => 0
def Term.depthL : List Term → Nat
  | [] => 0
  | x :: xs => max x.depth (Term.depthL xs)
def Term.depthF : List Triple → Nat
  | [] => 0
  | (s, p, o) :: ts => max (max s.depth p.depth) (max o.depth (Term.depthF ts))
end

/-- Fuel for log satisfaction: one more than the nesting depth of graph terms. -/
def Graph.depth (G : Graph) : Nat := Term.depthF G.F + 1

/-- "For the definitions below, we assume that the set of literals L contains the two boolean
literals true and false. The literal true stands for the graph term <∅, ∅, ∅>." -/
def BasicInterp.TrueIsEmpty (I : BasicInterp) : Prop :=
  I.DL ⟨"true", xsdBoolean, none⟩ = some (I.gt (.graph [] [] []))

/-- `I ⊨log G` (free variables universally, as for basic satisfaction). -/
def BasicInterp.LogSat (I : BasicInterp) (G : Graph) : Prop :=
  ∀ A0, I.IsAsg G.FV A0 → I.logSatN G.depth A0 G

/-- "G log-entails H, written as G ⊨log H, if and only if every interpretation I that log
satisfies G (I ⊨log G) also log satisfies H". -/
def LogEntails (G H : Graph) : Prop :=
  ∀ I : BasicInterp, I.TrueIsEmpty → I.LogSat G → I.LogSat H

/-! ## Stated facts -/

/-- "Note that if there are no logical predicates used in a graph, then the log-interpretation
coincides with the basic interpretation": for a log-free graph, log satisfaction (at any fuel)
is basic satisfaction. -/
theorem logSatN_logFree (I : BasicInterp) (G : Graph) (hG : G.logFree) :
    ∀ n A0, I.logSatN n A0 G ↔ I.satUnder A0 G
  | 0, _ => Iff.rfl
  | n + 1, A0 => by
      simp only [BasicInterp.logSatN, BasicInterp.satUnder]
      constructor
      · intro h A1 hA1
        obtain ⟨B1, hB1, hT, _⟩ := h A1 hA1
        exact ⟨B1, hB1, hT⟩
      · intro h A1 hA1
        obtain ⟨B1, hB1, hT⟩ := h A1 hA1
        refine ⟨B1, hB1, hT, ?_⟩
        intro t ht hp
        exact absurd (by simp [LP, hp]) (hG t ht)

/-- "All log-free graphs which are true under the basic interpretation are thus also true under
log-interpretation." -/
theorem logSat_iff_sat_of_logFree (I : BasicInterp) (G : Graph) (hG : G.logFree) :
    I.LogSat G ↔ I.Sat G := by
  unfold BasicInterp.LogSat BasicInterp.Sat
  constructor
  · intro h A0 hA0; exact (logSatN_logFree I G hG _ A0).mp (h A0 hA0)
  · intro h A0 hA0; exact (logSatN_logFree I G hG _ A0).mpr (h A0 hA0)

/-! ## Lemmas for the examples -/

namespace BasicInterp

variable (I : BasicInterp)

theorem isAsg_nil {A : I.Asg} (h : I.IsAsg [] A) : ∀ v, A v = none := by
  intro v
  have := h.1 v
  cases hv : A v with
  | none => rfl
  | some p => rw [hv] at this; simp at this

theorem emptyAsg_isAsg : I.IsAsg [] I.emptyAsg :=
  ⟨by intro v; simp [emptyAsg], by intro v d t h; cases h⟩

/-- A one-variable assignment to an IRI. -/
def asg1 (x : Var) (i : String) : I.Asg := fun v => if v = x then some (I.DR i, .iri i) else none

theorem asg1_isAsg (x : Var) (i : String) : I.IsAsg [x] (I.asg1 x i) := by
  constructor
  · intro v; by_cases h : v = x <;> simp [asg1, h]
  · intro v d t h
    by_cases hv : v = x
    · simp [asg1, hv] at h; obtain ⟨rfl, rfl⟩ := h; simp [Term.ground, evalG]
    · simp [asg1, hv] at h

theorem comb_none_left {α β : Type} (M N : α → Option β) (h : ∀ v, M v = none) : comb M N = N := by
  funext v; unfold comb; cases N v <;> simp [h]

theorem comb_none_right {α β : Type} (M N : α → Option β) (h : ∀ v, N v = none) : comb M N = M := by
  funext v; unfold comb; simp [h]

theorem evalA_iri (A : I.Asg) (i : String) : I.evalA A (.iri i) = some (I.DR i) := by
  simp [evalA, evalG]

theorem evalA_var (A : I.Asg) (v : Var) : I.evalA A (.var v) = (A v).map Prod.fst := by
  simp [evalA]

theorem asgTerm_empty : I.asgTerm I.emptyAsg = fun _ => none := by
  funext v; simp [asgTerm, emptyAsg]

theorem asgTerm_asg1 (x : Var) (i : String) :
    I.asgTerm (I.asg1 x i) = fun v => if v = x then some (.iri i) else none := by
  funext v; by_cases h : v = x <;> simp [asgTerm, asg1, h]

end BasicInterp

/-! ## The report's examples of basic entailment -/

namespace BasicInterp

variable (I : BasicInterp)

theorem eq_empty_of_isAsg_nil {A : I.Asg} (h : I.IsAsg [] A) : A = I.emptyAsg := by
  funext v; rw [I.isAsg_nil h v]; rfl

theorem comb_empty_left (A : I.Asg) : comb I.emptyAsg A = A := by
  funext v; unfold comb; cases A v <;> rfl

theorem comb_empty_right (A : I.Asg) : comb A I.emptyAsg = A := by
  funext v; rfl

/-- For a closed graph, satisfaction is satisfaction under the empty outer assignment. -/
theorem sat_closed (G : Graph) (h : G.FV = []) : I.Sat G ↔ I.satUnder I.emptyAsg G := by
  unfold Sat
  rw [h]
  constructor
  · intro hs; exact hs _ I.emptyAsg_isAsg
  · intro hs A0 hA0; rw [I.eq_empty_of_isAsg_nil hA0]; exact hs

end BasicInterp

/-- `:socrates :knows :plato.` b-entails `:socrates :knows _:x.` -/
theorem bentails_ex1 :
    BEntails ⟨[], [], [(ex "socrates", ex "knows", ex "plato")]⟩
             ⟨[], ["x"], [(ex "socrates", ex "knows", .var "x")]⟩ := by
  intro I hG
  rw [I.sat_closed _ (by decide)] at hG
  rw [I.sat_closed _ (by decide)]
  intro A1 hA1
  have eA1 : A1 = I.emptyAsg := I.eq_empty_of_isAsg_nil hA1
  subst eA1
  obtain ⟨B, hB, hT⟩ := hG I.emptyAsg I.emptyAsg_isAsg
  have eB : B = I.emptyAsg := I.eq_empty_of_isAsg_nil hB
  subst eB
  obtain ⟨a, b, c, ha, hb, hc, hext⟩ := hT (ex "socrates", ex "knows", ex "plato") (by simp)
  refine ⟨I.asg1 "x" (exNS ++ "plato"), I.asg1_isAsg _ _, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [ex, BasicInterp.evalA_iri] at ha hb hc
  refine ⟨a, b, c, ?_, ?_, ?_, hext⟩
  · simpa [ex, BasicInterp.evalA_iri] using ha
  · simpa [ex, BasicInterp.evalA_iri] using hb
  · simp [BasicInterp.evalA_var, comb, BasicInterp.asg1, BasicInterp.emptyAsg, hc]

/-- `?x :knows :plato.` b-entails `:socrates :knows :plato.` -/
theorem bentails_ex2 :
    BEntails ⟨["x"], [], [(.var "x", ex "knows", ex "plato")]⟩
             ⟨[], [], [(ex "socrates", ex "knows", ex "plato")]⟩ := by
  intro I hG
  rw [I.sat_closed _ (by decide)] at hG
  rw [I.sat_closed _ (by decide)]
  intro A1 hA1
  have eA1 : A1 = I.emptyAsg := I.eq_empty_of_isAsg_nil hA1
  subst eA1
  obtain ⟨B, hB, hT⟩ := hG (I.asg1 "x" (exNS ++ "socrates")) (I.asg1_isAsg _ _)
  have eB : B = I.emptyAsg := I.eq_empty_of_isAsg_nil hB
  subst eB
  obtain ⟨a, b, c, ha, hb, hc, hext⟩ := hT (.var "x", ex "knows", ex "plato") (by simp)
  refine ⟨I.emptyAsg, I.emptyAsg_isAsg, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [BasicInterp.comb_empty_left, BasicInterp.comb_empty_right, BasicInterp.evalA_var,
    BasicInterp.asg1, ite_true, Option.map_some, Option.some.injEq] at ha
  refine ⟨a, b, c, ?_, ?_, ?_, hext⟩
  · simp [ex, BasicInterp.evalA_iri, ← ha]
  · simpa [ex, BasicInterp.evalA_iri] using hb
  · simpa [ex, BasicInterp.evalA_iri] using hc

/-- `:socrates :says {:socrates a :Mortal}.` b-entails `@forSome :x. :x :says { :x a :Mortal}.`,
i.e. `({},{x},{(x, :says, <{},{},{(x, rdf:type, :Mortal)}>)})`. -/
theorem bentails_ex4 :
    BEntails ⟨[], [], [(ex "socrates", ex "says", .graph [] [] [(ex "socrates", rdfType, ex "Mortal")])]⟩
             ⟨[], ["x"], [(.var "x", ex "says", .graph [] [] [(.var "x", rdfType, ex "Mortal")])]⟩ := by
  intro I hG
  rw [I.sat_closed _ (by decide)] at hG
  rw [I.sat_closed _ (by decide)]
  intro A1 hA1
  have eA1 : A1 = I.emptyAsg := I.eq_empty_of_isAsg_nil hA1
  subst eA1
  obtain ⟨B, hB, hT⟩ := hG I.emptyAsg I.emptyAsg_isAsg
  have eB : B = I.emptyAsg := I.eq_empty_of_isAsg_nil hB
  subst eB
  obtain ⟨a, b, c, ha, hb, hc, hext⟩ :=
    hT (ex "socrates", ex "says", .graph [] [] [(ex "socrates", rdfType, ex "Mortal")]) (by simp)
  refine ⟨I.asg1 "x" (exNS ++ "socrates"), I.asg1_isAsg _ _, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [BasicInterp.comb_empty_left, BasicInterp.comb_empty_right] at ha hb hc ⊢
  refine ⟨a, b, c, ?_, ?_, ?_, hext⟩
  · simpa [ex, BasicInterp.evalA_var, BasicInterp.asg1, BasicInterp.evalA_iri] using ha
  · simpa [ex, BasicInterp.evalA_iri] using hb
  · simp only [BasicInterp.evalA, BasicInterp.asgTerm_asg1] at hc ⊢
    rw [BasicInterp.asgTerm_empty] at hc
    have : Term.totalApp (fun v => if v = "x" then some (Term.iri (exNS ++ "socrates")) else none)
        (.graph [] [] [(.var "x", rdfType, ex "Mortal")]) =
        Term.totalApp (fun _ => none) (.graph [] [] [(ex "socrates", rdfType, ex "Mortal")]) := by
      decide
    rw [this]; exact hc

/-- `{?x a :Human} => {?x a :Mortal}.` b-entails `{:socrates a :Human} => {:socrates a
:Mortal}.` -/
theorem bentails_ex3 :
    BEntails ⟨["x"], [], [(.graph [] [] [(.var "x", rdfType, ex "Human")], logImplies,
                           .graph [] [] [(.var "x", rdfType, ex "Mortal")])]⟩
             ⟨[], [], [(.graph [] [] [(ex "socrates", rdfType, ex "Human")], logImplies,
                        .graph [] [] [(ex "socrates", rdfType, ex "Mortal")])]⟩ := by
  intro I hG
  rw [I.sat_closed _ (by decide)] at hG
  rw [I.sat_closed _ (by decide)]
  intro A1 hA1
  have eA1 : A1 = I.emptyAsg := I.eq_empty_of_isAsg_nil hA1
  subst eA1
  obtain ⟨B, hB, hT⟩ := hG (I.asg1 "x" (exNS ++ "socrates")) (I.asg1_isAsg _ _)
  have eB : B = I.emptyAsg := I.eq_empty_of_isAsg_nil hB
  subst eB
  obtain ⟨a, b, c, ha, hb, hc, hext⟩ :=
    hT (.graph [] [] [(.var "x", rdfType, ex "Human")], logImplies,
        .graph [] [] [(.var "x", rdfType, ex "Mortal")]) (by simp)
  refine ⟨I.emptyAsg, I.emptyAsg_isAsg, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [BasicInterp.comb_empty_left, BasicInterp.comb_empty_right] at ha hb hc ⊢
  have k1 : Term.totalApp (fun v => if v = "x" then some (Term.iri (exNS ++ "socrates")) else none)
        (.graph [] [] [(.var "x", rdfType, ex "Human")]) =
        Term.totalApp (fun _ => none) (.graph [] [] [(ex "socrates", rdfType, ex "Human")]) := by decide
  have k2 : Term.totalApp (fun v => if v = "x" then some (Term.iri (exNS ++ "socrates")) else none)
        (.graph [] [] [(.var "x", rdfType, ex "Mortal")]) =
        Term.totalApp (fun _ => none) (.graph [] [] [(ex "socrates", rdfType, ex "Mortal")]) := by decide
  refine ⟨a, b, c, ?_, ?_, ?_, hext⟩
  · simp only [BasicInterp.evalA, BasicInterp.asgTerm_asg1, BasicInterp.asgTerm_empty] at ha ⊢
    rw [k1] at ha; exact ha
  · simpa [logImplies, BasicInterp.evalA_iri] using hb
  · simp only [BasicInterp.evalA, BasicInterp.asgTerm_asg1, BasicInterp.asgTerm_empty] at hc ⊢
    rw [k2] at hc; exact hc

end Owl2Verify.SemWeb.Full.N3
