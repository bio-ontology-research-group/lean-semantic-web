/-!
# Notation3 Semantics (W3C N3 CG): abstract syntax, variables, isomorphism

Sections "Abstract syntax", "Variables" and "Isomorphisms" of the Notation3 Semantics report
(https://w3c.github.io/N3/spec/semantics, saved copy in
`semweb-audit-scratch/full/n3/src/semantics-cg.html`).  Coverage table:
`audit/semweb/coverage/n3.md`.

Modelling notes:
* Variables, IRIs and literal parts are Lean strings.  Sets (quantification sets `U`, `E`, the
  triple set `F`) are lists read as sets; graph terms need finite graphs ("a graph term <G>
  where G is a finite graph"), and every graph here is finite (simplification: the report also
  allows infinite graphs at the top level).
* A triple is `Term × Term × Term`; a graph term is the constructor `Term.graph U E F`, a graph
  is the structure `Graph`.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- "the set V of Variables". -/
abbrev Var := String

/-- "the set L of Literals": lexical form, datatype IRI, optional language tag. -/
structure Literal where
  lex : String
  dt : String
  lang : Option String
  deriving DecidableEq, Repr

/-- "Terms, Triples and Graphs": a term is an atomic term (IRI, literal, variable), "a finite
(possibly empty) list of terms", or "a graph term <G> where G is a finite graph"; the graph is
given by its quantification sets `U`, `E` and triple set `F`. -/
inductive Term where
  | iri (i : String)
  | lit (l : Literal)
  | var (v : Var)
  | list (xs : List Term)
  | graph (U E : List Var) (F : List (Term × Term × Term))
  deriving Repr, Inhabited

/-- "A triple is made of a term called the subject ..., predicate ..., object". -/
abbrev Triple := Term × Term × Term

/-- "A graph is a tuple (U, E, F)": universally scoped variables, existentially scoped
variables, triples. -/
structure Graph where
  U : List Var
  E : List Var
  F : List Triple
  deriving Repr, Inhabited

/-- The graph term `<G>` of a graph. -/
def Graph.term (G : Graph) : Term := .graph G.U G.E G.F

/-! ## Decidable equality of terms -/

mutual
def Term.beq : Term → Term → Bool
  | .iri a, .iri b => a == b
  | .lit a, .lit b => a == b
  | .var a, .var b => a == b
  | .list xs, .list ys => Term.beqL xs ys
  | .graph U E F, .graph U' E' F' => U == U' && E == E' && Term.beqF F F'
  | _, _ => false
def Term.beqL : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => Term.beq x y && Term.beqL xs ys
  | _, _ => false
def Term.beqF : List Triple → List Triple → Bool
  | [], [] => true
  | (a, b, c) :: xs, (a', b', c') :: ys =>
      Term.beq a a' && Term.beq b b' && Term.beq c c' && Term.beqF xs ys
  | _, _ => false
end

mutual
theorem Term.eq_of_beq : ∀ (a b : Term), Term.beq a b = true → a = b
  | .iri a, b, h => by cases b <;> simp_all [Term.beq]
  | .lit a, b, h => by cases b <;> simp_all [Term.beq]
  | .var a, b, h => by cases b <;> simp_all [Term.beq]
  | .list xs, b, h => by
      cases b with
      | list ys => rw [Term.eqL_of_beqL xs ys (by simpa [Term.beq] using h)]
      | _ => simp [Term.beq] at h
  | .graph U E F, b, h => by
      cases b with
      | graph U' E' F' =>
          simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          rw [h1, h2, Term.eqF_of_beqF F F' h3]
      | _ => simp [Term.beq] at h
theorem Term.eqL_of_beqL : ∀ (xs ys : List Term), Term.beqL xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.beqL] at h
  | _ :: _, [], h => by simp [Term.beqL] at h
  | x :: xs, y :: ys, h => by
      simp only [Term.beqL, Bool.and_eq_true] at h
      rw [Term.eq_of_beq x y h.1, Term.eqL_of_beqL xs ys h.2]
theorem Term.eqF_of_beqF : ∀ (xs ys : List Triple), Term.beqF xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.beqF] at h
  | _ :: _, [], h => by simp [Term.beqF] at h
  | (a, b, c) :: xs, (a', b', c') :: ys, h => by
      simp only [Term.beqF, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [Term.eq_of_beq a a' h1, Term.eq_of_beq b b' h2, Term.eq_of_beq c c' h3,
        Term.eqF_of_beqF xs ys h4]
end

mutual
theorem Term.beq_refl : ∀ (a : Term), Term.beq a a = true
  | .iri a => by simp [Term.beq]
  | .lit a => by simp [Term.beq]
  | .var a => by simp [Term.beq]
  | .list xs => by simp only [Term.beq]; exact Term.beqL_refl xs
  | .graph U E F => by simp only [Term.beq, beq_self_eq_true, Bool.true_and]; exact Term.beqF_refl F
theorem Term.beqL_refl : ∀ (xs : List Term), Term.beqL xs xs = true
  | [] => rfl
  | x :: xs => by simp only [Term.beqL, Bool.and_eq_true]; exact ⟨Term.beq_refl x, Term.beqL_refl xs⟩
theorem Term.beqF_refl : ∀ (xs : List Triple), Term.beqF xs xs = true
  | [] => rfl
  | (a, b, c) :: xs => by
      simp only [Term.beqF, Bool.and_eq_true]
      exact ⟨⟨⟨Term.beq_refl a, Term.beq_refl b⟩, Term.beq_refl c⟩, Term.beqF_refl xs⟩
end

instance : DecidableEq Term := fun a b =>
  if h : Term.beq a b = true then isTrue (Term.eq_of_beq a b h)
  else isFalse (fun e => h (e ▸ Term.beq_refl a))

instance : DecidableEq Graph := fun a b =>
  if h : a.U = b.U ∧ a.E = b.E ∧ a.F = b.F then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl, rfl⟩))

/-! ## Vocabulary used in the examples -/

def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def logNS : String := "http://www.w3.org/2000/10/swap/log#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"
def exNS : String := "http://example.org/"

def rdfType : Term := .iri (rdfNS ++ "type")
def logImplies : Term := .iri (logNS ++ "implies")
def logImpliedBy : Term := .iri (logNS ++ "impliedBy")
def owlSameAs : Term := .iri (owlNS ++ "sameAs")
/-- `:name` in the examples: an IRI in the `http://example.org/` namespace. -/
def ex (n : String) : Term := .iri (exNS ++ n)
def xsdBoolean : String := xsdNS ++ "boolean"
def xsdString : String := xsdNS ++ "string"
def xsdInteger : String := xsdNS ++ "integer"
def xsdDecimal : String := xsdNS ++ "decimal"
def xsdDouble : String := xsdNS ++ "double"
def rdfLangString : String := rdfNS ++ "langString"
/-- The boolean literals `true` and `false` ("Log Semantics": "the set of literals L contains
the two boolean literals true and false"). -/
def litTrue : Term := .lit ⟨"true", xsdBoolean, none⟩
def litFalse : Term := .lit ⟨"false", xsdBoolean, none⟩

/-! ## "Abstract syntax": the six translation examples -/

def absEx1 : Graph := ⟨[], ["x"], [(ex "socrates", ex "knows", .var "x")]⟩
def absEx2 : Graph :=
  ⟨["x"], [], [(.graph [] [] [(.var "x", rdfType, ex "Human")], logImplies,
                .graph [] [] [(.var "x", rdfType, ex "Mortal")])]⟩
def absEx3 : Graph :=
  ⟨[], [], [(ex "socrates", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")])]⟩
def absEx4 : Graph :=
  ⟨[], ["y"], [(ex "socrates", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")]),
               (.var "y", ex "knows", ex "socrates")]⟩
def absEx5 : Graph :=
  ⟨["x"], [], [(.graph [] [] [(.var "x", rdfType, ex "Human")], logImplies,
                .graph [] ["y"] [(.var "x", ex "hasMother", .var "y")])]⟩
def absEx6 : Graph :=
  ⟨["x"], ["y"], [(.var "y", ex "says", .graph [] [] [(.var "x", rdfType, ex "Mortal")])]⟩

/-- "A graph G=(U, E, F) is finite if the sets U, E and F are finite": always the case here. -/
def Graph.Finite (_ : Graph) : Prop := True

/-! ## "Variables": direct constituents and constituents -/

mutual
/-- Direct constituents of a term: for a list, its elements and their direct constituents;
"Variables, IRIs, literals and graph terms do not have direct constituents." -/
def Term.dc : Term → List Term
  | .list xs => Term.dcOccL xs
  | _ => []
/-- A term occurrence together with its direct constituents. -/
def Term.dcOccL : List Term → List Term
  | [] => []
  | x :: xs => (x :: x.dc) ++ Term.dcOccL xs
end

/-- Direct constituents of a triple: "the subject, predicate or object of t, or a direct
constituent of" one of them. -/
def Triple.dc (t : Triple) : List Term :=
  (t.1 :: t.1.dc) ++ (t.2.1 :: t.2.1.dc) ++ (t.2.2 :: t.2.2.dc)

/-- `DC(G)`: "a direct constituent of a triple t ∈ F". -/
def Graph.DC (G : Graph) : List Term := G.F.flatMap Triple.dc

mutual
/-- A term occurrence with all its constituents (direct ones, and constituents of the graphs of
graph terms among them). -/
def Term.cOcc : Term → List Term
  | .list xs => .list xs :: Term.cOccL xs
  | .graph U E F => .graph U E F :: Term.cOccF F
  | t => [t]
def Term.cOccL : List Term → List Term
  | [] => []
  | x :: xs => x.cOcc ++ Term.cOccL xs
def Term.cOccF : List Triple → List Term
  | [] => []
  | (s, p, o) :: ts => s.cOcc ++ p.cOcc ++ o.cOcc ++ Term.cOccF ts
end

/-- `C(G)`: "a direct constituent of G1, or a constituent of graph G2, where the graph term
<G2> is a direct constituent of G1". -/
def Graph.C (G : Graph) : List Term := Term.cOccF G.F

/-! ## Free variables -/

mutual
/-- `FV(x)` of a term: ∅ for IRIs and literals, {x} for a variable, the union over a list's
elements, and `FV(F) \ (U ∪ E)` for a graph term `<U,E,F>`. -/
def Term.fv : Term → List Var
  | .iri _ => []
  | .lit _ => []
  | .var v => [v]
  | .list xs => Term.fvL xs
  | .graph U E F => (Term.fvF F).filter fun v => !(U.contains v || E.contains v)
def Term.fvL : List Term → List Var
  | [] => []
  | x :: xs => x.fv ++ Term.fvL xs
/-- `FV(x)` of a set of triples: the union of `FV(s) ∪ FV(p) ∪ FV(o)`. -/
def Term.fvF : List Triple → List Var
  | [] => []
  | (s, p, o) :: ts => s.fv ++ p.fv ++ o.fv ++ Term.fvF ts
end

/-- `FV` of a triple. -/
def Triple.fv (t : Triple) : List Var := t.1.fv ++ t.2.1.fv ++ t.2.2.fv

/-- Variables among the constituents of a graph: `V ∩ C(G)`. -/
def Graph.varsC (G : Graph) : List Var :=
  (G.C.filterMap fun t => match t with | .var v => some v | _ => none).eraseDups

/-- "v is free in G iff v ∉ U ∪ E and there exists x ∈ DC(G) such that v ∈ FV(x)". -/
def Graph.freeIn (G : Graph) (v : Var) : Bool :=
  !(G.U.contains v || G.E.contains v) && G.DC.any fun x => x.fv.contains v

/-- `FV(G)`: the variables of `C(G)` that are free in `G`. -/
def Graph.FV (G : Graph) : List Var := G.varsC.filter G.freeIn

/-- "Otherwise we call v scoped in G". -/
def Graph.scoped (G : Graph) (v : Var) : Bool := G.varsC.contains v && !G.freeIn v

/-- "A graph G=(U,E,F) is closed if all variables v ∈ C(G) ∩ V are scoped in G". -/
def Graph.closed (G : Graph) : Bool := G.varsC.all G.scoped

mutual
/-- "A term is ground if it is either an IRI, a Literal, a list of ground terms or the empty
list, a graph term <G> if G is closed." -/
def Term.ground : Term → Bool
  | .iri _ => true
  | .lit _ => true
  | .var _ => false
  | .list xs => Term.groundL xs
  | .graph U E F => (Graph.closed ⟨U, E, F⟩)
def Term.groundL : List Term → Bool
  | [] => true
  | x :: xs => x.ground && Term.groundL xs
end

/-- "A triple is ground if all of its direct constituents are ground." -/
def Triple.ground (t : Triple) : Bool := t.dc.all Term.ground

/-- "A graph G=(U,E,F) is ground if E=U=∅ and all triples in F are ground." -/
def Graph.ground (G : Graph) : Bool := G.U.isEmpty && G.E.isEmpty && G.F.all Triple.ground

/-- "an RDF graph is a graph that does not contain graph terms nor lists, does not have
literals as subjects or predicates, does not have variables as predicates, and for which U=∅". -/
def Graph.isRdf (G : Graph) : Bool :=
  G.U.isEmpty && G.F.all fun (s, p, o) =>
    (match s with | .iri _ | .var _ => true | _ => false) &&
    (match p with | .iri _ => true | _ => false) &&
    (match o with | .iri _ | .var _ | .lit _ => true | _ => false)

/-- Normalisation: "G^N = (U ∩ FV(F), E ∩ FV(F), F)". -/
def Graph.normalise (G : Graph) : Graph :=
  ⟨G.U.filter fun v => (Term.fvF G.F).contains v, G.E.filter fun v => (Term.fvF G.F).contains v, G.F⟩

/-! ### Checks: the report's examples for this section -/

/-- Example (point 3): direct constituents are `:socrates`, `:says` and the graph term;
constituents add `x`, `rdf:type`, `:Mortal`. -/
theorem dc_c_example3 :
    absEx3.DC = [ex "socrates", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")]] ∧
    (∀ t ∈ [.var "x", rdfType, ex "Mortal"], t ∈ absEx3.C) ∧ (.var "x") ∉ absEx3.DC := by
  decide

/-- The three free-variable examples: all scoped; `x` free and `y` scoped; `x` scoped and `y`
free. -/
theorem fv_examples :
    (Graph.FV ⟨["x"], ["y"], [(.var "x", ex "knows", .var "y")]⟩ = []) ∧
    (Graph.FV ⟨[], ["y"], [(.var "x", ex "knows", .var "y")]⟩ = ["x"]) ∧
    (Graph.scoped ⟨[], ["y"], [(.var "x", ex "knows", .var "y")]⟩ "y" = true) ∧
    (Graph.FV ⟨[], [], [(.var "y", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")])]⟩ = ["y"]) ∧
    (Graph.scoped ⟨[], [], [(.var "y", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")])]⟩ "x" = true) := by
  decide

/-- "An abstract N3 graph which is constructed from a graph in the direct N3 syntax cannot
contain free variables": the six translations are closed; the graph term of `_:y :says { ?x
:knows :bob }` viewed in isolation has `x` free. -/
theorem examples_closed :
    [absEx1, absEx2, absEx3, absEx4, absEx5, absEx6].all Graph.closed = true ∧
    Graph.FV ⟨[], [], [(.var "x", ex "knows", ex "bob")]⟩ = ["x"] := by
  decide

/-- The normalisation examples. -/
theorem normalise_examples :
    Graph.normalise ⟨["x", "z"], ["y"], [(.var "x", ex "knows", .var "y")]⟩ =
      ⟨["x"], ["y"], [(.var "x", ex "knows", .var "y")]⟩ ∧
    Graph.normalise ⟨["x1", "x2", "x3"], ["y1", "y2", "y3"], [(ex "socrates", ex "knows", ex "plato")]⟩ =
      ⟨[], [], [(ex "socrates", ex "knows", ex "plato")]⟩ ∧
    Graph.normalise ⟨["x"], ["y"], [(.var "y", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")])]⟩ =
      ⟨[], ["y"], [(.var "y", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Mortal")])]⟩ := by
  decide

/-- Ground terms and graphs; the "RDF graph" condition holds for example 1 only. -/
theorem ground_examples :
    (ex "a").ground = true ∧ (Term.list []).ground = true ∧ (Term.var "x").ground = false ∧
    (Term.graph [] ["x"] [(.var "x", rdfType, ex "Mortal")]).ground = true ∧
    (Term.graph [] [] [(.var "x", rdfType, ex "Mortal")]).ground = false ∧
    absEx1.ground = false ∧ (⟨[], [], [(ex "a", ex "b", ex "c")]⟩ : Graph).ground = true ∧
    [absEx1, absEx2, absEx3, absEx4, absEx5, absEx6].map Graph.isRdf =
      [true, false, false, false, false, false] := by
  decide

/-- The two characterisations of free variables agree on the examples: the literal definition
via `DC(G)` and `FV(F) \ (U ∪ E)`. -/
theorem fv_two_ways :
    [absEx1, absEx2, absEx3, absEx4, absEx5, absEx6,
      ⟨[], ["y"], [(.var "x", ex "knows", .var "y")]⟩].all
      (fun G => G.FV == ((Term.fvF G.F).filter fun v => !(G.U.contains v || G.E.contains v)).eraseDups) = true := by
  decide

/-! ## "Isomorphisms": combination of mappings, total application, isomorphism -/

/-- Combination of mappings: "M•N(v) = N(v) if v ∈ dom(N), M•N(v) = M(v) if v ∉ dom(N)"
(partial maps as `Option`-valued functions). -/
def comb {α β : Type} (M N : α → Option β) : α → Option β :=
  fun v => match N v with
    | some b => some b
    | none => M v

/-- The same for total maps whose second argument has the finite domain `D`. -/
def override (M P : Var → Var) (D : List Var) : Var → Var :=
  fun v => if D.contains v then P v else M v

/-- `P` is a bijection between the finite sets `A` and `B`. -/
def BijOn (P : Var → Var) (A B : List Var) : Prop :=
  (∀ a ∈ A, P a ∈ B) ∧ (∀ a ∈ A, ∀ a' ∈ A, P a = P a' → a = a') ∧ (∀ b ∈ B, ∃ a ∈ A, P a = b)

/-- `M` is a bijection of `V`. -/
def Bijective (M : Var → Var) : Prop :=
  (∀ a b, M a = M b → a = b) ∧ (∀ b, ∃ a, M a = b)

/-- Equality of lists read as sets. -/
def SameSet (A B : List Var) : Prop := ∀ v, v ∈ A ↔ v ∈ B

mutual
/-- Isomorphism of terms under `M`: "a variable v is isomorphic under M to M(v)", "an IRI or
Literal is isomorphic to itself", lists elementwise, and "a graph term <G1> is isomorphic under
M to <G2> if for G1^N=(U1,E1,F1) and G2^N=(U2,E2,F2) there is a bijection P between U1 ∪ E1
and U2 ∪ E2 such that G1 is isomorphic to G2 under M•P".  The clause "G1 is isomorphic to G2
under M•P" is unfolded (see `GraphIsoUnder`); `M•P` need not be a bijection (Observation 9). -/
def TermIsoUnder (M : Var → Var) : Term → Term → Prop
  | .var v, .var w => w = M v
  | .iri a, .iri b => a = b
  | .lit a, .lit b => a = b
  | .list xs, .list ys => ListIsoUnder M xs ys
  | .graph U1 E1 F1, .graph U2 E2 F2 =>
      let D1 := (U1 ++ E1).filter fun v => (Term.fvF F1).contains v
      let U1n := U1.filter fun v => (Term.fvF F1).contains v
      let E1n := E1.filter fun v => (Term.fvF F1).contains v
      let U2n := U2.filter fun v => (Term.fvF F2).contains v
      let E2n := E2.filter fun v => (Term.fvF F2).contains v
      ∃ P : Var → Var, BijOn P D1 (U2n ++ E2n) ∧
        SameSet (U1n.map (override M P D1)) U2n ∧ SameSet (E1n.map (override M P D1)) E2n ∧
        ∃ F2' : List Triple, F2'.Perm F2 ∧ TriplesIsoUnder (override M P D1) F1 F2'
  | _, _ => False
/-- Lists: "m=n and ... the element l_{1,i} of l1 is isomorphic under M to ... l_{2,i}". -/
def ListIsoUnder (M : Var → Var) : List Term → List Term → Prop
  | [], [] => True
  | x :: xs, y :: ys => TermIsoUnder M x y ∧ ListIsoUnder M xs ys
  | _, _ => False
/-- Position-wise isomorphism of two triple lists (the bijection `N` of the report is the
pairing of `F1` with a permutation of `F2`). -/
def TriplesIsoUnder (M : Var → Var) : List Triple → List Triple → Prop
  | [], [] => True
  | (s, p, o) :: xs, (s', p', o') :: ys =>
      TermIsoUnder M s s' ∧ TermIsoUnder M p p' ∧ TermIsoUnder M o o' ∧ TriplesIsoUnder M xs ys
  | _, _ => False
end

/-- "a set of triples F1 is isomorphic under M to a set of triples F2 if there is a bijection N
from F1 to F2 such that ... s1, p1 and o1 are isomorphic under M to s2, p2 and o2"; sets of
triples are duplicate-free lists, so the bijection is a permutation. -/
def TripleSetIsoUnder (M : Var → Var) (F1 F2 : List Triple) : Prop :=
  ∃ F2' : List Triple, F2'.Perm F2 ∧ TriplesIsoUnder M F1 F2'

/-- "a graph G1 is isomorphic to G2 under M iff, G1^N=(U1,E1,F1) and G2^N=(U2,E2,F2) and
M(U1) = U2 and M(E1) = E2 and F1 is isomorphic to F2 under M". -/
def GraphIsoUnder (M : Var → Var) (G1 G2 : Graph) : Prop :=
  let g1 := G1.normalise
  let g2 := G2.normalise
  SameSet (g1.U.map M) g2.U ∧ SameSet (g1.E.map M) g2.E ∧ TripleSetIsoUnder M g1.F g2.F

/-- "We call a graph G1 isomorphic to a graph G2, written as G1 ≃ G2, if there exists some M
such that G1 is isomorphic to G2 under M" (M a bijection between the variables of V). -/
def Iso (G1 G2 : Graph) : Prop := ∃ M, Bijective M ∧ GraphIsoUnder M G1 G2

/-- Isomorphism of graph terms (used by the conditions on `Q_I`): the graphs are isomorphic. -/
def TermIso : Term → Term → Prop
  | .graph U1 E1 F1, .graph U2 E2 F2 => Iso ⟨U1, E1, F1⟩ ⟨U2, E2, F2⟩
  | _, _ => False

/-! ### The report's isomorphism example -/

/-- `G1 = ({}, {x}, {(x, :knows, :p), (:p, :says, <{}, {x}, {(x, rdf:type, :Genius)}>)})`. -/
def isoG1 : Graph :=
  ⟨[], ["x"], [(.var "x", ex "knows", ex "p"),
               (ex "p", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Genius")])]⟩
/-- `G2 = ({}, {y}, {(y, :knows, :p), (:p, :says, <{}, {z}, {(z, rdf:type, :Genius)}>)})`. -/
def isoG2 : Graph :=
  ⟨[], ["y"], [(.var "y", ex "knows", ex "p"),
               (ex "p", ex "says", .graph [] ["z"] [(.var "z", rdfType, ex "Genius")])]⟩
/-- `G3 = ({}, {y}, {(y, :knows, :p), (:p, :says, <{}, {x, z}, {(x, rdf:type, z)}>)})`. -/
def isoG3 : Graph :=
  ⟨[], ["y"], [(.var "y", ex "knows", ex "p"),
               (ex "p", ex "says", .graph [] ["x", "z"] [(.var "x", rdfType, .var "z")])]⟩

/-- The swap of two variables (a bijection of `V`). -/
def swapVar (a b : Var) : Var → Var := fun v => if v = a then b else if v = b then a else v

theorem swapVar_bijective (a b : Var) : Bijective (swapVar a b) := by
  constructor
  · intro u v h
    unfold swapVar at h
    by_cases hua : u = a <;> by_cases hub : u = b <;> by_cases hva : v = a <;> by_cases hvb : v = b <;>
      simp_all
  · intro w
    by_cases hwa : w = a
    · exact ⟨b, by unfold swapVar; by_cases hba : b = a <;> simp_all⟩
    · by_cases hwb : w = b
      · exact ⟨a, by unfold swapVar; simp_all⟩
      · exact ⟨w, by unfold swapVar; simp_all⟩

/-- "Then G1 is isomorphic to G2: define M = {x ↦ y}, and for the inner graph term,
P = {x ↦ z}." -/
theorem iso_G1_G2 : Iso isoG1 isoG2 := by
  refine ⟨swapVar "x" "y", swapVar_bijective _ _, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v; simp [isoG1, isoG2, Graph.normalise, Term.fvF, Term.fv]
  · intro v; simp [isoG1, isoG2, Graph.normalise, Term.fvF, Term.fv, Term.fvL, swapVar]
  · refine ⟨isoG2.F, List.Perm.refl _, ?_⟩
    simp only [isoG1, isoG2, Graph.normalise, TriplesIsoUnder, TermIsoUnder, ex, rdfType,
      and_true, true_and]
    refine ⟨by decide, fun _ => "z", ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp [Term.fvF, Term.fv]
    · intro v; simp [Term.fvF, Term.fv]
    · intro v; simp [Term.fvF, Term.fv, Term.fvL, override]
    · refine ⟨_, List.Perm.refl _, ?_⟩
      simp [TriplesIsoUnder, TermIsoUnder, override, Term.fvF, Term.fv, ex, rdfType]

/-- `Forall2`-style pairing gives, for each triple of the first list, a partner in the second. -/
theorem TriplesIsoUnder.partner (M : Var → Var) :
    ∀ (xs ys : List Triple), TriplesIsoUnder M xs ys →
      ∀ t ∈ xs, ∃ u ∈ ys, TermIsoUnder M t.1 u.1 ∧ TermIsoUnder M t.2.1 u.2.1 ∧ TermIsoUnder M t.2.2 u.2.2
  | [], _, _, t, ht => by simp at ht
  | (s, p, o) :: xs, [], h, _, _ => by simp [TriplesIsoUnder] at h
  | (s, p, o) :: xs, (s', p', o') :: ys, h, t, ht => by
      simp only [TriplesIsoUnder] at h
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨(s', p', o'), List.mem_cons_self, h.1, h.2.1, h.2.2.1⟩
      · obtain ⟨u, hu, h'⟩ := TriplesIsoUnder.partner M xs ys h.2.2.2 t ht'
        exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

/-- "On the other hand, G1 is not isomorphic to G3": the inner graph term of G1 has one
quantified variable and that of G3 two, so no bijection `P` exists. -/
theorem not_iso_G1_G3 : ¬ Iso isoG1 isoG3 := by
  rintro ⟨M, _, _, _, F3', hperm, hiso⟩
  have hmem : ((ex "p", ex "says", .graph [] ["x"] [(.var "x", rdfType, ex "Genius")]) : Triple) ∈
      isoG1.normalise.F := by simp [isoG1, Graph.normalise]
  obtain ⟨u, hu, h1, h2, h3⟩ := TriplesIsoUnder.partner M _ _ hiso _ hmem
  have hu' : u ∈ isoG3.F := (hperm.mem_iff).mp (by simpa [Graph.normalise] using hu)
  simp only [isoG3, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  rcases hu' with rfl | rfl
  · simp [ex, TermIsoUnder] at h2
  · simp only [TermIsoUnder] at h3
    obtain ⟨P, ⟨_, hinj, hsurj⟩, _⟩ := h3
    have hx := hsurj "x" (by simp [Term.fvF, Term.fv])
    have hz := hsurj "z" (by simp [Term.fvF, Term.fv])
    simp [Term.fvF, Term.fv] at hx hz
    rw [hz] at hx
    exact absurd hx (by decide)

/-! ### Total application -/

mutual
/-- Total application, capture-avoiding reading: a variable is replaced by `M(x)` when it is not
bound by any quantification set on the way from the graph the application started at
(`bound`); lists and graph terms are traversed. -/
def Term.app (M : Var → Option Term) (bound : List Var) : Term → Term
  | .var v => if bound.contains v then .var v else (M v).getD (.var v)
  | .list xs => .list (Term.appL M bound xs)
  | .graph U E F => .graph U E (Term.appF M (bound ++ U ++ E) F)
  | t => t
def Term.appL (M : Var → Option Term) (bound : List Var) : List Term → List Term
  | [] => []
  | x :: xs => x.app M bound :: Term.appL M bound xs
def Term.appF (M : Var → Option Term) (bound : List Var) : List Triple → List Triple
  | [] => []
  | (s, p, o) :: ts => (s.app M bound, p.app M bound, o.app M bound) :: Term.appF M bound ts
end

/-- "A total application M^t(G) of M is defined as M^t(G) = (U, E, {(M^t(s), M^t(p), M^t(o)) |
(s,p,o) ∈ F})" with "If x ∈ FV(G) then M^t(x) = M(x)", lists and graph terms traversed, "M^t(x)
= x else".  `x ∈ FV(G)` for an occurrence is read as "not bound in G or in a graph term on the
way" (Observation 7). -/
def Graph.totalApp (M : Var → Option Term) (G : Graph) : Graph :=
  ⟨G.U, G.E, Term.appF M (G.U ++ G.E) G.F⟩

/-- Total application of a mapping to a graph term: `M^t(<H>) = <M^t(H)>`. -/
def Term.totalApp (M : Var → Option Term) (t : Term) : Term := t.app M []

mutual
/-- The most literal reading of the total application: inside each graph term only that graph's
own quantification set protects a variable ("If x ∈ FV(G)" with `G` the graph being
processed). -/
def Term.appLit (M : Var → Option Term) (bound : List Var) : Term → Term
  | .var v => if bound.contains v then .var v else (M v).getD (.var v)
  | .list xs => .list (Term.appLitL M bound xs)
  | .graph U E F => .graph U E (Term.appLitF M (U ++ E) F)
  | t => t
def Term.appLitL (M : Var → Option Term) (bound : List Var) : List Term → List Term
  | [] => []
  | x :: xs => x.appLit M bound :: Term.appLitL M bound xs
def Term.appLitF (M : Var → Option Term) (bound : List Var) : List Triple → List Triple
  | [] => []
  | (s, p, o) :: ts => (s.appLit M bound, p.appLit M bound, o.appLit M bound) :: Term.appLitF M bound ts
end

/-- The report's example: with `M(x) = tom`, `M(y) = mary`,
`M^t(<{},{y},{(x, :hasMother, y)}>) = <{},{y},{(tom, :hasMother, y)}>`. -/
theorem totalApp_example :
    let M : Var → Option Term := fun v => if v = "x" then some (ex "tom") else if v = "y" then some (ex "mary") else none
    Term.totalApp M (.graph [] ["y"] [(.var "x", ex "hasMother", .var "y")]) =
      .graph [] ["y"] [(ex "tom", ex "hasMother", .var "y")] := by
  decide

/-- Observation 7: the two readings differ once a variable that the mapping covers is
re-quantified in an intermediate graph term: in `<{},{},{(:a, :says, <{},{x},{(:b, :c,
<{},{},{(x, :d, :e)}>)}>)}>` the innermost `x` is bound by the middle graph, yet the literal
reading replaces it. -/
theorem totalApp_readings_differ :
    let M : Var → Option Term := fun v => if v = "x" then some (ex "tom") else none
    let t : Term := .graph [] [] [(ex "a", ex "says",
      .graph [] ["x"] [(ex "b", ex "c", .graph [] [] [(.var "x", ex "d", ex "e")])])]
    Term.totalApp M t = t ∧ t.appLit M [] ≠ t := by
  decide

end Owl2Verify.SemWeb.Full.N3
