import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation5
/-!
  SPARQL 1.1 Query Language, sections 18.2.1, 19.2 and 19.6: additions.

  * 19.2: the fuel of `unescapeCodepoints` does not limit the result: every fuel that is at least the
    length of the input gives the same output (`unescapeCodepoints_fuel`);
  * 19.6: blank node labels are scoped to the request string (`ScopedBnode`);
  * 18.2.1: the table of in-scope variables, checked form by form on the abstract syntax.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-- 19.2: any fuel at least as large as the input gives the same result, so the choice
    "fuel = length" in `Recogniser` is exact: the escapes are replaced everywhere in the text. -/
theorem unescapeCodepoints_fuel (n m : Nat) (l : List Char) (hn : l.length ≤ n)
    (hm : l.length ≤ m) : unescapeCodepoints n l = unescapeCodepoints m l := by
  induction n, l using unescapeCodepoints.induct generalizing m with
  | case1 n => cases m <;> simp [unescapeCodepoints]
  | case2 s hs =>
    have : s = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    exact absurd this hs
  | case3 n a b c d r h ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [unescapeCodepoints, h, ite_true]
      congr 1; exact ih m (by simp at hn; omega) (by simp at hm; omega)
  | case4 n a b c d r h ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [unescapeCodepoints, if_neg h]
      congr 1; exact ih m (by simp at hn ⊢; omega) (by simp at hm ⊢; omega)
  | case5 n a b c d e f g h' r h ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [unescapeCodepoints, h, ite_true]
      congr 1; exact ih m (by simp at hn; omega) (by simp at hm; omega)
  | case6 n a b c d e f g h' r h ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [unescapeCodepoints, if_neg h]
      congr 1; exact ih m (by simp at hn ⊢; omega) (by simp at hm ⊢; omega)
  | case7 n c r h1 h2 ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [unescapeCodepoints]
      congr 1; exact ih m (by simp at hn; omega) (by simp at hm; omega)

/-- 19.2 as used by the recogniser: the text is processed with fuel its length, and so with any
    larger fuel. -/
theorem unescapeCodepoints_length_fuel (n : Nat) (l : List Char) (h : l.length ≤ n) :
    unescapeCodepoints n l = unescapeCodepoints l.length l :=
  unescapeCodepoints_fuel n l.length l h (Nat.le_refl _)

/-! ## 19.6 Blank node labels are scoped to the request string -/

/-- 19.6: "Blank node labels are scoped to the SPARQL Request String in which they occur. Different
    uses of the same blank node label in a request string refer to the same blank node. Fresh blank
    nodes are generated for each request; blank nodes can not be referenced by label across
    requests."  The blank node denoted by a label is determined by the request (here its number)
    and the label. -/
structure ScopedBnode where
  request : Nat
  label : String
  deriving DecidableEq, Repr

/-- The same label in the same request is the same blank node; the same label in different requests,
    and different labels, are different blank nodes. -/
theorem scopedBnode_eq (r r' : Nat) (l l' : String) :
    ScopedBnode.mk r l = ScopedBnode.mk r' l' ↔ r = r' ∧ l = l' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem scopedBnode_across_requests (r r' : Nat) (l : String) (h : r ≠ r') :
    ScopedBnode.mk r l ≠ ScopedBnode.mk r' l := fun e => h ((scopedBnode_eq r r' l l).1 e).1

namespace Gaps
open Validation5
open Validation2

/-! ## 18.2.1 In-scope variables, one check per row of the table -/

def scopeOf (g : GroupGraphPattern) : List String := (ggpInfo 100 g).scope
def sameSet (a b : List String) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def abc : TriplesBlock := tb (vt "a") "b" (vt "c")

/-- Basic Graph Pattern: "v occurs in the BGP". -/
example : sameSet (scopeOf (ggp (some spo))) ["s", "p", "o"] = true := by decide +kernel
/-- Group: in-scope in one or more of P1, P2, ... -/
example : sameSet (scopeOf (ggp (some spo) [item (.optional (.mk (ggp (some abc))))])) ["s", "p", "o", "a", "b", "c"] = true := by
  decide +kernel
/-- OPTIONAL { P }: v is in-scope in P. -/
example : sameSet (scopeOf (ggp none [item (.optional (.mk (ggp (some abc))))])) ["a", "b", "c"] = true := by decide +kernel
/-- MINUS: "use of a variable ... in MINUS does not cause a variable to be in-scope". -/
example : sameSet (scopeOf (ggp (some spo) [item (.minus (.mk (ggp (some abc))))])) ["s", "p", "o"] = true := by decide +kernel
/-- FILTER: the same. -/
example : sameSet (scopeOf (ggp (some spo) [item (.filter (.mk (.bracketted (.mk (oneE "z")))))])) ["s", "p", "o"] = true := by
  decide +kernel
/-- GRAPH term { P }: v is term or v is in-scope in P. -/
example : sameSet (scopeOf (ggp none [item (.graph (.mk (.var (v1 "g")) (ggp (some abc))))])) ["g", "a", "b", "c"] = true := by
  decide +kernel
example : sameSet (scopeOf (ggp none [item (.graph (.mk (.iri (iriRef "http://g/")) (ggp (some abc))))])) ["a", "b", "c"] = true := by
  decide +kernel
/-- SERVICE term { P }: the same. -/
example : sameSet (scopeOf (ggp none [item (.service (.mk false (.var (v1 "g")) (ggp (some abc))))])) ["g", "a", "b", "c"] = true := by
  decide +kernel
/-- { P1 } UNION { P2 }: in-scope in P1 or in P2. -/
example : sameSet (scopeOf (ggp none [item (.groupOrUnion (.mk (ggp (some abc)) [ggp (some spo)]))]))
    ["a", "b", "c", "s", "p", "o"] = true := by decide +kernel
/-- BIND (expr AS v): v is in-scope. -/
example : sameSet (scopeOf (ggp (some spo) [bindItem (oneE "o") "x"])) ["s", "p", "o", "x"] = true := by decide +kernel
/-- VALUES varlist { values }: v is in-scope if v is in varlist. -/
example : sameSet (scopeOf (ggp none [item (.inlineData ⟨valuesFull 2 2⟩)])) ["0", "1"] = true := by decide +kernel
/-- SELECT .. v .. { P }: v is in-scope; SELECT (expr AS v): v is in-scope; variables not selected
    are not in scope outside the subquery. -/
example : sameSet (ssInfo 100 ⟨selVars ["s"], whereC (ggp (some spo)), noMods, ⟨none⟩⟩).scope ["s"] = true := by
  decide +kernel
example : sameSet (ssInfo 100 ⟨selAs (oneE "o") "z", whereC (ggp (some spo)), noMods, ⟨none⟩⟩).scope ["z"] = true := by
  decide +kernel
/-- SELECT * { P }: v is in-scope in P. -/
example : sameSet (ssInfo 100 ⟨selStar, whereC (ggp (some spo)), noMods, ⟨none⟩⟩).scope ["s", "p", "o"] = true := by
  decide +kernel

end Gaps
end Owl2Verify.SemWeb.Full.SparqlExpressions
