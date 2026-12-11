import Owl2Verify.SemWeb.Full.RifBldCore.Examples

/-!
# RIF-BLD §5: the syntactic transformations named in the conformance section

"For instance, disjunctions in rule premises can be eliminated through a standard
transformation, such as replacing p :- Or(q r) with a pair of rules p :- q, p :- r. Terms with
named arguments can be reduced to positional terms by ordering the arguments by their names and
incorporating the ordered argument names into the predicate name. For instance, p(bb->1 aa->2)
can be represented as p_aa_bb(2 1)." (RIF-BLD §5, after the RIF-BLD specific clauses.)

The first is proved sound for the §3.4 truth valuation; the second is given as a function with
the document's example checked (it is a change of signature, so only its effect on syntax is
stated).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace Transform

variable {P : DTB} {Lg : Lang} {K : Partition P}

/-- Disjunction elimination, `Forall ?V (p :- Or(q r))` ↦ `Forall ?V (p :- q)`,
`Forall ?V (p :- r)`: the two have the same truth value in every semantic structure. -/
theorem or_elimination (I : SemStruct P Lg K) (ν : Var → I.D) (vs : List Var) (p q r : Expr) :
    I.TVal ν (.forall vs (.implies p (.or [q, r]))) ↔
      I.TVal ν (.group [.forall vs (.implies p q), .forall vs (.implies p r)]) := by
  simp only [SemStruct.TVal, SemStruct.TValAll, SemStruct.TValAny, and_true]
  constructor
  · intro h
    refine ⟨fun ν' h1 h2 => ?_, fun ν' h1 h2 => ?_⟩
    · rcases h ν' h1 h2 with h | h
      · exact Or.inl h
      · exact Or.inr (fun hq => h (Or.inl hq))
    · rcases h ν' h1 h2 with h | h
      · exact Or.inl h
      · exact Or.inr (fun hr => h (Or.inr (Or.inl hr)))
  · rintro ⟨hq, hr⟩ ν' h1 h2
    rcases hq ν' h1 h2 with h | h
    · exact Or.inl h
    · rcases hr ν' h1 h2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (fun hor => by
          rcases hor with hq' | hr' | hf
          · exact h hq'
          · exact h' hr'
          · exact hf)

/-- Insert into a list of (name, value) pairs sorted by name. -/
def insertByName (x : ArgName × Expr) : List (ArgName × Expr) → List (ArgName × Expr)
  | [] => [x]
  | y :: ys => if decide (x.1 < y.1) || x.1 == y.1 then x :: y :: ys else y :: insertByName x ys

/-- Sort named arguments by name (insertion sort). -/
def sortByName : List (ArgName × Expr) → List (ArgName × Expr)
  | [] => []
  | x :: xs => insertByName x (sortByName xs)

/-- "ordering the arguments by their names and incorporating the ordered argument names into the
predicate name": `p(bb->1 aa->2)` ↦ `p_aa_bb(2 1)` (top level of an atom). -/
def namedToPositional : Expr → Expr
  | .named f ns vs =>
      let s := sortByName (ns.zip vs)
      .pos ⟨f.lex ++ String.join (s.map fun p => "_" ++ p.1), f.sym⟩ (s.map (·.2))
  | e => e

/-- The document's example: `p(bb->1 aa->2)` is represented as `p_aa_bb(2 1)`. -/
example :
    Expr.beq (namedToPositional (.named (iriC "p") ["bb", "aa"] [Expr.int "1", Expr.int "2"]))
      (.pos (iriC "p_aa_bb") [Expr.int "2", Expr.int "1"]) = true := by decide

end Transform
end Owl2Verify.SemWeb.Full.RifBldCore
