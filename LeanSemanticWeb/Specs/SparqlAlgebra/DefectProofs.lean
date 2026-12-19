import LeanSemanticWeb.Specs.SparqlAlgebra.Examples
import LeanSemanticWeb.Specs.SparqlAlgebra.Translate
/-!
  Defect statements for the SPARQL algebra module (batch d3; the ShEx and SHACL entries of the
  batch are in `Shex/DefectProofs.lean` and `ShaclFull/DefectProofs.lean`).
-/
namespace LeanSemanticWeb.Specs.SparqlAlgebra.DefectProofs
open LeanSemanticWeb.Specs.SparqlAlgebra LeanSemanticWeb.Specs.SparqlAlgebra.Examples

/-- SPARQLQUERY-10 (errata-query-7), SPARQL 1.1 Query 18.5 LeftJoin: on Ω1 = {μ0},
    Ω2 = {y:1, y:2}, expr = (?y = 1), the definition (Filter of the Join, plus Diff) gives
    {y:1}, while the "written in full" expansion with its "there is" clause gives {y:1, μ0},
    so the two forms of the same operator disagree. (The second part of the entry, the printed
    BIND term, is not an algebra term and cannot be stated.) -/
theorem sparqlquery_10_leftjoin_written_in_full :
    (opLeftJoin semEx yIs1 [mu0] [μy 1, μy 2]).toOption = some [μy 1] ∧
    (opLeftJoinWrittenInFull semEx yIs1 [mu0] [μy 1, μy 2]).toOption = some [μy 1, mu0] ∧
    (opLeftJoin semEx yIs1 [mu0] [μy 1, μy 2]).toOption ≠
      (opLeftJoinWrittenInFull semEx yIs1 [mu0] [μy 1, μy 2]).toOption := by
  decide

/-- Helper of mine: the names the text of 18.5.1 gives to the AggregateJoin results by
    position, "agg1 → val1, ..., aggn → valn". -/
def positionalNames (n : Nat) : List Var := (List.range n).map fun j => Var.agg (j + 1)

/-- NSQ-14, SPARQL 1.1 Query 18.2.4.1: "Global i := 1 # Initially 1 for each query processed"
    names the aggregate allocated by "Ai := Aggregation(...); Replace R(...) with aggi; i := i+1"
    `agg_i`. When the counter starts at 1 (a fresh counter per query level, the module's
    reading), a single aggregate is named `agg1`, as the positional naming of AggregateJoin
    expects; when the counter is global and a previous level has used `agg1` (it starts at 2),
    the allocated name is `agg2` and does not match the AggregateJoin name `agg1`. Uses the
    module's `allocAgg` and my `positionalNames`. -/
theorem nsq_14_global_counter_names :
    let s : AggSpec Unit Unit := ⟨[], true, .count, false, []⟩
    [((allocAgg s).run (1, [])).1] = positionalNames 1 ∧
    [((allocAgg s).run (2, [])).1] = [Var.agg 2] ∧
    [((allocAgg s).run (2, [])).1] ≠ positionalNames 1 := by
  decide

/-- Helper of mine: `out` is a duplicate-free subsequence of `inp` containing every mapping
    of `inp` (one reading of "preserves the ordering" for Distinct). -/
def okDistinct (out inp : SolSeq) : Bool :=
  out.isSublist inp && (out.all fun μ => inp.contains μ) && (inp.all fun μ => out.contains μ) &&
  (opDistinct out == out)

/-- The second reading of Distinct: keep the last occurrence (my helper). -/
def distinctLast (Ψ : SolSeq) : SolSeq := (opDistinct Ψ.reverse).reverse

/-- NSQ-28, SPARQL 1.1 Query 18.5 Project/Distinct: "The order of Distinct(Ψ) must preserve
    any ordering given by OrderBy". After OrderBy by ?x the sequence [{y:a}, {y:b}, {y:a}] is
    projected on ?y (x is no longer there) and made distinct. Keeping the first of equal
    mappings (the module's `opDistinct`) gives [a, b], keeping the last gives [b, a]; each is
    a duplicate-free subsequence containing every mapping (my helper `okDistinct`), i.e. each
    "preserves the ordering" in one reading, and they differ. -/
theorem nsq_28_distinct_order_ambiguous :
    let ya : Mu := [(v "y", int 1)]
    let yb : Mu := [(v "y", int 2)]
    let ordered : SolSeq := [[(v "x", int 1), (v "y", int 1)], [(v "x", int 2), (v "y", int 2)],
                             [(v "x", int 3), (v "y", int 1)]]
    let proj := opProject ordered [v "y"]
    proj = [ya, yb, ya] ∧ opDistinct proj = [ya, yb] ∧ distinctLast proj = [yb, ya] ∧
    okDistinct (opDistinct proj) proj = true ∧ okDistinct (distinctLast proj) proj = true ∧
    opDistinct proj ≠ distinctLast proj := by
  decide

end LeanSemanticWeb.Specs.SparqlAlgebra.DefectProofs
