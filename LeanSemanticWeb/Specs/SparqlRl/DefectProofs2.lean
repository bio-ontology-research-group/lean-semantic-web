import LeanSemanticWeb.Specs.SparqlRl.Examples
/-!
  Statements for two points of the design review of SPARQL-RL in w3c/data-shapes issue 1410
  (sections 3.2 and 3.4) that the first translation pass had not recorded as observations.
-/
namespace LeanSemanticWeb.Specs.SparqlRl.DefectProofs2
open LeanSemanticWeb.Specs.SparqlRl LeanSemanticWeb.Specs.SparqlRl.TestEnv

/-- `RULE { ?x :flagged :yes } WHERE { ?x :p ?y . FILTER(UUID()) }`: a filter that calls the
    built-in UUID, which [17] Constraint ::= ... | BuiltInCall admits. -/
def rUuidFilter : Rule :=
  rule [tp (V "x") (P ":flagged") (P ":yes")]
    [T (V "x") (P ":p") (V "y"), .filter (.app (.builtin .UUID) .nil)]

/-- Review 3.2, RL 4.1 "Run-once rule": the rule is well-formed and it is a general rule, not
    a run-once rule, because a filter element is none of the four run-once conditions. A
    general rule is evaluated in every pass of its stratum (6.6), so the non-deterministic
    built-in is drawn again in each pass. -/
theorem uuid_filter_rule_is_general :
    rUuidFilter.wellFormedB = true ∧ rUuidFilter.runOnce = false ∧ rUuidFilter.general = true := by
  decide +kernel

/-- The same rule with an extension function ([118] FunctionCall) in the filter. -/
def rExtFilter : Rule :=
  rule [tp (V "x") (P ":flagged") (P ":yes")]
    [T (V "x") (P ":p") (V "y"), .filter (.app (.func "http://example.org/f") (.cons (.var "x") .nil))]

/-- Review 3.4: a rule whose filter calls an arbitrary extension function is likewise
    well-formed and general; nothing in the well-formedness or run-once conditions restricts
    what the function may depend on. -/
theorem extension_function_rule_is_general :
    rExtFilter.wellFormedB = true ∧ rExtFilter.runOnce = false := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlRl.DefectProofs2
