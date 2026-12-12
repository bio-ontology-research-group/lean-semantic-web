import Owl2Verify.SemWeb.Full.SparqlFederated.Examples

/-!
# SPARQL 1.1 Federated Query: further checks (completion pass, December 2026)

Statements of the Recommendation that had no check: the result description of 1.1.2, the
remark of 2.2 that the remote endpoint must itself support federated query, and the remark of
2.4 that endpoints limiting the number of results may miss solutions that a VALUES-constrained
call finds.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated
namespace Examples

/-! ## 1.1.2 Result descriptions -/

/-- The row of the 1.1.2 table: x is "Alice", y is `<http://example/a>`, z is not bound. -/
def row112 : Mapping := [("x", str "Alice"), ("y", .iri "http://example/a")]

/-- "variable x is bound to "Alice", variable y is bound to http://example/a, and variable z is
not bound to an RDF term". -/
theorem result_112 :
    row112.get "x" = some (str "Alice") ∧ row112.get "y" = some (.iri "http://example/a") ∧
      row112.get "z" = none ∧ row112.WF := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold Mapping.WF Mapping.dom row112
  decide

/-! ## 2.2 The remote endpoint must support federated query -/

/-- "This query requires the SPARQL query service at http://people.example.org/sparql to support
basic federated query": if the first endpoint cannot itself call out (nesting depth 1 in
`envOfFed`: the endpoints it would call are unavailable to it), its nested SERVICE fails, the
endpoint returns an error, and the whole query fails (no SILENT). -/
theorem ex_2_2_requires_federation :
    resErr (envOfFed (webOf web22) [] rx 1) emptyDS q22 = true := by decide

/-- With federation support at the first endpoint (depth 2 suffices) the three solutions come
back. -/
theorem ex_2_2_depth_two :
    resIs (envOfFed (webOf web22) [] rx 2) emptyDS q22
      [ [("person", ex "people15")], [("person", ex "people16")],
        [("person", ex "people17"), ("interest", .iri "http://www.w3.org/2001/sw/rdb2rdf/"),
         ("known", ex "people19")] ] = true := by decide

/-! ## 2.4 Endpoints that limit the number of results -/

/-- An endpoint holding `remoteDS24` that returns at most two solutions, in an order of its own
choosing (here: reversed).  The order of a SPARQL result is not fixed for these queries; the
order is part of the constructed example. -/
def limitedEnv : Env :=
  { svc := fun c => if c = exEP then
        some (fun p => (eval (mkEnv []) remoteDS24 remoteDS24.dflt p).map fun l => l.reverse.take 2)
      else none
    known := [], regex := rx }

/-- "Many existing SPARQL endpoints have restrictions in the number of results they return and
may miss the ones matching subjects ?s from the local default graph": the naive query finds only
one of the two expected solutions. -/
theorem ex_2_4_limit_misses :
    resIs limitedEnv localDS24 q24 [[("s", ex "b"), ("o", ex "c")]] = true := by decide

/-- The VALUES-constrained call of 2.4 finds both expected solutions from the same limited
endpoint. -/
theorem ex_2_4_limit_values_finds_all :
    resIs limitedEnv localDS24 q24values exp24 = true := by decide

end Examples
end Owl2Verify.SemWeb.Full.SparqlFederated
