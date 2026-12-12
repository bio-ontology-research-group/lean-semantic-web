import Owl2Verify.SemWeb.Full.SparqlFederated.Core

/-!
# SPARQL 1.1 Federated Query: syntax, translation (Section 3.1), concrete federations

The REC has no grammar section of its own: Section 5 sends the reader to "SPARQL 1.1 Federated
Query Grammar" in the query document.  The productions that matter are those of SPARQL 1.1 Query
[53]-[68] (saved with the sources); `Elem`/`Grp` are their abstract syntax (no parser).
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

mutual
/-- Query grammar [56] `GraphPatternNotTriples` without the elements that Section 3.1 treats
one by one: `GroupOrUnionGraphPattern`, `GraphGraphPattern`, `InlineData`, a `TriplesBlock` and a
nested `GroupGraphPattern`.  Those are the "any other form" elements of Section 3.1. -/
inductive Other
  /-- [55] `TriplesBlock` -/
  | triples (ts : List TP)
  /-- [53] a nested `GroupGraphPattern` -/
  | group (g : Grp)
  /-- [67] `GroupOrUnionGraphPattern ::= GroupGraphPattern ( 'UNION' GroupGraphPattern )*`,
  binary form -/
  | union (a b : Grp)
  /-- [58] `GraphGraphPattern ::= 'GRAPH' VarOrIri GroupGraphPattern` -/
  | graph (c : VarOrIri) (g : Grp)
  /-- [61] `InlineData ::= 'VALUES' DataBlock`: variables and rows (`none` is `UNDEF`) -/
  | values (vars : List Var) (rows : List (List (Option Term)))
  /-- [67] third and later alternatives of a `GroupOrUnionGraphPattern`: `u UNION g`, where `u`
  is the union of the alternatives before it.  SPARQL 1.1 Query 18.2.2.6 translates the
  alternatives left to right: "A := Union(A, Transform(G))". -/
  | unionMore (u : Other) (g : Grp)
  /-- [53] `'{' SubSelect '}'`, reduced to `SELECT ( '*' | Var+ ) WHERE? GroupGraphPattern`
  (`none` is `*`); DISTINCT, expressions in the select clause, solution modifiers and the
  trailing VALUES clause of a sub-query are not part of the reduced form. -/
  | subSelect (W : Option (List Var)) (g : Grp)

/-- An element E of a GroupGraphPattern, as enumerated by the Section 3.1 loop. -/
inductive Elem
  /-- [68] `FILTER(expr)` -/
  | filter (e : Expr)
  /-- [57] `OPTIONAL{P}` -/
  | optional (g : Grp)
  /-- [66] `MINUS{P}` -/
  | minus (g : Grp)
  /-- [60] `BIND(expr AS var)` -/
  | bind (e : Expr) (v : Var)
  /-- [59] `ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern`:
  Section 3.1 "SERVICE [SILENT] IRI {P}"; `silent` is `SilentOp`. -/
  | service (silent : Bool) (c : VarOrIri) (g : Grp)
  /-- every other form -/
  | other (o : Other)

/-- [54] `GroupGraphPatternSub`: the sequence of elements of a group. -/
inductive Grp
  | nil
  | cons (e : Elem) (rest : Grp)
end

/-- Section 3.1: the conjunction of the filter expressions in FS ("Let X := Conjunction of
expressions in FS"; left nested). -/
def conj : Expr → List Expr → Expr
  | x, [] => x
  | x, y :: r => conj (.and x y) r

/-- Section 3.1 final steps: "If FS is not empty: Let X := Conjunction of expressions in FS;
G := Filter(X, G). The result is G." -/
def finishGroup (G : Pattern) : List Expr → Pattern
  | [] => G
  | x :: r => .filter (conj x r) G

/-- VALUES translation (Table): rows with `UNDEF` entries omit the variable. -/
def valuesTable (vs : List Var) (rows : List (List (Option Term))) : Pattern :=
  .table (rows.map fun r => (vs.zip r).filterMap fun p => p.2.map fun t => (p.1, t))

mutual
/-- `Transform(E)` for E "any other form". -/
def transformOther : Other → Pattern
  | .triples ts => .bgp ts
  | .group g => transformLoop (.bgp []) [] g
  | .union a b => .union (transformLoop (.bgp []) [] a) (transformLoop (.bgp []) [] b)
  | .graph c g => .graph c (transformLoop (.bgp []) [] g)
  | .values vs rows => valuesTable vs rows
  | .unionMore u g => .union (transformOther u) (transformLoop (.bgp []) [] g)
  | .subSelect none g => transformLoop (.bgp []) [] g
  | .subSelect (some W) g => .project W (transformLoop (.bgp []) [] g)

/-- The loop "For each element E in the GroupGraphPattern" of Section 3.1, with the accumulators
`G` and `FS` as arguments.  The SERVICE case is an exclusive case (see the observation in the
coverage file: read literally, a SERVICE element is also "any other form").  `Transform(P)` of a
nested group is the loop started from `Z` with empty `FS`. -/
def transformLoop (G : Pattern) (FS : List Expr) : Grp → Pattern
  | .nil => finishGroup G FS
  | .cons e rest => match e with
    | .filter x => transformLoop G (FS ++ [x]) rest
    | .optional p =>
        match transformLoop (.bgp []) [] p with
        | .filter F A2 => transformLoop (.leftJoin G A2 F) FS rest
        | A => transformLoop (.leftJoin G A (.const (.bool true))) FS rest
    | .minus p => transformLoop (.minus G (transformLoop (.bgp []) [] p)) FS rest
    | .bind x v => transformLoop (.extend G v x) FS rest
    | .service silent c p =>
        transformLoop (.join G (.service c (transformLoop (.bgp []) [] p) silent)) FS rest
    | .other o => transformLoop (.join G (transformOther o)) FS rest
end

/-- `Transform` of a group graph pattern: start with "G := the empty pattern, Z, a basic graph
pattern which is the empty set", "FS := the empty set". -/
def transformGrp (g : Grp) : Pattern := transformLoop (.bgp []) [] g

/-! ## Concrete federations (instantiation of the endpoint parameter) -/

/-- A web of SPARQL endpoints, each with its own fixed dataset (the function `ep` of the
Buil-Aranda et al. formalisation; used here to instantiate the abstract parameter `Env.svc`). -/
abbrev Federation := IRI → Option Dataset

/-- The environment induced by a federation.  An endpoint answers a pattern by evaluating it
against the default graph of its own dataset, with the same federation behind it (endpoints may
nest SERVICE).  Modelling note: the nesting depth is a fuel; at fuel 0 every endpoint is
unavailable.  Examples use fuel 3. -/
def envOfFed (fed : Federation) (known : List IRI) (rx : String → String → Bool) : Nat → Env
  | 0 => { svc := fun _ => none, known := known, regex := rx }
  | k + 1 => { svc := fun c => (fed c).map fun ds => fun p => eval (envOfFed fed known rx k) ds ds.dflt p
               known := known, regex := rx }

end Owl2Verify.SemWeb.Full.SparqlFederated
