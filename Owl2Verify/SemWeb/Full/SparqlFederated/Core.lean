/-!
# SPARQL 1.1 Federated Query: core translation

W3C Recommendation 21 March 2013, <https://www.w3.org/TR/sparql11-federated-query/>.

This file holds the local SPARQL algebra notions the federated query specification relies on
(solution mappings, multisets, Join, LeftJoin, Minus, Union, Filter, Extend, Table, group graph
patterns), the abstract syntax of group graph patterns including `SERVICE [SILENT] VarOrIri
GroupGraphPattern` (grammar rule [59] of the SPARQL 1.1 Query Language, to which the federated
query document defers), the translation of Section 3.1 and the evaluation of Section 3.2
(`Invocation`), with the endpoint world as a parameter.

Nothing here imports another module of the repository.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

/-! ## Terms, mappings, multisets -/

/-- IRIs are plain strings (RFC 3987 syntax is not checked). -/
abbrev IRI := String
/-- Query variables. -/
abbrev Var := String

/-- RDF terms (Section 1.1.3 reuses "IRI" from SPARQL 1.1 Query).  `bool` is a stand-in for
the `xsd:boolean` literals needed by FILTER expressions. -/
inductive Term
  | iri (s : IRI)
  | bnode (n : Nat)
  | lit (lex : String) (dt : Option IRI)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Section 1.1.2/1.1.3 "Solution Mapping": a partial function from variables to terms, as an
association list (a variable occurs at most once in a well-formed mapping, see `Mapping.WF`). -/
abbrev Mapping := List (Var × Term)

namespace Mapping

/-- Value of a variable. -/
def get : Mapping → Var → Option Term
  | [], _ => none
  | (y, t) :: r, x => if y = x then some t else get r x

/-- Domain. -/
def dom (μ : Mapping) : List Var := μ.map Prod.fst

/-- A mapping is a function: no variable twice. -/
def WF (μ : Mapping) : Prop := μ.dom.Nodup

/-- Compatibility of two solution mappings (agree on shared variables). -/
def compat (a b : Mapping) : Bool :=
  a.all fun p => match b.get p.1 with
    | some t' => decide (p.2 = t')
    | none => true

/-- Union of two compatible mappings. -/
def merge (a b : Mapping) : Mapping := a ++ b.filter fun p => (a.get p.1).isNone

/-- Restriction to a set of variables. -/
def restrict (W : List Var) (μ : Mapping) : Mapping := μ.filter fun p => decide (p.1 ∈ W)

/-- Extensional equality of mappings (order of the association list is irrelevant). -/
def eqv (a b : Mapping) : Bool :=
  a.all (fun p => b.get p.1 == some p.2) && b.all (fun p => a.get p.1 == some p.2)

/-- Disjoint domains. -/
def disjointDom (a b : Mapping) : Bool := a.all fun p => (b.get p.1).isNone

end Mapping

/-- Section 3.2: "Ω0 the solution set with one empty solution". -/
def omega0 : List Mapping := [[]]

/-- Multiplicity of a mapping in a multiset of mappings (lists model multisets). -/
def bagCount (m : Mapping) (l : List Mapping) : Nat := (l.filter (Mapping.eqv m)).length

/-- Equality of multisets of solution mappings (same mappings with the same multiplicities). -/
def bagEq (l1 l2 : List Mapping) : Bool :=
  l1.length == l2.length && l1.all fun m => bagCount m l1 == bagCount m l2

/-- Join of two multisets (SPARQL 1.1 Query, 18.5). -/
def joinL (l1 l2 : List Mapping) : List Mapping :=
  l1.flatMap fun a => l2.filterMap fun b => if a.compat b then some (a.merge b) else none

/-- Multiset union (SPARQL 1.1 Query, 18.5). -/
def unionL (l1 l2 : List Mapping) : List Mapping := l1 ++ l2

/-- Minus (SPARQL 1.1 Query, 18.5): drop μ1 when some μ2 is compatible with shared variables. -/
def minusL (l1 l2 : List Mapping) : List Mapping :=
  l1.filter fun a => l2.all fun b => !(a.compat b) || a.disjointDom b

/-! ## Graphs and datasets -/

/-- RDF triple (subject, predicate, object). -/
abbrev Triple := Term × Term × Term
/-- RDF graph, a list read as a set. -/
abbrev Graph := List Triple

/-- An RDF dataset: default graph and named graphs. -/
structure Dataset where
  dflt : Graph
  named : List (IRI × Graph)

namespace Dataset
/-- Names of the named graphs. -/
def names (ds : Dataset) : List Term := ds.named.map fun p => Term.iri p.1
/-- All graphs of the dataset. -/
def graphs (ds : Dataset) : List Graph := ds.dflt :: ds.named.map Prod.snd
/-- The graph with the given name. -/
def graphOf (ds : Dataset) (c : IRI) : Option Graph :=
  (ds.named.find? fun p => p.1 == c).map Prod.snd
/-- Elements mentioned in the graphs of the dataset. -/
def dom (ds : Dataset) : List Term :=
  ds.graphs.flatMap fun g => g.flatMap fun t => [t.1, t.2.1, t.2.2]
end Dataset

/-! ## Triple patterns and expressions -/

/-- A variable or an RDF term. -/
inductive VT
  | var (x : Var)
  | term (t : Term)
  deriving DecidableEq

/-- Triple pattern. -/
structure TP where
  s : VT
  p : VT
  o : VT
  deriving DecidableEq

/-- Variable or IRI (grammar `VarOrIri`). -/
inductive VarOrIri
  | var (x : Var)
  | iri (c : IRI)
  deriving DecidableEq

/-- Match one position. -/
def VT.bind : VT → Term → Option Mapping
  | .var x, t => some [(x, t)]
  | .term c, t => if c = t then some [] else none

/-- Match a triple pattern against a triple. -/
def TP.matchTriple (tp : TP) (tr : Triple) : Option Mapping :=
  match tp.s.bind tr.1, tp.p.bind tr.2.1, tp.o.bind tr.2.2 with
  | some a, some b, some c =>
    if a.compat b then
      let ab := a.merge b
      if ab.compat c then some (ab.merge c) else none
    else none
  | _, _, _ => none

/-- Evaluation of a basic graph pattern (no blank nodes in patterns) over a graph. -/
def evalBGP (g : Graph) (ts : List TP) : List Mapping :=
  ts.foldl (fun acc tp => joinL acc (g.filterMap tp.matchTriple)) omega0

/-- Filter / BIND expressions: the small stand-in language used by the examples (the full
expression language of SPARQL 1.1 Query, section 17, is another specification; `regex` is a
parameter of the environment). -/
inductive Expr
  | const (t : Term)
  | var (x : Var)
  | bound (x : Var)
  | isIRI (e : Expr)
  | isBlank (e : Expr)
  | isLiteral (e : Expr)
  | eq (a b : Expr)
  | not (e : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | regex (e : Expr) (pat : String)
  deriving DecidableEq

/-- Effective boolean value (only boolean terms; others are an error). -/
def ebv : Option Term → Option Bool
  | some (.bool b) => some b
  | _ => none

/-- Evaluation of an expression under a mapping; `none` is an error. -/
def evalExpr (rx : String → String → Bool) (μ : Mapping) : Expr → Option Term
  | .const t => some t
  | .var x => μ.get x
  | .bound x => some (.bool (μ.get x).isSome)
  | .isIRI e => (evalExpr rx μ e).map fun t => match t with | .iri _ => .bool true | _ => .bool false
  | .isBlank e => (evalExpr rx μ e).map fun t => match t with | .bnode _ => .bool true | _ => .bool false
  | .isLiteral e => (evalExpr rx μ e).map fun t => match t with | .lit _ _ => .bool true | _ => .bool false
  | .eq a b => match evalExpr rx μ a, evalExpr rx μ b with
      | some s, some t => some (.bool (decide (s = t)))
      | _, _ => none
  | .not e => (ebv (evalExpr rx μ e)).map fun b => .bool (!b)
  | .and a b => match ebv (evalExpr rx μ a), ebv (evalExpr rx μ b) with
      | some false, _ => some (.bool false)
      | _, some false => some (.bool false)
      | some true, some true => some (.bool true)
      | _, _ => none
  | .or a b => match ebv (evalExpr rx μ a), ebv (evalExpr rx μ b) with
      | some true, _ => some (.bool true)
      | _, some true => some (.bool true)
      | some false, some false => some (.bool false)
      | _, _ => none
  | .regex e pat => match evalExpr rx μ e with
      | some (.lit s _) => some (.bool (rx s pat))
      | _ => none

/-! ## The algebra -/

/-- SPARQL algebra expressions, restricted to the operators the federated query document and its
translation use (Section 3.1: BGP, Join, LeftJoin, Minus, Extend, Filter, Union, Table (VALUES),
Graph, Service), plus `project` for SELECT. -/
inductive Pattern
  | bgp (ts : List TP)
  | join (a b : Pattern)
  | leftJoin (a b : Pattern) (e : Expr)
  | union (a b : Pattern)
  | minus (a b : Pattern)
  | filter (e : Expr) (a : Pattern)
  | extend (a : Pattern) (v : Var) (e : Expr)
  | table (rows : List Mapping)
  | graph (c : VarOrIri) (a : Pattern)
  /-- Section 3.1/3.2: `Service(IRI, P, SilentOp)`; the endpoint may be a variable (Section 4). -/
  | service (c : VarOrIri) (a : Pattern) (silent : Bool)
  | project (W : List Var) (a : Pattern)
  deriving DecidableEq

/-- The query a remote endpoint answers: given the nested graph pattern `P` (the abstract form of
the serialisation `Q`, query `SELECT * WHERE Q`), it returns a multiset of solution mappings, or
`none` when the SPARQL Protocol execution is not successful. -/
abbrev Remote := Pattern → Option (List Mapping)

/-- The parameters of the evaluation: the web of endpoints (a function from IRIs to an optional
evaluation function), the IRIs a variable endpoint ranges over (Section 4 leaves the mechanism
undefined), the `regex` function, and the effect of crossing the protocol boundary on solutions
(Section 4 final paragraph: blank nodes are unique between service calls; the default is the
identity). -/
structure Env where
  svc : IRI → Option Remote
  known : List IRI
  regex : String → String → Bool
  importMu : IRI → Mapping → Mapping := fun _ μ => μ

/-- Section 3.2: the result of a failed invocation, `Ω0` if `SilentOp` is true, otherwise error. -/
def failure (silent : Bool) : Option (List Mapping) := if silent then some omega0 else none

/-- Section 3.2 `Invocation(IRI, P, SilentOp)`: the multiset of solution mappings returned by the
endpoint in case of a successful invocation, otherwise `Ω0` when `SilentOp` is true, otherwise
error.  An IRI with no endpoint behind it is a failed invocation. -/
def invocation (env : Env) (c : IRI) (p : Pattern) (silent : Bool) : Option (List Mapping) :=
  match env.svc c with
  | some r => match r p with
      | some l => some (l.map (env.importMu c))
      | none => failure silent
  | none => failure silent

/-- Filter test. -/
def filterOK (env : Env) (e : Expr) (μ : Mapping) : Bool := ebv (evalExpr env.regex μ e) == some true

/-- LeftJoin with filter (SPARQL 1.1 Query, 18.5). -/
def leftJoinL (env : Env) (l1 l2 : List Mapping) (e : Expr) : List Mapping :=
  l1.flatMap fun a =>
    let ms := l2.filterMap fun b =>
      if a.compat b then (if filterOK env e (a.merge b) then some (a.merge b) else none) else none
    if ms.isEmpty then [a] else ms

/-- Extend (BIND). -/
def extendL (env : Env) (l : List Mapping) (v : Var) (e : Expr) : List Mapping :=
  l.map fun μ => match μ.get v, evalExpr env.regex μ e with
    | none, some t => μ ++ [(v, t)]
    | _, _ => μ

/-- Evaluation `eval(D(G), P)`; `none` is the `error` outcome of Section 3.2, which propagates
through every operator.  For `Service` with an IRI the definition is exactly
`Invocation(iri, P, SilentOp)`.  For a variable endpoint (informative Section 4 only), the
evaluation is the union over the IRIs in `env.known` of the invocation joined with the binding of
the variable. -/
def eval (env : Env) (ds : Dataset) : Graph → Pattern → Option (List Mapping)
  | g, .bgp ts => some (evalBGP g ts)
  | g, .join a b => match eval env ds g a, eval env ds g b with
      | some l1, some l2 => some (joinL l1 l2)
      | _, _ => none
  | g, .leftJoin a b e => match eval env ds g a, eval env ds g b with
      | some l1, some l2 => some (leftJoinL env l1 l2 e)
      | _, _ => none
  | g, .union a b => match eval env ds g a, eval env ds g b with
      | some l1, some l2 => some (unionL l1 l2)
      | _, _ => none
  | g, .minus a b => match eval env ds g a, eval env ds g b with
      | some l1, some l2 => some (minusL l1 l2)
      | _, _ => none
  | g, .filter e a => (eval env ds g a).map fun l => l.filter (filterOK env e)
  | g, .extend a v e => (eval env ds g a).map fun l => extendL env l v e
  | _, .table rows => some rows
  | _, .graph (.iri c) a => match ds.graphOf c with
      | some g' => eval env ds g' a
      | none => some []
  | _, .graph (.var x) a =>
      (ds.named.mapM fun p => (eval env ds p.2 a).map (joinL [[(x, Term.iri p.1)]])).map List.flatten
  | _, .service (.iri c) a silent => invocation env c a silent
  | _, .service (.var x) a silent =>
      (env.known.mapM fun s => (invocation env s a silent).map (joinL [[(x, Term.iri s)]])).map List.flatten
  | g, .project W a => (eval env ds g a).map fun l => l.map (Mapping.restrict W)

/-- Top-level evaluation: active graph is the default graph. -/
def evalQuery (env : Env) (ds : Dataset) (p : Pattern) : Option (List Mapping) :=
  eval env ds ds.dflt p

end Owl2Verify.SemWeb.Full.SparqlFederated
