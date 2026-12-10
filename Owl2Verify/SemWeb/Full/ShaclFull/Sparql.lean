import Owl2Verify.SemWeb.Full.ShaclFull.Paths

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Sparql

  The SPARQL side of SHACL-SPARQL (Sec. 5, 6 and Appendix A).

  SPARQL 1.1 itself is another specification; following the brief it is a PARAMETER: the
  structure `SparqlEngine` supplies query parsing (surface syntax to algebra, SPARQL 1.1
  Sec. 18.2) and algebra evaluation (Sec. 18.5).  What SHACL itself defines is translated
  here, on a SPARQL algebra syntax tree that is rich enough to state it:
  * Appendix A "Values Insertion" Replace(X, μ) and "Pre-binding of variables";
  * the five restrictions on pre-bound queries (no MINUS, no SERVICE, no VALUES, no
    "AS ?var" for potentially pre-bound variables, subqueries return the pre-bound
    variables) as a decidable check;
  * 5.2 "The only legal use of the variable PATH ... is in the predicate position of a triple
    pattern" as a decidable check, and the $PATH substitution of 5.3 / 6.3 (done on the
    algebra tree rather than on the query string; see the coverage table);
  * 5.2.1 prefix declarations are in `Validate.lean` (they need the shapes graph).
  A small reference evaluator `toyEngine` for a fragment of the algebra is included only so
  that the document's SHACL-SPARQL examples can be run; it is not a SPARQL implementation.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

/-- A variable or an RDF term in a pattern position. -/
inductive VarOrTerm where
  | var (v : String)
  | term (t : Term)
deriving DecidableEq, Repr

/-- SPARQL triple pattern. -/
structure TriplePattern where
  s : VarOrTerm
  p : VarOrTerm
  o : VarOrTerm
deriving DecidableEq, Repr

mutual
/-- SPARQL 1.1 expressions (Sec. 17), abstractly: variables, constants, function / operator
    calls by name, and EXISTS / NOT EXISTS with a graph pattern. -/
inductive Expr where
  | var (v : String)
  | const (t : Term)
  | call (fn : String) (args : List Expr)
  | exists (p : Pattern)
  | notExists (p : Pattern)
/-- SPARQL 1.1 algebra graph patterns (Sec. 18.2 / 18.4): BGP, property path pattern, Join,
    LeftJoin, Filter, Union, Graph, Extend (BIND / "AS ?var"), Minus, Service, the VALUES
    table written by the user (`values`), the table Table(μ) inserted by pre-binding
    (`table`), a sub-SELECT (projection of an inner pattern) and grouping/aggregation. -/
inductive Pattern where
  | bgp (tps : List TriplePattern)
  | path (s : VarOrTerm) (p : SPath) (o : VarOrTerm)
  | join (a b : Pattern)
  | leftJoin (a b : Pattern) (e : Expr)
  | filter (e : Expr) (a : Pattern)
  | union (a b : Pattern)
  | graph (g : VarOrTerm) (a : Pattern)
  | extend (a : Pattern) (v : String) (e : Expr)
  | minus (a b : Pattern)
  | service (endpoint : VarOrTerm) (a : Pattern)
  | values (tbl : List Solution)
  | table (tbl : List Solution)
  | subSelect (vars : List String) (a : Pattern)
  | aggregate (a : Pattern) (keys : List Expr) (having : List Expr)
end

/-- SPARQL query form QF (only the two forms SHACL-SPARQL uses). -/
inductive QueryForm where
  | select (distinct : Bool) (vars : List String)
  | ask
deriving DecidableEq, Repr

/-- A SPARQL query Q = (E, DS, QF); the dataset DS is supplied by the SHACL processor. -/
structure Query where
  form : QueryForm
  pattern : Pattern

/-! ## Appendix A: Values insertion and pre-binding -/

mutual
/-- Replace(X, μ) inside expressions (EXISTS patterns contain graph patterns). -/
def replaceE (μ : Solution) : Expr → Expr
  | .var v => .var v
  | .const t => .const t
  | .call f args => .call f (replaceEs μ args)
  | .exists p => .exists (replaceP μ p)
  | .notExists p => .notExists (replaceP μ p)
def replaceEs (μ : Solution) : List Expr → List Expr
  | [] => []
  | e :: es => replaceE μ e :: replaceEs μ es
/-- Appendix A "DEFINITION: Values Insertion.  For solution mapping μ, define Table(μ) to be
    the multiset formed from μ.  Table(μ) = { μ }, Card[μ] = 1.  Define the Values Insertion
    function Replace(X, μ) to replace each occurence Y of a Basic Graph Pattern, Property Path
    Expression, Graph(Var, pattern) in X with join(Y, Table(μ))."  Occurrences inside a
    Graph(Var, pattern) and inside EXISTS are replaced too (they are occurrences in X). -/
def replaceP (μ : Solution) : Pattern → Pattern
  | .bgp tps => .join (.bgp tps) (.table [μ])
  | .path s p o => .join (.path s p o) (.table [μ])
  | .graph (.var v) a => .join (.graph (.var v) (replaceP μ a)) (.table [μ])
  | .graph (.term t) a => .graph (.term t) (replaceP μ a)
  | .join a b => .join (replaceP μ a) (replaceP μ b)
  | .leftJoin a b e => .leftJoin (replaceP μ a) (replaceP μ b) (replaceE μ e)
  | .filter e a => .filter (replaceE μ e) (replaceP μ a)
  | .union a b => .union (replaceP μ a) (replaceP μ b)
  | .extend a v e => .extend (replaceP μ a) v (replaceE μ e)
  | .minus a b => .minus (replaceP μ a) (replaceP μ b)
  | .service ep a => .service ep (replaceP μ a)
  | .values t => .values t
  | .table t => .table t
  | .subSelect vs a => .subSelect vs (replaceP μ a)
  | .aggregate a ks hs => .aggregate (replaceP μ a) (replaceEs μ ks) (replaceEs μ hs)
end

/-! ## Collecting sub-patterns and variable occurrences -/

mutual
def subPatternsE : Expr → List Pattern
  | .var _ => []
  | .const _ => []
  | .call _ args => subPatternsEs args
  | .exists p => subPatterns p
  | .notExists p => subPatterns p
def subPatternsEs : List Expr → List Pattern
  | [] => []
  | e :: es => subPatternsE e ++ subPatternsEs es
/-- Every graph pattern occurring in a pattern (itself included, EXISTS included). -/
def subPatterns : Pattern → List Pattern
  | .bgp tps => [.bgp tps]
  | .path s p o => [.path s p o]
  | .join a b => .join a b :: (subPatterns a ++ subPatterns b)
  | .leftJoin a b e => .leftJoin a b e :: (subPatterns a ++ subPatterns b ++ subPatternsE e)
  | .filter e a => .filter e a :: (subPatternsE e ++ subPatterns a)
  | .union a b => .union a b :: (subPatterns a ++ subPatterns b)
  | .graph g a => .graph g a :: subPatterns a
  | .extend a v e => .extend a v e :: (subPatterns a ++ subPatternsE e)
  | .minus a b => .minus a b :: (subPatterns a ++ subPatterns b)
  | .service ep a => .service ep a :: subPatterns a
  | .values t => [.values t]
  | .table t => [.table t]
  | .subSelect vs a => .subSelect vs a :: subPatterns a
  | .aggregate a ks hs => .aggregate a ks hs :: (subPatterns a ++ subPatternsEs ks ++ subPatternsEs hs)
end

def VarOrTerm.vars : VarOrTerm → List String
  | .var v => [v]
  | .term _ => []

mutual
def exprVars : Expr → List String
  | .var v => [v]
  | .const _ => []
  | .call _ args => exprVarsL args
  | .exists p => patVarsNonPred p
  | .notExists p => patVarsNonPred p
def exprVarsL : List Expr → List String
  | [] => []
  | e :: es => exprVars e ++ exprVarsL es
/-- Variable occurrences in every position except the predicate position of a triple
    pattern. -/
def patVarsNonPred : Pattern → List String
  | .bgp tps => tps.flatMap (fun tp => tp.s.vars ++ tp.o.vars)
  | .path s _ o => s.vars ++ o.vars
  | .join a b => patVarsNonPred a ++ patVarsNonPred b
  | .leftJoin a b e => patVarsNonPred a ++ patVarsNonPred b ++ exprVars e
  | .filter e a => exprVars e ++ patVarsNonPred a
  | .union a b => patVarsNonPred a ++ patVarsNonPred b
  | .graph g a => g.vars ++ patVarsNonPred a
  | .extend a v e => v :: (patVarsNonPred a ++ exprVars e)
  | .minus a b => patVarsNonPred a ++ patVarsNonPred b
  | .service ep a => ep.vars ++ patVarsNonPred a
  | .values t => t.flatMap (fun μ => μ.map (·.1))
  | .table t => t.flatMap (fun μ => μ.map (·.1))
  | .subSelect vs a => vs ++ patVarsNonPred a
  | .aggregate a ks hs => patVarsNonPred a ++ exprVarsL ks ++ exprVarsL hs
end

/-- Variables in triple predicate positions. -/
def predVars (p : Pattern) : List String :=
  (subPatterns p).flatMap (fun q => match q with
    | .bgp tps => tps.flatMap (fun tp => tp.p.vars)
    | _ => [])

/-- All variables mentioned by a query. -/
def Query.mentions (q : Query) (v : String) : Bool :=
  decide (v ∈ patVarsNonPred q.pattern) || decide (v ∈ predVars q.pattern) ||
  (match q.form with | .select _ vs => decide (v ∈ vs) | .ask => false)

/-- 5.2 / B PATH-position: "The only legal use of the variable PATH in the SPARQL queries of
    SPARQL-based constraints and SELECT-based validators is in the predicate position of a
    triple pattern.  A query that uses the variable PATH in any other position is
    ill-formed." -/
def pathPositionOK (q : Query) : Bool :=
  !(decide ("PATH" ∈ patVarsNonPred q.pattern)) &&
  (match q.form with | .select _ vs => !(decide ("PATH" ∈ vs)) | .ask => true)

/-- 5.2 "SELECT queries ... use a special variable named PATH as a placeholder"; 5.3 / 6.3
    "substitute the variable PATH where it appears in the predicate position of a triple
    pattern with a valid SPARQL surface syntax string of the SHACL property path".  On the
    algebra tree: each triple pattern (s, ?PATH, o) becomes the path pattern (s, P, o). -/
def substBgp (P : SPath) (tps : List TriplePattern) : Pattern :=
  let isPath (tp : TriplePattern) : Bool := decide (tp.p = .var "PATH")
  (tps.filter isPath).foldl (fun acc tp => .join acc (.path tp.s P tp.o))
    (.bgp (tps.filter (fun tp => !isPath tp)))

mutual
def substPathE (P : SPath) : Expr → Expr
  | .var v => .var v
  | .const t => .const t
  | .call f args => .call f (substPathEs P args)
  | .exists p => .exists (substPathP P p)
  | .notExists p => .notExists (substPathP P p)
def substPathEs (P : SPath) : List Expr → List Expr
  | [] => []
  | e :: es => substPathE P e :: substPathEs P es
def substPathP (P : SPath) : Pattern → Pattern
  | .bgp tps => substBgp P tps
  | .path s p o => .path s p o
  | .join a b => .join (substPathP P a) (substPathP P b)
  | .leftJoin a b e => .leftJoin (substPathP P a) (substPathP P b) (substPathE P e)
  | .filter e a => .filter (substPathE P e) (substPathP P a)
  | .union a b => .union (substPathP P a) (substPathP P b)
  | .graph g a => .graph g (substPathP P a)
  | .extend a v e => .extend (substPathP P a) v (substPathE P e)
  | .minus a b => .minus (substPathP P a) (substPathP P b)
  | .service ep a => .service ep (substPathP P a)
  | .values t => .values t
  | .table t => .table t
  | .subSelect vs a => .subSelect vs (substPathP P a)
  | .aggregate a ks hs => .aggregate (substPathP P a) (substPathEs P ks) (substPathEs P hs)
end

def Query.substPath (P : SPath) (q : Query) : Query := { q with pattern := substPathP P q.pattern }

/-- Appendix A restrictions.  "SHACL-SPARQL processors MUST report a failure when it is
    operating on a shapes graph that contains SHACL-SPARQL queries (via sh:select and sh:ask)
    that violate any of these restrictions.  Note that the term potentially pre-bound
    variables includes the variables this, shapesGraph, currentShape, value (for ASK queries),
    and any variables that represent the parameters of the constraint component that uses
    the query."  Returns the list of violated restrictions (empty = allowed). -/
def prebindingViolations (q : Query) (potentiallyPrebound : List String) : List String :=
  let ps := subPatterns q.pattern
  let r1 := if ps.any (fun p => match p with | .minus _ _ => true | _ => false)
    then ["SPARQL queries must not contain a MINUS clause"] else []
  let r2 := if ps.any (fun p => match p with | .service _ _ => true | _ => false)
    then ["SPARQL queries must not contain a federated query (SERVICE)"] else []
  let r3 := if ps.any (fun p => match p with | .values _ => true | _ => false)
    then ["SPARQL queries must not contain a VALUES clause"] else []
  let r4 := if ps.any (fun p => match p with
      | .extend _ v _ => decide (v ∈ potentiallyPrebound) | _ => false)
    then ["SPARQL queries must not use the syntax form AS ?var for any potentially pre-bound variable"] else []
  let required := potentiallyPrebound.filter (fun v => v ≠ "shapesGraph" ∧ v ≠ "currentShape")
  let r5 := if ps.any (fun p => match p with
      | .subSelect vs _ => required.any (fun v => !(decide (v ∈ vs))) | _ => false)
    then ["Subqueries must return all potentially pre-bound variables"] else []
  r1 ++ r2 ++ r3 ++ r4 ++ r5

/-! ## SPARQL evaluation as a parameter -/

/-- An RDF dataset: default graph and named graphs. -/
structure Dataset where
  dflt : Graph
  named : List (Term × Graph)

/-- SPARQL 1.1 as a parameter: `parse` maps a query string (with PREFIX lines prepended) to
    the algebra, `none` when it is not a valid SPARQL 1.1 query; `eval` evaluates an algebra
    pattern over a dataset (SPARQL 1.1 Sec. 18.5).  Assumed: they implement SPARQL 1.1. -/
structure SparqlEngine where
  parse : String → Option Query
  eval : Dataset → Pattern → List Solution

/-- Restriction of a solution to some variables (SPARQL Project). -/
def project (vs : List String) (μ : Solution) : Solution := μ.filter (fun b => decide (b.1 ∈ vs))

/-- Appendix A "DEFINITION: Pre-binding of variables.  The evaluation of the SPARQL Query
    Q = (E, DS, QF) with pre-bound variables μ is defined as the evaluation of SPARQL query
    Q' = (Replace(E, μ), DS, QF)."  SELECT: the projected solutions. -/
def evalSelectPrebound (E : SparqlEngine) (DS : Dataset) (q : Query) (μ : Solution) : List Solution :=
  let sols := E.eval DS (replaceP μ q.pattern)
  match q.form with
  | .select d vs => let r := sols.map (project vs); if d then dedup r else r
  | .ask => sols

/-- Pre-bound ASK: true iff the replaced pattern has a solution. -/
def evalAskPrebound (E : SparqlEngine) (DS : Dataset) (q : Query) (μ : Solution) : Bool :=
  !(E.eval DS (replaceP μ q.pattern)).isEmpty

/-! ## A reference evaluator for a fragment (only for running the document's examples) -/

/-- Compatibility of two solutions (SPARQL 18.3). -/
def compatible (μ₁ μ₂ : Solution) : Bool :=
  μ₁.all (fun b => match μ₂.get b.1 with | some t => decide (t = b.2) | none => true)

/-- Merge of compatible solutions. -/
def merge (μ₁ μ₂ : Solution) : Solution := μ₁ ++ μ₂.filter (fun b => (μ₁.get b.1).isNone)

/-- SPARQL Join of two multisets of solutions. -/
def joinSols (A B : List Solution) : List Solution :=
  A.flatMap (fun a => (B.filter (compatible a)).map (merge a))

/-- Match one position of a triple pattern. -/
def matchPos (μ : Solution) : VarOrTerm → Term → Option Solution
  | .term t, x => if t = x then some μ else none
  | .var v, x => match μ.get v with
    | some t => if t = x then some μ else none
    | none => some (μ ++ [(v, x)])

def matchTriple (μ : Solution) (tp : TriplePattern) (t : Triple) : Option Solution :=
  (matchPos μ tp.s t.s).bind (fun μ₁ => (matchPos μ₁ tp.p t.p).bind (fun μ₂ => matchPos μ₂ tp.o t.o))

def evalBgp (G : Graph) (tps : List TriplePattern) : List Solution :=
  tps.foldl (fun sols tp => sols.flatMap (fun μ => G.filterMap (matchTriple μ tp))) [[]]

/-- Property path pattern, with constants and variables at the ends (SPARQL 18.4). -/
def evalPathPattern (G : Graph) (s : VarOrTerm) (P : SPath) (o : VarOrTerm) : List Solution :=
  match s, o with
  | .term x, .term y => if y ∈ evalFrom G P x then [[]] else []
  | .term x, .var w => (evalFrom G P x).map (fun y => [(w, y)])
  | .var v, .term y => (evalTo G P y).map (fun x => [(v, x)])
  | .var v, .var w =>
    if v = w then ((evalPairs G P).filter (fun q => q.1 = q.2)).map (fun q => [(v, q.1)])
    else (evalPairs G P).map (fun q => [(v, q.1), (w, q.2)])

/-- Effective boolean value for the toy evaluator (booleans only). -/
def ebv : Option Term → Option Bool
  | some t => if t = trueT then some true else if t = falseT then some false else none
  | none => none

def boolT (b : Bool) : Term := if b then trueT else falseT

/-- Built-in functions of the toy evaluator: isIRI, isBlank, isLiteral, lang, str,
    langMatches, !, &&, ||, =, !=. -/
def toyCall (fn : String) (args : List (Option Term)) : Option Term :=
  match fn, args with
  | "isIRI", [some t] => some (boolT t.isIRI)
  | "isBlank", [some t] => some (boolT t.isBlank)
  | "isLiteral", [some t] => some (boolT t.isLiteral)
  | "lang", [some (.lit l)] => some (strLit l.lang)
  | "str", [some t] => (strOf t).map strLit
  | "langMatches", [some (.lit a), some (.lit b)] => some (boolT (langMatches a.lex b.lex))
  | "!", [x] => (ebv x).map (fun b => boolT (!b))
  | "&&", [x, y] => match ebv x, ebv y with
    | some false, _ => some falseT
    | _, some false => some falseT
    | some true, some true => some trueT
    | _, _ => none
  | "||", [x, y] => match ebv x, ebv y with
    | some true, _ => some trueT
    | _, some true => some trueT
    | some false, some false => some falseT
    | _, _ => none
  | "=", [some a, some b] => some (boolT (a = b))
  | "!=", [some a, some b] => some (boolT (a ≠ b))
  | _, _ => none

mutual
/-- Toy expression evaluation; `none` is a SPARQL error.  EXISTS is evaluated as "some
    solution of the pattern is compatible with the current solution". -/
def toyExpr (DS : Dataset) (G : Graph) (μ : Solution) : Expr → Option Term
  | .var v => μ.get v
  | .const t => some t
  | .call "bound" [.var v] => some (boolT (μ.get v).isSome)
  | .call f args => toyCall f (toyExprs DS G μ args)
  | .exists p => some (boolT ((toyEval DS G p).any (compatible μ)))
  | .notExists p => some (boolT !((toyEval DS G p).any (compatible μ)))
def toyExprs (DS : Dataset) (G : Graph) (μ : Solution) : List Expr → List (Option Term)
  | [] => []
  | e :: es => toyExpr DS G μ e :: toyExprs DS G μ es
/-- Toy pattern evaluation on active graph `G` (SPARQL 18.5 for the fragment BGP, path,
    Join, LeftJoin, Filter, Union, Graph, Extend, Table, sub-SELECT; others give no
    solutions). -/
def toyEval (DS : Dataset) (G : Graph) : Pattern → List Solution
  | .bgp tps => evalBgp G tps
  | .path s p o => evalPathPattern G s p o
  | .join a b => joinSols (toyEval DS G a) (toyEval DS G b)
  | .leftJoin a b e =>
    let B := toyEval DS G b
    (toyEval DS G a).flatMap (fun μ =>
      let ext := (B.filter (compatible μ)).map (merge μ)
      let ok := ext.filter (fun ν => ebv (toyExpr DS G ν e) = some true)
      if ok.isEmpty then [μ] else ok)
  | .filter e a => (toyEval DS G a).filter (fun μ => ebv (toyExpr DS G μ e) = some true)
  | .union a b => toyEval DS G a ++ toyEval DS G b
  | .graph (.term g) a =>
    match DS.named.find? (fun ng => ng.1 = g) with
    | some ng => toyEval DS ng.2 a
    | none => []
  | .graph (.var v) a =>
    DS.named.flatMap (fun ng => (toyEval DS ng.2 a).filterMap (fun μ =>
      match μ.get v with
      | some t => if t = ng.1 then some μ else none
      | none => some (μ ++ [(v, ng.1)])))
  | .extend a v e => (toyEval DS G a).map (fun μ =>
      match toyExpr DS G μ e with
      | some t => if (μ.get v).isNone then μ ++ [(v, t)] else μ
      | none => μ)
  | .minus _ _ => []
  | .service _ _ => []
  | .values t => t
  | .table t => t
  | .subSelect vs a => (toyEval DS G a).map (project vs)
  | .aggregate _ _ _ => []
end

/-- The toy engine; `parse` is a lookup table supplied by the example. -/
def toyEngine (parse : String → Option Query) : SparqlEngine :=
  { parse := parse, eval := fun DS p => toyEval DS DS.dflt p }

end Owl2Verify.SemWeb.Full.ShaclFull
