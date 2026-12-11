import Owl2Verify.SemWeb.Full.SparqlAlgebra.Eval

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Syntax

  SPARQL 1.1 Query Language, Section 18, part 4 of 6: the abstract syntax tree that
  Section 18.2 starts from ("At this point the abstract syntax tree is composed of:
  Patterns (RDF terms, Property path expression, Property path patterns, Groups, OPTIONAL,
  UNION, GRAPH, BIND, GROUP BY, HAVING, MINUS, FILTER), Modifiers (DISTINCT, REDUCED,
  Projection, ORDER BY, LIMIT, OFFSET, Select expressions), Query Forms (SELECT,
  CONSTRUCT, DESCRIBE, ASK), Other (VALUES, SERVICE)"), the "Expand syntax forms" step
  18.2.2.1 (for the abbreviations that are in the abstract syntax), 18.2.1 variable scope
  and the scope restrictions stated in 18.2.1.

  The concrete grammar (section 19) is not part of Section 18: the input here is the tree
  after parsing. The full section 4 expansion (prefixed names, relative IRIs, literals,
  blank node syntax, collections) is in `Abbrev.lean`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-- Property path expressions in SPARQL syntax (18.2.2.3, "Syntax Form (path)"). The
negated property set `!(:iri1|...|:irii|^:irii+1|...|^:irim)` keeps its forward and its
inverse IRIs ("The order of forms IRI and ^IRI in negated property sets is not relevant"). -/
inductive PathS where
  | iri (i : IRI)
  | inv (p : PathS)
  | seq (p q : PathS)
  | alt (p q : PathS)
  | star (p : PathS)
  | plus (p : PathS)
  | opt (p : PathS)
  | negSet (fwd bwd : List IRI)
  deriving DecidableEq, Repr

/-- The verb of a triple pattern in syntax: a variable or a property path (an IRI is the
path of length one). -/
inductive Verb where
  | var (v : Var)
  | path (p : PathS)
  deriving DecidableEq, Repr

/-- A triple or property path pattern in syntax. -/
abbrev SynTriple := TV × Verb × TV

/-- DISTINCT or REDUCED on a SELECT. -/
inductive SelMod where
  | none
  | distinct
  | reduced
  deriving DecidableEq, Repr

mutual
/-- GroupGraphPattern: "{ SubSelect | GroupGraphPatternSub }". -/
inductive GGP (Fn : Type) where
  | group (els : List (Elem Fn))
  | subSelect (q : SubQ Fn)

/-- Elements of a group graph pattern (TriplesBlock and GraphPatternNotTriples). -/
inductive Elem (Fn : Type) where
  | triples (tps : List SynTriple)
  | filter (e : Expr Fn (GGP Fn))
  | optional (p : GGP Fn)
  | minus (p : GGP Fn)
  | bind (e : Expr Fn (GGP Fn)) (v : Var)
  /-- GroupOrUnionGraphPattern: one or more groups separated by UNION. -/
  | union (alts : List (GGP Fn))
  | graph (g : TV) (p : GGP Fn)
  | service (silent : Bool) (g : TV) (p : GGP Fn)
  /-- InlineData: variables and rows; `none` is UNDEF. -/
  | values (vars : List Var) (rows : List (List (Option Term)))

/-- A SELECT item: a variable or (expr AS var). -/
inductive SelItem (Fn : Type) where
  | var (v : Var)
  | as (e : Expr Fn (GGP Fn)) (v : Var)

/-- A GROUP BY condition: an expression, or (expr AS var). -/
inductive GroupCond (Fn : Type) where
  | expr (e : Expr Fn (GGP Fn))
  | as (e : Expr Fn (GGP Fn)) (v : Var)

/-- An ORDER BY condition: ascending or descending expression. -/
inductive OrderCond (Fn : Type) where
  | mk (asc : Bool) (e : Expr Fn (GGP Fn))

/-- One query level (18.1.10 Definition: Query Level, "a graph pattern, a set of group and
aggregation, and a set of solution modifiers"): SELECT [DISTINCT|REDUCED] (* | items)
WHERE pattern GROUP BY HAVING ORDER BY LIMIT OFFSET VALUES. -/
inductive SubQ (Fn : Type) where
  | mk (modifier : SelMod) (star : Bool) (items : List (SelItem Fn)) (wher : GGP Fn)
      (groupBy : List (GroupCond Fn)) (having : List (Expr Fn (GGP Fn)))
      (orderBy : List (OrderCond Fn)) (limit offset : Option Nat)
      (values : Option (List Var × List (List (Option Term))))
end

/-- A query: query form, dataset and the top query level. 18.1.10 "A query is a tree of
"query levels", where each subquery forms one query level in the tree." -/
structure Query (Fn : Type) where
  form : QueryForm
  DS : Dataset
  level : SubQ Fn

/-! ## 18.2.2.1 Expand Syntax Forms (abbreviations of the triple syntax) -/

/-- A verb before expansion: the keyword `a` or a verb. -/
inductive VerbA where
  | a
  | verb (v : Verb)

/-- "Expand abbreviations for IRIs and triple patterns given in section 4": predicate-object
lists (`;`), object lists (`,`) and the keyword `a` (rdf:type). Prefixed names, relative
IRIs, collections, `[ ]` blank nodes and literal abbreviations are handled by the full
expansion of section 4 in `Abbrev.lean` (completion pass, December 2026). -/
def expandPropertyList (s : TV) (pos : List (VerbA × List TV)) : List SynTriple :=
  pos.flatMap fun (vb, os) =>
    let v : Verb := match vb with
      | .a => .path (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")
      | .verb v => v
    os.map fun o => (s, v, o)

/-! ## 18.2.1 Variable Scope -/

/-- Union of variable lists without repetition. -/
def vunion (a b : List Var) : List Var := a ++ b.filter fun v => !a.contains v

/-- Variables of a list of TV. -/
def tvVars (xs : List TV) : List Var := TV.vars xs

section Scope
variable {Fn : Type}

mutual
/-- 18.2.1 in-scope variables of a group graph pattern. -/
def scopeGGP : GGP Fn → List Var
  | .group els => scopeEls els
  | .subSelect q => scopeSubQ q

/-- "Group { P1 P2 ... }: v is in-scope if it is in-scope in one or more of P1, P2, ..." -/
def scopeEls : List (Elem Fn) → List Var
  | [] => []
  | e :: r => vunion (scopeElem e) (scopeEls r)

/-- In-scope variables contributed by one element (18.2.1 table). -/
def scopeElem : Elem Fn → List Var
  /- "Basic Graph Pattern (BGP): v occurs in the BGP"; "Path: v occurs in the path" -/
  | .triples tps => tvVars (tps.flatMap fun (s, v, o) =>
      match v with
      | .var x => [s, .var x, o]
      | .path _ => [s, o])
  /- "use of a variable in FILTER, or in MINUS does not cause a variable to be in-scope" -/
  | .filter _ => []
  /- "OPTIONAL {P}: v is in-scope in P" -/
  | .optional p => scopeGGP p
  | .minus _ => []
  /- "BIND (expr AS v): v is in-scope" -/
  | .bind _ v => [v]
  /- "{ P1 } UNION { P2 }: v is in-scope in P1 or in-scope in P2" -/
  | .union alts => scopeAlts alts
  /- "GRAPH term { P }: v is term or v is in-scope in P" -/
  | .graph g p => vunion (tvVars [g]) (scopeGGP p)
  /- "SERVICE term {P}: v is term or v is in-scope in P" -/
  | .service _ g p => vunion (tvVars [g]) (scopeGGP p)
  /- "VALUES varlist { values }: v is in-scope if v is in varlist" -/
  | .values vs _ => vs

def scopeAlts : List (GGP Fn) → List Var
  | [] => []
  | p :: r => vunion (scopeGGP p) (scopeAlts r)

/-- "SELECT .. v .. { P }: v is in-scope"; "SELECT ... (expr AS v): v is in-scope";
"SELECT * { P }: v is in-scope in P". -/
def scopeSubQ : SubQ Fn → List Var
  | .mk _ star items wher _ _ _ _ _ _ =>
    if star then scopeGGP wher else scopeItems items

def scopeItems : List (SelItem Fn) → List Var
  | [] => []
  | .var v :: r => vunion [v] (scopeItems r)
  | .as _ v :: r => vunion [v] (scopeItems r)
end

/-- "GROUP BY (expr AS v): v is in-scope" (within the query level). -/
def groupScope : List (GroupCond Fn) → List Var
  | [] => []
  | .expr (.var v) :: r => vunion [v] (groupScope r)
  | .expr _ :: r => groupScope r
  | .as _ v :: r => vunion [v] (groupScope r)

/-! ### Scope restrictions stated in 18.2.1 -/

mutual
/-- "BIND (expr AS v) requires that the variable v is not in-scope from the preceeding
elements in the group graph pattern in which it is used."  "In SELECT, the variable v must
not be in-scope in the graph pattern of the SELECT clause, nor used in another select
expression earlier in the clause."  Checked in every nested group and query level
(EXISTS patterns inside expressions are not visited). -/
def scopeOKGGP : GGP Fn → Bool
  | .group els => scopeOKEls [] els
  | .subSelect q => scopeOKSubQ q

/-- `before`: variables in scope from the preceding elements. -/
def scopeOKEls (before : List Var) : List (Elem Fn) → Bool
  | [] => true
  | e :: r =>
    let here : Bool := match e with
      | .bind _ v => !before.contains v
      | _ => true
    here && scopeOKElem e && scopeOKEls (vunion before (scopeElem e)) r

def scopeOKElem : Elem Fn → Bool
  | .optional p => scopeOKGGP p
  | .minus p => scopeOKGGP p
  | .union alts => scopeOKAlts alts
  | .graph _ p => scopeOKGGP p
  | .service _ _ p => scopeOKGGP p
  | _ => true

def scopeOKAlts : List (GGP Fn) → Bool
  | [] => true
  | p :: r => scopeOKGGP p && scopeOKAlts r

def scopeOKSubQ : SubQ Fn → Bool
  | .mk _ _ items wher _ _ _ _ _ _ =>
    scopeOKGGP wher && scopeOKItems (scopeGGP wher) items

/-- `seen`: variables in scope in the pattern plus targets of earlier select expressions. -/
def scopeOKItems (seen : List Var) : List (SelItem Fn) → Bool
  | [] => true
  | .var _ :: r => scopeOKItems seen r
  | .as _ v :: r => !seen.contains v && scopeOKItems (v :: seen) r
end

end Scope

end Owl2Verify.SemWeb.Full.SparqlAlgebra
