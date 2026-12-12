/-!
  Owl2Verify.SemWeb.Full.DataCube.Sparql

  Local support for the RDF Data Cube Vocabulary (W3C Recommendation 16 January 2014):
  RDF terms and graphs, and a small evaluator for the fragment of SPARQL 1.1 that the
  document uses in its normalization algorithm (section 10.1, SPARQL Update `INSERT ... WHERE`)
  and in its integrity constraints (section 11.1, SPARQL `ASK`).

  The fragment (everything the 21 constraints and the 9 update statements use, nothing else):
  triple patterns with variable or constant subject and object, a variable predicate or a
  property path (`p`, `p/q`, `^p`, `p*`, `p+`), groups with `FILTER` (whole-group scope),
  `FILTER NOT EXISTS`, `UNION`, `BIND`, sub-selects with `GROUP BY`, `COUNT`, `MIN` and `HAVING`,
  and the expressions `=`, `!=`, `isIRI`, `isBlank`.

  Modelling notes.  (1) Solutions are bags (lists), as in SPARQL.  (2) `NOT EXISTS` uses
  substitution semantics.  (3) Value equality `=` of literals is simplified: numeric literals
  of the integer and decimal types are compared by value, other literals are equal if they are
  the same term, `xsd:string`, `xsd:boolean` and `xsd:date` literals that differ are unequal,
  and any other pair of distinct literals is a type error, as in SPARQL 1.1 section 17.4.1.7.
  (4) Closure paths (`*`, `+`) use a breadth-first search with fuel; the fuel (twice the number
  of triples, plus one) suffices because a shortest path visits every node at most once.
  (5) `HAVING` does not see the aliases of the select clause, as SPARQL 1.1 section 18.2.4.2
  says ("expressions projected by the SELECT clause are not visible to the HAVING clause"); the
  lenient reading of some engines (Jena, RDF4J), in which the aliases are visible, is the flag
  `Cfg.havingSeesAliases := true` (`lenientCfg`; see Observation 11).  Before the completion pass
  of December 2026 the lenient reading was the default.
  (6) `MIN` follows SPARQL 1.1 section 18.5.1.5 and the `ORDER BY` ordering, in which an error
  (an unbound value) comes first: if the expression is unbound on some solution of the group,
  the aggregate is an error (see Observation 5).
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## RDF terms and graphs -/

/-- RDF terms (RDF Concepts): IRIs, blank nodes, literals.  A literal carries its lexical form,
its datatype IRI and its language tag (empty string if none). -/
inductive Term where
  | iri (s : String)
  | bnode (s : String)
  | lit (lex : String) (dt : String) (lang : String)
  deriving DecidableEq, Repr, Inhabited

/-- An RDF triple (subject, predicate, object); generalized RDF is allowed. -/
abbrev Triple := Term × Term × Term

/-- An RDF graph, as a finite list of triples (a set: duplicates are harmless). -/
abbrev Graph := List Triple

def Term.isIri : Term → Bool
  | .iri _ => true
  | _ => false

def Term.isBlank : Term → Bool
  | .bnode _ => true
  | _ => false

/-- The nodes of a graph: subjects and objects (SPARQL 1.1 section 18.1.7, zero-length paths). -/
def Graph.nodes (g : Graph) : List Term :=
  (g.map (fun t => t.1) ++ g.map (fun t => t.2.2)).eraseDups

/-- Add a triple unless it is already there. -/
def Graph.add (g : Graph) (t : Triple) : Graph :=
  if g.contains t then g else g ++ [t]

def Graph.addAll (g : Graph) (ts : List Triple) : Graph :=
  ts.foldl Graph.add g

/-! ## Namespaces used by the document (section 3) -/

def nsRdf := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs := "http://www.w3.org/2000/01/rdf-schema#"
def nsOwl := "http://www.w3.org/2002/07/owl#"
def nsXsd := "http://www.w3.org/2001/XMLSchema#"
def nsSkos := "http://www.w3.org/2004/02/skos/core#"
def nsQb := "http://purl.org/linked-data/cube#"
def nsScovo := "http://purl.org/NET/scovo#"
def nsEg := "http://example.org/ns#"

def rdf (l : String) : Term := .iri (nsRdf ++ l)
def rdfs (l : String) : Term := .iri (nsRdfs ++ l)
def owl (l : String) : Term := .iri (nsOwl ++ l)
def xsd (l : String) : Term := .iri (nsXsd ++ l)
def skos (l : String) : Term := .iri (nsSkos ++ l)
def qb (l : String) : Term := .iri (nsQb ++ l)
def scovo (l : String) : Term := .iri (nsScovo ++ l)
def eg (l : String) : Term := .iri (nsEg ++ l)

def rdfType : Term := rdf "type"

/-- A typed literal. -/
def typed (lex dt : String) : Term := .lit lex (nsXsd ++ dt) ""

def trueLit : Term := typed "true" "boolean"
def falseLit : Term := typed "false" "boolean"
def boolLit (b : Bool) : Term := if b then trueLit else falseLit
def intLit (n : Nat) : Term := typed (toString n) "integer"

/-! ## Value equality of literals (SPARQL `=`, simplified, modelling note 3) -/

/-- Parse a decimal lexical form `[+-]?digits(.digits)?` into (mantissa, scale). -/
def parseDecimal (s : String) : Option (Int × Nat) :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let isD (c : Char) := c.isDigit
  let intPart := cs.takeWhile isD
  let rest := cs.dropWhile isD
  let (fracPart, ok) := match rest with
    | [] => ([], true)
    | '.' :: r => (r, r.all isD)
    | _ => ([], false)
  if !ok || (intPart.isEmpty && fracPart.isEmpty) then none
  else
    let digits := intPart ++ fracPart
    let m : Nat := digits.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0
    some ((if neg then -(m : Int) else (m : Int)), fracPart.length)

def numericTypes : List String :=
  [nsXsd ++ "integer", nsXsd ++ "decimal", nsXsd ++ "int", nsXsd ++ "long",
   nsXsd ++ "short", nsXsd ++ "byte", nsXsd ++ "nonNegativeInteger"]

/-- SPARQL `=` on terms: `none` is a type error. -/
def sparqlEq : Term → Term → Option Bool
  | .lit l1 d1 g1, .lit l2 d2 g2 =>
    if l1 == l2 && d1 == d2 && g1 == g2 then some true
    else if numericTypes.contains d1 && numericTypes.contains d2 then
      match parseDecimal l1, parseDecimal l2 with
      | some (m1, s1), some (m2, s2) =>
        some (decide (m1 * (10 : Int) ^ s2 = m2 * (10 : Int) ^ s1))
      | _, _ => none
    else if d1 == d2 && (d1 == nsXsd ++ "string" || d1 == nsXsd ++ "boolean" || d1 == nsXsd ++ "date")
      then some false
    else none
  | .lit .., _ => some false
  | _, .lit .. => some false
  | a, b => some (a == b)

/-- Effective boolean value of a boolean literal. -/
def ebv : Term → Option Bool
  | .lit "true" d _ => if d == nsXsd ++ "boolean" then some true else none
  | .lit "1" d _ => if d == nsXsd ++ "boolean" then some true else none
  | .lit "false" d _ => if d == nsXsd ++ "boolean" then some false else none
  | .lit "0" d _ => if d == nsXsd ++ "boolean" then some false else none
  | _ => none

/-! ## Abstract syntax of the SPARQL fragment -/

/-- Variable or constant term in a triple pattern. -/
inductive VT where
  | v (x : String)
  | c (t : Term)

/-- Property paths (SPARQL 1.1 section 9). -/
inductive Path where
  | p (iri : Term)
  | seq (a b : Path)
  | inv (a : Path)
  | star (a : Path)
  | plus (a : Path)

/-- Predicate position: a variable or a property path. -/
inductive Pred where
  | var (x : String)
  | path (p : Path)

/-- A triple pattern. -/
structure TP where
  s : VT
  p : Pred
  o : VT

/-- Aggregates used by the document. -/
inductive Agg where
  | count (x : String)
  | min (x : String)

mutual
/-- Expressions (the subset used by the document). -/
inductive Ex where
  | var (x : String)
  | const (t : Term)
  | eq (a b : Ex)
  | ne (a b : Ex)
  | isIri (a : Ex)
  | isBlank (a : Ex)
  | notExists (g : GP)

/-- Group graph patterns, as the sequence of the elements of the group; `filter` elements
apply to the whole group. -/
inductive GP where
  | nil
  | tp (t : TP) (rest : GP)
  | union (a b : GP) (rest : GP)
  | filter (e : Ex) (rest : GP)
  | bind (x : String) (e : Ex) (rest : GP)
  | sub (q : Sel) (rest : GP)

/-- Sub-select: projected variables, aggregate aliases, body, `GROUP BY` variables, `HAVING`. -/
inductive Sel where
  | mk (proj : List String) (aggs : List (String × Agg)) (body : GP)
       (groupBy : List String) (having : Option Ex)
end

/-- Evaluation configuration; see modelling note 5.  The default is SPARQL 1.1 as written. -/
structure Cfg where
  havingSeesAliases : Bool := false

/-- The lenient reading of `HAVING` (select aliases visible), as in Jena and RDF4J. -/
def lenientCfg : Cfg := { havingSeesAliases := true }

/-! ## Evaluation -/

/-- A solution mapping. -/
abbrev Sol := List (String × Term)

/-- Reachable nodes by breadth-first search (modelling note 4). -/
def reach (step : Term → List Term) : Nat → List Term → List Term → List Term
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, frontier =>
    let next := (frontier.flatMap step).eraseDups.filter (fun t => !seen.contains t)
    reach step n (seen ++ next) next

/-- Nodes reached from `s` along `p`, forwards (`fwd = true`) or backwards. -/
def evalDir (g : Graph) (fwd : Bool) : Path → Term → List Term
  | .p i, s =>
    if fwd then g.filterMap (fun t => if t.1 == s && t.2.1 == i then some t.2.2 else none)
    else g.filterMap (fun t => if t.2.2 == s && t.2.1 == i then some t.1 else none)
  | .seq a b, s =>
    if fwd then (evalDir g fwd a s).flatMap (fun y => evalDir g fwd b y)
    else (evalDir g fwd b s).flatMap (fun y => evalDir g fwd a y)
  | .inv a, s => evalDir g (!fwd) a s
  | .plus a, s => reach (evalDir g fwd a) (2 * g.length + 1) [] [s]
  | .star a, s => (s :: reach (evalDir g fwd a) (2 * g.length + 1) [] [s]).eraseDups

def VT.resolve (μ : Sol) : VT → Option Term
  | .c t => some t
  | .v x => μ.lookup x

def unify (μ : Sol) (vt : VT) (val : Term) : Option Sol :=
  match vt with
  | .c t => if t == val then some μ else none
  | .v x => match μ.lookup x with
    | some t => if t == val then some μ else none
    | none => some ((x, val) :: μ)

/-- All solutions extending `μ` that match the triple pattern `t` in `g`. -/
def matchTP (g : Graph) (μ : Sol) (t : TP) : List Sol :=
  let bindSO (μ : Sol) (s o : Term) : Option Sol :=
    match unify μ t.s s with
    | none => none
    | some μ' => unify μ' t.o o
  match t.p with
  | .var x =>
    g.filterMap (fun tr =>
      match μ.lookup x with
      | some pt => if pt == tr.2.1 then bindSO μ tr.1 tr.2.2 else none
      | none => bindSO ((x, tr.2.1) :: μ) tr.1 tr.2.2)
  | .path pa =>
    match t.s.resolve μ, t.o.resolve μ with
    | some s, _ => (evalDir g true pa s).filterMap (fun o => bindSO μ s o)
    | none, some o => (evalDir g false pa o).filterMap (fun s => bindSO μ s o)
    | none, none =>
      g.nodes.flatMap (fun s => (evalDir g true pa s).filterMap (fun o => bindSO μ s o))

/-- Compatible merge of two solution mappings. -/
def joinSol (a b : Sol) : Option Sol :=
  b.foldl (fun acc (x, t) =>
    match acc with
    | none => none
    | some m => match m.lookup x with
      | some t' => if t' == t then some m else none
      | none => some ((x, t) :: m)) (some a)

def insertGroup (key : List (Option Term)) (μ : Sol) :
    List (List (Option Term) × List Sol) → List (List (Option Term) × List Sol)
  | [] => [(key, [μ])]
  | (k, ms) :: r => if k == key then (k, ms ++ [μ]) :: r else (k, ms) :: insertGroup key μ r

/-- Minimum of two boolean literals (`false < true`); other terms are ordered by lexical form. -/
def termMin (a b : Term) : Term :=
  match a, b with
  | .lit l1 _ _, .lit l2 _ _ => if decide (l1 ≤ l2) then a else b
  | _, _ => a

def Agg.eval (rows : List Sol) : Agg → Option Term
  | .count x => some (intLit (rows.filter (fun μ => (μ.lookup x).isSome)).length)
  | .min x =>
    -- modelling note 6: an error (unbound value) in the group makes `MIN` an error
    if rows.any (fun μ => (μ.lookup x).isNone) then none else
    match rows.filterMap (fun μ => μ.lookup x) with
    | [] => none
    | t :: ts => some (ts.foldl termMin t)

mutual
/-- Evaluate an expression; `none` is an error or an unbound variable. -/
def evalEx (cfg : Cfg) (g : Graph) (μ : Sol) : Ex → Option Term
  | .var x => μ.lookup x
  | .const t => some t
  | .eq a b =>
    match evalEx cfg g μ a, evalEx cfg g μ b with
    | some x, some y => (sparqlEq x y).map boolLit
    | _, _ => none
  | .ne a b =>
    match evalEx cfg g μ a, evalEx cfg g μ b with
    | some x, some y => (sparqlEq x y).map (fun r => boolLit (!r))
    | _, _ => none
  | .isIri a => (evalEx cfg g μ a).map (fun t => boolLit t.isIri)
  | .isBlank a => (evalEx cfg g μ a).map (fun t => boolLit t.isBlank)
  | .notExists gp => some (boolLit (evalGP cfg g gp [μ]).isEmpty)

/-- Evaluate a group with incoming solutions `sols`.  A `filter` element is applied to the
result of the rest of the group, so that it has the scope of the whole group. -/
def evalGP (cfg : Cfg) (g : Graph) : GP → List Sol → List Sol
  | .nil, sols => sols
  | .tp t rest, sols => evalGP cfg g rest (sols.flatMap (fun μ => matchTP g μ t))
  | .union a b rest, sols =>
    evalGP cfg g rest
      (sols.flatMap (fun μ => evalGP cfg g a [μ] ++ evalGP cfg g b [μ]))
  | .filter e rest, sols =>
    (evalGP cfg g rest sols).filter (fun μ => (evalEx cfg g μ e).bind ebv == some true)
  | .bind x e rest, sols =>
    evalGP cfg g rest
      (sols.map (fun μ => match evalEx cfg g μ e with
        | some v => (x, v) :: μ
        | none => μ))
  | .sub q rest, sols =>
    let rows := evalSel cfg g q
    evalGP cfg g rest (sols.flatMap (fun μ => rows.filterMap (fun r => joinSol μ r)))

/-- Evaluate a sub-select (SPARQL 1.1 section 18.2.4: grouping, aggregation, `HAVING`). -/
def evalSel (cfg : Cfg) (g : Graph) : Sel → List Sol
  | .mk proj aggs body groupBy having =>
    let sols := evalGP cfg g body [[]]
    if aggs.isEmpty && groupBy.isEmpty then
      sols.map (fun μ => proj.filterMap (fun x => (μ.lookup x).map (fun t => (x, t))))
    else
      let keyOf (μ : Sol) : List (Option Term) := groupBy.map (fun x => μ.lookup x)
      let groups : List (List (Option Term) × List Sol) :=
        if groupBy.isEmpty then [([], sols)]
        else sols.foldl (fun acc μ => insertGroup (keyOf μ) μ acc) []
      let rows : List Sol := groups.map (fun (key, ms) =>
        let keyBind : Sol := (groupBy.zip key).filterMap (fun (x, o) => o.map (fun t => (x, t)))
        let aggBind : Sol := aggs.filterMap (fun (a, ag) => (ag.eval ms).map (fun t => (a, t)))
        (keyBind, aggBind)) |>.map (fun (kb, ab) => kb ++ ab)
      let rows := rows.filter (fun r =>
        match having with
        | none => true
        | some h =>
          let scope : Sol := if cfg.havingSeesAliases then r else
            r.filter (fun p => !(aggs.any (fun a => a.1 == p.1)))
          (evalEx cfg g scope h).bind ebv == some true)
      rows.map (fun r => proj.filterMap (fun x => (r.lookup x).map (fun t => (x, t))) ++
        aggs.filterMap (fun a => (r.lookup a.1).map (fun t => (a.1, t))))
end

/-- `ASK { gp }`: true iff the pattern has a solution. -/
def ask (g : Graph) (gp : GP) (cfg : Cfg := {}) : Bool :=
  !(evalGP cfg g gp [[]]).isEmpty

/-! ## SPARQL Update: `INSERT { template } WHERE { pattern }` -/

/-- A triple template of an `INSERT` clause. -/
structure TT where
  s : VT
  p : VT
  o : VT

/-- One `INSERT { template } WHERE { body }` operation. -/
structure Update where
  template : List TT
  body : GP

/-- Apply an update: the pattern is evaluated on the graph as it is before the operation, then
the instantiated template triples are added (triples with an unbound variable are skipped). -/
def Update.apply (u : Update) (g : Graph) (cfg : Cfg := {}) : Graph :=
  let sols := evalGP cfg g u.body [[]]
  let ts : List Triple := sols.flatMap (fun μ => u.template.filterMap (fun t =>
    match t.s.resolve μ, t.p.resolve μ, t.o.resolve μ with
    | some s, some p, some o => some (s, p, o)
    | _, _, _ => none))
  g.addAll ts

/-- A sequence of update operations applied in turn (`;`). -/
def applyUpdates (us : List Update) (g : Graph) (cfg : Cfg := {}) : Graph :=
  us.foldl (fun g u => u.apply g cfg) g

/-! ## Notation helpers for writing patterns -/

/-- Elements of a group, written in the order of the query text. -/
inductive El where
  | tp (t : TP)
  | filter (e : Ex)
  | union (a b : GP)
  | bind (x : String) (e : Ex)
  | sub (q : Sel)

/-- Build a group graph pattern from its elements. -/
def grp : List El → GP
  | [] => .nil
  | .tp t :: r => .tp t (grp r)
  | .filter e :: r => .filter e (grp r)
  | .union a b :: r => .union a b (grp r)
  | .bind x e :: r => .bind x e (grp r)
  | .sub q :: r => .sub q (grp r)

/-- A variable. -/
def V (x : String) : VT := .v x
/-- A constant. -/
def C (t : Term) : VT := .c t
/-- An IRI as a path. -/
def I (t : Term) : Path := .p t
/-- Path sequence `a/b`. -/
def sq (a b : Path) : Path := .seq a b
/-- Triple pattern with a path predicate. -/
def T (s : VT) (p : Path) (o : VT) : El := .tp ⟨s, .path p, o⟩
/-- Triple pattern with a variable predicate. -/
def Tv (s : VT) (x : String) (o : VT) : El := .tp ⟨s, .var x, o⟩
/-- `s a c`. -/
def isA (s : VT) (c : Term) : El := T s (I rdfType) (C c)

end Owl2Verify.SemWeb.Full.DataCube
