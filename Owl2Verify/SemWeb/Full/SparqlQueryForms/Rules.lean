import Owl2Verify.SemWeb.Full.SparqlQueryForms.Run

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Rules

  The restrictions that sections 4 to 13 and 19 state in prose, as decidable checks on the
  parsed query (each `Bool`-valued; a query satisfies the restriction when the check is
  `true`), and a printer for algebra expressions used to compare translations.

  * 4.1.4, 5.1.1, 19.6: a blank node label is used in only one basic graph pattern;
  * 10.1, 18.2.1, 19.8 note 13: the three formulations of the BIND restriction;
  * 11: aggregates must be aliased; AS variables of aggregate projections are new;
  * 11.4: aggregate projection restrictions;
  * 19.5: BASE absolute, PREFIX not re-declared, IRI references conform to RFC 3987
    (parameter);
  * 19.8 notes 11, 12, 14, 15 (VALUES arity, SELECT AS scope, where aggregates may occur,
    DISTINCT only for custom aggregates).
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## Variables mentioned in syntax -/

mutual
/-- Every variable occurring in an expression (including inside EXISTS patterns). -/
def mentionedE : Nat → Expr GGP → List Var
  | 0, _ => []
  | f + 1, e =>
    match e with
    | .var v => [v]
    | .const _ => []
    | .bin _ a b => mentionedE f a ++ mentionedE f b
    | .un _ a => mentionedE f a
    | .inE _ a l => mentionedE f a ++ l.flatMap (mentionedE f)
    | .call _ l => l.flatMap (mentionedE f)
    | .func _ _ l => l.flatMap (mentionedE f)
    | .exists _ p => mentionedG f p
    | .agg _ _ a _ => (a.map (mentionedE f)).getD []

/-- Every variable occurring in a group graph pattern. -/
def mentionedG : Nat → GGP → List Var
  | 0, _ => []
  | f + 1, .group els => els.flatMap (mentionedEl f)
  | f + 1, .sub (.mk _ _ items w gb hv ob _ _ vals) =>
    items.flatMap (fun | .var v => [v] | .as e v => v :: mentionedE f e) ++ mentionedG f w ++
    gb.flatMap (fun | .expr e => mentionedE f e | .as e v => v :: mentionedE f e) ++
    hv.flatMap (mentionedE f) ++ ob.flatMap (fun | .mk _ e => mentionedE f e) ++
    (match vals with | some (vs, _) => vs | none => [])

/-- Every variable occurring in an element. -/
def mentionedEl : Nat → Elem → List Var
  | 0, _ => []
  | f + 1, el =>
    match el with
    | .triples ts => ts.flatMap fun (s, p, o) =>
        tvVars [s, o] ++ (match p with | .var v => [v] | .path _ => [])
    | .union alts => alts.flatMap (mentionedG f)
    | .optional p => mentionedG f p
    | .minus p => mentionedG f p
    | .graph g p => tvVars [g] ++ mentionedG f p
    | .service _ g p => tvVars [g] ++ mentionedG f p
    | .filter e => mentionedE f e
    | .bind e v => v :: mentionedE f e
    | .values vs _ => vs
end

/-! ## Visiting all groups and query levels -/

mutual
/-- All element lists of groups (the group itself and every nested group, including groups
inside EXISTS, OPTIONAL, MINUS, GRAPH, SERVICE, UNION and subqueries). -/
def allGroups : Nat → GGP → List (List Elem)
  | 0, _ => []
  | f + 1, .group els => els :: els.flatMap (groupsEl f)
  | f + 1, .sub q => groupsSel f q

def groupsEl : Nat → Elem → List (List Elem)
  | 0, _ => []
  | f + 1, el =>
    match el with
    | .union alts => alts.flatMap (allGroups f)
    | .optional p | .minus p | .graph _ p | .service _ _ p => allGroups f p
    | .filter e | .bind e _ => groupsE f e
    | _ => []

def groupsE : Nat → Expr GGP → List (List Elem)
  | 0, _ => []
  | f + 1, e =>
    match e with
    | .exists _ p => allGroups f p
    | .bin _ a b => groupsE f a ++ groupsE f b
    | .un _ a => groupsE f a
    | .inE _ a l => groupsE f a ++ l.flatMap (groupsE f)
    | .call _ l | .func _ _ l => l.flatMap (groupsE f)
    | _ => []

def groupsSel : Nat → Sel → List (List Elem)
  | 0, _ => []
  | f + 1, .mk _ _ items w gb hv ob _ _ _ =>
    allGroups f w ++ items.flatMap (fun | .as e _ => groupsE f e | .var _ => []) ++
    gb.flatMap (fun | .expr e | .as e _ => groupsE f e) ++ hv.flatMap (groupsE f) ++
    ob.flatMap (fun | .mk _ e => groupsE f e)
end

mutual
/-- All query levels (the top level and every subquery). -/
def allSels : Nat → Sel → List Sel
  | 0, _ => []
  | f + 1, q@(.mk _ _ _ w _ _ _ _ _ _) => q :: subsG f w

def subsG : Nat → GGP → List Sel
  | 0, _ => []
  | f + 1, .sub q => allSels f q
  | f + 1, .group els => els.flatMap (subsEl f)

def subsEl : Nat → Elem → List Sel
  | 0, _ => []
  | f + 1, el =>
    match el with
    | .union alts => alts.flatMap (subsG f)
    | .optional p | .minus p | .graph _ p | .service _ _ p => subsG f p
    | .filter e | .bind e _ => subsE f e
    | _ => []

def subsE : Nat → Expr GGP → List Sel
  | 0, _ => []
  | f + 1, e =>
    match e with
    | .exists _ p => subsG f p
    | .bin _ a b => subsE f a ++ subsE f b
    | .un _ a => subsE f a
    | .inE _ a l => subsE f a ++ l.flatMap (subsE f)
    | .call _ l | .func _ _ l => l.flatMap (subsE f)
    | _ => []
end

/-- The query levels of a query. -/
def Query.levels (q : Query) : List Sel := allSels 1000 q.level

/-- The group element lists of a query. -/
def Query.groups (q : Query) : List (List Elem) :=
  q.levels.flatMap fun (.mk _ _ _ w _ _ _ _ _ _) => (allGroups 1000 w)

/-! ## 4.1.4, 5.1.1, 19.6 Blank node labels -/

/-- The basic graph patterns of a group: 5.1 "A sequence of triple patterns, with optional
filters, comprises a single basic graph pattern. Any other graph pattern terminates a basic
graph pattern." Consecutive TriplesBlocks separated only by FILTERs form one BGP. -/
def groupBGPs (els : List Elem) : List (List PTriple) :=
  let rec go : List Elem → List PTriple → List (List PTriple)
    | [], cur => if cur.isEmpty then [] else [cur]
    | .triples ts :: r, cur => go r (cur ++ ts)
    | .filter _ :: r, cur => go r cur
    | _ :: r, cur => (if cur.isEmpty then [] else [cur]) ++ go r []
  go els []

/-- Blank node labels written in a BGP (pattern blank nodes ".l<label>"). -/
def bgpLabels (ts : List PTriple) : List Str :=
  (ts.flatMap fun (s, _, o) => [s, o].filterMap fun
    | .term (.bnode l) => if isPrefixOfL k!".l" l then some (l.drop 2) else none
    | _ => none).eraseDups

/-- Pairwise disjointness of a list of lists. -/
def pairwiseDisjoint (ls : List (List Str)) : Bool :=
  let rec go : List (List Str) → Bool
    | [] => true
    | l :: r => r.all (fun m => l.all fun x => !m.contains x) && go r
  go ls

/-- 4.1.4 "The same blank node label cannot be used in two different basic graph patterns in
the same query." 5.1.1 "A label can be used in only a single basic graph pattern in any
query." 19.6 "The same blank node label can not be used in: two basic graph patterns in a
SPARQL Query". (errata-query-17 proposes allowing reuse across property paths; the check
below follows the Recommendation text: every TriplesBlock counts, paths included.) -/
def bnodeLabelsOK (q : Query) : Bool :=
  pairwiseDisjoint ((q.groups.flatMap groupBGPs).map bgpLabels)

/-! ## 10.1 BIND -/

/-- Check a BIND restriction for every BIND of every group: `used els v` says whether `v`
counts as already used by the elements `els` preceding the BIND. -/
def bindCheck (used : List Elem → Var → Bool) (els : List Elem) : Bool :=
  let rec go : List Elem → List Elem → Bool
    | [], _ => true
    | .bind _ v :: r, pre => !used pre v && go r (pre ++ [.bind (.const (.iri [])) v])
    | e :: r, pre => go r (pre ++ [e])
  go els []

/-- 10.1 "The variable introduced by the BIND clause must not have been used in the group
graph pattern up to the point of use in BIND": every variable occurring anywhere in the
preceding elements counts. -/
def bindOK_10_1 (q : Query) : Bool :=
  q.groups.all (bindCheck fun pre v => (pre.flatMap (mentionedEl 1000)).contains v)

/-- 18.2.1 "BIND (expr AS v) requires that the variable v is not in-scope from the
preceeding elements in the group graph pattern in which it is used." -/
def bindOK_18_2_1 (q : Query) : Bool :=
  q.groups.all (bindCheck fun pre v => (scopeEls 1000 pre).contains v)

/-- 19.8 note 13 "The variable assigned in a BIND clause must not be already in-use within
the immediately preceding TriplesBlock within a GroupGraphPattern." -/
def bindOK_19_8 (q : Query) : Bool :=
  q.groups.all (bindCheck fun pre v =>
    match pre.getLast? with
    | some (.triples ts) => (mentionedEl 1000 (.triples ts)).contains v
    | _ => false)

/-! ## 11 Aggregates -/

/-- Aggregates occur only where 19.8 note 14 allows them: "Aggregate functions may only be
used in SELECT, HAVING and ORDER BY clauses" (not in FILTER, BIND, GROUP BY, or
patterns), and 11 "aggregate expressions are required to be aliased ... in order to project
them" (a SELECT item that is an aggregate is necessarily (expr AS var) in the grammar). -/
def aggPlacementOK (q : Query) : Bool :=
  q.groups.all (fun els => els.all fun
    | .filter e | .bind e _ => !hasAgg 1000 e
    | _ => true) &&
  q.levels.all fun (.mk _ _ _ _ gb _ _ _ _ _) =>
    gb.all fun | .expr e | .as e _ => !hasAgg 1000 e

/-- Does a query level use aggregates (GROUP BY or an aggregate in SELECT, HAVING, ORDER BY,
18.2.4.1)? -/
def Sel.usesAggregates : Sel → Bool
  | .mk _ _ items _ gb hv ob _ _ _ =>
    !gb.isEmpty || items.any (fun | .as e _ => hasAgg 1000 e | .var _ => false) ||
    hv.any (hasAgg 1000) || ob.any fun | .mk _ e => hasAgg 1000 e

/-- 11.4 "In a query level which uses aggregates, only expressions consisting of aggregates
and constants may be projected, with one exception. When GROUP BY is given with one or more
simple expressions consisting of just a variable, those variables may be projected from the
level." With the remark of 11.4 that "with GROUP BY (STR(?z) AS ?strZ) it would be possible
to project ?strZ", the variables of GROUP BY (expr AS v) count as such simple variables.
SELECT * is not allowed in such a level (nothing could be projected). -/
def aggProjectionOK (s : Sel) : Bool :=
  match s with
  | .mk _ star items _ gb _ _ _ _ _ =>
    if !s.usesAggregates then true else
    let gvars := gb.filterMap fun | .expr (.var v) => some v | .as _ v => some v | _ => none
    !star && items.all fun
      | .var v => gvars.contains v
      | .as e _ => (exprVars 1000 e).isEmpty

/-- 11 "It is an error for aggregates to project variables with a name already used in other
aggregate projections, or in the WHERE clause." -/
def aggAliasOK (s : Sel) : Bool :=
  match s with
  | .mk _ _ items w _ _ _ _ _ _ =>
    let whereVars := mentionedG 1000 w
    let targets := items.filterMap fun | .as e v => if hasAgg 1000 e then some v else none
                                       | .var _ => none
    targets.eraseDups.length == targets.length && targets.all fun v => !whereVars.contains v

/-! ## 19.5 IRI references, BASE and PREFIX -/

/-- 19.5 "Base IRIs declared with the BASE keyword must be absolute IRIs." -/
def baseAbsoluteOK (q : Query) : Bool := q.prologue.baseDecls.all isAbsoluteIRI

/-- 19.5 "A prefix declared with the PREFIX keyword may not be re-declared in the same
query." -/
def prefixNotRedeclaredOK (q : Query) : Bool :=
  let ps := q.prologue.prefixes.map Prod.fst
  ps.eraseDups.length == ps.length

/-- 19.5 "Text matched by the IRIREF production and PrefixedName (after prefix expansion)
production, after escape processing, must conform to the generic syntax of IRI references
in section 2.2 of RFC 3987". RFC 3987 is a parameter: `isIRIRef` decides the syntax of an IRI
reference. Checked on every IRIREF token of a request string. -/
def iriRefsOK (isIRIRef : Str → Bool) (s : Str) : Bool :=
  match tokenize s with
  | .ok ts => ts.all fun t => t.kind != .IRIREF || isIRIRef (iriRefValue t.text)
  | .error _ => false

/-! ## 19.8 notes 11, 12, 15 -/

/-- 19.8 note 11 "The number of variables in the variable list of VALUES block must be the
same as the number of each list of associated values in the DataBlock." -/
def valuesArityOK (q : Query) : Bool :=
  let ok : List Var → List (List (Option Term)) → Bool := fun vs rows =>
    rows.all (·.length == vs.length)
  q.groups.all (fun els => els.all fun | .values vs rows => ok vs rows | _ => true) &&
  q.levels.all fun (.mk _ _ _ _ _ _ _ _ _ vals) =>
    match vals with | some (vs, rows) => ok vs rows | none => true

/-- 19.8 note 12 "Variables introduced by AS in a SELECT clause must not already be
in-scope", read with 18.2.4.4: not in-scope in the WHERE pattern and not the target of an
earlier AS of the same clause. -/
def selectAsOK (s : Sel) : Bool :=
  match s with
  | .mk _ _ items w _ _ _ _ _ _ =>
    let inScope := scopeGGP 1000 w
    let rec go : List SelItem → List Var → Bool
      | [], _ => true
      | .as _ v :: r, seen => !inScope.contains v && !seen.contains v && go r (seen ++ [v])
      | .var v :: r, seen => go r (seen ++ [v])
    go items []

/-- 19.8 note 15 "Only custom aggregate functions use the DISTINCT keyword in a function
call." `isCustomAgg` (a parameter) tells which IRIs denote custom aggregates. -/
def distinctCallOK (isCustomAgg : IRI → Bool) (q : Query) : Bool :=
  let rec chk : Nat → Expr GGP → Bool
    | 0, _ => true
    | f + 1, e =>
      match e with
      | .func i d l => (!d || isCustomAgg i) && l.all (chk f)
      | .bin _ a b => chk f a && chk f b
      | .un _ a => chk f a
      | .inE _ a l => chk f a && l.all (chk f)
      | .call _ l => l.all (chk f)
      | .agg _ _ (some a) _ => chk f a
      | _ => true
  q.groups.all (fun els => els.all fun | .filter e | .bind e _ => chk 1000 e | _ => true) &&
  q.levels.all fun (.mk _ _ items _ _ hv ob _ _ _) =>
    items.all (fun | .as e _ => chk 1000 e | .var _ => true) && hv.all (chk 1000) &&
    ob.all fun | .mk _ e => chk 1000 e

/-- All the restrictions of sections 4-13 and 19 on a parsed query (with the 10.1 reading
of BIND and RFC 3987 / custom aggregates as parameters). -/
def Query.wf (isCustomAgg : IRI → Bool) (q : Query) : Bool :=
  bnodeLabelsOK q && bindOK_10_1 q && aggPlacementOK q && valuesArityOK q &&
  baseAbsoluteOK q && prefixNotRedeclaredOK q && distinctCallOK isCustomAgg q &&
  q.levels.all fun s => aggProjectionOK s && aggAliasOK s && selectAsOK s

/-! ## Printing algebra expressions (for comparing translations) -/

/-- Rendering of a term. -/
def termStr : Term → Str
  | .iri i => ['<'] ++ i ++ ['>']
  | .lit l => ['"'] ++ l.lex ++ ['"'] ++ (match l.lang with | some t => '@' :: t | none => []) ++
      (match l.dt with | some d => k!"^^<" ++ d ++ ['>'] | none => [])
  | .bnode b => k!"_:" ++ b

def tvStr : TV → Str
  | .var v => '?' :: v
  | .term t => termStr t

/-- Join with a separator. -/
def joinStr (sep : Str) : List Str → Str
  | [] => []
  | x :: r => r.foldl (fun acc y => acc ++ sep ++ y) x

def pathStr : PathA → Str
  | .link i => k!"link(<" ++ i ++ k!">)"
  | .inv p => k!"inv(" ++ pathStr p ++ k!")"
  | .seq p q => k!"seq(" ++ pathStr p ++ k!", " ++ pathStr q ++ k!")"
  | .alt p q => k!"alt(" ++ pathStr p ++ k!", " ++ pathStr q ++ k!")"
  | .zeroOrMore p => k!"ZeroOrMorePath(" ++ pathStr p ++ k!")"
  | .oneOrMore p => k!"OneOrMorePath(" ++ pathStr p ++ k!")"
  | .zeroOrOne p => k!"ZeroOrOnePath(" ++ pathStr p ++ k!")"
  | .nps s => k!"NPS({" ++ joinStr k!", " (s.map fun i => ['<'] ++ i ++ ['>']) ++ k!"})"

mutual
/-- An S-expression rendering of an algebra expression. -/
def algStr : Nat → Alg → Str
  | 0, _ => k!"…"
  | f + 1, a =>
    match a with
    | .bgp ts => k!"BGP(" ++ joinStr k!" . " (ts.map fun (s, p, o) =>
        tvStr s ++ [' '] ++ tvStr p ++ [' '] ++ tvStr o) ++ k!")"
    | .path x p y => k!"Path(" ++ tvStr x ++ k!", " ++ pathStr p ++ k!", " ++ tvStr y ++ k!")"
    | .join x y => k!"Join(" ++ algStr f x ++ k!", " ++ algStr f y ++ k!")"
    | .leftJoin x y e => k!"LeftJoin(" ++ algStr f x ++ k!", " ++ algStr f y ++ k!", " ++
        exprStr f e ++ k!")"
    | .filter e x => k!"Filter(" ++ exprStr f e ++ k!", " ++ algStr f x ++ k!")"
    | .union x y => k!"Union(" ++ algStr f x ++ k!", " ++ algStr f y ++ k!")"
    | .minus x y => k!"Minus(" ++ algStr f x ++ k!", " ++ algStr f y ++ k!")"
    | .graph g x => k!"Graph(" ++ tvStr g ++ k!", " ++ algStr f x ++ k!")"
    | .service s g x => k!"Service(" ++ (if s then k!"silent, " else []) ++ tvStr g ++ k!", " ++
        algStr f x ++ k!")"
    | .extend x v e => k!"Extend(" ++ algStr f x ++ k!", ?" ++ v ++ k!", " ++ exprStr f e ++ k!")"
    | .table rows => k!"Table(" ++ natChars rows.length ++ k!" rows)"
    | .groupAgg ks ags x => k!"AggregateJoin(Group((" ++ joinStr k!", " (ks.map (exprStr f)) ++
        k!"), " ++ algStr f x ++ k!"), " ++ joinStr k!", " (ags.map fun (v, s) =>
          '?' :: v ++ k!"=" ++ s.name ++ ['('] ++ (match s.arg with
            | some e => exprStr f e | none => ['*']) ++ [')']) ++ k!")"
    | .orderBy x cs => k!"OrderBy(" ++ algStr f x ++ k!", " ++ joinStr k!", " (cs.map fun (b, e) =>
        (if b then k!"ASC(" else k!"DESC(") ++ exprStr f e ++ k!")") ++ k!")"
    | .project x vs => k!"Project(" ++ algStr f x ++ k!", {" ++ joinStr k!", " (vs.map ('?' :: ·)) ++
        k!"})"
    | .distinct x => k!"Distinct(" ++ algStr f x ++ k!")"
    | .reduced x => k!"Reduced(" ++ algStr f x ++ k!")"
    | .slice x s l => k!"Slice(" ++ algStr f x ++ k!", " ++ natChars s ++ k!", " ++
        (match l with | some n => natChars n | none => ['_']) ++ k!")"
    | .toMultiset x => k!"ToMultiSet(" ++ algStr f x ++ k!")"

def exprStr : Nat → Expr Alg → Str
  | 0, _ => k!"…"
  | f + 1, e =>
    match e with
    | .var v => '?' :: v
    | .const t => termStr t
    | .bin op a b => ['('] ++ exprStr f a ++ [' '] ++ op ++ [' '] ++ exprStr f b ++ [')']
    | .un op a => op ++ exprStr f a
    | .inE ng a l => exprStr f a ++ (if ng then k!" NOT IN (" else k!" IN (") ++
        joinStr k!", " (l.map (exprStr f)) ++ [')']
    | .call nm l => nm ++ ['('] ++ joinStr k!", " (l.map (exprStr f)) ++ [')']
    | .func i _ l => ['<'] ++ i ++ ['>', '('] ++ joinStr k!", " (l.map (exprStr f)) ++ [')']
    | .exists ng p => (if ng then k!"fn:not(exists(" else k!"exists(") ++ algStr f p ++
        (if ng then k!"))" else k!")")
    | .agg nm _ a _ => nm ++ ['('] ++ (match a with | some x => exprStr f x | none => ['*']) ++ [')']
end

/-- The algebra expression of a query string, rendered; or the error. -/
def algebraOf (s : Str) : Str :=
  match parseQuery s >>= translateQuery with
  | .ok a => algStr 1000 a
  | .error e => k!"error: " ++ e

/-- The algebra of the WHERE pattern of a query (translate + simplify), rendered. -/
def patternAlgebraOf (s : Str) : Str :=
  match parseQuery s with
  | .ok q =>
    match q.level with
    | .mk _ _ _ w _ _ _ _ _ _ =>
      match (trGGP 1000 w).run {} with
      | .ok (a, _) => algStr 1000 (simpA 1000 a)
      | .error e => k!"error: " ++ e
  | .error e => k!"error: " ++ e

end Owl2Verify.SemWeb.Full.SparqlQueryForms
