import Owl2Verify.SemWeb.Full.Sparql12.Algebra
import Owl2Verify.SemWeb.Full.Sparql12.Syntax

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Translate

  SPARQL 1.2 Query 18.3 "Translation to the Algebraic Syntax", the new or changed steps:
  18.3.1 variable scope (variables inside nested triple patterns), 18.3.2 the step list with
  18.3.2.2 blank-node replacement (BV), 18.3.2.4 property path expressions, 18.3.2.5 property
  path patterns (endpoints may be triple patterns; recursive application, Issue 226),
  18.3.2.6 BGPs free of blank nodes, 18.3.2.7 group graph patterns starting from
  ContextSolution, 18.3.2.8 filters, 18.3.2.9 simplification, 18.3.4.4 SELECT expressions with
  VS' = VS \ BV, 18.3.5 solution modifiers (Slice(M, 0, limit) for LIMIT only).
  Grouping and aggregation translation (18.3.4.1, unchanged apart from editorial issues) is not
  modelled here.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## 18.3.2.4 Property path expressions -/

/-- Property path expressions of the query string ([94]-[102]). `neg` is `!( ... )`, each item
an IRI or `^IRI` (`true` = inverse). -/
inductive SPath where
  | iri (i : Iri)
  | inv (p : SPath)
  | neg (items : List (Bool × Iri))
  | seq (a b : SPath)
  | alt (a b : SPath)
  | star (p : SPath)
  | plus (p : SPath)
  | opt (p : SPath)
  deriving Repr

/-- 18.3.2.4 table: iri → Link(iri); ^path → Inv(path); !(:iri1|...|:irin) → NPS({...});
!(^:iri1|...|^:irin) → Inv(NPS({...})); mixed → Alt(NPS(fwd), Inv(NPS(inv))); / → Seq; | → Alt;
* → ZeroOrMorePath; + → OneOrMorePath; ? → ZeroOrOnePath. -/
def SPath.tr : SPath → PPE
  | .iri i => .link i
  | .inv p => .inv p.tr
  | .neg items =>
      let fwd := items.filterMap fun (b, i) => if b then none else some i
      let bwd := items.filterMap fun (b, i) => if b then some i else none
      if bwd.isEmpty then .nps fwd
      else if fwd.isEmpty then .inv (.nps bwd)
      else .alt (.nps fwd) (.inv (.nps bwd))
  | .seq a b => .seq a.tr b.tr
  | .alt a b => .alt a.tr b.tr
  | .star p => .zeroOrMore p.tr
  | .plus p => .oneOrMore p.tr
  | .opt p => .zeroOrOne p.tr

/-! ## 18.3.2.5 Property path patterns -/

/-- The fresh variable `var` of the Seq row ("?_V" in the examples). -/
def pathVar (n : Nat) : Var := ⟨"_:V" ++ toString n⟩

/-- An item produced by this step: a triple pattern or Path(x, ppe, y). -/
inductive PAtom where
  | tp (t : TriplePattern)
  | path (x : PNode) (p : PPE) (y : PNode)
  deriving DecidableEq, Repr

/-- 18.3.2.5 table, "Translations earlier in the table are applied in preference":
x Link(iri) y → x iri y; x Inv(iri) y → y iri x; x Seq(ppe1, ppe2) y → x ppe1 var . var ppe2 y
(applied again to both halves, the reading proposed in Issue 226); x ppe y → Path(x, ppe, y).
Returns the atoms and the next fresh-variable counter. -/
def trPathPattern : PNode → PPE → PNode → Nat → List PAtom × Nat
  | x, .link i, y, n => ([.tp ⟨x, .term (.iri i), y⟩], n)
  | x, .inv (.link i), y, n => ([.tp ⟨y, .term (.iri i), x⟩], n)
  | x, .seq a b, y, n =>
      let v : PNode := .var (pathVar n)
      let (l1, n1) := trPathPattern x a v (n + 1)
      let (l2, n2) := trPathPattern v b y n1
      (l1 ++ l2, n2)
  | x, p, y, n => ([.path x p y], n)

/-! ## Graph patterns of the query string -/

/-- The group graph pattern forms of 18.3 (after 18.3.2.1 expansion of syntax forms, so triple
blocks are lists of triple patterns, possibly with blank nodes).  Expressions are already
algebraic (EXISTS patterns already translated); `subSelect` is an already translated
sub-query. -/
inductive GP where
  | triples (B : BGP)
  | pathPat (x : PNode) (p : SPath) (y : PNode)
  | group (elts : List GP)
  | unionG (alts : List GP)
  | optional (g : GP)
  | minusG (g : GP)
  | filterG (e : Expr)
  | bindG (e : Expr) (v : Var)
  | graphG (x : PNode) (g : GP)
  | values (vs : List Var) (rows : List (List (Option Term)))
  | subSelect (A : Alg) (projected : List Var)

mutual
/-- 18.3.2.2 "all mentions of blank nodes in the group graph pattern are replaced by fresh
variables" (also inside nested triple patterns and path endpoints). -/
def GP.replB : GP → GP
  | .triples B => .triples B.replB
  | .pathPat x p y => .pathPat x.replB p y.replB
  | .group l => .group (GP.replBL l)
  | .unionG l => .unionG (GP.replBL l)
  | .optional g => .optional g.replB
  | .minusG g => .minusG g.replB
  | .graphG x g => .graphG x g.replB
  | .filterG e => .filterG e
  | .bindG e v => .bindG e v
  | .values vs rows => .values vs rows
  | .subSelect A pv => .subSelect A pv
def GP.replBL : List GP → List GP
  | [] => []
  | g :: r => g.replB :: GP.replBL r
end

mutual
/-- The set BV of fresh variables introduced by 18.3.2.2. -/
def GP.BV : GP → List Var
  | .triples B => B.BV
  | .pathPat x _ y => (x.bnodes ++ y.bnodes).map bnodeVar
  | .group l => GP.BVL l
  | .unionG l => GP.BVL l
  | .optional g | .minusG g | .graphG _ g => g.BV
  | .filterG _ | .bindG _ _ | .values _ _ | .subSelect _ _ => []
def GP.BVL : List GP → List Var
  | [] => []
  | g :: r => g.BV ++ GP.BVL r
end

mutual
/-- 18.3.1 in-scope variables ("Variable occurrence within BGPs and paths includes variables
that occur within nested triple patterns"); FILTER and MINUS contribute none. -/
def GP.inScope : GP → List Var
  | .triples B => B.vars
  | .pathPat x _ y => x.vars ++ y.vars
  | .group l => GP.inScopeL l
  | .unionG l => GP.inScopeL l
  | .optional g => g.inScope
  | .minusG _ | .filterG _ => []
  | .bindG _ v => [v]
  | .graphG x g => x.vars ++ g.inScope
  | .values vs _ => vs
  | .subSelect _ pv => pv
def GP.inScopeL : List GP → List Var
  | [] => []
  | g :: r => g.inScope ++ GP.inScopeL r
end

/-- 18.3.1 "BIND (expr AS v) requires that the variable v is not in-scope from the preceeding
elements in the group graph pattern in which it is used." -/
def bindsOk : List GP → List Var → Bool
  | [], _ => true
  | .bindG _ v :: r, seen => !seen.contains v && bindsOk r (v :: seen)
  | g :: r, seen => bindsOk r (seen ++ g.inScope)

/-! ## 18.3.2.6-18.3.2.9 Translation of graph patterns -/

def trueE : Expr := .const trueLit
def Z : Alg := .bgp []

/-- 18.3.2.7 "If the form is InlineData ... a solution mapping from the variable in the
corresponding position ..., omitting a binding if the DataBlockValue is the word UNDEF". -/
def inlineData (vs : List Var) (rows : List (List (Option Term))) : List Mu :=
  rows.map fun row => Mu.ofList ((vs.zip row).filterMap fun (v, t?) => t?.map (v, ·))

/-- 18.3.2.8 "Let X := Conjunction of expressions in FS". -/
def conj : List Expr → Expr
  | [] => trueE
  | [e] => e
  | e :: r => .and e (conj r)

/-- Collect atoms of adjacent triple/path elements into BGP / Path algebra expressions
(18.3.2.6 "any adjacent triple patterns are collected together to form a basic graph
pattern"). -/
def atomsToAlg : List PAtom → List Alg
  | [] => []
  | .tp t :: r =>
      match atomsToAlg r with
      | .bgp B :: rest => .bgp (t :: B) :: rest
      | rest => .bgp [t] :: rest
  | .path x p y :: r => .path x p y :: atomsToAlg r

/-- Adjacent TriplesBlock / path-pattern elements (no recursion into sub-patterns). -/
def collect : List GP → Nat → List PAtom × List GP × Nat
  | .triples B :: r, n =>
      let (a, rest, n1) := collect r n
      (B.map PAtom.tp ++ a, rest, n1)
  | .pathPat x p y :: r, n =>
      let (a1, n1) := trPathPattern x p.tr y n
      let (a2, rest, n2) := collect r n1
      (a1 ++ a2, rest, n2)
  | l, n => ([], l, n)

mutual
/-- 18.3.2.7 Translate(graph pattern).  The counter supplies fresh variables for 18.3.2.5;
`fuel` bounds the recursion (modelling device). -/
def translate : Nat → GP → Nat → Alg × Nat
  | 0, _, n => (Z, n)
  | f + 1, .group elts, n =>
      -- 18.3.2.3 collect FILTERs
      let FS := elts.filterMap fun e => match e with | .filterG x => some x | _ => none
      let (G, n1) := trElts f elts .ctx n
      -- 18.3.2.8 filters of group
      ((if FS.isEmpty then G else .filter (conj FS) G), n1)
  | _ + 1, .unionG [], n => (Z, n)
  | f + 1, .unionG (g :: gs), n =>
      let (A, n1) := translate f g n
      trUnion f gs A n1
  | f + 1, .graphG x g, n => let (A, n1) := translate f g n; (.graph x A, n1)
  | _ + 1, .values vs rows, n => (.ms (inlineData vs rows), n)
  | _ + 1, .subSelect A _, n => (.toMultiset A, n)
  | _ + 1, .triples B, n => (.bgp B, n)
  | _ + 1, .pathPat x p y, n =>
      let (atoms, n1) := trPathPattern x p.tr y n
      match atomsToAlg atoms with
      | [A] => (A, n1)
      | l => (l.foldl .join .ctx, n1)
  | f + 1, .optional g, n => translate f g n
  | f + 1, .minusG g, n => translate f g n
  | _ + 1, .filterG _, n => (Z, n)
  | _ + 1, .bindG _ _, n => (Z, n)

/-- "If the form is GroupOrUnionGraphPattern: ... A := Union(A, Translate(G))". -/
def trUnion : Nat → List GP → Alg → Nat → Alg × Nat
  | 0, _, A, n => (A, n)
  | _ + 1, [], A, n => (A, n)
  | f + 1, g :: gs, A, n => let (B, n1) := translate f g n; trUnion f gs (.union A B) n1

/-- "Let G := ContextSolution; For each element E in the sequence of elements in the
GroupGraphPattern: OPTIONAL{P}: A := Translate(P); if A is Filter(F, A2) then
G := LeftJoin(G, A2, F) else G := LeftJoin(G, A, true); MINUS{P}: G := Minus(G, Translate(P));
BIND(expr AS var): G := Extend(G, var, expr); any other form: G := Join(G, Translate(E))". -/
def trElts : Nat → List GP → Alg → Nat → Alg × Nat
  | 0, _, G, n => (G, n)
  | _ + 1, [], G, n => (G, n)
  | f + 1, .optional p :: r, G, n =>
      let (A, n1) := translate f p n
      let G' := match A with
        | .filter F A2 => Alg.leftJoin G A2 F
        | _ => .leftJoin G A trueE
      trElts f r G' n1
  | f + 1, .minusG p :: r, G, n => let (A, n1) := translate f p n; trElts f r (.minus G A) n1
  | f + 1, .bindG e v :: r, G, n => trElts f r (.extend G v e) n
  | f + 1, .filterG _ :: r, G, n => trElts f r G n
  | f + 1, .triples B :: r, G, n =>
      -- adjacent triples / paths are collected first
      let (atoms, rest, n1) := collect (.triples B :: r) n
      trElts f rest ((atomsToAlg atoms).foldl .join G) n1
  | f + 1, .pathPat x p y :: r, G, n =>
      let (atoms, rest, n1) := collect (.pathPat x p y :: r) n
      trElts f rest ((atomsToAlg atoms).foldl .join G) n1
  | f + 1, e :: r, G, n => let (A, n1) := translate f e n; trElts f r (.join G A) n1
end

/-- 18.3.2.9 "Replace Join(Z, A) by A; Replace Join(A, Z) by A" (applied everywhere, after all
transformations, "the preferred reading"). -/
def simplify : Alg → Alg
  | .join a b =>
      match simplify a, simplify b with
      | .bgp [], b' => b'
      | a', .bgp [] => a'
      | a', b' => .join a' b'
  | .union a b => .union (simplify a) (simplify b)
  | .minus a b => .minus (simplify a) (simplify b)
  | .leftJoin a b e => .leftJoin (simplify a) (simplify b) e
  | .filter e a => .filter e (simplify a)
  | .extend a v e => .extend (simplify a) v e
  | .graph x a => .graph x (simplify a)
  | .toMultiset a => .toMultiset (simplify a)
  | a => a

/-- translate(graph pattern) for a WHERE clause: replace blank nodes, translate, simplify. -/
def translateWhere (g : GP) : Alg := simplify (translate 1000 g.replB 0).1

/-! ## 18.3.4.4 SELECT expressions and 18.3.5 solution modifiers -/

/-- A select item: a variable or (expr AS var). -/
inductive SelItem where
  | v (x : Var)
  | asE (e : Expr) (x : Var)

/-- A SELECT query level without GROUP BY / aggregates. -/
structure SelectQuery where
  wherePat : GP
  star : Bool
  items : List SelItem
  orderBy : List (Expr × Bool) := []
  distinct : Bool := false
  reduced : Bool := false
  offset : Option Nat := none
  limit : Option Nat := none

/-- 18.3.4.4 "Let VS' := VS \ BV ... If "SELECT *" PV := VS'"; for (expr AS var): "var must not
appear in VS' nor in PV; if it does then generate a syntax error"; then Extend for each pair.
Returns (X, PV) or `none` for the syntax error. -/
def selectExprs (q : SelectQuery) (X : Alg) : Option (Alg × List Var) :=
  let VS := q.wherePat.inScope
  let BV := q.wherePat.BV
  let VS' := VS.filter fun v => !BV.contains v
  if q.star then some (X, VS')
  else
    let step : Option (List Var × List (Var × Expr)) → SelItem → Option (List Var × List (Var × Expr))
      | none, _ => none
      | some (PV, E), .v x => some (PV ++ [x], E)
      | some (PV, E), .asE e x =>
          if VS'.contains x || PV.contains x then none else some (PV ++ [x], E ++ [(x, e)])
    match q.items.foldl step (some ([], [])) with
    | none => none
    | some (PV, E) => some (E.foldl (fun A (v, e) => .extend A v e) X, PV)

/-- 18.3.5: "Let M := ToList(A)", then OrderBy, Project, Distinct, Reduced, and Slice:
"OFFSET offset" and "LIMIT limit" → Slice(M, offset, limit); only OFFSET → Slice(M, offset);
only LIMIT → Slice(M, 0, limit). -/
def modifiers (q : SelectQuery) (A : Alg) (PV : List Var) : Alg :=
  let M := Alg.toList A
  let M := if q.orderBy.isEmpty then M else .orderBy M q.orderBy
  let M := Alg.project M PV
  let M := if q.distinct then .distinct M else M
  let M := if q.reduced then .reduced M else M
  match q.offset, q.limit with
  | some o, some l => .slice M o (some l)
  | some o, none => .slice M o none
  | none, some l => .slice M 0 (some l)
  | none, none => M

/-- 18.3.5.6 "The overall algebraic query expression is M". -/
def translateSelect (q : SelectQuery) : Option Alg := do
  let A := translateWhere q.wherePat
  let (X, PV) ← selectExprs q A
  pure (modifiers q X PV)

end Owl2Verify.SemWeb.Full.Sparql12
