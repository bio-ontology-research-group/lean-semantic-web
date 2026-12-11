import Owl2Verify.SemWeb.Full.SparqlAlgebra.Entailment

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples

  Validation of the Section 18 translation:
  * a small concrete instance of the expression parameter (integers, booleans, simple
    literals; NOT the section 17 semantics, which is formalised elsewhere);
  * the worked examples of 18.2.2.4, 18.2.3, 18.2.4.1, 18.5.1 and 18.5.1.x, as `rfl` /
    `decide` checks;
  * evaluation checks for BGP matching (with blank nodes and multiplicities), property
    paths, Join, LeftJoin, Minus, Graph, aggregates;
  * cheap structural facts the text states (Ω0 is the join identity, P MINUS {} = P, the
    cardinality equations of Union and LeftJoin, Distinct, Slice, the default choices);
  * the headline findings of the earlier fragment audit (Owl2Verify/SemWeb/SparqlQuery.lean),
    re-derived against this full model.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples

open Owl2Verify.SemWeb.Full.SparqlAlgebra

/-! ## A small expression instance -/

def xsdInt : IRI := "http://www.w3.org/2001/XMLSchema#integer"
def xsdBoolean : IRI := "http://www.w3.org/2001/XMLSchema#boolean"

/-- xsd:integer literal. -/
def int (n : Nat) : Term := .lit ⟨Nat.repr n, some xsdInt, none⟩
/-- xsd:boolean literal. -/
def boolT (b : Bool) : Term := .lit ⟨if b then "true" else "false", some xsdBoolean, none⟩
/-- Simple literal. -/
def str (s : String) : Term := .lit ⟨s, none, none⟩

/-- Decimal digits. -/
def digits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digits cs (acc * 10 + (c.toNat - 48)) else none

/-- Value of an xsd:integer literal (non-negative only). -/
def natOf : Term → Option Nat
  | .lit ⟨lex, some dt, none⟩ => if dt = xsdInt && !lex.isEmpty then digits lex.toList 0 else none
  | _ => none

/-- Value of an xsd:boolean literal. -/
def boolOf : Term → Option Bool
  | .lit ⟨lex, some dt, none⟩ =>
    if dt = xsdBoolean then (if lex = "true" then some true else if lex = "false" then some false else none)
    else none
  | _ => none

/-- Operator symbols of the example instance. -/
inductive EFn where
  | and | or | not | eq | lt | mul | bound
  deriving DecidableEq, Repr

/-- EBV for booleans, integers and simple literals (a fragment of 17.2.2). -/
def ebvEx (t : Term) : Option Bool :=
  match boolOf t with
  | some b => some b
  | none =>
    match natOf t with
    | some n => some (n != 0)
    | none => if t.isSimpleLiteral then (match t with | .lit l => some (!l.lex.isEmpty) | _ => none) else none

/-- Operator table of the example instance (a fragment of 17.2 and 17.3). -/
def applyEx : EFn → List (Option Term) → Option Term
  | .and, [a, b] =>
    match a.bind ebvEx, b.bind ebvEx with
    | some true, some true => some (boolT true)
    | some false, _ => some (boolT false)
    | _, some false => some (boolT false)
    | _, _ => none
  | .or, [a, b] =>
    match a.bind ebvEx, b.bind ebvEx with
    | some false, some false => some (boolT false)
    | some true, _ => some (boolT true)
    | _, some true => some (boolT true)
    | _, _ => none
  | .not, [a] => (a.bind ebvEx).map fun b => boolT (!b)
  | .eq, [some x, some y] =>
    match natOf x, natOf y with
    | some m, some n => some (boolT (m == n))
    | _, _ => some (boolT (x == y))
  | .lt, [some x, some y] =>
    match natOf x, natOf y with
    | some m, some n => some (boolT (decide (m < n)))
    | _, _ => none
  | .mul, [some x, some y] =>
    match natOf x, natOf y with
    | some m, some n => some (int (m * n))
    | _, _ => none
  | .bound, [x] => some (boolT x.isSome)
  | _, _ => none

/-- ORDER BY ordering (fragment of 15.1): unbound/error < blank nodes < IRIs < literals;
integers numerically, other literals by lexical form. -/
def orderLtEx : Option Term → Option Term → Bool
  | none, some _ => true
  | some (.bnode a), some (.bnode b) => decide (a < b)
  | some (.bnode _), some (.iri _) => true
  | some (.bnode _), some (.lit _) => true
  | some (.iri a), some (.iri b) => decide (a < b)
  | some (.iri _), some (.lit _) => true
  | some (.lit a), some (.lit b) =>
    match natOf (.lit a), natOf (.lit b) with
    | some m, some n => decide (m < n)
    | _, _ => decide (a.lex < b.lex)
  | _, _ => false

/-- Join strings with a separator. -/
def joinStr (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: r => s ++ sep ++ joinStr sep r

/-- Lexical form of a value, for rendering. -/
def lexOf : Option Term → String
  | some (.lit l) => l.lex
  | some (.iri i) => i
  | some (.bnode b) => "_:" ++ Nat.repr b
  | none => "error"

/-- CONCAT on simple literals. -/
def concatEx (args : List (Option Term)) : Option Term := do
  let ss ← args.mapM fun a => do
    let t ← a
    match t with
    | .lit l => if l.isSimple then some l.lex else none
    | _ => none
  return str (joinStr "" ss)

/-- The example instance of the expression parameter. The extension aggregate `ex:agg`
renders its argument multiset, as the example of 18.5.1 writes it. -/
def semEx : ExprSem EFn where
  apply := applyEx
  ebv := ebvEx
  andFn := .and
  notFn := .not
  boolTerm := boolT
  intLit := int
  numericAdd := fun x y => do return int ((← natOf x) + (← natOf y))
  numericDivide := fun x y => do
    let m ← natOf x
    let n ← natOf y
    if n != 0 && m % n == 0 then some (int (m / n)) else none
  orderLt := orderLtEx
  concat := concatEx
  strLit := str
  extAgg := fun name M _ =>
    if name = "ex:agg" then
      some (str ("{" ++ joinStr ", " (M.map fun k => "(" ++ joinStr ", " (k.map lexOf) ++ ")") ++ "}"))
    else none

/-- Evaluation context with the default choices and no SERVICE endpoints. -/
def ctx : Ctx EFn := { sem := semEx, ch := defaultChoice, service := fun _ _ _ => none }

/-! ## Notation helpers -/

def v (s : String) : Var := .named s
def V (s : String) : TV := .var (v s)
def I (s : String) : TV := .term (.iri s)
def iri (s : String) : Term := .iri s
def L (n : Nat) : TV := .term (int n)
def T (s : TV) (p : String) (o : TV) : SynTriple := (s, .path (.iri p), o)
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfRest : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfFirst : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfValue : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#value"

abbrev A := Alg EFn
abbrev SE := Expr EFn (GGP EFn)
abbrev AE := Expr EFn (Alg EFn)

/-- Translate a group graph pattern without / with simplification. -/
def trNoSimp (p : GGP EFn) : Except String A := translateGGP semEx false p
def trSimp (p : GGP EFn) : Except String A := do return simpA (← translateGGP semEx false p)

/-- A SELECT query level. -/
def selQ (star : Bool) (items : List (SelItem EFn)) (w : GGP EFn)
    (gb : List (GroupCond EFn) := []) (hv : List SE := []) (ob : List (OrderCond EFn) := [])
    (m : SelMod := .none) (lim off : Option Nat := none)
    (vals : Option (List Var × List (List (Option Term))) := none) : SubQ EFn :=
  .mk m star items w gb hv ob lim off vals

/-- Multiset result of an evaluation, if any. -/
def okMs : Except Err Res → Option (List Mu)
  | .ok (.ms Ω) => some Ω
  | _ => none

/-- Failure of an evaluation, if any. -/
def errOf : Except Err Res → Option Err
  | .error e => some e
  | _ => none

/-- Evaluate an algebra expression over a dataset, active graph = default graph. -/
def runA (D : Dataset) (a : A) : Except Err Res := eval ctx 40 D D.dflt a

/-- Translate (preferred reading) and evaluate a SELECT query. -/
def runQ (D : Dataset) (q : SubQ EFn) (during : Bool := false) : Option (List Mu) :=
  match translate semEx during ⟨.select, D, q⟩ with
  | .ok aq => okMs (evalAbstract ctx 40 aq)
  | .error _ => none

def ds (g : Graph) : Dataset := ⟨g, []⟩

/-! ## 18.2.3 Examples of mapped graph patterns (both forms) -/

/-- "{ ?s ?p ?o }" → "Join(Z, BGP(?s ?p ?o))" → "BGP(?s ?p ?o)". -/
def gp1 : GGP EFn := .group [.triples [(V "s", .var (v "p"), V "o")]]
example : trNoSimp gp1 = .ok (.join .Z (.bgp [(V "s", V "p", V "o")])) := rfl
example : trSimp gp1 = .ok (.bgp [(V "s", V "p", V "o")]) := rfl

/-- "{ ?s :p1 ?v1 ; :p2 ?v2 }" → "BGP( ?s :p1 ?v1 . ?s :p2 ?v2 )" (with the expansion of
`;`, 18.2.2.1). -/
def gp2 : GGP EFn :=
  .group [.triples (expandPropertyList (V "s")
    [(.verb (.path (.iri ":p1")), [V "v1"]), (.verb (.path (.iri ":p2")), [V "v2"])])]
example : trSimp gp2 = .ok (.bgp [(V "s", I ":p1", V "v1"), (V "s", I ":p2", V "v2")]) := rfl

/-- The keyword `a` expands to rdf:type. -/
example : expandPropertyList (V "x") [(.a, [I ":C"])] = [(V "x", .path (.iri rdfType), I ":C")] := rfl

def bgpOf (s : TV) (p : String) (o : TV) : A := .bgp [(s, I p, o)]
def grp1 (s : TV) (p : String) (o : TV) : GGP EFn := .group [.triples [T s p o]]

/-- "{ { ?s :p1 ?v1 } UNION {?s :p2 ?v2 } }" → "Union( BGP(?s :p1 ?v1) , BGP(?s :p2 ?v2) )".
Before simplification the full algorithm also has the outer Join(Z, ·), which the printed
unsimplified form omits. -/
def gp3 : GGP EFn := .group [.union [grp1 (V "s") ":p1" (V "v1"), grp1 (V "s") ":p2" (V "v2")]]
example : trNoSimp gp3 = .ok (.join .Z (.union (.join .Z (bgpOf (V "s") ":p1" (V "v1")))
    (.join .Z (bgpOf (V "s") ":p2" (V "v2"))))) := rfl
example : trSimp gp3 = .ok (.union (bgpOf (V "s") ":p1" (V "v1")) (bgpOf (V "s") ":p2" (V "v2"))) := rfl

/-- Union of a union and a BGP: "Union( Union( BGP(?s :p1 ?v1) , BGP(?s :p2 ?v2)),
BGP(?s :p3 ?v3))". -/
def gp4 : GGP EFn := .group [.union [grp1 (V "s") ":p1" (V "v1"), grp1 (V "s") ":p2" (V "v2"),
  grp1 (V "s") ":p3" (V "v3")]]
example : trSimp gp4 = .ok (.union (.union (bgpOf (V "s") ":p1" (V "v1")) (bgpOf (V "s") ":p2" (V "v2")))
    (bgpOf (V "s") ":p3" (V "v3"))) := rfl

def tTrue : AE := .const (boolT true)

/-- "{ ?s :p1 ?v1 OPTIONAL {?s :p2 ?v2 } }" → "LeftJoin(Join(Z, BGP(?s :p1 ?v1)),
Join(Z, BGP(?s :p2 ?v2)), true)" → "LeftJoin(BGP(?s :p1 ?v1), BGP(?s :p2 ?v2), true)". -/
def gp5 : GGP EFn := .group [.triples [T (V "s") ":p1" (V "v1")], .optional (grp1 (V "s") ":p2" (V "v2"))]
example : trNoSimp gp5 = .ok (.leftJoin (.join .Z (bgpOf (V "s") ":p1" (V "v1")))
    (.join .Z (bgpOf (V "s") ":p2" (V "v2"))) tTrue) := rfl
example : trSimp gp5 = .ok (.leftJoin (bgpOf (V "s") ":p1" (V "v1")) (bgpOf (V "s") ":p2" (V "v2")) tTrue) := rfl

/-- Two OPTIONALs: "LeftJoin( LeftJoin( BGP(?s :p1 ?v1), BGP(?s :p2 ?v2), true) ,
BGP(?s :p3 ?v3), true)". -/
def gp6 : GGP EFn := .group [.triples [T (V "s") ":p1" (V "v1")], .optional (grp1 (V "s") ":p2" (V "v2")),
  .optional (grp1 (V "s") ":p3" (V "v3"))]
example : trSimp gp6 = .ok (.leftJoin (.leftJoin (bgpOf (V "s") ":p1" (V "v1"))
    (bgpOf (V "s") ":p2" (V "v2")) tTrue) (bgpOf (V "s") ":p3" (V "v3")) tTrue) := rfl

/-- ?v1 < 3 -/
def lt3 : SE := .app .lt [.var (v "v1"), .const (int 3)]
def lt3A : AE := .app .lt [.var (v "v1"), .const (int 3)]

/-- OPTIONAL with a FILTER: "LeftJoin( BGP(?s :p1 ?v1) , BGP(?s :p2 ?v2) , (?v1<3) )". -/
def gp7 : GGP EFn := .group [.triples [T (V "s") ":p1" (V "v1")],
  .optional (.group [.triples [T (V "s") ":p2" (V "v2")], .filter lt3])]
example : trNoSimp gp7 = .ok (.leftJoin (.join .Z (bgpOf (V "s") ":p1" (V "v1")))
    (.join .Z (bgpOf (V "s") ":p2" (V "v2"))) lt3A) := rfl
example : trSimp gp7 = .ok (.leftJoin (bgpOf (V "s") ":p1" (V "v1")) (bgpOf (V "s") ":p2" (V "v2")) lt3A) := rfl

/-- Union then OPTIONAL: "LeftJoin( Union(BGP(?s :p1 ?v1), BGP(?s :p2 ?v2)) , BGP(?s :p3
?v3) , true )". -/
def gp8 : GGP EFn := .group [.union [grp1 (V "s") ":p1" (V "v1"), grp1 (V "s") ":p2" (V "v2")],
  .optional (grp1 (V "s") ":p3" (V "v3"))]
example : trSimp gp8 = .ok (.leftJoin (.union (bgpOf (V "s") ":p1" (V "v1")) (bgpOf (V "s") ":p2" (V "v2")))
    (bgpOf (V "s") ":p3" (V "v3")) tTrue) := rfl

/-- BGP, FILTER, OPTIONAL: "Filter( ?v1 < 3 , LeftJoin( BGP(?s :p1 ?v1), BGP(?s :p2 ?v2),
true) )". -/
def gp9 : GGP EFn := .group [.triples [T (V "s") ":p1" (V "v1")], .filter lt3,
  .optional (grp1 (V "s") ":p2" (V "v2"))]
example : trSimp gp9 = .ok (.filter lt3A (.leftJoin (bgpOf (V "s") ":p1" (V "v1"))
    (bgpOf (V "s") ":p2" (V "v2")) tTrue)) := rfl

def twoV : SE := .app .mul [.const (int 2), .var (v "v")]
def twoVA : AE := .app .mul [.const (int 2), .var (v "v")]

/-- BIND: "{ ?s :p ?v . BIND (2*?v AS ?v2) ?s :p1 ?v2 }" → "Join( Extend( BGP(?s :p ?v),
?v2, 2*?v) , BGP(?s :p1 ?v2) )". -/
def gp10 : GGP EFn := .group [.triples [T (V "s") ":p" (V "v")], .bind twoV (v "v2"),
  .triples [T (V "s") ":p1" (V "v2")]]
example : trSimp gp10 = .ok (.join (.extend (bgpOf (V "s") ":p" (V "v")) (v "v2") twoVA)
    (bgpOf (V "s") ":p1" (V "v2"))) := rfl

/-- BIND after {}: the printed example "Join( BGP(?s :p ?v), ?v2, 2*?v) , Extend({}, ?v2,
2*?v) )" is not what the algorithm gives; errata-query-9 gives "Extend( BGP(?s :p ?v), ?v2,
2*?v )", which the algorithm produces. -/
def gp11 : GGP EFn := .group [.triples [T (V "s") ":p" (V "v")], .union [.group []], .bind twoV (v "v2")]
example : trSimp gp11 = .ok (.extend (bgpOf (V "s") ":p" (V "v")) (v "v2") twoVA) := rfl
example : trSimp gp11 ≠ .ok (.join (bgpOf (V "s") ":p" (V "v")) (.extend .Z (v "v2") twoVA)) := by
  intro h
  have h2 := (rfl : trSimp gp11 = .ok (.extend (bgpOf (V "s") ":p" (V "v")) (v "v2") twoVA)).symm.trans h
  cases h2

/-- errata-query-9, second part: "{ BIND(2*?v AS ?v2) ?s :p ?v }" → "Join( Extend( {} ,
?v2, 2*?v ) BGP(?s :p ?v) )". -/
def gp11b : GGP EFn := .group [.bind twoV (v "v2"), .triples [T (V "s") ":p" (V "v")]]
example : trSimp gp11b = .ok (.join (.extend .Z (v "v2") twoVA) (bgpOf (V "s") ":p" (V "v"))) := rfl

/-- MINUS: "Minus( BGP(?s :p ?v) BGP(?s :p1 ?v2))". -/
def gp12 : GGP EFn := .group [.triples [T (V "s") ":p" (V "v")], .minus (grp1 (V "s") ":p1" (V "v2"))]
example : trSimp gp12 = .ok (.minus (bgpOf (V "s") ":p" (V "v")) (bgpOf (V "s") ":p1" (V "v2"))) := rfl

/-- Subquery: "{ ?s :p ?o . {SELECT DISTINCT ?o {?o ?p ?z} } }" → "Join( BGP(?s :p ?o) ,
ToMultiSet( Distinct(Project(BGP(?o ?p ?z), {?o})) ) )". The algorithm (18.2.5) also
inserts ToList under OrderBy/Project, which the printed example omits. -/
def gp13 : GGP EFn := .group [.triples [T (V "s") ":p" (V "o")],
  .union [.subSelect (selQ false [.var (v "o")] (.group [.triples [(V "o", .var (v "p"), V "z")]])
    (m := .distinct))]]
example : trSimp gp13 = .ok (.join (bgpOf (V "s") ":p" (V "o"))
    (.toMultiSet (.distinct (.project (.toList (.bgp [(V "o", V "p", V "z")])) [v "o"])))) := rfl

/-! ## 18.2.2.3 / 18.2.2.4 property path translation examples -/

/-- 18.2.2.3 negated property sets. -/
example : trPath (.negSet [":a", ":b"] []) = .nps [":a", ":b"] := rfl
example : trPath (.negSet [] [":a"]) = .inv (.nps [":a"]) := rfl
example : trPath (.negSet [":a"] [":b"]) = .alt (.nps [":a"]) (.inv (.nps [":b"])) := rfl
example : trPath (.star (.seq (.iri ":p") (.iri ":q"))) =
    .zeroOrMore (.seq (.link ":p") (.link ":q")) := rfl

/-- "?s :p/:q ?o" → "?s :p ?_V . ?_V :q ?o". -/
def gpP1 : GGP EFn := .group [.triples [(V "s", .path (.seq (.iri ":p") (.iri ":q")), V "o")]]
example : trSimp gpP1 = .ok (.bgp [(V "s", I ":p", .var (.fresh 0)), (.var (.fresh 0), I ":q", V "o")]) := rfl

/-- "?s :p* ?o" → "Path(?s, ZeroOrMorePath(link(:p)), ?o)". -/
def gpP2 : GGP EFn := .group [.triples [(V "s", .path (.star (.iri ":p")), V "o")]]
example : trSimp gpP2 = .ok (.path (V "s") (.zeroOrMore (.link ":p")) (V "o")) := rfl

/-- ":list rdf:rest*/rdf:first ?member" → "Path(:list, ZeroOrMorePath(link(rdf:rest)), ?_V) .
?_V rdf:first ?member". -/
def gpP3 : GGP EFn := .group [.triples [(I ":list", .path (.seq (.star (.iri rdfRest)) (.iri rdfFirst)), V "member")]]
example : trSimp gpP3 = .ok (.join (.path (I ":list") (.zeroOrMore (.link rdfRest)) (.var (.fresh 0)))
    (.bgp [(.var (.fresh 0), I rdfFirst, V "member")])) := rfl

/-- "X inv(iri) Y → Y iri X". -/
def gpP4 : GGP EFn := .group [.triples [(V "x", .path (.inv (.iri ":p")), V "y")]]
example : trSimp gpP4 = .ok (.bgp [(V "y", I ":p", V "x")]) := rfl

/-! ## 18.3 Basic graph pattern matching -/

def Gb : Graph := [(iri ":a", iri ":p", iri ":b"), (iri ":b", iri ":p", iri ":c"), (iri ":a", iri ":p", iri ":c")]

/-- Multiplicity counts RDF instance mappings: in { ?x :p _:0 } the solution ?x = :a has
two instance mappings (_:0 ↦ :b, _:0 ↦ :c), so cardinality 2. -/
example : evalBGP Gb [(V "x", I ":p", .term (.bnode 0))] =
    [[(v "x", iri ":a")], [(v "x", iri ":b")], [(v "x", iri ":a")]] := by decide
example : card (evalBGP Gb [(V "x", I ":p", .term (.bnode 0))]) [(v "x", iri ":a")] = 2 := by decide

/-- The backtracking matcher agrees with the literal enumeration of the definition. -/
example : msEqB (evalBGP Gb [(V "x", I ":p", .term (.bnode 0)), (.term (.bnode 0), I ":p", V "y")])
    (evalBGPDef Gb [(V "x", I ":p", .term (.bnode 0)), (.term (.bnode 0), I ":p", V "y")]) = true := by decide
example : msEqB (evalBGP Gb [(V "x", I ":p", .term (.bnode 0))])
    (evalBGPDef Gb [(V "x", I ":p", .term (.bnode 0))]) = true := by decide
example : msEqB (evalBGP Gb [(V "x", V "p", V "y")]) (evalBGPDef Gb [(V "x", V "p", V "y")]) = true := by decide

/-- "If a basic graph pattern is the empty set, then the solution is Ω0." -/
theorem evalBGP_empty (G : Graph) : evalBGP G [] = Omega0 := rfl

/-- Literal subjects never match ("any SPARQL triple pattern with a literal as subject will
fail to match on any RDF graph") on a graph of well-formed triples. -/
example : evalBGP Gb [(L 1, V "p", V "o")] = [] := by decide

/-! ## 18.4 Property paths -/

def Glist : Graph := [(iri ":list", iri rdfRest, iri ":l2"), (iri ":list", iri rdfFirst, iri ":m1"),
  (iri ":l2", iri rdfRest, iri "nil"), (iri ":l2", iri rdfFirst, iri ":m2")]

/-- ":list rdf:rest*/rdf:first ?member" over a two-element list, translated and evaluated. -/
example : runQ (ds Glist) (selQ true [] gpP3) = some [[(v "member", iri ":m1")], [(v "member", iri ":m2")]] := by
  decide

def Gcyc : Graph := [(iri ":a", iri ":p", iri ":b"), (iri ":b", iri ":p", iri ":a")]

/-- ALP terminates on cycles and OneOrMorePath returns distinct nodes. -/
example : msEqB (evalPath Gcyc 0 (V "x") (.oneOrMore (.link ":p")) (V "y"))
    [[(v "x", iri ":a"), (v "y", iri ":b")], [(v "x", iri ":a"), (v "y", iri ":a")],
     [(v "x", iri ":b"), (v "y", iri ":a")], [(v "x", iri ":b"), (v "y", iri ":b")]] = true := by decide

/-- ZeroOrMorePath from a term not in the graph yields the term itself (zero-length path). -/
example : evalPath Gcyc 0 (I ":z") (.zeroOrMore (.link ":p")) (V "y") = [[(v "y", iri ":z")]] := by decide

/-- ZeroOrMorePath with a constant object uses the inverse path. -/
example : evalPath Gcyc 0 (V "x") (.zeroOrMore (.link ":p")) (I ":a") =
    [[(v "x", iri ":a")], [(v "x", iri ":b")]] := by decide

/-- ZeroOrOnePath var-var: node pairs (n, n) and one-step pairs, as a set. -/
example : evalPath [(iri ":a", iri ":p", iri ":b")] 0 (V "x") (.zeroOrOne (.link ":p")) (V "y") =
    [[(v "x", iri ":a"), (v "y", iri ":a")], [(v "x", iri ":b"), (v "y", iri ":b")],
     [(v "x", iri ":a"), (v "y", iri ":b")]] := by decide

/-- Sequence: project away the fresh variable. -/
example : evalPath Gb 0 (V "x") (.seq (.link ":p") (.link ":p")) (V "y") = [[(v "x", iri ":a"), (v "y", iri ":c")]] := by
  decide

/-- Negated property set (with dom(μ) = Var(x, y)). -/
example : evalPath [(iri ":a", iri ":p", iri ":b"), (iri ":a", iri ":q", iri ":c")] 0 (V "x") (.nps [":q"]) (V "y") =
    [[(v "x", iri ":a"), (v "y", iri ":b")]] := by decide

/-- Inverse. -/
example : evalPath Gb 0 (I ":c") (.inv (.link ":p")) (V "y") = [[(v "y", iri ":b")], [(v "y", iri ":a")]] := by decide

/-- Earlier finding SPARQLQUERY-4 (known, w3c/sparql-query#395): under the literal NPS
definition every mapping {?z ↦ t} is a solution of `:a !:q :b` over { :a :p :b }. -/
theorem nps_literal_unbounded (t : Term) :
    NPSLiteral [(iri ":a", iri ":p", iri ":b")] [":q"] (I ":a") (I ":b") [(v "z", t)] :=
  ⟨iri ":a", iri ":b", ":p", rfl, rfl, by decide, by decide⟩

/-! ## 18.5 Operators: examples and stated facts -/

/-- 18.3 / 18.2.2.8 "The empty graph pattern Z is the identity for join" (left). -/
theorem join_unit_left (Ω : Multiset) : opJoin Omega0 Ω = Ω := by
  unfold opJoin Omega0 mu0
  simp [compatible, merge]

theorem compatible_nil_right (μ : Mu) : compatible μ [] = true := by
  unfold compatible
  simp

theorem canon_tail (a : Var × Term) (r : Mu) (h : Canon (a :: r)) : Canon r := by
  cases r with
  | nil => trivial
  | cons b q => exact h.2

theorem merge_nil_right (μ : Mu) (h : Canon μ) : merge μ [] = μ := by
  induction μ with
  | nil => rfl
  | cons a r ih =>
    have hr := canon_tail a r h
    have e : merge (a :: r) [] = Mu.insert a.1 a.2 (merge r []) := rfl
    rw [e, ih hr]
    cases r with
    | nil => rfl
    | cons b q =>
      have hlt : Var.lt a.1 b.1 = true := h.1
      simp [Mu.insert, hlt]

/-- "The empty graph pattern Z is the identity for join" (right), on canonical mappings. -/
theorem join_cons_unit (μ : Mu) (r : Multiset) :
    opJoin (μ :: r) Omega0 = merge μ [] :: opJoin r Omega0 := by
  simp [opJoin, Omega0, mu0, compatible_nil_right]

theorem join_unit_right (Ω : Multiset) (h : ∀ μ ∈ Ω, Canon μ) : opJoin Ω Omega0 = Ω := by
  induction Ω with
  | nil => rfl
  | cons μ r ih =>
    rw [join_cons_unit, merge_nil_right μ (h μ (by simp)), ih (fun x hx => h x (by simp [hx]))]

/-- 18.5 Minus: "P MINUS {} would otherwise be empty"; with the disjoint-domain clause,
Minus(Ω, Ω0) = Ω. -/
theorem minus_unit_right (Ω : Multiset) : opMinus Ω Omega0 = Ω := by
  unfold opMinus Omega0 mu0 domDisjoint
  simp

/-- Without the clause on dom, Minus(Ω, Ω0) would be empty. -/
theorem minus_without_disjoint_clause (Ω : Multiset) :
    Ω.filter (fun μ => Omega0.all fun μ' => !compatible μ μ') = [] := by
  unfold Omega0 mu0
  simp [compatible_nil_right]

/-- Union: "card[Union(Ω1, Ω2)](μ) = card[Ω1](μ) + card[Ω2](μ)". -/
theorem union_card (Ω1 Ω2 : Multiset) (μ : Mu) : card (opUnion Ω1 Ω2) μ = card Ω1 μ + card Ω2 μ := by
  simp [card, opUnion, List.count_append]

/-- LeftJoin: "card[LeftJoin(Ω1, Ω2, expr)](μ) = card[Filter(expr, Join(Ω1, Ω2))](μ) +
card[Diff(Ω1, Ω2, expr)](μ)". -/
theorem leftJoin_card {Fn : Type} (sem : ExprSem Fn) (e : ExprVal) (Ω1 Ω2 F D : Multiset)
    (hF : opFilter sem e (opJoin Ω1 Ω2) = .ok F) (hD : opDiff sem e Ω1 Ω2 = .ok D) :
    opLeftJoin sem e Ω1 Ω2 = .ok (F ++ D) ∧ ∀ μ, card (F ++ D) μ = card F μ + card D μ := by
  refine ⟨?_, fun μ => by simp [card, List.count_append]⟩
  simp only [opLeftJoin, hF, hD]
  rfl

theorem count_filter_ne {α : Type} [DecidableEq α] (l : List α) (a x : α) (h : x ≠ a) :
    (l.filter (· ≠ a)).count x = l.count x := by
  rw [List.count_filter]
  simp [h]

theorem count_filter_eq {α : Type} [DecidableEq α] (l : List α) (a : α) :
    (l.filter (· ≠ a)).count a = 0 := by
  rw [List.count_eq_zero]
  simp

theorem count_dedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (dedup l).count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [dedup]
  | cons a r ih =>
    by_cases hx : x = a
    · subst hx
      rw [dedup, List.count_cons_self, count_filter_eq]
      simp
    · rw [dedup, List.count_cons, count_filter_ne _ _ _ hx, ih]
      simp [hx, Ne.symm hx]

/-- The two `BEq` instances on mappings give the same counts. -/
theorem count_inst (l : List Mu) (x : Mu) :
    @List.count Mu List.instBEq x l = @List.count Mu instBEqOfDecidableEq x l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [List.count_cons, ih]

/-- Distinct: "card[Distinct(Ψ)](μ) = 1" for every μ in Ψ (and 0 otherwise). -/
theorem distinct_card (Ψ : SolSeq) (μ : Mu) : card (opDistinct Ψ) μ = if μ ∈ Ψ then 1 else 0 := by
  unfold card opDistinct
  rw [count_inst, count_dedup]
  by_cases h : μ ∈ Ψ <;> simp [h]

/-- Slice: "Slice(Ψ, start, length)[i] = Ψ[start+i] for i = 0 to (length-1)". -/
theorem slice_get (Ψ : SolSeq) (start len i : Nat) :
    (opSlice Ψ start (some len))[i]? = if i < len then Ψ[start + i]? else none := by
  unfold opSlice
  split <;> simp_all [List.getElem?_take, List.getElem?_drop]

/-- Project keeps cardinality positions: length is preserved. -/
theorem project_length (Ψ : SolSeq) (PV : List Var) : (opProject Ψ PV).length = Ψ.length := by
  simp [opProject]

/-- Extend: "Extend is undefined when var in dom(μ)." -/
theorem extend_undefined (μ : Mu) (x : Var) (t : Term) (e : ExprVal) (h : μ.app x = some t) :
    extendOne μ x e = .error .extendUndefined := by
  simp [extendOne, h]
  rfl

/-! ### The default choices satisfy the stated constraints (except ORDER BY sortedness) -/

theorem default_perm_ok {α : Type} [DecidableEq α] (l : List α) : MsEq (defaultChoice.perm l) l :=
  fun _ => rfl

theorem count_insertBy {α : Type} [DecidableEq α] (lt : α → α → Bool) (a x : α) (l : List α) :
    (insertBy lt a l).count x = (a :: l).count x := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    unfold insertBy
    split
    · rfl
    · simp only [List.count_cons, ih]
      omega

theorem default_sortBy_perm {α : Type} [DecidableEq α] (lt : α → α → Bool) (l : List α) :
    MsEq (defaultChoice.sortBy lt l) l := by
  intro x
  show (insertionSort lt l).count x = l.count x
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [insertionSort, count_insertBy, List.count_cons, ih]

theorem default_reduce_card {α : Type} [DecidableEq α] (l : List α) (x : α) (h : x ∈ l) :
    1 ≤ (defaultChoice.reduce l).count x ∧ (defaultChoice.reduce l).count x ≤ l.count x :=
  ⟨List.count_pos_iff.mpr h, Nat.le_refl _⟩

theorem default_pick_mem {α : Type} (l : List α) (x : α) (h : defaultChoice.pick l = some x) : x ∈ l := by
  cases l with
  | nil => simp [defaultChoice] at h
  | cons a r =>
    simp [defaultChoice] at h
    simp [h]

/-- ToMultiSet(ToList(Ω)) = Ω under the default choice. -/
example (Ω : Multiset) : opToMultiSet (opToList defaultChoice Ω) = Ω := rfl

/-! ### Operator examples -/

def μx (n : Nat) : Mu := [(v "x", int n)]
def μy (n : Nat) : Mu := [(v "y", int n)]

/-- Join cardinality is the sum of products: two copies of {x:1} joined with {y:2}. -/
example : card (opJoin [μx 1, μx 1] [μy 2]) [(v "x", int 1), (v "y", int 2)] = 2 := by decide

/-- ?y = 1 -/
def yIs1 : ExprVal := fun μ => .ok (applyEx .eq [μ.app (v "y"), some (int 1)])

/-- Earlier finding SPARQLQUERY-10 / errata-query-7: the "Written in full" expansion of
LeftJoin (with ∃ in the third clause) disagrees with the definition Filter ∪ Diff. -/
example : (opLeftJoin semEx yIs1 [mu0] [μy 1, μy 2]).toOption = some [μy 1] := by decide
example : (opLeftJoinWrittenInFull semEx yIs1 [mu0] [μy 1, μy 2]).toOption = some [μy 1, mu0] := by decide

/-- ?z < 1 with ?z unbound: an expression error. -/
def zErr : ExprVal := fun μ => .ok (applyEx .lt [μ.app (v "z"), some (int 1)])

/-- errata-query-12: under the literal Diff an error drops μ from the LeftJoin entirely;
the clarified Diff keeps it. -/
example : (opLeftJoin semEx zErr [μx 1] [μy 2]).toOption = some [] := by decide
example : (do let f ← opFilter semEx zErr (opJoin [μx 1] [μy 2])
              let d ← opDiffErrata12 semEx zErr [μx 1] [μy 2]
              return f ++ d : Except Err Multiset).toOption = some [μx 1] := by decide

/-- Minus: removes compatible mappings that share a variable. -/
example : opMinus [μx 1, μx 2] [μx 1] = [μx 2] := by decide
example : opMinus [μx 1] [μy 1] = [μx 1] := by decide

/-- Graph(?g, P) evaluation over named graphs. -/
def Dg : Dataset := ⟨[], [(":g1", [(iri ":a", iri ":p", iri ":b")]), (":g2", [(iri ":c", iri ":p", iri ":d")])]⟩
example : okMs (runA Dg (.graph (V "g") (bgpOf (V "x") ":p" (V "y")))) =
    some [[(v "g", iri ":g1"), (v "x", iri ":a"), (v "y", iri ":b")],
          [(v "g", iri ":g2"), (v "x", iri ":c"), (v "y", iri ":d")]] := by decide
example : okMs (runA Dg (.graph (I ":g2") (bgpOf (V "x") ":p" (V "y")))) =
    some [[(v "x", iri ":c"), (v "y", iri ":d")]] := by decide
example : okMs (runA Dg (.graph (I ":g3") (bgpOf (V "x") ":p" (V "y")))) = some [] := by decide

/-- Dataset merge (18.1.3): named graphs with the same IRI are merged. -/
example : (Dataset.merge ⟨[], [(":g", [(iri ":a", iri ":p", iri ":b")])]⟩
    ⟨[], [(":g", [(iri ":c", iri ":p", iri ":d")]), (":h", [])]⟩).named =
    [(":g", [(iri ":a", iri ":p", iri ":b"), (iri ":c", iri ":p", iri ":d")]), (":h", [])] := by decide

/-! ## 18.5.1 Aggregates -/

def mXYZ (x y z : Nat) : Mu := [(v "x", int x), (v "y", int y), (v "z", int z)]
def Ωagg : Multiset := [mXYZ 1 2 3, mXYZ 1 3 4, mXYZ 2 5 6]

/-- "G = Group((?x), Ω) = { ( (1), { μ1, μ2 } ), ( (2), { μ3 } ) }". -/
example : (runA (ds []) (.group [.var (v "x")] (.table Ωagg)) |> fun r =>
    match r with | .ok (.groups g) => some g | _ => none) =
    some [([some (int 1)], [mXYZ 1 2 3, mXYZ 1 3 4]), ([some (int 2)], [mXYZ 2 5 6])] := by decide

/-- "Aggregation((?y, ?z), ex:agg, {}, G) = { ((1), eg:agg({(2, 3), (3, 4)}, {})), ((2),
eg:agg({(5, 6)}, {})) }" (`ex:agg` renders its argument). -/
example : (runA (ds []) (.aggregation [.var (v "y"), .var (v "z")] false (.ext "ex:agg") false []
      (.group [.var (v "x")] (.table Ωagg))) |> fun r =>
    match r with | .ok (.aggs a) => some a | _ => none) =
    some [([some (int 1)], some (str "{(2, 3), (3, 4)}")), ([some (int 2)], some (str "{(5, 6)}"))] := by
  decide

/-- One-column multisets of lists. -/
def M1 (xs : List Term) : List Key := xs.map fun t => [some t]

/-- 18.5.1.3 "Sum({1, 2, 3}) = op:numeric-add(1, op:numeric-add(2, op:numeric-add(3, 0)))". -/
example : setSum semEx defaultChoice (M1 [int 1, int 2, int 3]) = some (int 6) := by decide
example : setSum semEx defaultChoice [] = some (int 0) := by decide
/-- 18.5.1.4 "Avg({1, 2, 3}) = Sum({1, 2, 3})/Count({1, 2, 3}) = 6/3 = 2". -/
example : setAvg semEx defaultChoice (M1 [int 1, int 2, int 3]) = some (int 2) := by decide
example : setAvg semEx defaultChoice [] = some (int 0) := by decide
/-- 18.5.1.2 Count removes errors. -/
example : setCount semEx [[some (int 1)], [none], [some (int 1)]] = some (int 2) := by decide
/-- 18.5.1.5 / 18.5.1.6 Min and Max; "Min({}) = error". -/
example : setMin semEx defaultChoice (M1 [int 3, int 1, int 2]) = some (int 1) := by decide
example : setMax semEx defaultChoice (M1 [int 3, int 1, int 2]) = some (int 3) := by decide
example : setMin semEx defaultChoice [] = none := by decide
/-- With an error in the group, the literal Min returns the error (errors sort first under
ORDER BY ASC) while Max ignores it (errata-query-6, -23). -/
example : setMin semEx defaultChoice [[none], [some (int 1)]] = none := by decide
example : setMax semEx defaultChoice [[none], [some (int 1)]] = some (int 1) := by decide
/-- 18.5.1.7 "GroupConcat({"a", "b", "c"}, {"separator" → "."}) = "a.b.c"". -/
example : setGroupConcat semEx defaultChoice (M1 [str "a", str "b", str "c"]) [("separator", ".")] =
    some (str "a.b.c") := by decide
/-- Default separator is the space character. -/
example : setGroupConcat semEx defaultChoice (M1 [str "a", str "b"]) [] = some (str "a b") := by decide
/-- 18.5.1.8 "given Sample({"a", "b", "c"}), "a", "b", and "c" are all valid return values":
two different admissible pick choices give "a" and "c". -/
def lastChoice : Choice := { defaultChoice with pick := fun l => l.getLast? }
example : setSample defaultChoice (M1 [str "a", str "b", str "c"]) = some (str "a") := by decide
example : setSample lastChoice (M1 [str "a", str "b", str "c"]) = some (str "c") := by decide
example : setSample defaultChoice [] = none := by decide

/-! ## 18.2.4.1 example, translated and evaluated -/

/-- "SELECT (SUM(?val) AS ?sum) (COUNT(?a) AS ?count) WHERE { ?a rdf:value ?val . } GROUP BY ?a" -/
def qAgg : SubQ EFn :=
  selQ false [.as (.agg .sum false false [.var (v "val")] []) (v "sum"),
              .as (.agg .count false false [.var (v "a")] []) (v "count")]
    (grp1 (V "a") rdfValue (V "val")) (gb := [.expr (.var (v "a"))])

/-- "Let G := Group((?a), BGP(?a rdf:value ?val)); A1 = Aggregation((?val), Sum, {}, G);
A2 = Aggregation((?a), Count, {}, G); A := (A1, A2); Let P := AggregateJoin(A)", followed
by Extend for the SELECT expressions and the solution modifiers. -/
def Gagg : A := .group [.var (v "a")] (bgpOf (V "a") rdfValue (V "val"))
example : (translate semEx false ⟨.select, ds [], qAgg⟩).map (·.E) =
    .ok (.project (.toList (.extend (.extend
      (.aggregateJoin [.agg 1, .agg 2]
        [.aggregation [.var (v "val")] false .sum false [] Gagg,
         .aggregation [.var (v "a")] false .count false [] Gagg])
      (v "sum") (.var (.agg 1))) (v "count") (.var (.agg 2)))) [v "sum", v "count"]) := rfl

def Gval : Graph := [(iri ":a", iri rdfValue, int 1), (iri ":a", iri rdfValue, int 2), (iri ":b", iri rdfValue, int 3)]
example : runQ (ds Gval) qAgg =
    some [[(v "count", int 2), (v "sum", int 3)], [(v "count", int 1), (v "sum", int 3)]] := by decide

/-- HAVING (18.2.4.2): "HAVING (SUM(?val) > 2)" written as 2 < SUM(?val) keeps both
groups; with 3 < SUM(?val) none. -/
example : runQ (ds Gval) (selQ false [.as (.agg .sum false false [.var (v "val")] []) (v "sum")]
    (grp1 (V "a") rdfValue (V "val")) (gb := [.expr (.var (v "a"))])
    (hv := [.app .lt [.const (int 3), .agg .sum false false [.var (v "val")] []]])) = some [] := by decide

/-- A bare GROUP BY variable in SELECT becomes Sample(?a) (agg_i bound to ?a). -/
example : runQ (ds Gval) (selQ false [.var (v "a"), .as (.agg .count false true [] []) (v "n")]
    (grp1 (V "a") rdfValue (V "val")) (gb := [.expr (.var (v "a"))])) =
    some [[(v "a", iri ":a"), (v "n", int 2)], [(v "a", iri ":b"), (v "n", int 1)]] := by decide

/-! ## Solution modifiers, translated and evaluated -/

/-- ORDER BY DESC(?val) LIMIT 2 OFFSET 0 over the value graph. -/
example : runQ (ds Gval) (selQ false [.var (v "val")] (grp1 (V "a") rdfValue (V "val"))
    (ob := [.mk false (.var (v "val"))]) (lim := some 2)) =
    some [[(v "val", int 3)], [(v "val", int 2)]] := by decide

/-- SELECT DISTINCT ?a. -/
example : runQ (ds Gval) (selQ false [.var (v "a")] (grp1 (V "a") rdfValue (V "val")) (m := .distinct)) =
    some [[(v "a", iri ":a")], [(v "a", iri ":b")]] := by decide

/-- 18.2.4.4 syntax error: "SELECT (?val AS ?val) { ?a rdf:value ?val }". -/
example : (translate semEx false ⟨.select, ds [], selQ false [.as (.var (v "val")) (v "val")]
    (grp1 (V "a") rdfValue (V "val"))⟩).toOption.isNone = true := by decide

/-! ## Earlier findings re-derived against the full model -/

/-- SPARQLQUERY-8 / errata-query-21 (known): implicit grouping over no solutions gives no
row. "SELECT (COUNT(*) AS ?c) { ?s ?p ?o }" on the empty graph: no row; on "{}": one row. -/
def qCount (w : GGP EFn) : SubQ EFn := selQ false [.as (.agg .count false true [] []) (v "c")] w
example : runQ (ds []) (qCount (.group [.triples [(V "s", .var (v "p"), V "o")]])) = some [] := by decide
example : runQ (ds []) (qCount (.group [])) = some [[(v "c", int 1)]] := by decide

/-- SPARQLQUERY-9 (known, acknowledged in the text): "SELECT * { ?s :p ?v OPTIONAL { { ?s
:q ?w FILTER(?v = 1) } } }" over ":a :p 1 . :a :q 2": preferred reading (simplify after)
leaves ?w unbound; simplification during translation binds it. -/
def Gnest : Graph := [(iri ":a", iri ":p", int 1), (iri ":a", iri ":q", int 2)]
def qNest : SubQ EFn := selQ true [] (.group [.triples [T (V "s") ":p" (V "v")],
  .optional (.group [.union [.group [.triples [T (V "s") ":q" (V "w")],
    .filter (.app .eq [.var (v "v"), .const (int 1)])]]])])
example : runQ (ds Gnest) qNest = some [[(v "s", iri ":a"), (v "v", int 1)]] := by decide
example : runQ (ds Gnest) qNest (during := true) =
    some [[(v "s", iri ":a"), (v "v", int 1), (v "w", int 2)]] := by decide

/-- SPARQLQUERY-5 (known, CG Issue 3): substitute puts a blank node of the data into the
EXISTS pattern, where it acts as a variable. Data "_:c :p :d . :e :q :b"; query
"SELECT ?x { ?x :p :d FILTER EXISTS { ?x :q :b } }": the literal 1.1 answer is ?x = _:c
(renamed to _:1 by the scoping graph), although _:c has no :q. -/
def Gbn : Graph := [(.bnode 0, iri ":p", iri ":d"), (iri ":e", iri ":q", iri ":b")]
def qBn : SubQ EFn := selQ false [.var (v "x")] (.group [.triples [T (V "x") ":p" (I ":d")],
  .filter (.existsE (.group [.triples [T (V "x") ":q" (I ":b")]]))])
example : (match translate semEx false ⟨.select, ds Gbn, qBn⟩ with
    | .ok aq => okMs (evalAbstractScoped ctx 40 aq) | _ => none) = some [[(v "x", .bnode 1)]] := by decide

/-- SPARQLQUERY-1 (partly known): "SELECT * { ?s :p ?x FILTER EXISTS { BIND(1 AS ?x) } }"
passes the 18.2.1 scope checks (which do not look inside EXISTS) and its evaluation is
undefined: substitute puts a term in the target of Extend. -/
def qBindEx : SubQ EFn := selQ true [] (.group [.triples [T (V "s") ":p" (V "x")],
  .filter (.existsE (.group [.bind (.const (int 1)) (v "x")]))])
example : scopeOKSubQ qBindEx = true := by decide
example : (match translate semEx false ⟨.select, ds [(iri ":a", iri ":p", int 2)], qBindEx⟩ with
    | .ok aq => errOf (evalAbstract ctx 40 aq) | _ => none) = some .illFormed := by decide

/-- SPARQLQUERY-2 (partly known): "SELECT (1 AS ?x) {} VALUES ?x {2}" passes the 18.2.4.4
check (VS is the scope of the WHERE pattern) and the 18.2.1 checks as modelled, and its
algebra Extend(Join(…, ToMultiSet(data)), ?x, 1) is undefined. -/
def qValAs : SubQ EFn := selQ false [.as (.const (int 1)) (v "x")] (.group [])
  (vals := some ([v "x"], [[some (int 2)]]))
example : scopeOKSubQ qValAs = true := by decide
example : (match translate semEx false ⟨.select, ds [], qValAs⟩ with
    | .ok aq => errOf (evalAbstract ctx 40 aq) | _ => none) = some .extendUndefined := by decide

/-- 18.2.1 BIND scope restriction: "{ ?s :p ?v BIND(1 AS ?v) }" is rejected. -/
example : scopeOKGGP (.group [.triples [T (V "s") ":p" (V "v")], .bind (.const (int 1)) (v "v")] : GGP EFn) =
    false := by decide

/-! ## 18.7 Simple entailment, condition 3 on an example -/

/-- SG = { :a :p _:5 }, BGP = { ?x :p _:0 }, the solution {?x ↦ :a} with BGP1 = { ?x :p _:7 }:
SG simply entails SG ∪ μ(BGP1). -/
example : (instBGP [(v "x", iri ":a")] [(V "x", I ":p", .term (.bnode 7))]).map
    (fun g => simplyEntailsB [[(iri ":a", iri ":p", .bnode 5)]]
      ([(iri ":a", iri ":p", .bnode 5)] ++ g)) = some true := by decide

/-- A graph does not simply entail a triple it lacks. -/
example : simplyEntailsB [[(iri ":a", iri ":p", .bnode 5)]] [(iri ":a", iri ":q", .bnode 1)] = false := by decide


/-! ## Sample of the official test suite (w3c/rdf-tests, sparql11) -/

def ex (s : String) : String := "http://example/" ++ s
def EX (s : String) : TV := I (ex s)
def eiri (s : String) : Term := iri (ex s)

/-- negation/part-minuend.ttl -/
def Gpm : Graph :=
  [(eiri "a1", iri rdfType, eiri "Min"), (eiri "a1", eiri "p1", eiri "b1"),
   (eiri "a2", iri rdfType, eiri "Min"), (eiri "a2", eiri "p1", eiri "b2"),
   (eiri "a3", iri rdfType, eiri "Min"), (eiri "a3", eiri "p1", eiri "b3"),
   (eiri "a4", iri rdfType, eiri "Min"),
   (eiri "d1", iri rdfType, eiri "Sub"), (eiri "d1", eiri "q1", eiri "b1"),
   (eiri "d3", iri rdfType, eiri "Sub"), (eiri "d3", eiri "q1", eiri "b3"), (eiri "d3", eiri "q2", eiri "c3"),
   (eiri "d4", iri rdfType, eiri "Sub"), (eiri "d4", eiri "q1", eiri "b4"), (eiri "d4", eiri "q2", eiri "c4"),
   (eiri "d5", iri rdfType, eiri "Sub")]

/-- negation/part-minuend.rq: "select ?a ?b ?c { ?a a :Min OPTIONAL { ?a :p1 ?b } OPTIONAL
{ ?a :p2 ?c } MINUS { ?d a :Sub OPTIONAL { ?d :q1 ?b } OPTIONAL { ?d :q2 ?c } } } order by ?a" -/
def qPm : SubQ EFn :=
  selQ false [.var (v "a"), .var (v "b"), .var (v "c")]
    (.group [.triples [T (V "a") rdfType (EX "Min")],
      .optional (grp1 (V "a") (ex "p1") (V "b")), .optional (grp1 (V "a") (ex "p2") (V "c")),
      .minus (.group [.triples [T (V "d") rdfType (EX "Sub")],
        .optional (grp1 (V "d") (ex "q1") (V "b")), .optional (grp1 (V "d") (ex "q2") (V "c"))])])
    (ob := [.mk true (.var (v "a"))])

/-- Expected result part-minuend.srx: (a2, b2) and (a4). -/
example : runQ (ds Gpm) qPm = some [[(v "a", eiri "a2"), (v "b", eiri "b2")], [(v "a", eiri "a4")]] := by
  decide

/-- aggregates/agg-empty-group-count-1: "SELECT (count(*) AS ?C) WHERE { ?s :p ?x } GROUP BY
?s" on empty data: expected no result. The model agrees. -/
example : runQ (ds []) (selQ false [.as (.agg .count false true [] []) (v "C")]
    (grp1 (V "s") (ex "p") (V "x")) (gb := [.expr (.var (v "s"))])) = some [] := by decide

/-- aggregates/agg-empty-group-count-2: the same without GROUP BY: expected one result
C = 0. The literal Section 18 gives no result (errata-query-21). -/
example : runQ (ds []) (selQ false [.as (.agg .count false true [] []) (v "C")]
    (grp1 (V "s") (ex "p") (V "x"))) = some [] := by decide

/-- aggregates/agg-avg-03: "SELECT (AVG(?o) AS ?avg) WHERE { ?s ?p ?o }" with no data:
expected one result avg = 0; the literal Section 18 gives none (errata-query-21). The set
function itself gives 0 on an empty group (`setAvg semEx defaultChoice [] = some (int 0)`). -/
example : runQ (ds []) (selQ false [.as (.agg .avg false false [.var (v "o")] []) (v "avg")]
    (.group [.triples [(V "s", .var (v "p"), V "o")]])) = some [] := by decide


/-! ## Observations 10, 16, 17 of the coverage file

Review (audit/semweb/newdefects/sparql-query.md): Observation 10 is KNOWN
(w3c/sparql-query#393, #402; fixed in the SPARQL 1.2 draft by PR #417); 16 is confirmed
but narrow (section 11.2 states the intended meaning); 17 is confirmed. The theorems state
what the literal Section 18 text gives. -/

/-- Observation 10: a blank node as endpoint of a non-trivial path is an RDF term (x:term)
in 18.4, so `_:b :p* ?y` starts ALP at the query's own blank node: the zero-length step
returns ?y = _:b (a blank node of the query, in no graph), while the one-step matches go
through the BGP rule, where the same blank node acts as a variable. In the triple pattern
`_:b :p ?y` only the variable reading applies. (Known: w3c/sparql-query#393, #402.) -/
theorem bnode_path_endpoint :
    okMs (runA (ds Gcyc) (.path (.term (.bnode 9)) (.zeroOrMore (.link ":p")) (V "y"))) =
      some [[(v "y", .bnode 9)], [(v "y", iri ":b")], [(v "y", iri ":a")]] ∧
    okMs (runA (ds Gcyc) (.bgp [(.term (.bnode 9), I ":p", V "y")])) =
      some [[(v "y", iri ":b")], [(v "y", iri ":a")]] := by decide

/-- Observation 16: GROUP BY (expr AS v) never binds v under the literal 18.2.4.1
translation: "SELECT ?k (COUNT(*) AS ?n) WHERE { ?a rdf:value ?val } GROUP BY (?a AS ?k)".
Section 11.2 states the intended meaning ("equivalent to { ... BIND (?x + ?y AS ?z) } GROUP
BY ?z"), which the 18.2.4.1 algorithm does not realise. -/
theorem group_by_as_unbound :
    runQ (ds Gval) (selQ false [.var (v "k"), .as (.agg .count false true [] []) (v "n")]
      (grp1 (V "a") rdfValue (V "val")) (gb := [.as (.var (v "a")) (v "k")])) =
      some [[(v "n", int 2)], [(v "n", int 1)]] := by decide

/-- Observation 17: a grouped query without aggregates and without bare SELECT variables has
no solution at all: "SELECT (1 AS ?one) WHERE { ?a rdf:value ?val } GROUP BY ?a". -/
theorem agg_join_no_aggregates :
    runQ (ds Gval) (selQ false [.as (.const (int 1)) (v "one")]
      (grp1 (V "a") rdfValue (V "val")) (gb := [.expr (.var (v "a"))])) = some [] := by decide

end Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples
