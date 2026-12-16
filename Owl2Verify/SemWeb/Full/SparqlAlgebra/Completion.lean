import Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Abbrev

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Completion

  Checks added in the completion pass (December 2026):
  * section 4 abbreviations (18.2.2.1), with the document's own examples, including the
    exact blank-node allocation of the collection examples of 4.2.3;
  * SERVICE (SPARQL 1.1 Federated Query 3.1 and 3.2): translation examples of 3.2.1 and
    the three outcomes of Invocation;
  * the four special cases of the predicate property path (18.4), ListEval of an unbound
    variable (18.5.1), "A property path does not span multiple graphs" (18.1.7);
  * order preservation of Distinct and Reduced (18.5), errata-query-16 on SAMPLE;
  * a further sample of the official test suite (w3c/rdf-tests sparql11: property-path
    pp11, pp14, path-2-2 on data-diamond and data-diamond-loop; exists01; group01; sq11),
    with the queries written in the section 4 syntax and expanded by `Abbrev`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra.Completion

open Owl2Verify.SemWeb.Full.SparqlAlgebra
open Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples

/-! ## Section 4 abbreviations (18.2.2.1) -/

/-- A stand-in for the RFC 3986 section 5.2 resolution parameter, correct only for the
references used below: a reference containing ':' is absolute; otherwise it is appended to
the base. -/
def toyResolve (base : IRI) (ref : String) : IRI := if ref.toList.contains ':' then ref else base ++ ref

/-- The prologue of the section 4 examples. -/
def pro4 : Prologue where
  base := "http://example.org/book/"
  prefixes := [("book", "http://example.org/book/"), ("", "http://example.org/"),
    ("foaf", "http://xmlns.com/foaf/0.1/"), ("dc", "http://purl.org/dc/elements/1.1/"),
    ("appNS", "http://example.org/app#"), ("ns", "http://example.org/ns#")]
  resolve := toyResolve

def runX {α : Type} (m : XM α) : Option α := (m.run' (0, [])).toOption
def xb (blk : List TriplesS) : Option (List SynTriple) := (expandBlockFrom pro4 0 blk).toOption

def pn (l : String) : IriS := .pname "" l
def P (l : String) : VerbS := .path (.iri (pn l))
def ex4 (l : String) : TV := .term (.iri ("http://example.org/" ++ l))
def b (n : Nat) : TV := .term (.bnode n)
def pv (l : String) : Verb := .path (.iri ("http://example.org/" ++ l))
def rdfV (l : String) : Verb := .path (.iri (rdfNS ++ l))
def litI (n : String) : TV := .term (.lit ⟨n, some (xsdNS ++ "integer"), none⟩)
def sL (s : String) : TV := .term (str s)

/-- 4.1.1 "The following fragments are some of the different ways to write the same IRI:
<http://example.org/book/book1>; BASE <http://example.org/book/> <book1>; PREFIX book:
<http://example.org/book/> book:book1". -/
example : runX (expandIri pro4 (.ref "http://example.org/book/book1")) = some "http://example.org/book/book1" := by
  decide +kernel
example : runX (expandIri pro4 (.ref "book1")) = some "http://example.org/book/book1" := by decide +kernel
example : runX (expandIri pro4 (.pname "book" "book1")) = some "http://example.org/book/book1" := by decide +kernel

/-- 4.1.1.1 "SPARQL local names also allow the non-alphanumeric characters allowed in IRIs
via backslash character escapes (e.g. ns:id\=123)". -/
example : runX (expandIri pro4 (.pname "ns" "id\\=123")) = some "http://example.org/ns#id=123" := by decide +kernel

/-- An undeclared prefix is an error. -/
example : runX (expandIri pro4 (.pname "zz" "a")) = none := by decide +kernel

/-- 4.1.2 "1, which is the same as "1"^^xsd:integer; 1.3, which is the same as
"1.3"^^xsd:decimal; 1.300 ... "1.300"^^xsd:decimal; 1.0e6 ... "1.0e6"^^xsd:double; true
... "true"^^xsd:boolean; false ... "false"^^xsd:boolean"; 'chat'@fr; "abc"^^appNS:appDataType. -/
example : runX (expandLit pro4 (.integer "1")) = some ⟨"1", some (xsdNS ++ "integer"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.integer "1")) = some (match int 1 with | .lit l => l | _ => ⟨"", none, none⟩) := by
  decide +kernel
example : runX (expandLit pro4 (.decimal "1.3")) = some ⟨"1.3", some (xsdNS ++ "decimal"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.decimal "1.300")) = some ⟨"1.300", some (xsdNS ++ "decimal"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.double "1.0e6")) = some ⟨"1.0e6", some (xsdNS ++ "double"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.bool true)) = some ⟨"true", some (xsdNS ++ "boolean"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.bool false)) = some ⟨"false", some (xsdNS ++ "boolean"), none⟩ := by decide +kernel
example : runX (expandLit pro4 (.lang "chat" "fr")) = some ⟨"chat", none, some "fr"⟩ := by decide +kernel
example : runX (expandLit pro4 (.typed "abc" (.pname "appNS" "appDataType"))) =
    some ⟨"abc", some "http://example.org/app#appDataType", none⟩ := by decide +kernel

/-- 4.1.4 "[ :p "v" ] :q "w" . which is equivalent to the two triples: _:b57 :p "v" .
_:b57 :q "w" ." (the allocated label is _:0 here). -/
example : xb [(.bnodePL [.mk (P "p") [.lit (.str "v")]], [.mk (P "q") [.lit (.str "w")]])] =
    some [(b 0, pv "p", sL "v"), (b 0, pv "q", sL "w")] := by decide +kernel

/-- "[ :p "v" ] ." and "[] :p "v" ." are both equivalent to "_:b57 :p "v" .". -/
example : xb [(.bnodePL [.mk (P "p") [.lit (.str "v")]], [])] = some [(b 0, pv "p", sL "v")] := by decide +kernel
example : xb [(.anon, [.mk (P "p") [.lit (.str "v")]])] = some [(b 0, pv "p", sL "v")] := by decide +kernel

/-- ":x :q [ :p "v" ] . which is equivalent to the two triples: :x :q _:b57 . _:b57 :p "v" .". -/
example : xb [(.iri (pn "x"), [.mk (P "q") [.bnodePL [.mk (P "p") [.lit (.str "v")]]]])] =
    some [(ex4 "x", pv "q", b 0), (b 0, pv "p", sL "v")] := by decide +kernel

/-- "[ foaf:name ?name ; foaf:mbox <mailto:alice@example.org> ] ... is the same as writing
_:b18 foaf:name ?name . _:b18 foaf:mbox <mailto:alice@example.org> .". -/
example : xb [(.bnodePL [.mk (.path (.iri (.pname "foaf" "name"))) [.var (v "name")],
      .mk (.path (.iri (.pname "foaf" "mbox"))) [.iri (.ref "mailto:alice@example.org")]], [])] =
    some [(b 0, .path (.iri "http://xmlns.com/foaf/0.1/name"), V "name"),
          (b 0, .path (.iri "http://xmlns.com/foaf/0.1/mbox"), I "mailto:alice@example.org")] := by decide +kernel

/-- 4.2.1 / 4.2.2 "?x foaf:name ?name ; foaf:nick "Alice" , "Alice_" . is equivalent to
?x foaf:name ?name . ?x foaf:nick "Alice" . ?x foaf:nick "Alice_" .". -/
example : xb [(.var (v "x"), [.mk (.path (.iri (.pname "foaf" "name"))) [.var (v "name")],
      .mk (.path (.iri (.pname "foaf" "nick"))) [.lit (.str "Alice"), .lit (.str "Alice_")]])] =
    some [(V "x", .path (.iri "http://xmlns.com/foaf/0.1/name"), V "name"),
          (V "x", .path (.iri "http://xmlns.com/foaf/0.1/nick"), sL "Alice"),
          (V "x", .path (.iri "http://xmlns.com/foaf/0.1/nick"), sL "Alice_")] := by decide +kernel

/-- 4.2.3 "(1 ?x 3 4) :p "w" . is syntactic sugar for ... _:b0 rdf:first 1 ; rdf:rest _:b1 .
_:b1 rdf:first ?x ; rdf:rest _:b2 . _:b2 rdf:first 3 ; rdf:rest _:b3 . _:b3 rdf:first 4 ;
rdf:rest rdf:nil . _:b0 :p "w" ." (same labels b0 to b3). -/
example : xb [(.coll [.lit (.integer "1"), .var (v "x"), .lit (.integer "3"), .lit (.integer "4")],
      [.mk (P "p") [.lit (.str "w")]])] =
    some [(b 0, rdfV "first", litI "1"), (b 0, rdfV "rest", b 1),
          (b 1, rdfV "first", V "x"), (b 1, rdfV "rest", b 2),
          (b 2, rdfV "first", litI "3"), (b 2, rdfV "rest", b 3),
          (b 3, rdfV "first", litI "4"), (b 3, rdfV "rest", .term (.iri (rdfNS ++ "nil"))),
          (b 0, pv "p", sL "w")] := by decide +kernel

/-- 4.2.3 "(1 [:p :q] ( 2 ) ) . is syntactic sugar for: _:b0 rdf:first 1 ; rdf:rest _:b1 .
_:b1 rdf:first _:b2 . _:b2 :p :q . _:b1 rdf:rest _:b3 . _:b3 rdf:first _:b4 . _:b4
rdf:first 2 ; rdf:rest rdf:nil . _:b3 rdf:rest rdf:nil ." (same labels and the same order). -/
example : xb [(.coll [.lit (.integer "1"), .bnodePL [.mk (P "p") [.iri (pn "q")]],
      .coll [.lit (.integer "2")]], [])] =
    some [(b 0, rdfV "first", litI "1"), (b 0, rdfV "rest", b 1),
          (b 1, rdfV "first", b 2), (b 2, pv "p", ex4 "q"),
          (b 1, rdfV "rest", b 3), (b 3, rdfV "first", b 4),
          (b 4, rdfV "first", litI "2"), (b 4, rdfV "rest", .term (.iri (rdfNS ++ "nil"))),
          (b 3, rdfV "rest", .term (.iri (rdfNS ++ "nil")))] := by decide +kernel

/-- "The form "()" is an alternative for the IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#nil." -/
example : xb [(.var (v "x"), [.mk (P "p") [.coll []]])] =
    some [(V "x", pv "p", .term (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))] := by decide +kernel

/-- 4.2.4 "?x a :Class1 . [ a :appClass ] :p "v" . is syntactic sugar for: ?x rdf:type
:Class1 . _:b0 rdf:type :appClass . _:b0 :p "v" .". -/
example : xb [(.var (v "x"), [.mk .a [.iri (pn "Class1")]]),
      (.bnodePL [.mk .a [.iri (pn "appClass")]], [.mk (P "p") [.lit (.str "v")]])] =
    some [(V "x", rdfV "type", ex4 "Class1"), (b 0, rdfV "type", ex4 "appClass"),
          (b 0, pv "p", sL "v")] := by decide +kernel

/-- Blank node labels: the same label is the same blank node; `[]` never reuses one. -/
example : xb [(.bnodeLabel "abc", [.mk (P "p") [.bnodeLabel "abc", .anon]]),
      (.bnodeLabel "x", [.mk (P "q") [.bnodeLabel "abc"]])] =
    some [(b 0, pv "p", b 0), (b 0, pv "p", b 1), (b 2, pv "q", b 0)] := by decide +kernel

/-- 4.2 "The following examples express the same query": dc:title with a full IRI, a
prefixed name and a relative IRI give the same triple pattern. -/
example : xb [(.iri (.ref "http://example.org/book/book1"), [.mk (.path (.iri (.pname "dc" "title"))) [.var (v "title")]])] =
    xb [(.iri (.pname "book" "book1"), [.mk (.path (.iri (.pname "dc" "title"))) [.var (v "title")]])] := by decide +kernel
example : xb [(.iri (.ref "book1"), [.mk (.path (.iri (.pname "dc" "title"))) [.var (v "title")]])] =
    xb [(.iri (.pname "book" "book1"), [.mk (.path (.iri (.pname "dc" "title"))) [.var (v "title")]])] := by decide +kernel

/-- Paths with prefixed names: "?s :p/:q ?o". -/
example : xb [(.var (v "s"), [.mk (.path (.seq (.iri (pn "p")) (.iri (pn "q")))) [.var (v "o")]])] =
    some [(V "s", .path (.seq (.iri "http://example.org/p") (.iri "http://example.org/q")), V "o")] := by decide +kernel

/-! ## SERVICE (SPARQL 1.1 Federated Query 3) -/

/-- Federated Query 3.2.1, first example: "... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2
?v2 } { ?s :p3 ?v2 } }" printed as "Join( Service( <srvc>, BGP( ?s :p2 ?v2 ), false ),
BGP( ?s :p3 ?v2 ) )". The algorithm of 3.1 also keeps the first group (Observations 33). -/
def gS (silent : Bool) : GGP EFn :=
  .group [.union [grp1 (V "s") ":p1" (V "v1")], .service silent (I "srvc") (grp1 (V "s") ":p2" (V "v2")),
    .union [grp1 (V "s") ":p3" (V "v2")]]
example : trSimp (gS false) = .ok (.join (.join (bgpOf (V "s") ":p1" (V "v1"))
    (.service false (I "srvc") (bgpOf (V "s") ":p2" (V "v2")))) (bgpOf (V "s") ":p3" (V "v2"))) := rfl
/-- Second example: SERVICE SILENT gives "Service( <srvc>, BGP( ?s :p2 ?v2 ), true )". -/
example : trSimp (gS true) = .ok (.join (.join (bgpOf (V "s") ":p1" (V "v1"))
    (.service true (I "srvc") (bgpOf (V "s") ":p2" (V "v2")))) (bgpOf (V "s") ":p3" (V "v2"))) := rfl

/-- A context whose only reachable endpoint is <ok>, returning one solution. -/
def ctxS : Ctx EFn :=
  { ctx with service := fun _ t _ => if t = iri "ok" then some [[(v "x", int 1)]] else none }

/-- Invocation: a successful invocation returns the remote solutions; a failed SILENT one
returns Ω0; a failed non-silent one is an error; SERVICE ?var has no official semantics. -/
example : okMs (eval ctxS 10 (ds []) [] (.service false (I "ok") .Z)) = some [[(v "x", int 1)]] := by decide +kernel
example : okMs (eval ctxS 10 (ds []) [] (.service true (I "down") .Z)) = some Omega0 := by decide +kernel
example : errOf (eval ctxS 10 (ds []) [] (.service false (I "down") .Z)) = some .serviceFailed := by decide +kernel
example : errOf (eval ctxS 10 (ds []) [] (.service false (V "srv") .Z)) = some .serviceFailed := by decide +kernel
/-- A failed SERVICE SILENT is the join identity: the rest of the group is unaffected. -/
example : okMs (eval ctxS 10 (ds Gb) Gb (.join (bgpOf (V "x") ":p" (I ":c")) (.service true (I "down") .Z))) =
    some [[(v "x", iri ":b")], [(v "x", iri ":a")]] := by decide +kernel

/-! ## 18.4 predicate property path: the four special cases -/

/-- "eval(Path(X:var, link(iri), Y:var)) = { (X, xn) (Y, yn) | ... triple (xn iri yn) is in
the active graph }". -/
example : evalPath Gb 0 (V "x") (.link ":p") (V "y") =
    [[(v "x", iri ":a"), (v "y", iri ":b")], [(v "x", iri ":b"), (v "y", iri ":c")],
     [(v "x", iri ":a"), (v "y", iri ":c")]] := by decide +kernel
/-- "eval(Path(X:var, link(iri), Y:term)) = { (X, xn) | ... triple (xn iri Y) ... }". -/
example : evalPath Gb 0 (V "x") (.link ":p") (I ":c") = [[(v "x", iri ":b")], [(v "x", iri ":a")]] := by decide +kernel
/-- "eval(Path(X:term, link(iri), Y:var)) = { (Y, yn) | ... triple (X iri yn) ... }". -/
example : evalPath Gb 0 (I ":a") (.link ":p") (V "y") = [[(v "y", iri ":b")], [(v "y", iri ":c")]] := by decide +kernel
/-- "eval(Path(X:term, link(iri), Y:term)) = { μ0 } if triple (X iri Y) is in the active
graph = Ω0" and "{ } if triple (X iri Y) is not in the active graph". -/
example : evalPath Gb 0 (I ":a") (.link ":p") (I ":b") = Omega0 := by decide +kernel
example : evalPath Gb 0 (I ":b") (.link ":p") (I ":a") = [] := by decide +kernel

/-- 18.1.7 "A property path does not span multiple graphs in a dataset": :a :p :b in one
named graph and :b :p :c in another give no :a :p+ :c. -/
def Dsp : Dataset := ⟨[], [(":g1", [(iri ":a", iri ":p", iri ":b")]), (":g2", [(iri ":b", iri ":p", iri ":c")])]⟩
example : okMs (runA Dsp (.graph (V "g") (.path (I ":a") (.oneOrMore (.link ":p")) (V "y")))) =
    some [[(v "g", iri ":g1"), (v "y", iri ":b")]] := by decide +kernel

/-! ## 18.5.1 ListEval of an unbound variable -/

/-- "ListEval((unbound), μ) = (error), as the evaluation of an unbound expression is an
error." -/
example : (listEval [fun μ => .ok (μ.app (v "z"))] [(v "x", int 1)]).toOption = some [none] := by decide +kernel

/-! ## 18.5 order preservation of Distinct and Reduced -/

theorem dedup_sublist {α : Type} [DecidableEq α] (l : List α) : (dedup l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a r ih => exact ((List.filter_sublist (l := dedup r)).trans ih).cons_cons a

/-- "The order of Distinct(Ψ) must preserve any ordering given by OrderBy": Distinct keeps
a subsequence of its input. -/
theorem distinct_sublist (Ψ : SolSeq) : (opDistinct Ψ).Sublist Ψ := dedup_sublist Ψ

/-- The default REDUCED choice satisfies the order field `reduce_order`. -/
theorem default_reduce_order {α : Type} [DecidableEq α] (l : List α) :
    (defaultChoice.reduce l).Sublist l := List.Sublist.refl l

/-! ## errata-query-16: SAMPLE should prefer a defined value -/

/-- errata-query-16 (a suggested "SHOULD"): "SAMPLE should return a defined value in
preference to "undef" (i.e. when "error" is in the choice multiset)". -/
def SamplePrefersDefined (c : Choice) : Prop :=
  ∀ M : List Key, (flatten M).any Option.isSome = true → (setSample c M).isSome = true

/-- The default oracle (first element) does not follow the suggestion. (A polymorphic oracle
cannot inspect whether a value is an error, so no `Choice` of this model can follow it for
every M; see the coverage file.) -/
theorem default_sample_not_preferring : ¬ SamplePrefersDefined defaultChoice := by
  intro h
  have := h [[none], [some (str "a")]] (by decide)
  exact absurd this (by decide)

/-! ## Test suite sample (w3c/rdf-tests, sparql/sparql11), queries in section 4 syntax -/

/-- A triples block written in section 4 syntax, expanded with the prologue `pro`. -/
def blk (pro : Prologue) (bl : List TriplesS) : Elem EFn :=
  .triples ((expandBlockFrom pro 0 bl).toOption.getD [])

def proPP : Prologue := { base := "", resolve := toyResolve, prefixes := [("ex", "http://www.example.org/schema#"), ("in", "http://www.example.org/instance#")] }
def sch (l : String) : Term := iri ("http://www.example.org/schema#" ++ l)
def ins (l : String) : Term := iri ("http://www.example.org/instance#" ++ l)

/-- property-path/pp11.ttl -/
def Gpp11 : Graph := [(ins "a", sch "p1", ins "b"), (ins "b", sch "p2", ins "c"),
  (ins "a", sch "p1", ins "d"), (ins "d", sch "p2", ins "c")]
/-- property-path/pp11.rq: "select * where { in:a ex:p1/ex:p2 ?x }"; pp11.srx: two rows x = in:c. -/
def qpp11 : SubQ EFn := selQ true [] (.group [blk proPP [(.iri (.pname "in" "a"),
  [.mk (.path (.seq (.iri (.pname "ex" "p1")) (.iri (.pname "ex" "p2")))) [.var (v "x")]])]])
example : runQ (ds Gpp11) qpp11 = some [[(v "x", ins "c")], [(v "x", ins "c")]] := by decide +kernel

def proEx : Prologue := { base := "", resolve := toyResolve, prefixes := [("", "http://example/")] }
def e (l : String) : Term := iri ("http://example/" ++ l)

/-- property-path/data-diamond.ttl and data-diamond-loop.ttl -/
def Gdiamond : Graph := [(e "a", e "p", e "b"), (e "b", e "p", e "z"), (e "a", e "p", e "c"), (e "c", e "p", e "z")]
def GdiamondLoop : Graph := Gdiamond ++ [(e "c", e "p", e "c")]
/-- property-path/path-2-2.rq: "select * where { :a :p+ ?z }". -/
def qpath22 : SubQ EFn := selQ true [] (.group [blk proEx [(.iri (pn "a"), [.mk (.path (.plus (.iri (pn "p")))) [.var (v "z")]])]])
/-- diamond-2.srx: z = :b, :c, :z (each once: "distinct nodes connected by the path"). -/
example : (runQ (ds Gdiamond) qpath22).map (msEqB · [[(v "z", e "b")], [(v "z", e "c")], [(v "z", e "z")]]) =
    some true := by decide +kernel
/-- diamond-loop-2.srx: z = :c, :z, :b. -/
example : (runQ (ds GdiamondLoop) qpath22).map (msEqB · [[(v "z", e "c")], [(v "z", e "z")], [(v "z", e "b")]]) =
    some true := by decide +kernel

def proFoaf : Prologue := { base := "", resolve := toyResolve, prefixes := [("", "http://example.org/"), ("foaf", "http://xmlns.com/foaf/0.1/")] }
def o (l : String) : Term := iri ("http://example.org/" ++ l)
def knows : Term := iri "http://xmlns.com/foaf/0.1/knows"
/-- property-path/pp14.ttl -/
def Gpp14 : Graph := [(o "a", knows, o "b"), (o "b", knows, o "c")]
/-- property-path/pp14.rq: "SELECT * WHERE { ?X foaf:knows* ?Y } ORDER BY ?X ?Y". -/
def qpp14 : SubQ EFn := selQ true [] (.group [blk proFoaf [(.var (v "X"),
    [.mk (.path (.star (.iri (.pname "foaf" "knows")))) [.var (v "Y")]])]])
  (ob := [.mk true (.var (v "X")), .mk true (.var (v "Y"))])
/-- pp14.srx: (a,a) (a,b) (a,c) (b,b) (b,c) (c,c), in this order. -/
example : runQ (ds Gpp14) qpp14 =
    some [[(v "X", o "a"), (v "Y", o "a")], [(v "X", o "a"), (v "Y", o "b")],
          [(v "X", o "a"), (v "Y", o "c")], [(v "X", o "b"), (v "Y", o "b")],
          [(v "X", o "b"), (v "Y", o "c")], [(v "X", o "c"), (v "Y", o "c")]] := by decide +kernel

def proExO : Prologue := { base := "", resolve := toyResolve, prefixes := [("ex", "http://www.example.org/")] }
def w (l : String) : Term := iri ("http://www.example.org/" ++ l)
/-- exists/exists01.ttl: ":s :p :o, :o1, :o2. :t :p :o1, :o2." -/
def Gex01 : Graph := [(w "s", w "p", w "o"), (w "s", w "p", w "o1"), (w "s", w "p", w "o2"),
  (w "t", w "p", w "o1"), (w "t", w "p", w "o2")]
/-- exists/exists01.rq: "select * where { ?s ?p ?o filter exists {?s ?p ex:o} }". -/
def qex01 : SubQ EFn := selQ true [] (.group [
  blk proExO [(.var (v "s"), [.mk (.var (v "p")) [.var (v "o")]])],
  .filter (.existsE (.group [blk proExO [(.var (v "s"), [.mk (.var (v "p")) [.iri (.pname "ex" "o")]])]]))])
/-- exists01.srx: (s, p, o), (s, p, o1), (s, p, o2). -/
example : (runQ (ds Gex01) qex01).map (msEqB · [[(v "o", w "o"), (v "p", w "p"), (v "s", w "s")],
    [(v "o", w "o1"), (v "p", w "p"), (v "s", w "s")], [(v "o", w "o2"), (v "p", w "p"), (v "s", w "s")]]) =
    some true := by decide +kernel

/-- grouping/group-data-1.ttl: ":s1 :p 1 . :s1 :q 9 . :s2 :p 2 ." -/
def Ggr : Graph := [(e "s1", e "p", int 1), (e "s1", e "q", int 9), (e "s2", e "p", int 2)]
/-- grouping/group01.rq: "SELECT ?s { ?s :p ?v . } GROUP BY ?s"; group01.srx: s1, s2. -/
def qgr01 : SubQ EFn := selQ false [.var (v "s")]
  (.group [blk proEx [(.var (v "s"), [.mk (P "p") [.var (v "v")]])]]) (gb := [.expr (.var (v "s"))])
example : runQ (ds Ggr) qgr01 = some [[(v "s", e "s1")], [(v "s", e "s2")]] := by decide +kernel

/-- subquery/sq11: the prefix ":" is <http://www.example.org> (no trailing slash). -/
def proSq : Prologue := { base := "", resolve := toyResolve, prefixes := [("", "http://www.example.org"), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#")] }
def q (l : String) : Term := iri ("http://www.example.org" ++ l)
def rdfsLabel : Term := iri "http://www.w3.org/2000/01/rdf-schema#label"
def xsdDecimal : IRI := "http://www.w3.org/2001/XMLSchema#decimal"
/-- An order item "[ :amount a ; rdfs:label "l" ; :price p ]" as blank node `n`. -/
def item (ord : String) (n : Nat) (amt : Nat) (l : String) (price : Term) : Graph :=
  [(q ord, q "hasItem", .bnode n), (.bnode n, q "amount", int amt), (.bnode n, rdfsLabel, str l),
   (.bnode n, q "price", price)]
/-- subquery/sq11.ttl -/
def Gsq11 : Graph :=
  [(q "order1", iri rdfType, q "Order")] ++ item "order1" 100 2 "Ice Cream" (int 4) ++
    item "order1" 101 2 "Pizza" (int 10) ++ item "order1" 102 1 "Wine" (int 8) ++
  [(q "order2", iri rdfType, q "Order")] ++ item "order2" 103 3 "Ice Cream" (int 4) ++
    item "order2" 104 2 "Pasta" (int 8) ++ item "order2" 105 3 "Soft Drink" (int 6) ++
  [(q "order3", iri rdfType, q "Order")] ++ item "order3" 106 1 "Sandwich" (int 3) ++
    item "order3" 107 1 "Soft Drink" (int 2) ++
  [(q "order4", iri rdfType, q "Order")] ++ item "order4" 108 1 "Bagel" (.lit ⟨"3.5", some xsdDecimal, none⟩) ++
    item "order4" 109 1 "Soft Drink" (int 2)
/-- subquery/sq11.rq: "SELECT ?L WHERE { ?O :hasItem [ rdfs:label ?L ] . { SELECT DISTINCT
?O WHERE { ?O a :Order } ORDER BY ?O LIMIT 2 } } ORDER BY ?L". -/
def qsq11 : SubQ EFn :=
  selQ false [.var (v "L")]
    (.group [blk proSq [(.var (v "O"), [.mk (P "hasItem") [.bnodePL [.mk (.path (.iri (.pname "rdfs" "label"))) [.var (v "L")]]]])],
      .union [.subSelect (selQ false [.var (v "O")] (.group [blk proSq [(.var (v "O"), [.mk .a [.iri (pn "Order")]])]])
        (ob := [.mk true (.var (v "O"))]) (m := .distinct) (lim := some 2))]])
    (ob := [.mk true (.var (v "L"))])
/-- sq11.srx: "Ice Cream", "Ice Cream", "Pasta", "Pizza", "Soft Drink", "Wine". -/
example : runQ (ds Gsq11) qsq11 =
    some [[(v "L", str "Ice Cream")], [(v "L", str "Ice Cream")], [(v "L", str "Pasta")],
          [(v "L", str "Pizza")], [(v "L", str "Soft Drink")], [(v "L", str "Wine")]] := by decide +kernel

/-! ## 18.1.1 IRI syntax -/

/-- 18.1.1 "Let I be the set of all IRIs": the IRI syntax (RFC 3987, delegated) is the explicit
argument `isIri`; a term is an IRI of the set I when it is an IRI term whose string satisfies it,
and a literal's datatype IRI is in I. -/
def termIriOk (isIri : String → Bool) : Term → Prop
  | .iri i => isIri i = true
  | .lit l => ∀ d, l.dt = some d → isIri d = true
  | .bnode _ => True

/-- A graph all of whose terms have IRIs in the set I. -/
def graphIriOk (isIri : String → Bool) (G : Graph) : Prop :=
  ∀ t ∈ G, termIriOk isIri t.1 ∧ termIriOk isIri t.2.1 ∧ termIriOk isIri t.2.2

theorem graphIriOk_nil (isIri : String → Bool) : graphIriOk isIri [] := by
  intro t ht; simp at ht

end Owl2Verify.SemWeb.Full.SparqlAlgebra.Completion
