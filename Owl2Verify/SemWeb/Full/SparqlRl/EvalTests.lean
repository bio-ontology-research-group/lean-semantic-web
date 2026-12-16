import Owl2Verify.SemWeb.Full.SparqlRl.TestSuite
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.EvalTests

  The evaluation tests of the official SPARQL-RL test suite (`eval/manifest.ttl`, 66 entries),
  hand-translated to the abstract syntax: the 60 entries that `TestSuite` does not contain, with
  the six already there (`eval_group_03`, `eval_group_05`, `eval_neg_ground_01`,
  `eval_where_ground_01`, `eval_data_01`, `eval_negation_01`).  Each test compares the
  inference graph returned by `infer` for the data graph of the manifest entry with the result
  graph, *up to a bijection of blank nodes* (`isoEq`: an explicit bijection is searched and
  verified).  IRIs are the prefixed names as strings (`":x"` is `<http://example/x>`).

  The numeric instance (`TestEnv`) divides with six fraction digits, so 1/2 is
  "0.500000"^^xsd:decimal where the test writes 0.5 (the same value).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.EvalTests
open Owl2Verify.SemWeb.Full.SparqlRl Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
  Owl2Verify.SemWeb.Full.SparqlRl.TestSuite

/-! ## Graph equality up to blank node renaming -/

def mapT (σ : List (BNode × BNode)) : Term → Option Term
  | .bnode b => (σ.lookup b).map Term.bnode
  | .triple s p o => do
      let s' ← mapT σ s; let p' ← mapT σ p; let o' ← mapT σ o
      pure (.triple s' p' o')
  | t => some t

def mapTr (σ : List (BNode × BNode)) (t : Triple) : Option Triple := do
  let s ← mapT σ t.s; let p ← mapT σ t.p; let o ← mapT σ t.o
  pure ⟨s, p, o⟩

def bnT : Term → List BNode
  | .bnode b => [b]
  | .triple s p o => bnT s ++ bnT p ++ bnT o
  | _ => []

def bnG (G : Graph) : List BNode :=
  (G.flatMap fun t => bnT t.s ++ bnT t.p ++ bnT t.o).foldl
    (fun acc b => if acc.contains b then acc else acc ++ [b]) []

/-- Partial consistency: every triple of `E` all of whose blank nodes are mapped is in `G`. -/
def partialOk (E G : Graph) (σ : List (BNode × BNode)) : Bool :=
  E.all fun t => match mapTr σ t with | some t' => G.contains t' | none => true

def isoSearch (E G : Graph) : Nat → List BNode → List BNode → List (BNode × BNode) → Bool
  | 0, _, _, _ => false
  | _ + 1, [], _, σ =>
      match E.mapM (mapTr σ) with
      | some E' => sameSet E' G
      | none => false
  | f + 1, b :: bs, avail, σ =>
      avail.any fun c =>
        let σ' := (b, c) :: σ
        partialOk E G σ' && isoSearch E G f bs (avail.erase c) σ'

/-- `G` is `E` with its blank nodes renamed by a bijection (searched, then verified). -/
def isoEq (G E : Graph) : Bool :=
  (bnG G).length == (bnG E).length && isoSearch E G 64 (bnG E) (bnG G) []

/-- `infer` (no imports, fuel 40, the base graph `G0`) is the expected graph up to blank nodes. -/
def inferIso (G0 : Graph) (rs : RuleSet) (expected : Graph) : Bool :=
  match infer tEnv noImports 40 none G0 rs with
  | .ok GI => isoEq GI expected
  | .error _ => false

def bn (s : String) : Term := .bnode (.label s)
def sL (s : String) : Term := .lit { lex := s, dt := xsd "string" }
def PB (s : String) : PTerm := .bnode (.label s)
def mk (rules : List Rule) (data : List Graph := []) : RuleSet := ⟨rules, data, []⟩
def agg (v : Var) (n : AggName) (a : AggArg) (d : Bool := false) : AggAssign := ⟨v, ⟨n, a, d⟩⟩
def tpp := tp
def ty : PTerm := P "rdf:type"

/-! ## Basic, blank nodes in patterns, data blocks -/

theorem eval_basic_01 : inferIso [tr ":s" ":p" ":o"]
    (single (rule [tp (P ":x") (P ":q") (V "o")] [T (P ":s") (P ":p") (V "o")]))
    [tr ":x" ":q" ":o"] = true := by decide +kernel

theorem eval_basic_02 : inferIso [tr ":s" ":p" ":z", tr ":z" ":q" ":o"]
    (single (rule [tp (P ":x") (P ":q") (V "o")]
      [T (P ":s") (P ":p") (V "z"), T (V "z") (P ":q") (V "o")]))
    [tr ":x" ":q" ":o"] = true := by decide +kernel

theorem eval_basic_bnodes_pattern_1 : inferIso [tr ":s" ":p" ":o"]
    (single (rule [tp (P ":x") (P ":q") (V "o")] [T (PB "b") (P ":p") (V "o")]))
    [tr ":x" ":q" ":o"] = true := by decide +kernel

theorem eval_basic_bnodes_pattern_2 : inferIso [tr ":s" ":p" ":o"]
    (single (rule [tp (V "s") (P ":q") (N 123)] [T (V "s") (P ":p") (PB "b")]))
    [trL ":s" ":q" (int 123)] = true := by decide +kernel

theorem eval_basic_bnodes_pattern_3 : inferIso [tr ":s" ":p" ":o", tr ":x" ":p" ":x"]
    (single (rule [tp (P ":x") (V "p") (S "match")] [T (PB "b") (V "p") (PB "b")]))
    [trL ":x" ":p" (sL "match")] = true := by decide +kernel

theorem eval_basic_bnodes_pattern_4 :
    inferIso [tr ":s1" ":p1" ":z1", tr ":z1" ":p2" ":o", tr ":s2" ":p1" ":z2", tr ":z2" ":p1" ":o"]
    (single (rule [tp (V "s") (P ":q") (V "o")]
      [T (V "s") (P ":p1") (PB "b"), T (PB "b") (P ":p2") (V "o")]))
    [tr ":s1" ":q" ":o"] = true := by decide +kernel

theorem eval_data_02 : inferIso []
    (mk [rule [] []] [[tr ":a" ":b" ":c1", tr ":a" ":b" ":c2"], [tr ":a" ":b1" ":c1", tr ":a" ":b2" ":c2"]])
    [tr ":a" ":b" ":c1", tr ":a" ":b" ":c2", tr ":a" ":b1" ":c1", tr ":a" ":b2" ":c2"] = true := by
  decide +kernel

/-- Blank nodes in the head are fresh for every rule and every solution. -/
theorem eval_bnodes_01 : inferIso []
    (mk [rule [tp (PB "h") (P ":q") (S "Rule")] [T (V "s") (P ":p") (V "o")]] [[tr ":s" ":p" ":o"]])
    [tr ":s" ":p" ":o", ⟨bn "b", I ":q", sL "Rule"⟩] = true := by
  decide +kernel

theorem eval_bnodes_02 : inferIso []
    (mk [rule [tp (PB "h") (P ":q") (S "Rule")] [T (V "s") (P ":p") (V "o")],
         rule [tp (PB "h") (P ":q") (S "Rule")] [T (V "s") (P ":p") (V "o")]] [[tr ":s" ":p" ":o"]])
    [tr ":s" ":p" ":o", ⟨bn "b0", I ":q", sL "Rule"⟩, ⟨bn "b1", I ":q", sL "Rule"⟩] = true := by
  decide +kernel

theorem eval_bnodes_03 : inferIso []
    (mk [rule [tp (PB "h") (P ":q") (S "Rule")] [T (V "s") (P ":p") (V "o")],
         rule [tp (PB "h") (P ":q") (S "Rule")] [T (V "s") (P ":p") (V "o")]]
      [[tr ":s" ":p" ":o1", tr ":s" ":p" ":o2"]])
    [tr ":s" ":p" ":o1", tr ":s" ":p" ":o2", ⟨bn "b0", I ":q", sL "Rule"⟩, ⟨bn "b1", I ":q", sL "Rule"⟩,
     ⟨bn "b2", I ":q", sL "Rule"⟩, ⟨bn "b3", I ":q", sL "Rule"⟩] = true := by
  decide +kernel

/-! ## Negation (stratified) -/

def negRules : List Rule := [
  rule [tp (P ":x") (P ":level0") (N 123)] [T (P ":x1") (P ":data") (N 123)],
  rule [tp (P ":x") (P ":level0") (N 2)] [T (P ":x1") (P ":data") (N 2)],
  rule [tp (P ":x") (P ":q") (N 123)] [neg [tp (V "a") (P ":level0") (N 123)]],
  rule [tp (P ":x") (P ":q") (N 999)] [neg [tp (V "a") (P ":level0") (N 999)]],
  rule [tp (P ":X") (P ":p") (S "AAA")] [neg [tp (V "x") (P ":q") (N 123)]]]

def negData : Graph := [trL ":x1" ":data" (int 123), trL ":x1" ":data" (int 122),
  trL ":x2" ":data" (int 2), trL ":x3" ":data" (int 1), trL ":x" ":q" (int 1), trL ":x" ":q" (int 2)]

def negExpected : Graph := [trL ":X" ":p" (sL "AAA"), trL ":x" ":q" (int 999), trL ":x" ":level0" (int 123)]

/-- Level 0, 1, 2 in this order (eval-negation-02a). -/
theorem eval_neg_02a : inferIso negData (mk negRules) negExpected = true := by decide +kernel

/-- The same rules in the reverse order (eval-negation-02b): the result does not depend on the
order. -/
theorem eval_neg_02b : inferIso negData (mk negRules.reverse) negExpected = true := by decide +kernel

/-! ## RDFS -/

def rdfsRules : RuleSet := mk [
  rule [tp (V "a") (P "rdfs:subClassOf") (V "c")]
    [T (V "a") (P "rdfs:subClassOf") (V "b"), T (V "b") (P "rdfs:subClassOf") (V "c")],
  rule [tp (V "a") ty (V "y")] [T (V "a") ty (V "x"), T (V "x") (P "rdfs:subClassOf") (V "y")],
  rule [tp (V "a") (P "rdfs:subPropertyOf") (V "c")]
    [T (V "a") (P "rdfs:subPropertyOf") (V "b"), T (V "b") (P "rdfs:subPropertyOf") (V "c")],
  rule [tp (V "a") (V "prop") (V "o")]
    [T (V "a") (V "subProp") (V "o"), T (V "subProp") (P "rdfs:subPropertyOf") (V "prop")],
  rule [tp (V "a") ty (V "y")] [T (V "a") (V "p") (V "o"), T (V "p") (P "rdfs:domain") (V "y")],
  rule [tp (V "a") ty (V "y")] [T (V "s") (V "p") (V "a"), T (V "p") (P "rdfs:range") (V "y")]]

theorem eval_rdfs_subclass_1 :
    inferIso [tr ":A" "rdf:type" ":S", tr ":S" "rdfs:subClassOf" ":T1", tr ":T1" "rdfs:subClassOf" ":T2"]
      rdfsRules [tr ":S" "rdfs:subClassOf" ":T2", tr ":A" "rdf:type" ":T1", tr ":A" "rdf:type" ":T2"]
      = true := by decide +kernel

theorem eval_rdfs_subproperty_1 :
    inferIso [tr ":s" ":p" ":o", tr ":p" "rdfs:subPropertyOf" ":p1", tr ":p1" "rdfs:subPropertyOf" ":p2"]
      rdfsRules [tr ":p" "rdfs:subPropertyOf" ":p2", tr ":s" ":p1" ":o", tr ":s" ":p2" ":o"]
      = true := by decide +kernel

theorem eval_rdfs_domain_1 :
    inferIso [tr ":p" "rdfs:domain" ":T", trL ":s" ":p" (sL "123")] rdfsRules
      [tr ":s" "rdf:type" ":T"] = true := by decide +kernel

theorem eval_rdfs_domain_2 :
    inferIso [tr ":p" "rdfs:domain" ":T1", tr ":T1" "rdfs:subClassOf" ":T2", trL ":s" ":p" (sL "123")]
      rdfsRules [tr ":s" "rdf:type" ":T1", tr ":s" "rdf:type" ":T2"] = true := by decide +kernel

theorem eval_rdfs_range_1 :
    inferIso [tr ":p" "rdfs:range" ":T", tr ":s" ":p" ":o"] rdfsRules [tr ":o" "rdf:type" ":T"]
      = true := by decide +kernel

theorem eval_rdfs_range_2 :
    inferIso [tr ":p" "rdfs:range" ":T1", tr ":T1" "rdfs:subClassOf" ":T2", tr ":s" ":p" ":o"]
      rdfsRules [tr ":o" "rdf:type" ":T1", tr ":o" "rdf:type" ":T2"] = true := by decide +kernel

/-! ## Filter and assignment; errors -/

theorem eval_filter_01 : inferIso [trL ":s" ":p" (int 1), trL ":s" ":p" (int 2)]
    (single (rule [tp (P ":x") (P ":q") (V "v")]
      [T (P ":s") (V "p") (V "v"), .filter (bin .gt (EV "v") (EN 1))]))
    [trL ":x" ":q" (int 2)] = true := by decide +kernel

/-- `FILTER(1/?o)` with ?o = 0 is an error: the solution is dropped. -/
theorem eval_filter_error_1 : inferIso [trL ":x2" ":data" (int 2), trL ":x0" ":data" (int 0)]
    (single (rule [tp (V "x") (P ":out") (V "o")]
      [T (V "x") (P ":data") (V "o"), .filter (bin .div (EN 1) (EV "o"))]))
    [trL ":x2" ":out" (int 2)] = true := by decide +kernel

theorem eval_assign_01 : inferIso []
    (single (rule [tp (P ":s") (P ":p") (V "v")] [.assign "v" (EN 1)])) [trL ":s" ":p" (int 1)]
    = true := by decide +kernel

theorem eval_assign_02 : inferIso [trL ":x" ":xv" (int 1)]
    (single (rule [tp (P ":s") (P ":p") (V "v1")]
      [T (P ":x") (P ":xv") (V "v"), .assign "v1" (bin .add (EV "v") (EN 1))]))
    [trL ":s" ":p" (int 2)] = true := by decide +kernel

/-- `SET(?x := 1/0)`: the expected result is empty. -/
theorem eval_assign_03 : inferIso [trL ":s" ":p" (int 1)]
    (single (rule [tp (P ":Z") (V "p") (P ":z")]
      [.assign "x" (bin .div (EN 1) (EN 0)), T (P ":s") (V "p") (V "x")])) [] = true := by
  decide +kernel

/-- `SET(?z := 1/?o)` with ?o = 0 is an error: the solution is dropped; 1/2 is 0.5. -/
theorem eval_assign_error_1 : inferIso [trL ":x2" ":data" (int 2), trL ":x0" ":data" (int 0)]
    (single (rule [tp (V "x") (P ":in") (V "o"), tp (V "x") (P ":out") (V "z")]
      [T (V "x") (P ":data") (V "o"), .assign "z" (bin .div (EN 1) (EV "o"))]))
    [trL ":x2" ":in" (int 2), trL ":x2" ":out" (dec "0.500000")] = true := by decide +kernel

/-! ## NOT GROUND and WHERE GROUND -/

theorem eval_neg_ground_02 : inferIso []
    (mk [rule [tp (P ":s") (P ":p") (P ":o")] [],
         rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")] [.neg true [.tp (tp (P ":s") (P ":p") (V "o"))]]])
    [tr ":s" ":p" ":o", trL ":x" ":msg" (sL ":s :p :o inferred")] = true := by decide +kernel

theorem eval_neg_ground_03 : inferIso []
    (mk [rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")] [.neg true [.tp (tp (P ":s") (P ":p") (V "o"))]]]
      [[tr ":s" ":p" ":o"]])
    [tr ":s" ":p" ":o", trL ":x" ":msg" (sL ":s :p :o inferred")] = true := by decide +kernel

theorem eval_neg_ground_04 : inferIso [tr ":s" ":p" ":o"]
    (single (rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")]
      [T (P ":s") (P ":p") (V "o"), .neg true [.tp (tp (P ":s") (P ":p") (V "o"))]])) [] = true := by
  decide +kernel

theorem eval_neg_ground_05 : inferIso []
    (mk [rule [tp (P ":s") (P ":p") (P ":o")] [],
         rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")]
           [T (P ":s") (P ":p") (V "o"), .neg true [.tp (tp (P ":s") (P ":p") (V "o"))]]])
    [tr ":s" ":p" ":o", trL ":x" ":msg" (sL ":s :p :o inferred")] = true := by decide +kernel

theorem eval_neg_ground_06 : inferIso []
    (mk [rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")]
           [T (P ":s") (P ":p") (V "o"), .neg true [.tp (tp (P ":s") (P ":p") (V "o"))]]]
      [[tr ":s" ":p" ":o"]])
    [tr ":s" ":p" ":o", trL ":x" ":msg" (sL ":s :p :o inferred")] = true := by decide +kernel

theorem eval_where_ground_02 : inferIso []
    (mk [rule [tp (P ":s") (P ":p") (P ":o")] [],
         ruleG [tp (P ":x") (P ":msg") (S ":s :p :o seen")]
           [T (P ":s") (P ":p") (V "o"), neg [tp (P ":s") (P ":p") (V "o")]]])
    [tr ":s" ":p" ":o"] = true := by decide +kernel

theorem eval_where_ground_03 : inferIso []
    (mk [ruleG [tp (P ":x") (P ":msg") (S ":s :p :o seen")]
           [T (P ":s") (P ":p") (V "o"), neg [tp (P ":s") (P ":p") (V "o")]]] [[tr ":s" ":p" ":o"]])
    [tr ":s" ":p" ":o"] = true := by decide +kernel

/-! ## Grouping and aggregation -/

theorem eval_group_01 :
    inferIso [tr ":frontend" "rdf:type" ":Component", tr ":frontend" ":exposedTo" ":vuln1",
      tr ":frontend" ":exposedTo" ":vuln2", tr ":db" "rdf:type" ":Component",
      tr ":db" ":exposedTo" ":vuln1", tr ":logger" "rdf:type" ":Component"]
    (single (rule [tp (V "x") (P ":vulnerabilityCount") (V "n")]
      [T (V "x") ty (P ":Component"), grp ["x"] [iT (V "x") (P ":exposedTo") (V "v")] [count "n"]]))
    [trL ":frontend" ":vulnerabilityCount" (int 2), trL ":db" ":vulnerabilityCount" (int 1)] = true := by
  decide +kernel

/-- A GROUP with no BY whose pattern has no solutions forms one empty group: COUNT(*) is 0. -/
theorem eval_group_02 : inferIso [trL ":a" ":q" (int 1)]
    (single (rule [tp (P ":all") (P ":count") (V "n")]
      [grp [] [iT (V "s") (P ":p") (V "o")] [count "n"]])) [trL ":all" ":count" (int 0)] = true := by
  decide +kernel

theorem eval_group_04 :
    inferIso [trL ":ann" ":salary" (int 100), trL ":ann" ":salary" (int 200), trL ":bob" ":salary" (int 150)]
    (single (rule [tp (P ":staff") (P ":rows") (V "r"), tp (P ":staff") (P ":employees") (V "e")]
      [grp [] [iT (V "x") (P ":salary") (V "s")]
        [agg "r" .COUNT (.var "x"), agg "e" .COUNT (.var "x") true]]))
    [trL ":staff" ":rows" (int 3), trL ":staff" ":employees" (int 2)] = true := by decide +kernel

theorem eval_group_06 : inferIso [trL ":a" ":age" (int 30), trL ":b" ":age" (int 7), trL ":c" ":age" (int 12)]
    (single (rule [tp (P ":ages") (P ":min") (V "lo"), tp (P ":ages") (P ":max") (V "hi")]
      [grp [] [iT (V "x") (P ":age") (V "a")] [agg "lo" .MIN (.var "a"), agg "hi" .MAX (.var "a")]]))
    [trL ":ages" ":min" (int 7), trL ":ages" ":max" (int 30)] = true := by decide +kernel

theorem eval_group_07 : inferIso [trL ":a" ":v" (int 1), trL ":b" ":v" (dec "2.5")]
    (single (rule [tp (P ":t") (P ":sum") (V "t")]
      [grp [] [iT (V "x") (P ":v") (V "o")] [sum "t" "o"]])) [trL ":t" ":sum" (dec "3.5")] = true := by
  decide +kernel

/-- A non-numeric value makes the SUM of its group an error: no triples for that group. -/
theorem eval_group_08 : inferIso [trL ":a" ":v" (int 1), trL ":a" ":v" (sL "x"), trL ":b" ":v" (int 2),
      trL ":b" ":v" (int 3)]
    (single (rule [tp (V "x") (P ":n") (V "n"), tp (V "x") (P ":sum") (V "t")]
      [grp ["x"] [iT (V "x") (P ":v") (V "o")] [count "n", sum "t" "o"]]))
    [trL ":b" ":n" (int 2), trL ":b" ":sum" (int 5)] = true := by decide +kernel

theorem eval_group_09 : inferIso [tr ":x" ":p" ":o1", tr ":x" ":p" ":o4", tr ":x" ":q" ":o2", tr ":x" ":q" ":o3"]
    (single (rule [tp (V "x") (P ":r") (V "o"), tp (V "x") (P ":n") (V "n")]
      [T (V "x") (P ":p") (V "o"), grp ["x"] [iT (V "x") (P ":q") (V "z")] [count "n"]]))
    [tr ":x" ":r" ":o1", tr ":x" ":r" ":o4", trL ":x" ":n" (int 2)] = true := by decide +kernel

theorem eval_group_10 : inferIso [tr ":a" "rdf:type" ":C", tr ":b" "rdf:type" ":C",
      trL ":s1" ":p" (int 1), trL ":s2" ":p" (int 2)]
    (single (rule [tp (V "x") (P ":total") (V "n")]
      [T (V "x") ty (P ":C"), grp ["x"] [iT (V "s") (P ":p") (V "o")] [count "n"]]))
    [trL ":a" ":total" (int 2), trL ":b" ":total" (int 2)] = true := by decide +kernel

theorem eval_group_11 : inferIso [trL ":a" ":limit" (int 5), trL ":a" ":score" (int 3), trL ":a" ":score" (int 7),
      trL ":a" ":score" (int 9), trL ":b" ":limit" (int 8), trL ":b" ":score" (int 3),
      trL ":b" ":score" (int 7), trL ":b" ":score" (int 9)]
    (single (rule [tp (V "x") (P ":above") (V "n")]
      [T (V "x") (P ":limit") (V "lim"),
       grp ["x", "lim"] [iT (V "x") (P ":score") (V "s"), .filter (bin .gt (EV "s") (EV "lim"))] [count "n"]]))
    [trL ":a" ":above" (int 2), trL ":b" ":above" (int 1)] = true := by decide +kernel

theorem eval_group_12 : inferIso [trL ":a" ":weight" (int 4), tr ":a" ":part" ":p1", tr ":a" ":part" ":p2"]
    (single (rule [tp (V "x") (P ":partsWeight") (V "t")]
      [T (V "x") (P ":weight") (V "w"), grp ["x", "w"] [iT (V "x") (P ":part") (V "p")] [sum "t" "w"]]))
    [trL ":a" ":partsWeight" (int 8)] = true := by decide +kernel

/-- A collection in the head is expanded to blank node cells (`rdf:first`, `rdf:rest`). -/
theorem eval_group_13 :
    inferIso [tr ":t1" "rdf:type" ":Team", tr ":t1" ":owns" ":c1", tr ":t1" ":owns" ":c2",
      tr ":t1" ":owns" ":c3", tr ":c1" ":status" ":ok", tr ":c2" ":status" ":bad", tr ":c3" ":status" ":bad"]
    (single (rule [tp (V "t") (P ":summary") (PB "l1"), tp (PB "l1") rdfFirst (V "st"),
        tp (PB "l1") rdfRest (PB "l2"), tp (PB "l2") rdfFirst (V "n"), tp (PB "l2") rdfRest rdfNil]
      [T (V "t") ty (P ":Team"),
       grp ["t", "st"] [iT (V "t") (P ":owns") (V "c"), iT (V "c") (P ":status") (V "st")] [count "n"]]))
    [⟨I ":t1", I ":summary", bn "a"⟩, ⟨bn "a", I "rdf:first", I ":ok"⟩, ⟨bn "a", I "rdf:rest", bn "a2"⟩,
     ⟨bn "a2", I "rdf:first", int 1⟩, ⟨bn "a2", I "rdf:rest", I "rdf:nil"⟩,
     ⟨I ":t1", I ":summary", bn "b"⟩, ⟨bn "b", I "rdf:first", I ":bad"⟩, ⟨bn "b", I "rdf:rest", bn "b2"⟩,
     ⟨bn "b2", I "rdf:first", int 2⟩, ⟨bn "b2", I "rdf:rest", I "rdf:nil"⟩] = true := by decide +kernel

theorem eval_group_14 : inferIso [tr ":o1" ":line" ":l1", tr ":o1" ":line" ":l2", trL ":l1" ":price" (int 2),
      trL ":l1" ":qty" (int 3), trL ":l2" ":price" (int 5), trL ":l2" ":qty" (int 1)]
    (single (rule [tp (V "x") (P ":total") (V "t")]
      [grp ["x"] [iT (V "x") (P ":line") (V "l"), iT (V "l") (P ":price") (V "p"), iT (V "l") (P ":qty") (V "q"),
        .assign "z" (bin .mul (EV "p") (EV "q"))] [sum "t" "z"]]))
    [trL ":o1" ":total" (int 11)] = true := by decide +kernel

theorem eval_group_15 : inferIso [trL ":a" ":p" (int 1), trL ":a" ":p" (int 2), trL ":b" ":p" (int 1)]
    (single (rule [tp (V "s") ty (P ":Busy")]
      [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"], .filter (bin .gt (EV "n") (EN 1))]))
    [tr ":a" "rdf:type" ":Busy"] = true := by decide +kernel

theorem eval_group_16 : inferIso [trL ":a" ":age" (int 30), trL ":b" ":age" (int 7), trL ":c" ":age" (int 7)]
    (single (rule [tp (V "who") ty (P ":Youngest")]
      [grp [] [iT (V "p") (P ":age") (V "a")] [agg "m" .MIN (.var "a")], T (V "who") (P ":age") (V "m")]))
    [tr ":b" "rdf:type" ":Youngest", tr ":c" "rdf:type" ":Youngest"] = true := by decide +kernel

/-! ### eval-group-17: IRI, CONCAT and LANG (an extension of the numeric instance) -/

def langLit (s l : String) : Term := .lit { lex := s, dt := rdfNs "langString", lang := l }

def tApply17 (op : Op) (args : List Term) (μ : Solution) : Option Term :=
  match op, args with
  | .builtin .LANG, [.lit l] => some (sL l.lang)
  | .builtin .CONCAT, ts =>
      (ts.mapM fun t => match t with
        | Term.lit l => if l.dt == xsd "string" then some l.lex else none
        | _ => none).map fun ss => sL (String.join ss)
  | .builtin .IRI, [.lit l] => if l.dt == xsd "string" then some (.iri l.lex) else none
  | _, _ => tApply op args μ

def tEnv17 : Env := { tEnv with apply := tApply17 }

theorem eval_group_17 :
    (match infer tEnv17 noImports 40 none
      [⟨I "http://example/x", I "http://example/label", langLit "cat" "en"⟩,
       ⟨I "http://example/x", I "http://example/label", langLit "kitty" "en"⟩,
       ⟨I "http://example/y", I "http://example/label", langLit "chat" "fr"⟩]
      (single (rule [tp (V "k") (P "http://example/labelCount") (V "n")]
        [grp ["k"] [iT (V "x") (P "http://example/label") (V "l"),
           .assign "k" (.app (.builtin .IRI) (.cons (.app (.builtin .CONCAT) (.cons (EL (sL "http://example/lang/"))
             (.cons (.app (.builtin .LANG) (.cons (EV "l") .nil)) .nil))) .nil))] [count "n"]])) with
    | .ok GI => isoEq GI [⟨I "http://example/lang/en", I "http://example/labelCount", int 2⟩,
                         ⟨I "http://example/lang/fr", I "http://example/labelCount", int 1⟩]
    | .error _ => false) = true := by decide +kernel

theorem eval_group_18 : inferIso [tr ":p1" "rdf:type" ":Person", tr ":p1" ":child" ":c1", tr ":p1" ":child" ":c2",
      tr ":p1" ":pet" ":d1", tr ":p2" "rdf:type" ":Person", tr ":p2" ":child" ":c3"]
    (single (rule [tp (V "x") (P ":children") (V "nc"), tp (V "x") (P ":pets") (V "np")]
      [T (V "x") ty (P ":Person"), grp ["x"] [iT (V "x") (P ":child") (V "c")] [count "nc"],
       grp ["x"] [iT (V "x") (P ":pet") (V "d")] [count "np"]]))
    [trL ":p1" ":children" (int 2), trL ":p1" ":pets" (int 1)] = true := by decide +kernel

theorem eval_group_19 : inferIso []
    (single (rule [tp (P ":x") (P ":count") (V "n")] [grp [] [] [count "n"]]))
    [trL ":x" ":count" (int 1)] = true := by decide +kernel

theorem eval_group_20 : inferIso [tr ":a" ":parent" ":b", tr ":b" ":parent" ":c", tr ":c" ":parent" ":d"]
    (mk [rule [tp (V "x") (P ":ancestor") (V "y")] [T (V "x") (P ":parent") (V "y")],
         rule [tp (V "x") (P ":ancestor") (V "z")] [T (V "x") (P ":parent") (V "y"), T (V "y") (P ":ancestor") (V "z")],
         rule [tp (V "x") (P ":ancestorCount") (V "n")]
           [grp ["x"] [iT (V "x") (P ":ancestor") (V "y")] [count "n"]]])
    [tr ":a" ":ancestor" ":b", tr ":a" ":ancestor" ":c", tr ":a" ":ancestor" ":d", tr ":b" ":ancestor" ":c",
     tr ":b" ":ancestor" ":d", tr ":c" ":ancestor" ":d", trL ":a" ":ancestorCount" (int 3),
     trL ":b" ":ancestorCount" (int 2), trL ":c" ":ancestorCount" (int 1)] = true := by decide +kernel

/-- A `WHERE GROUND` group sees the base graph only: `:a :p :c` is not counted. -/
theorem eval_group_21 : inferIso [tr ":a" ":p" ":b"]
    (mk [rule [tp (P ":a") (P ":p") (P ":c")] [],
         ruleG [tp (V "s") (P ":pCount") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"]]])
    [tr ":a" ":p" ":c", trL ":a" ":pCount" (int 1)] = true := by decide +kernel

theorem eval_group_22 : inferIso [trL ":a" ":p" (int 1), trL ":a" ":p" (int 2)]
    (single (rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (PB "b")] [count "n"]]))
    [trL ":a" ":n" (int 2)] = true := by decide +kernel

theorem eval_group_23 : inferIso [trL ":a" ":p" (int 1), trL ":a" ":p" (int 2), trL ":b" ":p" (int 1)]
    (mk [rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
         rule [tp (V "s") ty (P ":Busy")] [T (V "s") (P ":n") (V "n"), .filter (bin .gt (EV "n") (EN 1))]])
    [trL ":a" ":n" (int 2), trL ":b" ":n" (int 1), tr ":a" "rdf:type" ":Busy"] = true := by decide +kernel

theorem eval_group_24 : inferIso [tr ":a" "rdf:type" ":C", tr ":a" ":item" ":i1", tr ":a" ":item" ":i2",
      tr ":a" ":item" ":i3", tr ":b" "rdf:type" ":C", tr ":i1" ":kind" ":red", tr ":i2" ":kind" ":red",
      tr ":i3" ":kind" ":blue"]
    (single (rule [tp (V "x") (P ":hasKind") (V "k")]
      [T (V "x") ty (P ":C"), grp ["x", "k"] [iT (V "x") (P ":item") (V "i"), iT (V "i") (P ":kind") (V "k")] []]))
    [tr ":a" ":hasKind" ":red", tr ":a" ":hasKind" ":blue"] = true := by decide +kernel

theorem eval_group_25 : inferIso [tr ":a" "rdf:type" ":C", trL ":a" ":score" (int 3), trL ":a" ":score" (int 7),
      tr ":b" "rdf:type" ":C"]
    (single (rule [tp (V "x") (P ":count") (V "n"), tp (V "x") (P ":max") (V "m")]
      [T (V "x") ty (P ":C"), grp ["x"] [iT (V "x") (P ":score") (V "s")] [count "n", agg "m" .MAX (.var "s")]]))
    [trL ":a" ":count" (int 2), trL ":a" ":max" (int 7)] = true := by decide +kernel

theorem eval_group_26 : inferIso [tr ":a" "rdf:type" ":C", trL ":a" ":score" (int 3), trL ":a" ":score" (int 7),
      tr ":b" "rdf:type" ":C"]
    (single (rule [tp (V "x") (P ":count") (V "n")]
      [T (V "x") ty (P ":C"), grp ["x"] [iT (V "x") (P ":score") (V "s")] [agg "n" .COUNT (.var "s")]]))
    [trL ":a" ":count" (int 2)] = true := by decide +kernel

theorem eval_group_27 : inferIso [trL ":a" ":q" (int 1)]
    (single (rule [tp (P ":all") (P ":count") (V "n"), tp (P ":all") (P ":countVar") (V "c"),
        tp (P ":all") (P ":sum") (V "t")]
      [grp [] [iT (V "s") (P ":p") (V "o")] [count "n", agg "c" .COUNT (.var "o"), sum "t" "o"]]))
    [trL ":all" ":count" (int 0), trL ":all" ":countVar" (int 0), trL ":all" ":sum" (int 0)] = true := by
  decide +kernel

/-- MIN of an empty group is an error: the head is not instantiated. -/
theorem eval_group_28 : inferIso [trL ":a" ":q" (int 1)]
    (single (rule [tp (P ":all") (P ":count") (V "n"), tp (P ":all") (P ":min") (V "m")]
      [grp [] [iT (V "s") (P ":p") (V "o")] [count "n", agg "m" .MIN (.var "o")]])) [] = true := by
  decide +kernel

theorem eval_group_29 : inferIso [trL ":a" ":q" (int 1)]
    (single (rule [tp (P ":x") (P ":checked") (PL (.lit { lex := "true", dt := xsd "boolean" }))]
      [grp [] [iT (V "s") (P ":p") (V "o")] []]))
    [trL ":x" ":checked" (.lit { lex := "true", dt := xsd "boolean" })] = true := by decide +kernel

theorem eval_group_30 : inferIso [tr ":s0" "rdf:type" ":T", tr ":s1" "rdf:type" ":T", trL ":s1" ":p" (int 11),
      tr ":s2" "rdf:type" ":T", trL ":s2" ":p" (int 10), trL ":s2" ":p" (int 20)]
    (single (rule [tp (V "s") (P ":count") (V "c"), tp (V "s") (P ":sum") (V "t"), tp (V "s") (P ":min") (V "lo"),
        tp (V "s") (P ":max") (V "hi")]
      [T (V "s") ty (P ":T"), grp ["s"] [iT (V "s") (P ":p") (V "x")]
        [count "c", sum "t" "x", agg "lo" .MIN (.var "x"), agg "hi" .MAX (.var "x")]]))
    [trL ":s1" ":count" (int 1), trL ":s1" ":sum" (int 11), trL ":s1" ":min" (int 11), trL ":s1" ":max" (int 11),
     trL ":s2" ":count" (int 2), trL ":s2" ":sum" (int 30), trL ":s2" ":min" (int 10), trL ":s2" ":max" (int 20)]
    = true := by decide +kernel

/-- Collections in a data block and in the head: three rows, each a list. -/
theorem eval_group_31 :
    inferIso [trL ":a" ":p" (sL "A"), trL ":b" ":p" (sL "B"), trL ":c" ":p" (sL "C"),
      trL ":x" ":q" (int 10), trL ":y" ":q" (int 20)]
    (mk [rule [tp (P ":table") (P ":row") (PB "r1"), tp (PB "r1") rdfFirst (V "u"), tp (PB "r1") rdfRest (PB "r2"),
        tp (PB "r2") rdfFirst (V "w"), tp (PB "r2") rdfRest (PB "r3"), tp (PB "r3") rdfFirst (V "n"),
        tp (PB "r3") rdfRest rdfNil]
      [T (V "u") (P ":p") (V "w"), grp [] [iT (V "s") (P ":q") (V "o")] [count "n"]]]
      [[⟨I ":table", I ":cols", bn "c1"⟩, ⟨bn "c1", I "rdf:first", sL "?u"⟩, ⟨bn "c1", I "rdf:rest", bn "c2"⟩,
        ⟨bn "c2", I "rdf:first", sL "?w"⟩, ⟨bn "c2", I "rdf:rest", bn "c3"⟩, ⟨bn "c3", I "rdf:first", sL "?n"⟩,
        ⟨bn "c3", I "rdf:rest", I "rdf:nil"⟩]])
    ([⟨I ":table", I ":cols", bn "c1"⟩, ⟨bn "c1", I "rdf:first", sL "?u"⟩, ⟨bn "c1", I "rdf:rest", bn "c2"⟩,
      ⟨bn "c2", I "rdf:first", sL "?w"⟩, ⟨bn "c2", I "rdf:rest", bn "c3"⟩, ⟨bn "c3", I "rdf:first", sL "?n"⟩,
      ⟨bn "c3", I "rdf:rest", I "rdf:nil"⟩] ++
     (["c", "b", "a"].zip ["C", "B", "A"]).flatMap fun (u, w) =>
       [⟨I ":table", I ":row", bn ("r" ++ u)⟩, ⟨bn ("r" ++ u), I "rdf:first", I (":" ++ u)⟩,
        ⟨bn ("r" ++ u), I "rdf:rest", bn ("s" ++ u)⟩, ⟨bn ("s" ++ u), I "rdf:first", sL w⟩,
        ⟨bn ("s" ++ u), I "rdf:rest", bn ("t" ++ u)⟩, ⟨bn ("t" ++ u), I "rdf:first", int 2⟩,
        ⟨bn ("t" ++ u), I "rdf:rest", I "rdf:nil"⟩]) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.EvalTests
