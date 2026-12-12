import Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.TestSuite

  Cases of the official SPARQL-RL test suite
  (https://github.com/w3c/data-shapes/tree/gh-pages/shacl12-test-suite/tests/sparql-rl,
  saved under `src/ts/`), hand-translated to the abstract syntax:
  * all 86 well-formedness tests (`wellformed/`): positive tests must pass `Rule.wellFormedB`,
    negative tests must fail it;
  * all 21 stratification tests (`stratification/`): positive tests must have a stratification
    (`stratificationAlg` succeeds), negative tests must not;
  * a sample of the evaluation tests (`eval/`).
  The expected outcome is the test type of the manifest (positive / negative), not what the code
  returns. Blank node property lists, collections and reifiers are expanded by hand as Turtle
  does (fresh labels `_:a1`, `_:l1`, ...).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.TestSuite
open Owl2Verify.SemWeb.Full.SparqlRl Owl2Verify.SemWeb.Full.SparqlRl.TestEnv

def S (s : String) : PTerm := .lit { lex := s, dt := xsd "string" }
def N (k : Int) : PTerm := PL (int k)
def TT (s p o : PTerm) : PTerm := .tt s p o
def neg (ps : List TriplePattern) : RuleElement := .neg false (ps.map InnerElt.tp)
def grp (keys : List Var) (pat : List InnerElt) (aggs : List AggAssign) : RuleElement :=
  .group keys pat aggs
def iT (s p o : PTerm) : InnerElt := .tp ⟨s, p, o⟩
def sum (v x : Var) : AggAssign := ⟨v, ⟨.SUM, .var x, false⟩⟩
def EN (k : Int) : Expr := EL (int k)
def rdfFirst : PTerm := P "rdf:first"
def rdfRest : PTerm := P "rdf:rest"
def rdfNil : PTerm := P "rdf:nil"
def reifies : PTerm := P "rdf:reifies"
def a : PTerm := P "rdf:type"

/-! ## Well-formedness tests: positive -/

def wfGood : List Rule := [
  -- wellformed-01 .. 04
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (V "p") (V "o")],
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (V "p") (V "o"), .filter (bin .lt (EV "o") (EN 50))],
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (P ":p") (V "o"), .assign "p" (EL (I ":p"))],
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (P ":p") (P ":z"), neg [tp (V "s") (P ":q") (V "y")],
    T (V "s") (P ":q") (V "o"), .assign "p" (EL (I ":p"))],
  -- wellformed-bnode-usage-01 .. 14
  rule [tp (P ":x") (P ":q") (V "o")] [T (B "b") (P ":p") (V "o")],
  rule [tp (V "s") (P ":q") (V "o")] [T (V "s") (P ":p1") (B "b"), T (B "b") (P ":p2") (V "o")],
  rule [tp (P ":x") (P ":q") (V "o")] [T (B "b") (P ":p1") (N 1), T (B "b") (P ":p2") (V "o"),
    T (V "s") (P ":p3") (B "b")],
  rule [tp (V "s") (P ":q") (V "o")] [T (B "a") (P ":p") (V "s"),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (B "b") (P ":p2") (V "o")],
  rule [tp (V "s") (P ":q") (V "o")] [T (V "s") (P ":p") (B "anon1"),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (B "anon2") (P ":p2") (V "o")],
  rule [tp (V "s") (P ":q") (V "o")] [T (V "s") (P ":p") (B "a1"), T (B "a1") (P ":p2") (V "o"),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (B "b") (P ":p3") (V "s")],
  rule [tp (V "s") (P ":q") (V "o")] [T (V "s") (P ":p") (B "l1"), T (B "l1") rdfFirst (N 1),
    T (B "l1") rdfRest (B "l2"), T (B "l2") rdfFirst (N 2), T (B "l2") rdfRest rdfNil,
    .filter (bin .ne (EV "s") (EL (I ":z"))),
    T (V "o") (P ":p2") (B "l3"), T (B "l3") rdfFirst (N 3), T (B "l3") rdfRest (B "l4"),
    T (B "l4") rdfFirst (N 4), T (B "l4") rdfRest rdfNil],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (B "b") (P ":r") (V "s")]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (B "b")] [count "n"]],
  rule [tp (V "s") (P ":q") (V "o")] [T (B "a") (P ":p") (V "s"), T (V "s") (P ":p2") (V "o"),
    neg [tp (B "b") (P ":r") (V "s")]],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1),
    neg [tp (B "b") (P ":r") (V "s"), tp (B "b") (P ":t") (N 2)]],
  rule [tp (V "s") (P ":n") (V "n")]
    [grp ["s"] [iT (V "s") (P ":p") (B "b"), iT (B "b") (P ":q") (N 1)] [count "n"]],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1),
    T (B "r") reifies (TT (V "s") (P ":p") (N 1)), T (B "r") (P ":src") (P ":a")],
  rule [tp (P ":x") (P ":q") (N 1)] [T (V "s") (P ":p") (TT (B "b") (P ":q") (N 1)),
    T (V "s") (P ":p2") (TT (B "b") (P ":r") (N 2))],
  -- wellformed-group-01 .. 10
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
  rule [tp (V "x") (P ":total") (V "n")] [T (V "x") a (P ":C"),
    grp ["x"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
  rule [tp (V "x") (P ":label") (V "l"), tp (V "x") (P ":n") (V "n")] [T (V "x") (P ":label") (V "l"),
    grp ["x"] [iT (V "x") (P ":p") (V "o")] [count "n"]],
  rule [tp (V "x") (P ":r") (V "o"), tp (V "x") (P ":n") (V "n")] [T (V "x") (P ":p") (V "o"),
    grp ["x"] [iT (V "x") (P ":q") (V "z")] [count "n"]],
  rule [tp (V "x") (P ":above") (V "n")] [T (V "x") (P ":limit") (V "lim"),
    grp ["x", "lim"] [iT (V "x") (P ":score") (V "s"), .filter (bin .gt (EV "s") (EV "lim"))]
      [count "n"]],
  rule [tp (V "x") (P ":partsWeight") (V "t")] [T (V "x") (P ":weight") (V "w"),
    grp ["x", "w"] [iT (V "x") (P ":part") (V "p")] [sum "t" "w"]],
  rule [tp (V "k") (P ":labelCount") (V "n")]
    [grp ["k"] [iT (V "x") (P ":label") (V "l"),
      .assign "k" (.app (.builtin .IRI) (.cons (.app (.builtin .CONCAT)
        (.cons (EL (.lit { lex := "http://example/lang/", dt := xsd "string" }))
          (.cons (.app (.builtin .LANG) (.cons (EV "l") .nil)) .nil))) .nil))] [count "n"]],
  rule [tp (V "x") (P ":children") (V "nc"), tp (V "x") (P ":pets") (V "np")]
    [T (V "x") a (P ":Person"), grp ["x"] [iT (V "x") (P ":child") (V "c")] [count "nc"],
     grp ["x"] [iT (V "x") (P ":pet") (V "d")] [count "np"]],
  rule [tp (V "x") (P ":n") (V "n")]
    [grp ["x"] [iT (V "x") (P ":p") (V "y1")] [count "a"],
     grp ["x"] [iT (V "x") (P ":q") (V "y2")] [count "n"]],
  rule [tp (V "s") (P ":m") (V "m")]
    [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"], .assign "m" (bin .add (EV "n") (EN 1))],
  -- wellformed-group-inuse-01 .. 06 (04 is the same rule as group-10)
  rule [tp (V "x") (P ":n") (V "c")] [T (V "x") (P ":w") (V "v"),
    grp ["x", "v"] [iT (V "v") (P ":m") (V "z")] [count "c"]],
  rule [tp (V "x") (P ":n") (V "c")] [T (V "x") (P ":w") (V "v"),
    grp ["x"] [iT (V "x") (P ":m") (V "z")] [count "c"]],
  rule [tp (V "k") (P ":n") (V "c")] [grp ["k"] [iT (V "x") (P ":item") (V "k")] [count "c"]],
  rule [tp (V "x") (P ":a") (V "c"), tp (V "x") (P ":b") (V "d")] [T (V "x") (P ":t") (N 1),
    grp ["x"] [iT (V "x") (P ":p") (V "u")] [count "c"],
    grp ["x"] [iT (V "x") (P ":q") (V "w")] [count "d"]],
  rule [tp (V "s") (P ":t") (V "t")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [sum "t" "o"]],
  -- wellformed-inuse-01 .. 06
  rule [tp (V "s") (P ":r") (V "o")] [T (V "s") (P ":p") (V "o"), neg [tp (V "s") (P ":q") (V "o")]],
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "a") (P ":q") (V "b")]],
  rule [tp (V "s") (P ":r") (V "o")] [T (V "s") (P ":p") (V "o"), neg [tp (V "s") (P ":q") (V "o")],
    T (V "o") (P ":t") (N 1)],
  rule [tp (V "s") (P ":r") (V "z")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    T (V "s") (P ":t") (V "z")],
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    neg [tp (V "s") (P ":t") (V "z")]],
  rule [tp (V "s") (P ":r") (V "z")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    .assign "z" (EN 1)]]

/-- The positive well-formedness tests listed above (39 rules for 40 tests; inuse-04 is the same rule as group-10) pass the conditions of 4.2. -/
theorem wellformed_positive : wfGood.all Rule.wellFormedB = true := by decide +kernel

/-! ## Well-formedness tests: negative -/

def wfBad : List Rule := [
  -- wellformed-bad-01 .. 04
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (V "p") (V "o"), .assign "o" (EN 123)],
  rule [tp (P ":s") (P ":p") (V "x")] [.assign "x" (EN 1), .assign "x" (EN 1)],
  rule [tp (V "s") (V "p") (V "o")] [.filter (bin .lt (EV "o") (EN 50)), T (V "s") (V "p") (V "o")],
  rule [tp (V "s") (V "p") (V "o")] [T (V "s") (V "p") (V "z")],
  -- wellformed-bnode-usage-bad-01 .. 13
  rule [tp (V "s") (P ":q") (V "o")] [T (B "b") (P ":p") (V "s"),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (B "b") (P ":p2") (V "o")],
  rule [tp (V "s") (P ":q") (V "o")] [T (B "b") (P ":p") (V "s"), .assign "o" (EN 1),
    T (B "b") (P ":p2") (V "s")],
  rule [tp (V "s") (P ":q") (V "o")] [T (B "b") (P ":p") (V "s"), neg [tp (V "s") (P ":r") (N 1)],
    T (B "b") (P ":p2") (V "o")],
  rule [tp (V "s") (P ":q") (N 1)] [T (B "b") (P ":p") (V "s"), neg [tp (B "b") (P ":r") (V "s")]],
  rule [tp (V "s") (P ":n") (V "n")] [T (B "b") (P ":p") (V "s"),
    grp ["s"] [iT (V "s") (P ":q") (B "b")] [count "n"]],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (B "b") (P ":r") (V "s")],
    neg [tp (B "b") (P ":t") (V "s")]],
  rule [tp (V "s") (P ":n") (V "n")] [T (V "s") (P ":p") (N 1), neg [tp (B "b") (P ":r") (V "s")],
    grp ["s"] [iT (V "s") (P ":q") (B "b")] [count "n"]],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1),
    .neg false [iT (B "b") (P ":r") (V "y"), .filter (bin .gt (EV "y") (EN 1)),
      iT (B "b") (P ":t") (V "y")]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (B "b") (P ":p") (V "s"), .assign "v" (EN 1),
    iT (B "b") (P ":q") (V "s")] [count "n"]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (B "b")] [count "n"],
    T (B "b") (P ":q") (V "s")],
  rule [tp (V "s") (P ":q") (V "o")] [T (B "b") (P ":p") (V "s"),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (V "o") (P ":list") (B "l1"),
    T (B "l1") rdfFirst (B "b"), T (B "l1") rdfRest (B "l2"), T (B "l2") rdfFirst (N 1),
    T (B "l2") rdfRest rdfNil],
  rule [tp (V "s") (P ":q") (N 1)] [T (V "s") (P ":p") (N 1),
    T (B "r") reifies (TT (V "s") (P ":p") (N 1)), .filter (bin .ne (EV "s") (EL (I ":z"))),
    T (V "s") (P ":p2") (N 2), T (B "r") reifies (TT (V "s") (P ":p2") (N 2))],
  rule [tp (P ":x") (P ":q") (N 1)] [T (V "s") (P ":p") (TT (B "b") (P ":q") (N 1)),
    .filter (bin .ne (EV "s") (EL (I ":z"))), T (V "s") (P ":p2") (TT (B "b") (P ":r") (N 2))],
  -- wellformed-group-bad-01 .. 15, extra-16
  rule [tp (V "k") (P ":n") (V "n")] [grp ["k"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
  rule [tp (V "s") (P ":n") (V "o")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "o"]],
  rule [tp (V "s") (P ":n") (V "n")] [T (V "s") (P ":q") (V "n"),
    grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
  rule [tp (V "s") (P ":n") (V "s")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "s"]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n", sum "n" "o"]],
  rule [tp (P ":x") (P ":sum") (V "t")] [grp [] [iT (V "s") (P ":p") (V "o")] [sum "t" "z"]],
  rule [tp (V "s") (P ":t") (V "t")] [T (V "s") (P ":w") (V "v"),
    grp ["s"] [iT (V "s") (P ":p") (V "o")] [sum "t" "v"]],
  rule [tp (V "x") (P ":above") (V "n")] [T (V "x") (P ":limit") (V "lim"),
    grp ["x"] [iT (V "x") (P ":score") (V "s"), .filter (bin .gt (EV "s") (EV "lim"))] [count "n"]],
  rule [tp (V "x") (P ":t") (V "t")] [T (V "x") (P ":rate") (V "r"),
    grp ["x"] [iT (V "x") (P ":v") (V "o"), .assign "z" (bin .mul (EV "o") (EV "r"))] [sum "t" "z"]],
  rule [tp (V "x") (P ":n") (V "n")] [T (V "x") (P ":p") (V "o"),
    grp ["x"] [iT (V "z") (P ":q") (V "y"), .assign "x" (EV "y")] [count "n"]],
  rule [tp (V "x") (P ":v") (V "v")] [T (V "x") a (P ":C"),
    grp ["x"] [iT (V "x") (P ":e") (V "v")] [count "n"]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"],
    .filter (bin .gt (EV "o") (EN 1))],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"],
    .assign "n" (EN 0)],
  rule [tp (V "x") (P ":n") (V "n")] [grp ["x"] [iT (V "x") (P ":p") (V "y")] [count "n"],
    grp ["x"] [iT (V "x") (P ":q") (V "y")] [count "n"]],
  rule [tp (P ":x") (P ":n") (V "n")]
    [grp [] [iT (V "s") (P ":p") (V "o"), .filter (bin .gt (EV "n") (EN 0))] [count "n"]],
  rule [tp (P ":x") (P ":n") (V "d")]
    [grp [] [iT (V "s") (P ":p") (V "o")] [count "c", sum "d" "c"]],
  -- wellformed-group-inuse-bad-01 .. 07
  rule [tp (V "x") (P ":n") (V "c")] [T (V "x") (P ":w") (V "v"),
    grp ["x"] [iT (V "x") (P ":m") (V "v")] [count "c"]],
  rule [tp (V "x") (P ":n") (V "d")] [grp ["x"] [iT (V "x") (P ":p") (V "u")] [count "c"],
    grp ["x"] [iT (V "x") (P ":q") (V "u")] [count "d"]],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"],
    T (V "o") (P ":q") (N 1)],
  rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"],
    .assign "o" (EN 1)],
  rule [tp (V "s") (P ":n") (V "n")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    grp ["s"] [iT (V "s") (P ":r") (V "y")] [count "n"]],
  rule [tp (V "s") (P ":n") (V "y")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    grp ["s"] [iT (V "s") (P ":r") (V "o")] [count "y"]],
  rule [tp (V "k") (P ":n") (V "n")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "k")],
    grp ["k"] [iT (V "k") (P ":r") (V "o")] [count "n"]],
  -- wellformed-inuse-bad-01 .. 06
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    T (V "y") (P ":t") (N 2)],
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    .assign "y" (EN 2)],
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    neg [tp (V "s") (P ":t") (V "y")]],
  rule [tp (V "s") (P ":r") (V "y")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")]],
  rule [tp (V "s") (P ":r") (N 1)] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    .filter (bin .gt (EV "y") (EN 1))],
  rule [tp (V "s") (P ":r") (V "z")] [T (V "s") (P ":p") (N 1), neg [tp (V "s") (P ":q") (V "y")],
    .assign "z" (bin .add (EV "y") (EN 1))]]

/-- The 46 negative well-formedness tests listed above fail the conditions of 4.2. -/
theorem wellformed_negative : wfBad.all (fun r => !r.wellFormedB) = true := by decide +kernel

/-! ## Stratification tests -/

def single (r : Rule) : RuleSet := ⟨[r], [], []⟩

def stratGood : List RuleSet := [
  single (rule [] []),
  single (rule [] [T (V "s") (V "p") (V "o")]),
  single (rule [] [T (P ":s") (P ":p") (V "o"), neg [tp (P ":x") (P ":data") (V "z")]]),
  ⟨[rule [tp (V "s") (P ":p") (S "abc")] [neg [tp (V "x") (P ":p") (S "XYZ")], .assign "s" (EL (I ":sz"))],
    rule [tp (P ":s") (P ":p") (S "ABC")] [T (V "s") (P ":q") (P ":z")]], [], []⟩,
  single (rule [tp (B "x") (P ":q") (S "Rule")] [T (V "s") (P ":z") (V "o")]),
  single (rule [tp (V "x") (P ":p") (TT (P ":x") (P ":p") (N 1))] [T (V "x") (P ":p") (N 1)]),
  single (rule [tp (V "x") (P ":p") (TT (P ":x") (V "p") (P ":y"))] [T (V "x") (V "p") (P ":")]),
  ⟨[rule [tp (V "x") (P ":exposedTo") (V "v")]
      [T (V "x") (P ":dependsOn") (V "y"), T (V "y") (P ":hasVulnerability") (V "v")],
    rule [tp (V "x") (P ":vulnerabilityCount") (V "n")]
      [grp ["x"] [iT (V "x") (P ":exposedTo") (V "v")] [count "n"]]], [], []⟩,
  ⟨[rule [tp (V "x") (P ":ancestor") (V "y")] [T (V "x") (P ":parent") (V "y")],
    rule [tp (V "x") (P ":ancestor") (V "z")] [T (V "x") (P ":parent") (V "y"),
      T (V "y") (P ":ancestor") (V "z")],
    rule [tp (V "x") (P ":ancestorCount") (V "n")]
      [grp ["x"] [iT (V "x") (P ":ancestor") (V "y")] [count "n"]]], [], []⟩,
  single (ruleG [tp (V "x") (P ":n") (V "n")] [grp ["x"] [iT (V "x") (P ":n") (V "y")] [count "n"]]),
  ⟨[rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":p") (V "o")] [count "n"]],
    rule [tp (V "s") a (P ":Busy")] [T (V "s") (P ":n") (V "n"), .filter (bin .gt (EV "n") (EN 1))]],
    [], []⟩]

/-- The 11 positive stratification tests have a stratification. -/
theorem stratification_positive :
    stratGood.all (fun rs => (stratificationAlg rs).isSome) = true := by decide +kernel

def stratBad : List RuleSet := [
  single (rule [tp (V "s") (P ":p") (S "ABC")] [T (V "s") (P ":data") (S ""),
    neg [tp (V "s") (P ":p") (S "ABC")]]),
  ⟨[rule [tp (V "s") (P ":p") (S "abc")] [T (V "s") (P ":data") (S ""),
      neg [tp (V "s") (P ":p") (S "ABC")]],
    rule [tp (P ":s") (P ":p") (S "ABC")] [neg [tp (V "x") (P ":p") (S "abc")],
      T (V "s") (P ":data") (S "")]], [], []⟩,
  single (rule [tp (B "x") (P ":q") (S "Rule")] [T (V "s") (P ":q") (V "o")]),
  ⟨[rule [tp (B "x") (P ":q") (V "o")] [T (V "s") (P ":p") (V "o")],
    rule [tp (V "s") (P ":p") (S "Rule")] [T (V "s") (V "p") (S "Rule")],
    rule [tp (V "s") (P ":q") (S "Rule")] [T (V "s") (P ":q") (V "o")]], [], []⟩,
  single (rule [tp (V "x") (P ":distanceKm") (V "kilometers")]
    [T (V "x") (P ":distanceMiles") (V "miles"), neg [tp (V "x") (P ":distanceKm") (V "km")],
     .assign "kilometers" (.app (.func (xsd "integer"))
       (.cons (bin .mul (EV "miles") (EL (dec "1.60934"))) .nil))]),
  single (rule [tp (V "x") (P ":p") (TT (V "x") (P ":p") (V "y"))] [T (V "x") (P ":p") (V "y")]),
  ⟨[rule [tp (V "x") (P ":p") (TT (V "x") (P ":p") (V "y"))] [T (V "x") (P ":q") (V "y")],
    rule [tp (V "a") (P ":q") (V "b")] [T (V "a") (P ":p") (V "b")]], [], []⟩,
  single (rule [tp (V "s") (P ":n") (V "n")] [grp ["s"] [iT (V "s") (P ":n") (V "o")] [count "n"]]),
  ⟨[rule [tp (V "s") (P ":a") (V "n")] [grp ["s"] [iT (V "s") (P ":b") (V "o")] [count "n"]],
    rule [tp (V "s") (P ":b") (V "o")] [T (V "s") (P ":a") (V "o")]], [], []⟩,
  ⟨[rule [tp (V "s") (P ":a") (V "n")] [T (V "s") (P ":b") (V "x"),
      grp ["s"] [iT (V "s") (P ":c") (V "o")] [count "n"]],
    rule [tp (V "s") (P ":b") (V "o")] [T (V "s") (P ":a") (V "o")]], [], []⟩]

/-- The 10 negative stratification tests have no stratification. -/
theorem stratification_negative :
    stratBad.all (fun rs => (stratificationAlg rs).isNone) = true := by decide +kernel

/-- All stratification test rule sets are well-formed ("All the stratification tests are
    syntactically legal and well-formed"). -/
theorem stratification_tests_wf :
    (stratGood ++ stratBad).all RuleSet.wellFormedB = true := by decide +kernel

/-! ## Evaluation tests (sample) -/

/-- eval-group-03: COUNT(*), SUM and COUNT(DISTINCT) without GROUP BY. -/
theorem eval_group_03 :
    inferIs [trL ":a" ":p" (int 1), trL ":b" ":p" (int 2), trL ":c" ":p" (int 2)]
      (single (rule [tp (P ":all") (P ":count") (V "n"), tp (P ":all") (P ":sum") (V "t"),
          tp (P ":all") (P ":distinct") (V "d")]
        [grp [] [iT (V "s") (P ":p") (V "o")]
          [count "n", sum "t" "o", ⟨"d", ⟨.COUNT, .var "o", true⟩⟩]]))
      [trL ":all" ":count" (int 3), trL ":all" ":sum" (int 5), trL ":all" ":distinct" (int 2)]
      = true := by
  decide +kernel

/-- eval-group-05: COUNT(*) and COUNT(DISTINCT *). -/
theorem eval_group_05 :
    inferIs [trL ":ann" ":salary" (int 100), trL ":ann" ":salary" (int 200),
        trL ":bob" ":salary" (int 150)]
      (single (rule [tp (P ":staff") (P ":star") (V "a"), tp (P ":staff") (P ":distinctStar") (V "b")]
        [grp [] [iT (V "x") (P ":salary") (V "s")] [count "a", ⟨"b", ⟨.COUNT, .star, true⟩⟩]]))
      [trL ":staff" ":star" (int 3), trL ":staff" ":distinctStar" (int 3)] = true := by
  decide +kernel

/-- eval-neg-ground-01: `NOT GROUND` sees only the base graph; empty result. -/
theorem eval_neg_ground_01 :
    inferIs [tr ":s" ":p" ":o"]
      (single (rule [tp (P ":x") (P ":msg") (S ":s :p :o inferred")]
        [.neg true [iT (P ":s") (P ":p") (V "o")]])) [] = true := by
  decide +kernel

/-- eval-where-ground-01: empty result. -/
theorem eval_where_ground_01 :
    inferIs [tr ":s" ":p" ":o"]
      (single (ruleG [tp (P ":x") (P ":msg") (S ":s :p :o seen")]
        [T (P ":s") (P ":p") (V "o"), neg [tp (P ":s") (P ":p") (V "o")]])) [] = true := by
  decide +kernel

/-- eval-data-01: a data block alone. -/
theorem eval_data_01 : inferIs [] ⟨[], [[tr ":a" ":b" ":c"]], []⟩ [tr ":a" ":b" ":c"] = true := by
  decide +kernel

/-- eval-negation-01: negation on an empty base graph. -/
theorem eval_negation_01 :
    inferIs [] (single (rule [tp (P ":x") (P ":p") (S ":q absent")]
      [neg [tp (V "s") (P ":q") (V "o")]])) [⟨I ":x", I ":p", .lit { lex := ":q absent", dt := xsd "string" }⟩]
      = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.TestSuite
