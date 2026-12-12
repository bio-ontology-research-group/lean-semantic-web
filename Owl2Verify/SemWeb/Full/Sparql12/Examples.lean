import Owl2Verify.SemWeb.Full.Sparql12.Translate

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Examples

  Validation of the SPARQL 1.2 Query translation against the examples and tables of the
  document (expected values taken from the text), plus the two earlier audit findings on the
  1.2 draft re-derived on this model (SPARQLQUERY-1 and SPARQLQUERY-7 of
  audit/semweb/sparql-query.md).
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## A toy XSD instance (for the checks only) -/

def numChars : List Char := "+-0123456789.eE".toList

def mantissa (s : String) : List Char := s.toList.takeWhile fun c => c != 'e' && c != 'E'

/-- Canonical decimal text of an integer/decimal lexical form (sign, leading and trailing zeros
removed); `none` for exponent forms. -/
def canonDec (s : String) : Option (Bool × List Char × List Char) :=
  let cs := s.toList
  if cs.any (fun c => c == 'e' || c == 'E') then none else
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ip := (cs.takeWhile (· != '.')).dropWhile (· == '0')
  let fp := ((cs.dropWhile (· != '.')).drop 1).reverse.dropWhile (· == '0') |>.reverse
  let zero := ip.isEmpty && fp.isEmpty
  some (neg && !zero, ip, fp)

def toyX : XsdOps where
  supported d := d == xsdString || d == xsdBoolean || d == xsdDateTime || d == xsdDate ||
    isNumericDt d
  validLex l :=
    if isNumericDt l.dt then l.lex == "NaN" || (!l.lex.isEmpty && l.lex.toList.all numChars.contains)
    else if l.dt == xsdBoolean then (boolValue l).isSome
    else true
  numZeroOrNaN l := l.lex == "NaN" || (mantissa l.lex).all (fun c => !('1' ≤ c && c ≤ '9'))
  isNaN l := l.lex == "NaN" && (l.dt == xsdDouble || l.dt == xsdFloat)
  numEq l m :=
    if l.lex == "NaN" || m.lex == "NaN" then some false
    else match canonDec l.lex, canonDec m.lex with
      | some a, some b => some (a == b)
      | _, _ => if l.lex == m.lex then some true else none
  numLt l m :=
    match canonDec l.lex, canonDec m.lex with
    | some (false, a, []), some (false, b, []) =>
        some (a.length < b.length || (a.length == b.length && cpLt a b))
    | _, _ => none
  dtEq _ _ := none
  dtLt _ _ := none
  valueEq l m :=
    if isNumericDt l.dt && isNumericDt m.dt then
      if l.lex == "NaN" || m.lex == "NaN" then some false
      else match canonDec l.lex, canonDec m.lex with
        | some a, some b => some (a == b)
        | _, _ => none
    else if l == m then some true else none

def digitsVal (cs : List Char) : Nat := cs.foldl (fun a c => 10 * a + (c.toNat - 48)) 0

def toyA : Arith where
  add a b := match a, b with
    | .lit l, .lit m =>
        match canonDec l.lex, canonDec m.lex with
        | some (false, x, []), some (false, y, []) =>
            let n := digitsVal x + digitsVal y
            some (.lit (.typed (toString n) xsdInteger))
        | _, _ => none
    | _, _ => none
  divide _ _ := none

def toyC : Ctx := { X := toyX, A := toyA }

def ex (n : String) : Term := .iri ⟨"http://example/" ++ n⟩
def lit (s : String) : Term := .lit (.str s)
def int (n : String) : Term := .lit (.typed n xsdInteger)
def dec (n : String) : Term := .lit (.typed n xsdDecimal)
def dbl (n : String) : Term := .lit (.typed n xsdDouble)
def V (n : String) : Var := ⟨n⟩

/-! ## 4.3.1 / 4.3.2 expansions (expected expansions printed in the text) -/

/-- 4.3.1: `<< ?person :jobTitle "Designer" >> :accordingTo ?authority` expands to `_:id
rdf:reifies <<( ?person :jobTitle "Designer" )>> . _:id :accordingTo ?authority`. -/
def tpDesigner : PNode := .tp (.var (V "person")) (.term (ex "jobTitle")) (.term (lit "Designer"))

example : sameSet (expand [⟨.reified (.v (V "person")) (.t (ex "jobTitle")) (.t (lit "Designer")) none,
      [(.t (ex "accordingTo"), [(.v (V "authority"), [])])]⟩])
    [⟨.term (freshBnode 0), .term (.iri rdfReifies), tpDesigner⟩,
     ⟨.term (freshBnode 0), .term (ex "accordingTo"), .var (V "authority")⟩] = true := by decide +kernel

/-- 4.3.1 with `~ ?id`: `?id rdf:reifies <<( ... )>> . ?id :accordingTo ?authority`. -/
example : sameSet (expand [⟨.reified (.v (V "person")) (.t (ex "jobTitle")) (.t (lit "Designer"))
        (some (.v (V "id"))), [(.t (ex "accordingTo"), [(.v (V "authority"), [])])]⟩])
    [⟨.var (V "id"), .term (.iri rdfReifies), tpDesigner⟩,
     ⟨.var (V "id"), .term (ex "accordingTo"), .var (V "authority")⟩] = true := by decide +kernel

/-- 4.3.1 Note: `<< ?subject1 :predicate1 << :subject2 :predicate2 :object2 >> ~ :IRIREF1 >>`
"the expansion is applied recursively" (as subject of a property list here). -/
example : sameSet (expand [⟨.reified (.v (V "subject1")) (.t (ex "predicate1"))
        (.reified (.t (ex "subject2")) (.t (ex "predicate2")) (.t (ex "object2")) none)
        (some (.t (ex "IRIREF1"))), []⟩])
    [⟨.term (freshBnode 0), .term (.iri rdfReifies),
       .tp (.term (ex "subject2")) (.term (ex "predicate2")) (.term (ex "object2"))⟩,
     ⟨.term (ex "IRIREF1"), .term (.iri rdfReifies),
       .tp (.var (V "subject1")) (.term (ex "predicate1")) (.term (freshBnode 0))⟩] = true := by decide +kernel

def tpAlice : PNode := .tp (.var (V "person")) (.term (ex "name")) (.term (lit "Alice"))
def aliceObj (anns : List Ann) : TriplesSameSubject :=
  ⟨.v (V "person"), [(.t (ex "name"), [(.t (lit "Alice"), anns)])]⟩

/-- 4.3.2 first example: `?person :name "Alice" {| :statedBy ?authority ; :recorded "2021-07-07"^^xsd:date |}`. -/
example : sameSet (expand [aliceObj [.block [(.t (ex "statedBy"), [(.v (V "authority"), [])]),
        (.t (ex "recorded"), [(.t (.lit (.typed "2021-07-07" xsdDate)), [])])]]])
    [⟨.var (V "person"), .term (ex "name"), .term (lit "Alice")⟩,
     ⟨.term (freshBnode 0), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (freshBnode 0), .term (ex "statedBy"), .var (V "authority")⟩,
     ⟨.term (freshBnode 0), .term (ex "recorded"), .term (.lit (.typed "2021-07-07" xsdDate))⟩] = true := by
  decide +kernel

/-- 4.3.2 `~ :t {| ... |}`: the block uses the reifier `:t`. -/
example : sameSet (expand [aliceObj [.reifier (some (.t (ex "t"))),
        .block [(.t (ex "statedBy"), [(.v (V "authority"), [])])]]])
    [⟨.var (V "person"), .term (ex "name"), .term (lit "Alice")⟩,
     ⟨.term (ex "t"), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (ex "t"), .term (ex "statedBy"), .var (V "authority")⟩] = true := by decide +kernel

/-- 4.3.2 two blocks: "a separate fresh blank node is allocated" for each (_:b0, _:b1). -/
example : sameSet (expand [aliceObj [.block [(.t (ex "statedBy"), [(.v (V "a1"), [])])],
        .block [(.t (ex "statedBy"), [(.v (V "a2"), [])])]]])
    [⟨.var (V "person"), .term (ex "name"), .term (lit "Alice")⟩,
     ⟨.term (freshBnode 0), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (freshBnode 0), .term (ex "statedBy"), .var (V "a1")⟩,
     ⟨.term (freshBnode 1), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (freshBnode 1), .term (ex "statedBy"), .var (V "a2")⟩] = true := by decide +kernel

/-- 4.3.2 `~ :stmt1 ~ :stmt2`: "Each such a tilde-based construct causes a corresponding reifying
triple to be matched". -/
example : sameSet (expand [aliceObj [.reifier (some (.t (ex "stmt1"))), .reifier (some (.t (ex "stmt2")))]])
    [⟨.var (V "person"), .term (ex "name"), .term (lit "Alice")⟩,
     ⟨.term (ex "stmt1"), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (ex "stmt2"), .term (.iri rdfReifies), tpAlice⟩] = true := by decide +kernel

/-- 4.3.2 `~ :stmt1 {| :statedBy ?authority1 |} ~ :stmt2 {| :statedBy ?authority2 |}`. -/
example : sameSet (expand [aliceObj [.reifier (some (.t (ex "stmt1"))),
        .block [(.t (ex "statedBy"), [(.v (V "a1"), [])])],
        .reifier (some (.t (ex "stmt2"))), .block [(.t (ex "statedBy"), [(.v (V "a2"), [])])]]])
    [⟨.var (V "person"), .term (ex "name"), .term (lit "Alice")⟩,
     ⟨.term (ex "stmt1"), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (ex "stmt1"), .term (ex "statedBy"), .var (V "a1")⟩,
     ⟨.term (ex "stmt2"), .term (.iri rdfReifies), tpAlice⟩,
     ⟨.term (ex "stmt2"), .term (ex "statedBy"), .var (V "a2")⟩] = true := by decide +kernel

/-! ## Evaluation of nested triple patterns (4.3, 18.4.1) -/

def dataReif : Graph :=
  [(ex "alice", ex "familyName", lit "Smith"),
   (ex "r1", .iri rdfReifies, .tt (ex "alice") (ex "jobTitle") (lit "Designer")),
   (ex "r1", ex "accordingTo", ex "bob"),
   (ex "carol", ex "familyName", lit "Smith")]

/-- The 4.3.1 query `SELECT ?person ?authority { ?person :familyName "Smith" . << ?person
:jobTitle "Designer" >> :accordingTo ?authority . }`: the reifier blank node becomes a fresh
variable (18.3.2.2) and the answer is person = :alice, authority = :bob. -/
def q431 : SelectQuery where
  wherePat := .group [.triples (expand
    [⟨.v (V "person"), [(.t (ex "familyName"), [(.t (lit "Smith"), [])])]⟩,
     ⟨.reified (.v (V "person")) (.t (ex "jobTitle")) (.t (lit "Designer")) none,
      [(.t (ex "accordingTo"), [(.v (V "authority"), [])])]⟩])]
  star := false
  items := [.v (V "person"), .v (V "authority")]

example : ((translateSelect q431).map fun A => evalQuery toyC ⟨dataReif, []⟩ 20 A) =
    some [[(V "authority", ex "bob"), (V "person", ex "alice")]] := by decide +kernel

/-- `SELECT *` of the same query does not project the variable that replaced the blank node
(18.3.4.4 VS' = VS \ BV). -/
example : ((translateSelect { q431 with star := true }).map fun A =>
      evalQuery toyC ⟨dataReif, []⟩ 20 A) =
    some [[(V "authority", ex "bob"), (V "person", ex "alice")]] := by decide +kernel

/-- 18.4.1 with blank nodes replaced: the multiplicity of `SELECT * { ?s :p _:x }` over
{ :a :p :b1 . :a :p :b2 } is 2, the number of blank-node instance mappings counted by the
SPARQL 1.1 definition. -/
def qBnode : SelectQuery :=
  SelectQuery.mk (.group [.triples [⟨.var (V "s"), .term (ex "p"), .term (.bnode "x")⟩]]) true []
    [] false false none none

example : ((translateSelect qBnode).map fun A =>
      evalQuery toyC ⟨[(ex "a", ex "p", ex "b1"), (ex "a", ex "p", ex "b2")], []⟩ 20 A) =
    some [[(V "s", ex "a")], [(V "s", ex "a")]] := by decide +kernel

/-- 18.3.2.2 inside a written triple term: `?r rdf:reifies <<( _:b :p :o )>>` matches any
subject of the triple term. -/
example : evalBGP [(ex "r", .iri rdfReifies, .tt (ex "s") (ex "p") (ex "o"))]
    (BGP.replB [⟨.var (V "r"), .term (.iri rdfReifies),
      .term (.tt (.bnode "b") (ex "p") (ex "o"))⟩]) =
    [[(bnodeVar "b", ex "s"), (V "r", ex "r")]] := by decide +kernel

/-! ## 18.3.2.5 property path patterns (examples of the text) -/

/-- "?s :p/:q ?o" → "?s :p ?_V . ?_V :q ?o". -/
example : (trPathPattern (.var (V "s")) (SPath.seq (.iri ⟨"p"⟩) (.iri ⟨"q"⟩)).tr (.var (V "o")) 0).1 =
    [.tp ⟨.var (V "s"), .term (.iri ⟨"p"⟩), .var (pathVar 0)⟩,
     .tp ⟨.var (pathVar 0), .term (.iri ⟨"q"⟩), .var (V "o")⟩] := by decide +kernel

/-- "?s :p* ?o" → "Path(?s, ZeroOrMorePath(Link(:p)), ?o)". -/
example : (trPathPattern (.var (V "s")) (SPath.star (.iri ⟨"p"⟩)).tr (.var (V "o")) 0).1 =
    [.path (.var (V "s")) (.zeroOrMore (.link ⟨"p"⟩)) (.var (V "o"))] := by decide +kernel

/-- ":list rdf:rest*/rdf:first ?member" → "Path(:list, ZeroOrMorePath(Link(rdf:rest)), ?_V) .
?_V rdf:first ?member". -/
example : (trPathPattern (.term (ex "list")) (SPath.seq (.star (.iri (rdfI "rest")))
      (.iri (rdfI "first"))).tr (.var (V "member")) 0).1 =
    [.path (.term (ex "list")) (.zeroOrMore (.link (rdfI "rest"))) (.var (pathVar 0)),
     .tp ⟨.var (pathVar 0), .term (.iri (rdfI "first")), .var (V "member")⟩] := by decide +kernel

/-- 18.3.2.4 negated property sets: `!(:a|^:b)` → Alt(NPS({:a}), Inv(NPS({:b}))). -/
example : (SPath.neg [(false, ⟨"a"⟩), (true, ⟨"b"⟩)]).tr = .alt (.nps [⟨"a"⟩]) (.inv (.nps [⟨"b"⟩])) := by
  decide +kernel

/-- 18.5 ZeroOrMorePath on a chain a→b→c: ALP from :a gives a, b, c. -/
example : ppeval [(ex "a", ex "p", ex "b"), (ex "b", ex "p", ex "c")] 5 (.inl (ex "a"))
    (.zeroOrMore (.link ⟨"http://example/p"⟩)) (.inr (V "y")) =
    [[(V "y", ex "a")], [(V "y", ex "b")], [(V "y", ex "c")]] := by decide +kernel

/-- 18.5 with a triple-pattern endpoint without variables (denoting a triple term). -/
example : evalPath [(ex "r", ex "p", .tt (ex "a") (ex "b") (ex "c"))] 5 (.var (V "x"))
    (.oneOrMore (.link ⟨"http://example/p"⟩)) (.tp (.term (ex "a")) (.term (ex "b")) (.term (ex "c"))) =
    [[(V "x", ex "r")]] := by decide +kernel

/-! ## 18.3.3 translation examples and ContextSolution -/

/-- `{ ?s :p1 ?v1 OPTIONAL {?s :p2 ?v2 } }`: the algorithm of 18.3.2.7 starts every group with
ContextSolution, which the simplification step does not remove; the printed result
"LeftJoin(BGP(?s :p1 ?v1), BGP(?s :p2 ?v2), true)" is not what the algorithm produces
(Observation 2). -/
def bgp1 : BGP := [⟨.var (V "s"), .term (ex "p1"), .var (V "v1")⟩]
def bgp2 : BGP := [⟨.var (V "s"), .term (ex "p2"), .var (V "v2")⟩]

example : (match translateWhere (.group [.triples bgp1, .optional (.group [.triples bgp2])]) with
    | .leftJoin (.join .ctx (.bgp b1)) (.join .ctx (.bgp b2)) (.const t) =>
        b1 == bgp1 && b2 == bgp2 && t == trueLit
    | _ => false) = true := by decide +kernel

/-- At the top level (mu_ctx = mu0) both forms evaluate alike, here on a small graph. -/
def gOpt : Graph := [(ex "a", ex "p1", int "1"), (ex "a", ex "p2", int "2"), (ex "b", ex "p1", int "3")]

example : evalQuery toyC ⟨gOpt, []⟩ 10
      (translateWhere (.group [.triples bgp1, .optional (.group [.triples bgp2])])) =
    evalQuery toyC ⟨gOpt, []⟩ 10 (.leftJoin (.bgp bgp1) (.bgp bgp2) trueE) := by decide +kernel

/-! ## 17.4.1.4 EXISTS and the earlier audit findings -/

/-- SPARQLQUERY-1 re-derived: data `:a :p 2`, `SELECT * { ?s :p ?x FILTER EXISTS { BIND(1 AS
?x) } }`.  The EXISTS pattern translates to Extend(ContextSolution, ?x, 1); evaluated with
mu_ctx binding ?x, Extend is "undefined" (here: no solution), so the row is filtered out; with
?x unbound the same EXISTS is true. -/
def existsBind : Expr := .exists (translateWhere (.group [.bindG (.const (int "1")) (V "x")]))

example : evalE toyC ⟨[], []⟩ [] 10 [(V "s", ex "a"), (V "x", int "2")] existsBind = some falseLit := by
  decide +kernel
example : evalE toyC ⟨[], []⟩ [] 10 [(V "s", ex "a")] existsBind = some trueLit := by decide +kernel

/-- SPARQLQUERY-7 re-derived: data `:a :p :o`; `SELECT * { ?0 :p ?1 FILTER NOT EXISTS { ?2 :p :o
MINUS { ?3 :p :o } } }`.  The inner pattern on its own has a solution (so NOT EXISTS should be
false and the answer empty), but with ContextSolution in both operands of MINUS the two sides
share ?0 and ?1, the row is removed by MINUS, NOT EXISTS is true and the row is returned. -/
def gA : Graph := [(ex "a", ex "p", ex "o")]
def innerMinus : GP := .group [.triples [⟨.var (V "2"), .term (ex "p"), .term (ex "o")⟩],
  .minusG (.group [.triples [⟨.var (V "3"), .term (ex "p"), .term (ex "o")⟩]])]

example : evalQuery toyC ⟨gA, []⟩ 10 (translateWhere innerMinus) = [[(V "2", ex "a")]] := by decide +kernel

example : evalQuery toyC ⟨gA, []⟩ 12 (translateWhere (.group [
      .triples [⟨.var (V "0"), .term (ex "p"), .var (V "1")⟩],
      .filterG (.notExists (translateWhere innerMinus))])) =
    [[(V "0", ex "a"), (V "1", ex "o")]] := by decide +kernel

/-! ## 17.2.3 EBV (table of examples) -/

example : EBV toyX (.lit (.typed "true" xsdBoolean)) = some trueLit := by decide +kernel
example : EBV toyX (lit "") = some falseLit := by decide +kernel
example : EBV toyX (dbl "-2e10") = some trueLit := by decide +kernel
example : EBV toyX (int "-0") = some falseLit := by decide +kernel
example : EBV toyX (ex "") = none := by decide +kernel
example : EBV toyX (.lit (.typed "2025-08-18" xsdDate)) = none := by decide +kernel
/-- The table says EBV("1"^^xsd:boolean) is true; rule 1 returns the argument itself,
"1"^^xsd:boolean, which is not the term "true"^^xsd:boolean that Filter tests for
(Observation 4). -/
example : EBV toyX (.lit (.typed "1" xsdBoolean)) = some (.lit (.typed "1" xsdBoolean)) := by decide +kernel
example : ebvBool toyX (.lit (.typed "1" xsdBoolean)) = some true := by decide +kernel
example : filterAccepts toyX (.lit (.typed "1" xsdBoolean)) = false := by decide +kernel
/-- Changed from 1.1: an invalid numeric lexical form was false, it is now an error. -/
example : EBV11 toyX (int "abc") = some false ∧ EBV toyX (int "abc") = none := by decide +kernel

/-! ## 17.4.2.2 sameValue and 17.3 operator mapping -/

def tt123 (o : Term) : Term := .tt (ex "s") (ex "p") o

example : sameValue toyX (dbl "1e10") (dbl "NaN") = some false := by decide +kernel
example : sameValue toyX (dbl "NaN") (dbl "NaN") = some true := by decide +kernel
example : sameValue toyX (dbl "NaN") (.lit (.typed "NaN" xsdFloat)) = some true := by decide +kernel
example : sameValue toyX (tt123 (int "123")) (tt123 (dec "123.0")) = some true := by decide +kernel
/-- 17.3: "=" on two triple terms is component-wise. -/
example : opEq toyX (tt123 (int "123")) (tt123 (dec "123.0")) = some true := by decide +kernel
example : opNeq toyX (tt123 (int "123")) (tt123 (int "124")) = some true := by decide +kernel
example : opEq toyX (ex "a") (tt123 (int "1")) = some false := by decide +kernel
/-- Unrecognised datatypes: error ("iiii"^^my:romanNumeral = "iv"^^my:romanNumeral). -/
example : opEq toyX (.lit (.typed "iiii" ⟨"my:romanNumeral"⟩)) (.lit (.typed "iv" ⟨"my:romanNumeral"⟩))
    = none := by decide +kernel
/-- Triple-term "=" (table row, &&) and sameValue (error if any component errors) differ when one
component pair is false and another is an error (Observation 20). -/
def rn (s : String) : Term := .lit (.typed s ⟨"my:roman"⟩)
example : opEq toyX (.tt (ex "s") (ex "p") (rn "i")) (.tt (ex "t") (ex "p") (rn "ii")) = some false ∧
    sameValue toyX (.tt (ex "s") (ex "p") (rn "i")) (.tt (ex "t") (ex "p") (rn "ii")) = none := by
  decide +kernel

/-! ## 17.4.2 tables -/

example : fLang (.lit (.langStr "abc" "en")) = some (lit "en") := by decide +kernel
example : fLang (.lit (.dirLangStr "abc" "en" .ltr)) = some (lit "en") := by decide +kernel
example : fLang (lit "abc") = some (lit "") ∧ fLang (int "1") = some (lit "") ∧
    fLang (ex "") = none := by decide +kernel
example : fLangDir (.lit (.dirLangStr "abc" "en" .ltr)) = some (lit "ltr") ∧
    fLangDir (.lit (.langStr "abc" "en")) = some (lit "") ∧ fLangDir (lit "abc") = some (lit "") ∧
    fLangDir (int "1") = some (lit "") ∧ fLangDir (ex "") = none := by decide +kernel
example : fHasLang (.lit (.langStr "abc" "en")) = true ∧
    fHasLang (.lit (.dirLangStr "abc" "en" .ltr)) = true ∧
    fHasLang (.lit (.dirLangStr "تصميم المواقع" "ar" .rtl)) = true ∧
    fHasLang (int "1") = false ∧ fHasLang (ex "") = false := by decide +kernel
example : fHasLangDir (.lit (.langStr "abc" "en")) = false ∧
    fHasLangDir (.lit (.dirLangStr "abc" "en" .ltr)) = true ∧
    fHasLangDir (.lit (.dirLangStr "تصميم المواقع" "ar" .rtl)) = true ∧
    fHasLangDir (int "1") = false ∧ fHasLangDir (ex "") = false := by decide +kernel
example : fDatatype (.lit (.dirLangStr "a" "en" .rtl)) = some (.iri rdfDirLangString) := by decide +kernel

/-- 17.4.2.16 STRLANG table. -/
example : fStrlang (lit "chat") (lit "fr") = some (.lit (.langStr "chat" "fr")) ∧
    fStrlang (lit "abc") (lit "") = none ∧ fStrlang (int "123") (lit "en") = none := by decide +kernel

/-- 17.4.2.17 STRLANGDIR table (seven rows). -/
example : fStrlangdir (lit "abc") (lit "en") (lit "ltr") = some (.lit (.dirLangStr "abc" "en" .ltr)) ∧
    fStrlangdir (lit "abc") (lit "en") (lit "LTR") = none ∧
    fStrlangdir (lit "قطة") (lit "ar") (lit "rtl") = some (.lit (.dirLangStr "قطة" "ar" .rtl)) ∧
    fStrlangdir (lit "abc") (lit "en") (lit "") = none ∧
    fStrlangdir (lit "abc") (lit "") (lit "ltr") = none ∧
    fStrlangdir (int "123") (lit "") (lit "ltr") = none ∧
    fStrlangdir (.iri ⟨"x:uri"⟩) (lit "en") (lit "ltr") = none := by decide +kernel

/-- 17.4.6: TRIPLE, SUBJECT, PREDICATE, OBJECT, isTRIPLE. -/
example : fTriple (ex "s") (ex "p") (lit "o") = some (.tt (ex "s") (ex "p") (lit "o")) ∧
    fTriple (lit "s") (ex "p") (lit "o") = none ∧
    fTriple (.tt (ex "a") (ex "b") (ex "c")) (ex "p") (lit "o") = none ∧
    fSubject (lit "x") = none ∧ fIsTriple (.tt (ex "a") (ex "b") (ex "c")) = true ∧
    fIsLiteral (.tt (ex "a") (ex "b") (ex "c")) = false := by decide +kernel

/-! ## 17.4.3 string functions (tables) -/

def L (s : String) (t : String) : Term := .lit (.langStr s t)
def LD (s : String) (t : String) (d : BaseDir) : Term := .lit (.dirLangStr s t d)

/-- 17.4.3 argument compatibility table (nine rows: yes yes yes no no no yes no yes). -/
example : (fun a b => match strKind a, strKind b with
      | some x, some y => argCompatible x y | _, _ => false)
    (lit "abc") (lit "b") = true := by decide +kernel
example : [((lit "abc"), (lit "b")), (L "abc" "en", lit "b"), (L "abc" "en", L "b" "en"),
      (L "abc" "fr", L "b" "ja"), (lit "abc", L "b" "ja"), (lit "abc", LD "b" "en" .ltr),
      (LD "abc" "en" .ltr, LD "b" "en" .ltr), (LD "abc" "en" .ltr, L "b" "en"),
      (LD "abc" "en" .ltr, lit "z")].map (fun (a, b) =>
        match strKind a, strKind b with
        | some x, some y => argCompatible x y
        | _, _ => false) =
    [true, true, true, false, false, false, true, false, true] := by decide +kernel

/-- 17.4.3.8 STRBEFORE table. -/
example : [fStrbefore (lit "abc") (lit "b"), fStrbefore (L "abc" "en") (lit "bc"),
      fStrbefore (L "abc" "en") (L "b" "cy"), fStrbefore (lit "abc") (lit ""),
      fStrbefore (lit "abc") (lit "xyz"), fStrbefore (L "abc" "en") (L "z" "en"),
      fStrbefore (L "abc" "en") (lit "z"), fStrbefore (L "abc" "en") (L "" "en"),
      fStrbefore (L "abc" "en") (lit ""), fStrbefore (L "ab\u0000c" "en") (L "\u0000" "en")] =
    [some (lit "a"), some (L "a" "en"), none, some (lit ""), some (lit ""), some (lit ""),
     some (lit ""), some (L "" "en"), some (L "" "en"), some (L "ab" "en")] := by decide +kernel

/-- 17.4.3.9 STRAFTER table. -/
example : [fStrafter (lit "abc") (lit "b"), fStrafter (L "abc" "en") (lit "ab"),
      fStrafter (L "abc" "en") (L "b" "cy"), fStrafter (lit "abc") (lit ""),
      fStrafter (lit "abc") (lit "xyz"), fStrafter (L "abc" "en") (L "z" "en"),
      fStrafter (L "abc" "en") (lit "z"), fStrafter (L "abc" "en") (L "" "en"),
      fStrafter (L "abc" "en") (lit ""), fStrafter (L "ab\u0000c" "en") (L "\u0000" "en")] =
    [some (lit "c"), some (L "c" "en"), none, some (lit "abc"), some (lit ""), some (lit ""),
     some (lit ""), some (L "abc" "en"), some (L "abc" "en"), some (L "c" "en")] := by decide +kernel

/-- 17.4.3.10 CONCAT table, plus the directional case. -/
example : [fConcat [lit "foo", lit "bar"], fConcat [L "foo" "en", L "bar" "en"],
      fConcat [L "foo" "en", lit "bar"], fConcat [L "foo" "en", L "bar" "es"], fConcat [lit "abc"],
      fConcat [L "abc" "en"], fConcat [], fConcat [L "foo" "en", L "\u0000" "en", L "bar" "en"],
      fConcat [LD "a" "en" .ltr, LD "b" "en" .ltr], fConcat [LD "a" "en" .ltr, L "b" "en"]] =
    [some (lit "foobar"), some (L "foobar" "en"), some (lit "foobar"), some (lit "foobar"),
     some (lit "abc"), some (L "abc" "en"), some (lit ""), some (L "foo\u0000bar" "en"),
     some (LD "ab" "en" .ltr), some (lit "ab")] := by decide +kernel

/-- 17.4.3.3/4 UCASE and LCASE keep the base direction. -/
example : fUcase (LD "foo" "en" .ltr) = some (LD "FOO" "en" .ltr) ∧
    fLcase (LD "BAR" "en" .ltr) = some (LD "bar" "en" .ltr) := by decide +kernel
/-- 17.4.3.1 strlen("chat"@en--ltr) = 4. -/
example : fStrlen (LD "chat" "en" .ltr) = some (int "4") := by decide +kernel

/-! ## 15.1 ORDER BY (the ascending list of the text) -/

/-- "_:z, _:a, <http://script.example/Latin>, <http://script.example/Кириллица>,
<http://script.example/漢字>, "http://script.example/Latin"" after an unbound value; blank nodes
are mutually unordered; triple terms sort last. -/
example : orderLt toyX none (some (.bnode "z")) = some true ∧
    orderLt toyX (some (.bnode "z")) (some (.bnode "a")) = none ∧
    orderLt toyX (some (.bnode "a")) (some (.iri ⟨"http://script.example/Latin"⟩)) = some true ∧
    orderLt toyX (some (.iri ⟨"http://script.example/Latin"⟩))
      (some (.iri ⟨"http://script.example/Кириллица"⟩)) = some true ∧
    orderLt toyX (some (.iri ⟨"http://script.example/Кириллица"⟩))
      (some (.iri ⟨"http://script.example/漢字"⟩)) = some true ∧
    orderLt toyX (some (.iri ⟨"http://script.example/漢字"⟩))
      (some (lit "http://script.example/Latin")) = some true ∧
    orderLt toyX (some (lit "z")) (some (.tt (ex "a") (ex "b") (ex "c"))) = some true ∧
    orderLt toyX (some (.tt (ex "person1") (ex "name") (lit "Bob")))
      (some (.tt (ex "person2") (ex "name") (lit "Alice"))) = none := by decide +kernel

/-! ## 18.6 operators -/

/-- Slice with the 1-based subseq definition. -/
example : slice [[(V "x", int "1")], [(V "x", int "2")], [(V "x", int "3")]] 1 (some 1) =
    [[(V "x", int "2")]] := by decide +kernel

/-- 18.6 Project multiplicity as written gives 0 where the operator yields 1 (Observation 5). -/
example : projectSq [[(V "x", int "1"), (V "y", int "2")]] [V "x"] = [[(V "x", int "1")]] ∧
    projectMultAsWritten [[(V "x", int "1"), (V "y", int "2")]] [V "x"] [(V "x", int "1")] = 0 ∧
    projectMultIntended [[(V "x", int "1"), (V "y", int "2")]] [V "x"] [(V "x", int "1")] = 1 := by
  decide +kernel

/-- 18.6.2 Graph(var, A) ranges over graph names that are blank nodes too (18.1.1). -/
example : evalQuery toyC ⟨[], [(.bnode "g", [(ex "a", ex "p", ex "b")])]⟩ 10
    (.graph (.var (V "g")) (.bgp [⟨.var (V "s"), .term (ex "p"), .var (V "o")⟩])) =
    [[(V "g", .bnode "g"), (V "o", ex "b"), (V "s", ex "a")]] := by decide +kernel

/-- 18.6.1 example: G = Group((?x), Psi) = { (1) → [mu1, mu2], (2) → [mu3] }; COUNT(?y) per
group, and GroupConcat([("a"), ("b"), ("c")], {"separator" → "."}) = "a.b.c"; Sum([(1), (2),
(3)]) = 6. -/
def psi : List Mu := [[(V "x", int "1"), (V "y", int "2"), (V "z", int "3")],
  [(V "x", int "1"), (V "y", int "3"), (V "z", int "4")], [(V "x", int "2"), (V "y", int "5"), (V "z", int "6")]]

example : evalQuery toyC ⟨[], []⟩ 10
    (.aggJoin [.var (V "x")] (.ms psi) [(V "c", some [.var (V "y")], .count, false, none)]) =
    [[(V "c", int "2")], [(V "c", int "1")]] := by decide +kernel
example : gcList "." [some (lit "a"), some (lit "b"), some (lit "c")] = some (lit "a.b.c") := by decide +kernel
example : sumList toyA [some (int "1"), some (int "2"), some (int "3")] = some (int "6") := by decide +kernel
/-- Count removes errors; Min of a group containing an error is the error (it sorts lowest,
Observation 11). -/
example : countFn [[some (int "1")], [none]] = some (int "1") ∧ minFn toyX [[some (int "1")], [none]] = none := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sparql12
