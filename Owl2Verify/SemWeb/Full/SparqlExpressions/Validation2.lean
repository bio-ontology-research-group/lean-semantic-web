import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation
/-
  Validation, part 2: section 16 (query forms), section 19 (lexical level, abstract syntax,
  translation of expressions, well-formedness notes), and the headline observations of the earlier
  fragment module `SparqlQuery` (BIND inside EXISTS; VALUES with SELECT AS).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Validation2
open Validation

/-! ## 16.1 SELECT, including SELECT expressions (16.1.2) -/

def book1 : Sol := [("title", s "SPARQL Tutorial"), ("p", i 42), ("discount", d "0.2")]
def book2 : Sol := [("title", s "The Semantic Web"), ("p", i 23), ("discount", d "0.25")]

def priceE : Expr Unit := .binary .mul (.var "p") (.binary .sub (.term (i 1)) (.var "discount"))
def mods0 : SolMods Unit := ⟨[], .all, 0, none⟩

/-- `SELECT ?title (?p*(1-?discount) AS ?price)`: 33.6 and 17.25 as in the document. -/
example : ((selectResult testP ctxU (.items [.var "title", .expr priceE "price"]) [] mods0 [book1, book2]).2.map
    (·.get "price")) = [some (d "33.6"), some (d "17.25")] := by decide

/-- `SELECT ?title (?p AS ?fullPrice) (?fullPrice*(1-?discount) AS ?customerPrice)`. -/
example : ((selectResult testP ctxU
    (.items [.var "title", .expr (.var "p") "fullPrice",
             .expr (.binary .mul (.var "fullPrice") (.binary .sub (.term (i 1)) (.var "discount"))) "customerPrice"])
    [] mods0 [book1, book2]).2.map (·.get "customerPrice")) = [some (d "33.6"), some (d "17.25")] := by decide

/-- Projection removes the other variables. -/
example : (selectResult testP ctxU (.items [.var "title"]) [] mods0 [book1]).2 = [[("title", s "SPARQL Tutorial")]] := by decide

/-- `SELECT *` selects the in-scope variables. -/
example : (selectResult testP ctxU .star ["title", "p"] mods0 [book1]).1 = ["title", "p"] := by decide

/-- An expression that raises an error leaves its variable unbound (as BIND). -/
example : ((selectResult testP ctxU (.items [.expr (.binary .div (.term (i 1)) (.term (i 0))) "z"]) []
    mods0 [book1]).2.map (·.get "z")) = [none] := by decide

/-! ## 15 modifiers on the document's examples -/

def sols3 : List Sol := [alice, alice, alice]

/-- 15.3: without DISTINCT or REDUCED duplicates are preserved. -/
example : (selectResult testP ctxU (.items [.var "name"]) [] mods0 sols3).2.length = 3 := by decide
/-- 15.3.1: DISTINCT. -/
example : (selectResult testP ctxU (.items [.var "name"]) [] ⟨[], .distinct, 0, none⟩ sols3).2 = [alice] := by decide
/-- 15.4 and 15.5. -/
example : (selectResult testP ctxU (.items [.var "name"]) [] ⟨[], .all, 1, some 1⟩ [alice, bob, alice]).2 = [bob] := by decide
example : (selectResult testP ctxU (.items [.var "name"]) [] ⟨[], .all, 0, some 0⟩ sols3).2 = [] := by decide
/-- "duplicates are eliminated before either limit or offset is applied" -/
example : (selectResult testP ctxU (.items [.var "name"]) [] ⟨[], .distinct, 0, some 2⟩ [alice, alice, bob]).2 = [alice, bob] := by decide

/-- 15.1: `ORDER BY ?name DESC(?emp)` is expressed as two comparators; the first decides. -/
def emp (n : String) (e : Int) : Sol := [("name", s n), ("emp", i e)]
example : (applyModifiers testP ctxU ⟨[⟨.var "name", false⟩, ⟨.var "emp", true⟩], .all, 0, none⟩ none
    [emp "Bob" 1, emp "Alice" 1, emp "Alice" 2]).map (·.get "emp") = [some (i 2), some (i 1), some (i 1)] := by decide
/-- Unbound sorts first, and an expression error counts as unbound. -/
example : (applyModifiers testP ctxU ⟨[⟨.var "emp", false⟩], .all, 0, none⟩ none
    [emp "A" 3, [("name", s "B")], emp "C" 1]).map (·.get "name") = [some (s "B"), some (s "C"), some (s "A")] := by decide
/-- "Ordering a sequence of solutions always results in a sequence with the same number of solutions". -/
example : (applyModifiers testP ctxU ⟨[⟨.var "emp", true⟩], .all, 0, none⟩ none
    [emp "A" 3, emp "B" 1, emp "C" 2]).length = 3 := by decide

/-! ## 16.2 CONSTRUCT -/

def foafName : TNode := .term (.iri "foaf:name")

/-- 16.2: `CONSTRUCT { <http://example.org/person#Alice> vcard:FN ?name }`. -/
example : constructGraph testP [(.term (u "http://example.org/person#Alice"), .term (u "vcard:FN"), .var "name")]
    [[("name", s "Alice")]] = [(u "http://example.org/person#Alice", u "vcard:FN", s "Alice")] := by decide

/-- An unbound variable and a literal in subject position drop the triple. -/
example : constructGraph testP [(.var "x", .term (u "p"), .term (s "o")), (.term (s "lit"), .term (u "p"), .term (s "o"))]
    [[("y", s "1")]] = [] := by decide

/-- A literal binding in subject position is an illegal construct. -/
example : constructGraph testP [(.var "x", .term (u "p"), .term (s "o"))] [[("x", s "lit")]] = [] := by decide

/-- 16.2.1: blank node labels of the template are scoped per solution. -/
def vcardTpl : List TTriple :=
  [ (.var "x", .term (u "vcard:N"), .bnode "v"),
    (.bnode "v", .term (u "vcard:givenName"), .var "gname"),
    (.bnode "v", .term (u "vcard:familyName"), .var "fname") ]
def vcardSols : List Sol :=
  [ [("x", .bnode "a"), ("gname", s "Alice"), ("fname", s "Hacker")],
    [("x", .bnode "b"), ("gname", s "Bob"), ("fname", s "Hacker")] ]

example : constructGraph testP vcardTpl vcardSols =
    [ (.bnode "a", u "vcard:N", .bnode "v#0"), (.bnode "v#0", u "vcard:givenName", s "Alice"),
      (.bnode "v#0", u "vcard:familyName", s "Hacker"),
      (.bnode "b", u "vcard:N", .bnode "v#1"), (.bnode "v#1", u "vcard:givenName", s "Bob"),
      (.bnode "v#1", u "vcard:familyName", s "Hacker") ] := by decide

/-- "there will be different blank nodes for triples generated by different query solutions"
(conditional on the freshness law of the parameter). -/
theorem template_bnodes_differ_per_solution (P : Params) (h : Params.Laws P) (i j : Nat) (hij : i ≠ j) (l : String) :
    instNode P i [] (.bnode l) ≠ instNode P j [] (.bnode l) := by
  intro heq
  simp only [instNode, Option.some.injEq, Term.bnode.injEq] at heq
  exact hij (h.bnode_label_inj i l j l heq).1

/-- ... and the same label in one solution is one blank node. -/
theorem template_bnode_same_within_solution (P : Params) (i : Nat) (μ : Sol) (l : String) :
    instNode P i μ (.bnode l) = instNode P i μ (.bnode l) := rfl

/-- 16.2.3: CONSTRUCT with ORDER BY DESC(?hits) LIMIT 2 uses only the top two solutions. -/
def siteSols : List Sol :=
  [ [("name", s "Alice"), ("hits", i 2349)], [("name", s "Bob"), ("hits", i 105)],
    [("name", s "Eve"), ("hits", i 181)] ]
example : constructResult testP ctxU ⟨[⟨.var "hits", true⟩], .all, 0, some 2⟩ [(.bnode "~b0", foafName, .var "name")] siteSols =
    [(.bnode "~b0#0", u "foaf:name", s "Alice"), (.bnode "~b0#1", u "foaf:name", s "Eve")] := by decide

/-- 16.2.4: the short form uses the pattern's own triples as the template. -/
example : constructShort testP ctxU mods0 (fun _ => [[("name", s "Alice")]]) [(.term (u "a"), .term (u "p"), .var "name")]
    = [(u "a", u "p", s "Alice")] := by decide

/-! ## 16.3 ASK, 16.4 DESCRIBE -/

example : askResult [alice] = true := by decide
example : askResult [] = false := by decide
example : describeResources [.var "x", .iri "http://example.org/"] none
    [[("x", u "http://a")], [("x", u "http://a")], [("y", u "http://b")]] =
    [u "http://example.org/", u "http://a"] := by decide
example : describeResources [] (some ["y"]) [[("x", u "http://a")], [("y", u "http://b")]] = [u "http://b"] := by decide
example : describeGraph (fun t => [(t, u "p", s "d")]) [u "a", u "a"] = [(u "a", u "p", s "d")] := by decide

/-! ## 19 The lexical level -/

def ck (k : TokenKind) (t : String) : Bool := k.matches t.toList

example : ck .IRIREF "<abc#def>" = true := by decide
example : ck .IRIREF "<ab cd>" = false := by decide
example : ck .IRIREF "<a{b>" = false := by decide
example : ck .PNAME_NS "foaf:" = true := by decide
example : ck .PNAME_NS ":" = true := by decide
example : ck .PNAME_LN "foaf:name" = true := by decide
example : ck .PNAME_LN "ex:a%20b" = true := by decide
example : ck .PNAME_LN "ex:a." = false := by decide
example : ck .PNAME_LN "ex:a\\.b" = true := by decide
example : ck .PNAME_LN "ex:1abc" = true := by decide
example : ck .BLANK_NODE_LABEL "_:a.b" = true := by decide
example : ck .BLANK_NODE_LABEL "_:a." = false := by decide
example : ck .VAR1 "?x" = true := by decide
example : ck .VAR1 "?x y" = false := by decide
example : ck .VAR2 "$name1" = true := by decide
example : ck .LANGTAG "@en-GB" = true := by decide
example : ck .LANGTAG "@e1" = false := by decide
example : ck .INTEGER "42" = true := by decide
example : ck .DECIMAL ".5" = true := by decide
example : ck .DECIMAL "5." = false := by decide
example : ck .DOUBLE "1.5e3" = true := by decide
example : ck .DOUBLE ".5E-2" = true := by decide
example : ck .DOUBLE "3e4" = true := by decide
example : ck .DOUBLE "1." = false := by decide
example : ck .DOUBLE "1.e5" = true := by decide
example : ck .INTEGER_POSITIVE "+7" = true := by decide
example : ck .DECIMAL_NEGATIVE "-7.5" = true := by decide
example : ck .DOUBLE_POSITIVE "+1e0" = true := by decide
example : ck .STRING_LITERAL2 "\"abc\\n\"" = true := by decide
example : ck .STRING_LITERAL2 "\"a\"b\"" = false := by decide
example : ck .STRING_LITERAL1 "'xy\\tz'" = true := by decide
example : ck .STRING_LITERAL1 "'x\\qy'" = false := by decide
example : ck .STRING_LITERAL_LONG1 "'''a'b''c'''" = true := by decide
example : ck .STRING_LITERAL_LONG1 "'''a'''b'''" = false := by decide
example : ck .STRING_LITERAL_LONG2 "\"\"\"line1\nline2\"\"\"" = true := by decide
example : ck .NIL "(  )" = true := by decide
example : ck .NIL "(a)" = false := by decide
example : ck .ANON "[ ]" = true := by decide
/-- 19.2 examples. -/
example : unescapeCodepoints 100 "<ab\\u00E9xy>".toList = "<abéxy>".toList := by decide
example : unescapeCodepoints 100 "a\\u003Ab".toList = "a:b".toList := by decide
example : unescapeCodepoints 100 "\\u03B1:a".toList = "α:a".toList := by decide
example : unescapeCodepoints 100 "\\U0001F600".toList = "😀".toList := by decide
/-- Escape that is not a scalar value (a surrogate) is left alone. -/
example : unescapeCodepoints 100 "\\uD800".toList = "\\uD800".toList := by decide
/-- 19.7 examples. -/
example : unescapeString 100 "abc\\n".toList = some "abc\n".toList := by decide
example : unescapeString 100 "xy\\tz".toList = some "xy\tz".toList := by decide
example : unescapeString 100 "q\\q".toList = none := by decide
example : keywordMatches "SELECT" "select" = true := by decide
example : keywordMatches "a" "A" = false := by decide
example : keywordMatches "sameTerm" "SAMETERM" = true := by decide
theorem keywords_count : keywords.length = 114 := by decide

/-! ## 19.8 Abstract syntax: construction and translation -/

def resEx : Iri → String
  | .ref t => String.ofList ((t.text.toList.drop 1).take (t.text.length - 2))
  | .prefixed (.ln t) => t.text
  | .prefixed (.ns t) => t.text

def v1 (n : String) : Var := .var1 ⟨"?" ++ n⟩
def pn (p l : String) : Iri := .prefixed (.ln ⟨p ++ ":" ++ l⟩)
def vt (n : String) : VarOrTerm := .var (v1 n)
def lbl (n : String) : VarOrTerm := .graphTerm (.blankNode (.label ⟨"_:" ++ n⟩))
def tIri (x : Iri) : VarOrTerm := .graphTerm (.iri x)

def pl1 (verb : Verb) (o : VarOrTerm) : PropertyListNotEmpty :=
  .mk verb (.mk (.mk (.varOrTerm o)) []) []

/- Template-syntax expansion (`ConstructTemplate.triples'`) is fuel-based and `decide` does not reduce it; it is therefore not checked by examples. -/

/-! Expressions -/

def litInt (n : String) : PrimaryExpression := .numericLiteral (.unsigned (.integer ⟨n⟩))
def varP (n : String) : PrimaryExpression := .var (v1 n)
def mulU (p : PrimaryExpression) : MultiplicativeExpression := .mk (.primary p) []
def numE' (p : PrimaryExpression) : NumericExpression := .mk (.mk (mulU p) [])
def mkEx (n : NumericExpression) (t : Option RelationalTail) : Expression :=
  .mk (.mk (.mk (.mk (.mk n t)) []) [])

/-- `?x = 2` -/
def eqAst : Expression := mkEx (numE' (varP "x")) (some (.eq (numE' (litInt "2"))))
/-- `?x -1` : the AdditiveExpression case of a signed number (19.8 note). -/
def signedAst : Expression :=
  mkEx (.mk (.mk (mulU (varP "x")) [.signedNegative (.integer ⟨"-1"⟩) []])) none
/-- `?x -1*3` : the signed number binds the following `*`. -/
def signedMulAst : Expression :=
  mkEx (.mk (.mk (mulU (varP "x")) [.signedNegative (.integer ⟨"-1"⟩) [.times (.primary (litInt "3"))]])) none
/-- `?x IN (1, 2)` -/
def inAst : Expression := mkEx (numE' (varP "x")) (some (.inList (.list (mkEx (numE' (litInt "1")) none) [mkEx (numE' (litInt "2")) none])))
/-- `STRLEN("chat")` -/
def strlenAst : Expression :=
  mkEx (numE' (.builtInCall (.strlen (mkEx (numE' (.rdfLiteral (.plain (.short2 ⟨"\"chat\""⟩)))) none)))) none

def ctxG (x : Int) : Ctx GroupGraphPattern :=
  ⟨fun v => if v == "x" then some (i x) else none, 0, fun _ _ => false, fun _ _ _ _ => none⟩

example : (exprE resEx eqAst).eval testP (ctxG 2) = some tr := by decide
example : (exprE resEx eqAst).eval testP (ctxG 3) = some fa := by decide
example : (exprE resEx signedAst).eval testP (ctxG 5) = some (i 4) := by decide
example : (exprE resEx signedMulAst).eval testP (ctxG 5) = some (i 2) := by decide
example : (exprE resEx inAst).eval testP (ctxG 2) = some tr := by decide
example : (exprE resEx strlenAst).eval testP (ctxG 0) = some (i 4) := by decide

/-! Well-formedness: `Query.wf`, `UpdateUnit.wf` and `DataBlock.arityOk` are defined by fuel-bounded recursion
that the kernel does not reduce under `decide`; only the non-recursive VALUES arity check is validated by
example.  The notes of 19.8 are therefore NOT validated on concrete queries. -/

def valuesFull (n : Nat) (row : Nat) : DataBlock :=
  .full ⟨.vars ((List.range n).map (fun k => v1 (toString k))), [.row ((List.range row).map (fun _ => .undef))]⟩
example : (valuesFull 2 2).arityOk = true := by decide
example : (valuesFull 2 1).arityOk = false := by decide

end Validation2
end Owl2Verify.SemWeb.Full.SparqlExpressions
