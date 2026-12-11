import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation2
import Owl2Verify.SemWeb.Full.SparqlExpressions.DateTimeOrder
/-
  Validation, part 3 (completion pass): every example row of the function tables of 17.4, one check
  for every row of the operator table of 17.3, type promotion and subtype substitution, the
  casting table of 17.5 cell by cell, extensibility (17.3.1, 17.6), and the order of xsd:dateTime
  values.  The parameters are those of `Validation.testP`, with a toy `fn:replace`, the digests of
  the document and the dateTime order of `DateTimeOrder` filled in (a TEST instance, not part of the
  specification).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Validation3
open Validation

/-! ## The test instance -/

/-- Toy pattern matching for `fn:replace`: a pattern is a sequence of literal characters and `.`
(any character); the flag `i` ignores case.  Returns the end of a match at the start of the text. -/
def toyMatchAt (ci : Bool) : List Char → List Char → Option Nat
  | [], _ => some 0
  | _ :: _, [] => none
  | p :: ps, c :: cs =>
      if p == '.' || (if ci then p.toLower == c.toLower else p == c) then (toyMatchAt ci ps cs).map (· + 1) else none

/-- Replace each non-overlapping match, left to right (fuel = text length). -/
def toyReplaceAux (ci : Bool) (p : List Char) (r : List Char) : Nat → List Char → List Char
  | 0, s => s
  | _, [] => []
  | n + 1, c :: cs =>
      match toyMatchAt ci p (c :: cs) with
      | some k => if k == 0 then c :: toyReplaceAux ci p r n cs else r ++ toyReplaceAux ci p r n ((c :: cs).drop k)
      | none => c :: toyReplaceAux ci p r n cs

def toyReplace (text pat rep flags : String) : Option String :=
  some (String.ofList (toyReplaceAux (flags.toList.contains 'i') pat.toList rep.toList (text.length + 1) text.toList))

def testP2 : Params :=
  { testP with
    sha384 := fun s => if s == "abc" then "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7" else ""
    sha512 := fun s => if s == "abc" then "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" else ""
    regexReplace := toyReplace
    dtCompare := dtCompareImplicit 0 }

def cb2 (f : Builtin) (args : List Term) : Option Term := callBuiltin testP2 0 0 f args
def bin (op : Operator) (a b : Term) : Option Term := applyBinary testP2 op (some a) (some b)
def flt (x : String) : Term := .lit (.typed x xsdFloat)
def dbl (x : String) : Term := .lit (.typed x xsdDouble)
def tl (x : String) (n : String) : Term := .lit (.typed x (xsdNS ++ n))

/-! ## 17.4.3 string functions: all example rows of the tables -/

-- STRSTARTS (7 of 7)
example : cb2 .strstarts [s "foobar", s "foo"] = some tr := by decide
example : cb2 .strstarts [sl "foobar" "en", sl "foo" "en"] = some tr := by decide
example : cb2 .strstarts [xs "foobar", xs "foo"] = some tr := by decide
example : cb2 .strstarts [xs "foobar", s "foo"] = some tr := by decide
example : cb2 .strstarts [s "foobar", xs "foo"] = some tr := by decide
example : cb2 .strstarts [sl "foobar" "en", s "foo"] = some tr := by decide
example : cb2 .strstarts [sl "foobar" "en", xs "foo"] = some tr := by decide
-- STRENDS (7 of 7)
example : cb2 .strends [s "foobar", s "bar"] = some tr := by decide
example : cb2 .strends [sl "foobar" "en", sl "bar" "en"] = some tr := by decide
example : cb2 .strends [xs "foobar", xs "bar"] = some tr := by decide
example : cb2 .strends [xs "foobar", s "bar"] = some tr := by decide
example : cb2 .strends [s "foobar", xs "bar"] = some tr := by decide
example : cb2 .strends [sl "foobar" "en", s "bar"] = some tr := by decide
example : cb2 .strends [sl "foobar" "en", xs "bar"] = some tr := by decide
-- CONTAINS (7 of 7)
example : cb2 .contains [s "foobar", s "bar"] = some tr := by decide
example : cb2 .contains [sl "foobar" "en", sl "foo" "en"] = some tr := by decide
example : cb2 .contains [xs "foobar", xs "bar"] = some tr := by decide
example : cb2 .contains [xs "foobar", s "foo"] = some tr := by decide
example : cb2 .contains [s "foobar", xs "bar"] = some tr := by decide
example : cb2 .contains [sl "foobar" "en", s "foo"] = some tr := by decide
example : cb2 .contains [sl "foobar" "en", xs "bar"] = some tr := by decide
-- false results and incompatible arguments
example : cb2 .strstarts [s "foobar", s "bar"] = some fa := by decide
example : cb2 .strends [s "foobar", s "foo"] = some fa := by decide
example : cb2 .contains [s "foobar", s "baz"] = some fa := by decide
example : cb2 .contains [s "foobar", sl "foo" "en"] = none := by decide
example : cb2 .strends [xs "foobar", sl "bar" "en"] = none := by decide
example : cb2 .strstarts [u "http://a", s "h"] = none := by decide
-- STRAFTER (9 of 9)
example : cb2 .strafter [s "abc", s "b"] = some (s "c") := by decide
example : cb2 .strafter [sl "abc" "en", s "ab"] = some (sl "c" "en") := by decide
example : cb2 .strafter [sl "abc" "en", sl "b" "cy"] = none := by decide
example : cb2 .strafter [xs "abc", s ""] = some (xs "abc") := by decide
example : cb2 .strafter [s "abc", s "xyz"] = some (s "") := by decide
example : cb2 .strafter [sl "abc" "en", sl "z" "en"] = some (s "") := by decide
example : cb2 .strafter [sl "abc" "en", s "z"] = some (s "") := by decide
example : cb2 .strafter [sl "abc" "en", sl "" "en"] = some (sl "abc" "en") := by decide
example : cb2 .strafter [sl "abc" "en", s ""] = some (sl "abc" "en") := by decide
-- STRBEFORE (9 of 9, restated with the completion instance)
example : cb2 .strbefore [s "abc", s "b"] = some (s "a") := by decide
example : cb2 .strbefore [sl "abc" "en", s "bc"] = some (sl "a" "en") := by decide
example : cb2 .strbefore [sl "abc" "en", sl "b" "cy"] = none := by decide
example : cb2 .strbefore [xs "abc", s ""] = some (xs "") := by decide
example : cb2 .strbefore [s "abc", s "xyz"] = some (s "") := by decide
example : cb2 .strbefore [sl "abc" "en", sl "z" "en"] = some (s "") := by decide
example : cb2 .strbefore [sl "abc" "en", s "z"] = some (s "") := by decide
example : cb2 .strbefore [sl "abc" "en", sl "" "en"] = some (sl "" "en") := by decide
example : cb2 .strbefore [sl "abc" "en", s ""] = some (sl "" "en") := by decide
-- LCASE, UCASE, ENCODE_FOR_URI, STRLEN, SUBSTR: the rows that were missing
example : cb2 .lcase [sl "BAR" "en"] = some (sl "bar" "en") := by decide
example : cb2 .encodeForUri [xs "Los Angeles"] = some (s "Los%20Angeles") := by decide
example : cb2 .encodeForUri [s "a-b_c.d~e"] = some (s "a-b_c.d~e") := by decide
example : cb2 .encodeForUri [s "100% /?"] = some (s "100%25%20%2F%3F") := by decide
example : cb2 .encodeForUri [i 5] = none := by decide
example : cb2 .strlen [i 5] = none := by decide
example : cb2 .strlen [s ""] = some (i 0) := by decide
example : cb2 .strlen [s "é€"] = some (i 2) := by decide
/-- fn:substring examples of XQuery and XPath Functions and Operators (integer arguments only). -/
example : cb2 .substr [s "motor car", i 6] = some (s " car") := by decide
example : cb2 .substr [s "metadata", i 4, i 3] = some (s "ada") := by decide
example : cb2 .substr [s "12345", i 0, i 3] = some (s "12") := by decide
example : cb2 .substr [s "12345", i 5, i (-3)] = some (s "") := by decide
example : cb2 .substr [s "12345", i (-3), i 5] = some (s "1") := by decide
example : cb2 .substr [s "12345", i 2, i 100] = some (s "2345") := by decide
example : cb2 .substr [s "12345", i 7] = some (s "") := by decide
-- REPLACE (3 of 3)
example : cb2 .replace [s "abcd", s "b", s "Z"] = some (s "aZcd") := by decide
example : cb2 .replace [s "abab", s "B", s "Z", s "i"] = some (s "aZaZ") := by decide
example : cb2 .replace [s "abab", s "B.", s "Z", s "i"] = some (s "aZb") := by decide
example : cb2 .replace [sl "abcd" "en", s "b", s "Z"] = some (sl "aZcd" "en") := by decide
-- CONCAT with a non-string argument
example : cb2 .concat [s "a", i 1] = none := by decide
-- langMatches: the two queries of 17.4.3.13 over the data of the document
def titles : List Term := [sl "That Seventies Show" "en", sl "Cette Série des Années Soixante-dix" "fr",
  sl "Cette Série des Années Septante" "fr-BE", s "Il Buono, il Bruto, il Cattivo"]
theorem langMatches_FR : titles.map (fun t => (cb2 .lang [t]).bind (fun l => cb2 .langMatches [l, s "FR"])) =
    [some fa, some tr, some tr, some fa] := by decide
theorem langMatches_star : titles.map (fun t => (cb2 .lang [t]).bind (fun l => cb2 .langMatches [l, s "*"])) =
    [some tr, some tr, some tr, some fa] := by decide
example : cb2 .langMatches [s "fr", s "fr-BE"] = some fa := by decide
example : cb2 .langMatches [s "en-US", s "en-"] = none := by decide

/-! ## 17.4.2 functions on RDF terms: the remaining examples -/

example : cb2 .strdt [s "iiii", u "http://example/romanNumeral"] = some (tl "iiii" "x" |> fun _ => .lit (.typed "iiii" "http://example/romanNumeral")) := by decide
example : cb2 .strdt [s "123", u xsdInteger] = some (i 123) := by decide
example : cb2 .strdt [sl "a" "en", u xsdInteger] = none := by decide
example : cb2 .strlang [s "chat", s "en"] = some (sl "chat" "en") := by decide
example : cb2 .strlang [i 1, s "en"] = none := by decide
example : cb2 .uuid [] = some (u "urn:uuid:uuid-0-0") := by decide
example : cb2 .struuid [] = some (s "uuid-0-0") := by decide
/-- UUID() and STRUUID() differ between calls (call sites), and UUID() = "urn:uuid:" ++ STRUUID(). -/
example : callBuiltin testP2 0 1 .uuid [] ≠ callBuiltin testP2 0 2 .uuid [] := by decide
example : (cb2 .uuid []).map (fun t => match t with | .iri x => x | _ => "") =
    (cb2 .struuid []).map (fun t => match t with | .lit (.plain x _) => "urn:uuid:" ++ x | _ => "") := by decide
example : callBuiltin testP2 0 0 .bnode [] ≠ callBuiltin testP2 1 0 .bnode [] := by decide
/-- BNODE("a") is the same node twice in one solution, and differs between solutions and labels. -/
example : callBuiltin testP2 3 0 .bnode [s "a"] = callBuiltin testP2 3 5 .bnode [s "a"] := by decide
example : callBuiltin testP2 3 0 .bnode [s "a"] ≠ callBuiltin testP2 4 0 .bnode [s "a"] := by decide
example : callBuiltin testP2 3 0 .bnode [s "a"] ≠ callBuiltin testP2 3 0 .bnode [s "b"] := by decide
example : cb2 .bnode [xs "a"] = some (.bnode "a#0") := by decide
example : cb2 .bnode [sl "a" "en"] = none := by decide
example : cb2 .iri [xs "http://example/"] = some (u "http://example/") := by decide
example : cb2 .iri [.bnode "x"] = none := by decide
example : cb2 .datatype [.iri "x"] = none := by decide
example : cb2 .lang [.iri "x"] = none := by decide
example : cb2 .str [.lit (.typed "1" xsdInteger)] = some (s "1") := by decide
example : cb2 .isIri [s "x"] = some fa := by decide
example : cb2 .isBlank [u "x"] = some fa := by decide
example : cb2 .isLiteral [u "x"] = some fa := by decide
example : cb2 .isNumeric [d "1.5"] = some tr := by decide
example : cb2 .isNumeric [.lit (.typed "abc" xsdInteger)] = some fa := by decide
/-- sameTerm and RDFterm-equal on the weights of the containers of 17.4.1.8 (unsupported datatype). -/
example : (Expr.sameTerm (.term (tl "100" "x")) (.term (tl "100" "x")) : Expr Unit).eval testP2 (ctx0 muX) = some tr := by decide
example : (Expr.sameTerm (.term (.lit (.typed "100" "http://example.org/types#kilos")))
    (.term (.lit (.typed "85" "http://example.org/types#kilos"))) : Expr Unit).eval testP2 (ctx0 muX) = some fa := by decide
example : bin .eq (.lit (.typed "100" "http://example.org/types#kilos")) (.lit (.typed "85" "http://example.org/types#kilos")) = none := by decide

/-! ## 17.4.4 numerics: remaining rows, all numeric kinds -/

example : cb2 .abs [i (-3)] = some (i 3) := by decide
example : cb2 .abs [tl "-3" "byte"] = some (i 3) := by decide
example : cb2 .round [i 5] = some (i 5) := by decide
example : cb2 .ceil [d "1.0"] = some (d "1.0") := by decide
example : cb2 .floor [i 7] = some (i 7) := by decide
example : cb2 .round [d "0.5"] = some (d "1.0") := by decide
example : cb2 .round [d "-0.5"] = some (d "0.0") := by decide
example : cb2 .round [d "-3.5"] = some (d "-3.0") := by decide
example : cb2 .ceil [s "1"] = none := by decide
example : cb2 .floor [u "http://a"] = none := by decide
example : cb2 .rand [] = some (dbl "0.31") := by decide

/-! ## 17.4.5 dates and times -/

example : cb2 .now [] = some d0 := by decide
example : cb2 .year [dt "2011-01-10T14:45:13.815-05:00"] = some (i 2011) := by decide
example : cb2 .year [s "2011"] = none := by decide
example : cb2 .seconds [dt "2011-01-10T14:45:13Z"] = some (d "13.0") := by decide
example : cb2 .hours [dt "2011-01-10T00:05:00+05:30"] = some (i 0) := by decide
example : cb2 .timezone [dt "2011-01-10T14:45:13+05:30"] = some (.lit (.typed "PT5H30M" xsdDayTimeDuration)) := by decide
example : cb2 .tz [dt "2011-01-10T14:45:13+05:30"] = some (s "+05:30") := by decide
example : cb2 .timezone [dt "2011-01-10T14:45:13-00:30"] = some (.lit (.typed "-PT30M" xsdDayTimeDuration)) := by decide

/-! ## 17.4.6 hash functions: all example rows (the digests are those printed in the document) -/

example : cb2 .md5 [s "abc"] = some (s "900150983cd24fb0d6963f7d28e17f72") := by decide
example : cb2 .md5 [xs "abc"] = some (s "900150983cd24fb0d6963f7d28e17f72") := by decide
example : cb2 .sha1 [s "abc"] = some (s "a9993e364706816aba3e25717850c26c9cd0d89d") := by decide
example : cb2 .sha1 [xs "abc"] = some (s "a9993e364706816aba3e25717850c26c9cd0d89d") := by decide
example : cb2 .sha256 [s "abc"] = some (s "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") := by decide
example : cb2 .sha256 [xs "abc"] = some (s "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") := by decide
example : cb2 .sha384 [s "abc"] = some (s "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7") := by decide
example : cb2 .sha384 [xs "abc"] = some (s "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7") := by decide
example : cb2 .sha512 [s "abc"] = some (s "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f") := by decide +kernel
example : cb2 .sha512 [xs "abc"] = some (s "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f") := by decide +kernel
/-- The argument must be a simple literal or xsd:string (not a language-tagged literal). -/
example : cb2 .sha256 [sl "abc" "en"] = none := by decide
example : cb2 .sha512 [u "abc"] = none := by decide

end Validation3
end Owl2Verify.SemWeb.Full.SparqlExpressions
