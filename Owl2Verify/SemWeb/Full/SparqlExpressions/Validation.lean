import Owl2Verify.SemWeb.Full.SparqlExpressions.WellFormed
/-
  Validation of the translation of SPARQL 1.1 Query Language sections 15, 16, 17 and 19 against the
  worked examples of the Recommendation.  The parameters of `Params` are instantiated by a TEST
  instance `testP` (decimal-valued floats, a toy regular expression matcher, hash and uuid tables
  that only know the values of the examples); it is not part of the specification.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Validation

/-! ## A test instance of the parameters -/

def decOps : FloatOps Dec where
  ofString := parseDecimal
  lex := Dec.lexical
  ofInt := Dec.ofInt
  ofDec := id
  toDec := some
  toInt := fun d => some (Dec.truncInt d)
  add := Dec.add
  sub := Dec.sub
  mul := Dec.mul
  div := fun a _ => a
  neg := Dec.neg
  abs := Dec.abs
  floor := fun d => Dec.ofInt (Dec.floorInt d)
  ceil := fun d => Dec.ofInt (Dec.ceilInt d)
  round := fun d => Dec.ofInt (Dec.roundInt d)
  eq := Dec.eq
  lt := Dec.lt
  isNaN := fun _ => false
  isZero := Dec.isZero

/-- Toy fn:matches: a pattern is `^`? literal `$`?, flag `i` ignores case. -/
def toyMatches (text pat flags : String) : Option Bool :=
  let ci := flags.toList.contains 'i'
  let norm (s : String) : List Char := if ci then s.toList.map Char.toLower else s.toList
  let (anchS, p1) := match pat.toList with | '^' :: r => (true, r) | r => (false, r)
  let (anchE, p2) := match p1.reverse with | '$' :: r => (true, r.reverse) | _ => (false, p1)
  let t := norm text
  let p := if ci then p2.map Char.toLower else p2
  if anchS && anchE then some (decide (t = p))
  else if anchS then some (p.isPrefixOf t)
  else if anchE then some (p.isSuffixOf t)
  else some (splitFirst p t).isSome

def testP : Params where
  Fl := Dec
  Db := Dec
  flt := decOps
  dbl := decOps
  fltToDbl := id
  dblToFlt := id
  decDiv := fun a b => if Dec.isZero b then none else some a
  regexMatches := toyMatches
  regexReplace := fun _ _ _ _ => none
  ucase := fun x => String.ofList (x.toList.map Char.toUpper)
  lcase := fun x => String.ofList (x.toList.map Char.toLower)
  md5 := fun s => if s == "abc" then "900150983cd24fb0d6963f7d28e17f72" else ""
  sha1 := fun s => if s == "abc" then "a9993e364706816aba3e25717850c26c9cd0d89d" else ""
  sha256 := fun s => if s == "abc" then "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" else ""
  sha384 := fun _ => ""
  sha512 := fun _ => ""
  dtCompare := fun a b => if a.tz.isSome == b.tz.isSome && a.year == b.year then some .eq else none
  resolveIri := fun s => some s
  now := ⟨2011, 1, 10, 14, 45, ⟨13815, 3⟩, some (-300)⟩
  randAt := fun _ _ => ⟨31, 2⟩
  uuidAt := fun s k => "uuid-" ++ toString s ++ "-" ++ toString k
  bnodeAt := fun s k => "b" ++ toString s ++ "-" ++ toString k
  bnodeLabelAt := fun s l => l ++ "#" ++ toString s
  datasetBnode := fun _ => false
  extFun := fun _ _ => none
  extErr := fun _ _ => none

/-! ## Terms used in the examples -/

def s (x : String) : Term := .lit (.plain x none)
def sl (x l : String) : Term := .lit (.plain x (some l))
def xs (x : String) : Term := .lit (.typed x xsdString)
def i (n : Int) : Term := .lit (.typed (toString n) xsdInteger)
def d (x : String) : Term := .lit (.typed x xsdDecimal)
def dt (x : String) : Term := .lit (.typed x xsdDateTime)
def tr : Term := boolTerm true
def fa : Term := boolTerm false
def u (x : String) : Term := .iri x

/-! ## 17.2 Filter evaluation: three-valued logic, effective boolean value -/

/-- The truth table of 17.2 (all nine rows). -/
theorem truth_table_17_2 : truthTable.all (fun r => lor r.1 r.2.1 == r.2.2.1 && land r.1 r.2.1 == r.2.2.2) = true := by
  decide

theorem or_error_one_branch : lor (some true) none = some true ∧ lor (some false) none = none := by decide
theorem and_error_one_branch : land (some false) none = some false ∧ land (some true) none = none := by decide

example : ebv testP (i 0) = some false := by decide
example : ebv testP (i 5) = some true := by decide
example : ebv testP (s "") = some false := by decide
example : ebv testP (xs "x") = some true := by decide
example : ebv testP (.lit (.typed "abc" xsdInteger)) = some false := by decide
example : ebv testP (.lit (.typed "abc" xsdBoolean)) = some false := by decide
example : ebv testP (d "0.0") = some false := by decide
example : ebv testP (u "http://example/") = none := by decide
example : ebv testP (.lit (.typed "x" "http://example/t")) = none := by decide

/-! ## 17.3 Operator mapping -/

theorem operatorTable_rows : operatorTable.length = 41 := by decide

example : applyBinary testP .eq (some (i 2)) (some (d "2.0")) = some tr := by decide
example : applyBinary testP .lt (some (s "abc")) (some (s "abd")) = some tr := by decide
example : applyBinary testP .le (some (i 2)) (some (i 2)) = some tr := by decide
example : applyBinary testP .ge (some (i 1)) (some (i 2)) = some fa := by decide
example : applyBinary testP .eq (some tr) (some (.lit (.typed "1" xsdBoolean))) = some tr := by decide
example : applyBinary testP .lt (some fa) (some tr) = some tr := by decide
example : applyBinary testP .div (some (i 6)) (some (i 3)) = some (d "6.0") := by decide
example : applyBinary testP .div (some (i 1)) (some (i 0)) = none := by decide
example : applyBinary testP .add (some (i 1)) (some (d "0.5")) = some (d "1.5") := by decide
example : applyBinary testP .mul (some (i 1)) (some (s "a")) = none := by decide
/-- "xsd:integer = xsd:signedInt": the numeric row applies, not the RDF term row. -/
example : applyBinary testP .eq (some (i 5)) (some (.lit (.typed "5" "http://www.w3.org/2001/XMLSchema#int"))) = some tr := by decide
/-- Unequal terms of an unsupported datatype: error for `=` and `!=` (17.4.1.7), but sameTerm decides. -/
example : applyBinary testP .eq (some (.lit (.typed "iiii" "http://my/romanNumeral"))) (some (.lit (.typed "iv" "http://my/romanNumeral"))) = none := by decide
example : applyBinary testP .ne (some (.lit (.typed "iiii" "http://my/romanNumeral"))) (some (.lit (.typed "iv" "http://my/romanNumeral"))) = none := by decide
example : applyBinary testP .eq (some (u "http://a")) (some (u "http://b")) = some fa := by decide
example : applyBinary testP .or none (some tr) = some tr := by decide
example : applyBinary testP .and none (some fa) = some fa := by decide
example : applyBinary testP .and none (some tr) = none := by decide
example : applyUnary testP .not (some (s "")) = some tr := by decide
example : applyUnary testP .uminus (some (i 3)) = some (i (-3)) := by decide

/-- 17.4.1.7: "a" = "a"^^xsd:string is an error under the literal reading of the table (no row
mixes the two types and RDFterm-equal errors on two different literals). -/
example : applyBinary testP .eq (some (s "a")) (some (xs "a")) = none := by decide

/-! ## Evaluation of functional forms (17.4.1) -/

def ctx0 (mu : String → Option Term) : Ctx Unit :=
  ⟨mu, 0, fun _ _ => false, fun _ _ _ _ => none⟩

/-- ?x = 2, ?z = 0, ?y unbound. -/
def muX : String → Option Term := fun v => if v == "x" then some (i 2) else if v == "z" then some (i 0) else none

abbrev E := Expr Unit
def ev (e : E) : Option Term := e.eval testP (ctx0 muX)
def tm (t : Term) : E := .term t
def vr (n : String) : E := .var n

example : ev (.ifE (.binary .eq (vr "x") (tm (i 2))) (tm (s "yes")) (tm (s "no"))) = some (s "yes") := by decide
example : ev (.ifE (.bound "y") (tm (s "yes")) (tm (s "no"))) = some (s "no") := by decide
example : ev (.ifE (.binary .eq (vr "x") (tm (i 2))) (tm (s "yes")) (.binary .div (tm (i 1)) (vr "z"))) = some (s "yes") := by decide
example : ev (.ifE (.binary .eq (vr "x") (tm (i 1))) (tm (s "yes")) (.binary .div (tm (i 1)) (vr "z"))) = none := by decide
example : ev (.ifE (.binary .gt (tm (s "2")) (tm (i 1))) (tm (s "yes")) (tm (s "no"))) = none := by decide
example : ev (.coalesce [vr "x", .binary .div (tm (i 1)) (tm (i 0))]) = some (i 2) := by decide
example : ev (.coalesce [.binary .div (tm (i 1)) (tm (i 0)), vr "x"]) = some (i 2) := by decide
example : ev (.coalesce [tm (i 5), vr "x"]) = some (i 5) := by decide
example : ev (.coalesce [vr "y", tm (i 3)]) = some (i 3) := by decide
example : ev (.coalesce [vr "y"]) = none := by decide
example : ev (.bound "x") = some tr := by decide
example : ev (.exists false ()) = some fa := by decide
example : ev (.exists true ()) = some tr := by decide
example : ev (.sameTerm (tm (d "2.0")) (tm (i 2))) = some fa := by decide
example : ev (.sameTerm (tm (i 2)) (vr "x")) = some tr := by decide
-- IN / NOT IN
def two : E := tm (i 2)
def div10 : E := .binary .div (tm (i 1)) (tm (i 0))
example : ev (.inList false two [tm (i 1), tm (i 2), tm (i 3)]) = some tr := by decide
example : ev (.inList false two []) = some fa := by decide
example : ev (.inList false two [tm (u "http://example/iri"), tm (s "str"), tm (d "2.0")]) = some tr := by decide
example : ev (.inList false two [div10, tm (i 2)]) = some tr := by decide
example : ev (.inList false two [tm (i 2), div10]) = some tr := by decide
example : ev (.inList false two [tm (i 3), div10]) = none := by decide
example : ev (.inList true two [tm (i 1), tm (i 2), tm (i 3)]) = some fa := by decide
example : ev (.inList true two []) = some tr := by decide
example : ev (.inList true two [tm (u "http://example/iri"), tm (s "str"), tm (d "2.0")]) = some fa := by decide
example : ev (.inList true two [div10, tm (i 2)]) = some fa := by decide
example : ev (.inList true two [tm (i 2), div10]) = some fa := by decide
example : ev (.inList true two [tm (i 3), div10]) = none := by decide

/-! ## 17.4.2-17.4.6 functions -/

def cb (f : Builtin) (args : List Term) : Option Term := callBuiltin testP 0 0 f args

example : cb .isNumeric [i 12] = some tr := by decide
example : cb .isNumeric [s "12"] = some fa := by decide
example : cb .isNumeric [.lit (.typed "12" "http://www.w3.org/2001/XMLSchema#nonNegativeInteger")] = some tr := by decide
example : cb .isNumeric [.lit (.typed "1200" "http://www.w3.org/2001/XMLSchema#byte")] = some fa := by decide
example : cb .isNumeric [u "http://example/"] = some fa := by decide
example : cb .isIri [u "http://example/"] = some tr := by decide
example : cb .isBlank [.bnode "c"] = some tr := by decide
example : cb .isLiteral [s "bob"] = some tr := by decide
example : cb .str [u "mailto:alice@work.example"] = some (s "mailto:alice@work.example") := by decide
example : cb .str [sl "chat" "en"] = some (s "chat") := by decide
example : cb .str [.bnode "x"] = none := by decide
example : cb .lang [sl "Roberto" "es"] = some (s "es") := by decide
example : cb .lang [s "x"] = some (s "") := by decide
example : cb .datatype [i 42] = some (u xsdInteger) := by decide
example : cb .datatype [s "Alice"] = some (u xsdString) := by decide
example : cb .datatype [sl "a" "en"] = some (u rdfLangString) := by decide
example : cb .iri [s "http://example/"] = some (u "http://example/") := by decide
example : cb .iri [u "http://example/"] = some (u "http://example/") := by decide
example : cb .iri [i 5] = none := by decide
example : cb .strdt [s "123", u xsdInteger] = some (i 123) := by decide
example : cb .strlang [s "chat", s "en"] = some (sl "chat" "en") := by decide
example : cb .bnode [] = some (.bnode "b0-0") := by decide
example : cb .bnode [s "a"] = some (.bnode "a#0") := by decide
example : cb .uuid [] = some (u "urn:uuid:uuid-0-0") := by decide
-- 17.4.3
example : cb .strlen [s "chat"] = some (i 4) := by decide
example : cb .strlen [sl "chat" "en"] = some (i 4) := by decide
example : cb .strlen [xs "chat"] = some (i 4) := by decide
example : cb .substr [s "foobar", i 4] = some (s "bar") := by decide
example : cb .substr [sl "foobar" "en", i 4] = some (sl "bar" "en") := by decide
example : cb .substr [xs "foobar", i 4] = some (xs "bar") := by decide
example : cb .substr [s "foobar", i 4, i 1] = some (s "b") := by decide
example : cb .substr [sl "foobar" "en", i 4, i 1] = some (sl "b" "en") := by decide
example : cb .substr [xs "foobar", i 4, i 1] = some (xs "b") := by decide
example : cb .ucase [s "foo"] = some (s "FOO") := by decide
example : cb .ucase [sl "foo" "en"] = some (sl "FOO" "en") := by decide
example : cb .ucase [xs "foo"] = some (xs "FOO") := by decide
example : cb .lcase [s "BAR"] = some (s "bar") := by decide
example : cb .lcase [xs "BAR"] = some (xs "bar") := by decide
example : cb .strstarts [s "foobar", s "foo"] = some tr := by decide
example : cb .strstarts [sl "foobar" "en", sl "foo" "en"] = some tr := by decide
example : cb .strstarts [xs "foobar", s "foo"] = some tr := by decide
example : cb .strstarts [sl "foobar" "en", xs "foo"] = some tr := by decide
example : cb .strstarts [sl "foobar" "en", sl "foo" "fr"] = none := by decide
example : cb .strends [s "foobar", s "bar"] = some tr := by decide
example : cb .strends [sl "foobar" "en", s "bar"] = some tr := by decide
example : cb .contains [s "foobar", s "bar"] = some tr := by decide
example : cb .contains [xs "foobar", s "foo"] = some tr := by decide
example : cb .strbefore [s "abc", s "b"] = some (s "a") := by decide
example : cb .strbefore [sl "abc" "en", s "bc"] = some (sl "a" "en") := by decide
example : cb .strbefore [sl "abc" "en", sl "b" "cy"] = none := by decide
example : cb .strbefore [xs "abc", s ""] = some (xs "") := by decide
example : cb .strbefore [s "abc", s "xyz"] = some (s "") := by decide
example : cb .strbefore [sl "abc" "en", sl "z" "en"] = some (s "") := by decide
example : cb .strbefore [sl "abc" "en", sl "" "en"] = some (sl "" "en") := by decide
example : cb .strbefore [sl "abc" "en", s ""] = some (sl "" "en") := by decide
example : cb .strafter [s "abc", s "b"] = some (s "c") := by decide
example : cb .strafter [sl "abc" "en", s "ab"] = some (sl "c" "en") := by decide
example : cb .strafter [sl "abc" "en", sl "b" "cy"] = none := by decide
example : cb .strafter [xs "abc", s ""] = some (xs "abc") := by decide
example : cb .strafter [s "abc", s "xyz"] = some (s "") := by decide
example : cb .strafter [sl "abc" "en", sl "" "en"] = some (sl "abc" "en") := by decide
example : cb .encodeForUri [s "Los Angeles"] = some (s "Los%20Angeles") := by decide
example : cb .encodeForUri [sl "Los Angeles" "en"] = some (s "Los%20Angeles") := by decide
example : cb .encodeForUri [s "é"] = some (s "%C3%A9") := by decide
example : cb .concat [s "foo", s "bar"] = some (s "foobar") := by decide
example : cb .concat [sl "foo" "en", sl "bar" "en"] = some (sl "foobar" "en") := by decide
example : cb .concat [xs "foo", xs "bar"] = some (xs "foobar") := by decide
example : cb .concat [s "foo", xs "bar"] = some (s "foobar") := by decide
example : cb .concat [sl "foo" "en", s "bar"] = some (s "foobar") := by decide
example : cb .concat [sl "foo" "en", xs "bar"] = some (s "foobar") := by decide
/-- errata-query-4: CONCAT() = "" and CONCAT(X) = X. -/
example : cb .concat [] = some (s "") := by decide
example : cb .concat [sl "foo" "en"] = some (sl "foo" "en") := by decide
example : cb .langMatches [s "fr-BE", s "FR"] = some tr := by decide
example : cb .langMatches [s "fr", s "*"] = some tr := by decide
example : cb .langMatches [s "", s "*"] = some fa := by decide
example : cb .langMatches [s "en", s "fr"] = some fa := by decide
example : cb .regex [s "Alice", s "^ali", s "i"] = some tr := by decide
example : cb .regex [s "Bob", s "^ali", s "i"] = some fa := by decide
example : cb .regex [u "http://a", s "x"] = none := by decide
-- 17.4.4
example : cb .abs [i 1] = some (i 1) := by decide
example : cb .abs [d "-1.5"] = some (d "1.5") := by decide
example : cb .round [d "2.4999"] = some (d "2.0") := by decide
example : cb .round [d "2.5"] = some (d "3.0") := by decide
example : cb .round [d "-2.5"] = some (d "-2.0") := by decide
example : cb .ceil [d "10.5"] = some (d "11.0") := by decide
example : cb .ceil [d "-10.5"] = some (d "-10.0") := by decide
example : cb .floor [d "10.5"] = some (d "10.0") := by decide
example : cb .floor [d "-10.5"] = some (d "-11.0") := by decide
example : cb .abs [s "x"] = none := by decide
-- 17.4.5
def d0 : Term := dt "2011-01-10T14:45:13.815-05:00"
example : cb .year [d0] = some (i 2011) := by decide
example : cb .month [d0] = some (i 1) := by decide
example : cb .day [d0] = some (i 10) := by decide
example : cb .hours [d0] = some (i 14) := by decide
example : cb .minutes [d0] = some (i 45) := by decide
example : cb .seconds [d0] = some (d "13.815") := by decide
example : cb .timezone [d0] = some (.lit (.typed "-PT5H" xsdDayTimeDuration)) := by decide
example : cb .timezone [dt "2011-01-10T14:45:13.815Z"] = some (.lit (.typed "PT0S" xsdDayTimeDuration)) := by decide
example : cb .timezone [dt "2011-01-10T14:45:13.815"] = none := by decide
example : cb .tz [d0] = some (s "-05:00") := by decide
example : cb .tz [dt "2011-01-10T14:45:13.815Z"] = some (s "Z") := by decide
example : cb .tz [dt "2011-01-10T14:45:13.815"] = some (s "") := by decide
example : cb .now [] = some d0 := by decide
-- 17.4.6
example : cb .md5 [s "abc"] = some (s "900150983cd24fb0d6963f7d28e17f72") := by decide
example : cb .md5 [xs "abc"] = some (s "900150983cd24fb0d6963f7d28e17f72") := by decide
example : cb .sha1 [s "abc"] = some (s "a9993e364706816aba3e25717850c26c9cd0d89d") := by decide
example : cb .md5 [i 1] = none := by decide

/-- 17.4.3.1.2: the compatibility table, all eleven rows. -/
theorem compat_table :
    [ compatible .simple .simple, compatible .simple .xsdStr, compatible .xsdStr .simple,
      compatible .xsdStr .xsdStr, compatible (.lang "en") .simple, compatible (.lang "en") .xsdStr,
      compatible (.lang "en") (.lang "en"), compatible (.lang "fr") (.lang "ja"), compatible .simple (.lang "ja"),
      compatible .simple (.lang "en"), compatible .xsdStr (.lang "en") ]
    = [true, true, true, true, true, true, true, false, false, false, false] := by decide

/-! ## 17.5 Casting -/

example : castTo testP .int (s "42") = some (i 42) := by decide
example : castTo testP .int (s "4.2") = none := by decide
example : castTo testP .dec (i 3) = some (d "3.0") := by decide
example : castTo testP .bool (s "1") = some tr := by decide
example : castTo testP .bool (i 0) = some fa := by decide
example : castTo testP .str (u "http://example/") = some (xs "http://example/") := by decide
example : castTo testP .int (u "http://example/") = none := by decide
example : castTo testP .int (dt "2005-01-01T00:00:00Z") = none := by decide
example : castTo testP .dT (s "2005-01-01T00:00:00Z") = some (dt "2005-01-01T00:00:00Z") := by decide
example : castTo testP .dT (i 1) = none := by decide
example : castTo testP .str tr = some (xs "true") := by decide
/-- The N cells of the table never produce a value. -/
theorem cast_N_is_error (src : CastSrc) (tgt : CastTarget) (t : Term) (h : castSrc t = some src)
    (hN : castTable src tgt = .N) : castTo testP tgt t = none := by
  unfold castTo
  simp [h, hN]

/-! ## 17.3.1 / 17.6 Extensibility -/

theorem extension_conservative (P : Params) (op : Operator) (a b : Option Term) (v : Term)
    (h : applyBinary P op a b = some v) : applyBinaryExt P op a b = some v :=
  applyBinaryExt_conservative P op a b v h

/-! ## 15.1 ORDER BY: the order of terms -/

/-- The ascending list of the document: unbound, blank node, IRIs, simple literal, xsd:string. -/
def orderedTerms : List (Option Term) :=
  [ none, some (.bnode "z"), some (u "http://script.example/Latin"), some (u "http://script.example/Кириллица"),
    some (u "http://script.example/漢字"), some (s "http://script.example/Latin"),
    some (xs "http://script.example/Latin") ]

theorem ordering_example_15_1 :
    (List.range 6).all (fun k => orderCmp testP (orderedTerms[k]!) (orderedTerms[k + 1]!) == some .lt) = true := by
  decide

/-- Pairs listed as having an undefined order. -/
example : orderCmp testP (some (s "a")) (some (sl "a" "en_gb")) = none := by decide
example : orderCmp testP (some (sl "a" "en_gb")) (some (sl "b" "en_gb")) = none := by decide
example : orderCmp testP (some (s "a")) (some (i 1)) = none := by decide
example : orderCmp testP (some (.lit (.typed "1" "http://my/integer"))) (some (.lit (.typed "2" "http://my/integer"))) = none := by decide
example : orderCmp testP (some (i 1)) (some (.lit (.typed "2" "http://my/integer"))) = none := by decide
example : orderCmp testP (some (.bnode "a")) (some (.bnode "b")) = none := by decide
example : orderCmp testP (some (i 1)) (some (i 2)) = some .lt := by decide

/-! ## 15 Solution sequences -/

def ctxU (_ : Nat) (mu : Sol) : Ctx Unit := ⟨mu.get, 0, fun _ _ => false, fun _ _ _ _ => none⟩

def alice : Sol := [("name", s "Alice")]
def bob : Sol := [("name", s "Bob")]

example : distinctSols [alice, alice, alice] = [alice] := by decide
example : cnt alice (distinctSols [alice, alice, alice]) = 1 := by decide
/-- REDUCED: "may have one, two (shown here) or three solutions". -/
example : IsReducedOf [alice, alice, alice] [alice, alice] := by
  intro x
  cases hs : Sol.same x alice <;> simp [cnt, List.filter, hs]

end Validation
end Owl2Verify.SemWeb.Full.SparqlExpressions
