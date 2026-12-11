import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation3
/-
  Validation, part 4 (completion pass): one check per row of the operator table of 17.3 (all 41
  rows), numeric type promotion and subtype substitution, effective boolean value, the casting table
  of 17.5 cell by cell (all 63 cells, each with a value where the cell allows one), operator
  extensibility (17.3.1, 17.6) and the xsd:dateTime order including the examples of XQuery and
  XPath Functions and Operators.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Validation4
open Validation Validation3

/-- Decimal division to 20 fractional digits (precision is implementation-defined in F&O: TEST). -/
def decDivTest (a b : Dec) : Option Dec :=
  if Dec.isZero b then none
  else some ⟨Int.tdiv (a.mant * Dec.pow10 b.scale * Dec.pow10 20) (b.mant * Dec.pow10 a.scale), 20⟩

/-- The toy float operations of `testP` divide by returning the dividend; here division is real
(20 fractional digits; the zero divisor gives the dividend, as IEEE infinities are not modelled). -/
def decOps3 : FloatOps Dec := { decOps with div := fun a b => (decDivTest a b).getD a }

def testP3 : Params :=
  { testP2 with flt := decOps3, dbl := decOps3, decDiv := decDivTest, dtCompare := dtCompareImplicit (-300) }

def b3 (op : Operator) (a b : Term) : Option Term := applyBinary testP3 op (some a) (some b)

/-- Short rendering of a term for table comparisons: lexical form and local datatype name. -/
def summ : Option Term → String
  | none => "ERR"
  | some (.lit (.typed l dt)) => l ++ "^^" ++ (xsdLocal dt).getD dt
  | some (.lit (.plain l _)) => "\"" ++ l ++ "\""
  | some (.iri x) => "<" ++ x ++ ">"
  | some (.bnode x) => "_:" ++ x

/-! ## 17.3: every row of the operator table -/

/-- For one operand type: the results of `= != < > <= >=` on two pairs of operands (an unequal ordered
pair and an equal pair). -/
def sixRows (a b : Term) (e1 : List Bool) (c : Term) (e2 : List Bool) : List (Operator × Term × Term × Bool) :=
  let ops := [Operator.eq, .ne, .lt, .gt, .le, .ge]
  (List.zip ops e1).map (fun p => (p.1, a, b, p.2)) ++ (List.zip ops e2).map (fun p => (p.1, c, c, p.2))

def tfFirst : List Bool := [false, true, true, false, true, false]   -- a op b for a < b
def tfSame : List Bool := [true, false, false, false, true, true]    -- c op c

/-- Rows 6 to 35: numeric, simple literal, xsd:string, xsd:boolean, xsd:dateTime. -/
def comparisonChecks : List (Operator × Term × Term × Bool) :=
  sixRows (i 2) (d "3.0") tfFirst (d "2.0") tfSame ++
  sixRows (s "a") (s "b") tfFirst (s "b") tfSame ++
  sixRows (xs "a") (xs "b") tfFirst (xs "b") tfSame ++
  sixRows fa tr tfFirst tr tfSame ++
  sixRows (dt "2005-01-01T00:00:00Z") (dt "2005-01-01T00:00:01Z") tfFirst (dt "2004-12-31T19:00:00-05:00") tfSame

theorem comparison_rows : comparisonChecks.all (fun c => b3 c.1 c.2.1 c.2.2.1 == some (boolTerm c.2.2.2)) = true := by
  decide +kernel

theorem comparison_rows_count : comparisonChecks.length = 60 := by decide

/-- Rows 36 to 39: `*`, `/`, `+`, `-` and the promotion of the result type. -/
example : summ (b3 .mul (i 2) (i 3)) = "6^^integer" := by decide
example : summ (b3 .div (i 6) (i 3)) = "2.0^^decimal" := by decide
example : summ (b3 .div (i 1) (i 4)) = "0.25^^decimal" := by decide
example : summ (b3 .div (i 1) (i 0)) = "ERR" := by decide
example : summ (b3 .div (d "7.5") (d "2.5")) = "3.0^^decimal" := by decide
example : summ (b3 .add (i 2) (i 3)) = "5^^integer" := by decide
example : summ (b3 .sub (i 2) (i 3)) = "-1^^integer" := by decide
/-- Type promotion (XPath): integer < decimal < float < double. -/
example : summ (b3 .add (i 1) (d "0.5")) = "1.5^^decimal" := by decide
example : summ (b3 .add (i 1) (flt "0.5")) = "1.5^^float" := by decide
example : summ (b3 .add (i 1) (dbl "0.5")) = "1.5^^double" := by decide
example : summ (b3 .add (d "1.5") (flt "0.5")) = "2.0^^float" := by decide
example : summ (b3 .add (d "1.5") (dbl "0.5")) = "2.0^^double" := by decide
example : summ (b3 .add (flt "1.5") (dbl "0.5")) = "2.0^^double" := by decide
example : summ (b3 .mul (flt "1.5") (flt "2")) = "3.0^^float" := by decide
example : summ (b3 .div (i 3) (flt "2")) = "1.5^^float" := by decide
/-- Subtype substitution: the derived integer types are accepted where xsd:integer is and the result is
xsd:integer. -/
example : summ (b3 .add (tl "1" "byte") (tl "2" "short")) = "3^^integer" := by decide
example : summ (b3 .mul (tl "3" "unsignedLong") (tl "4" "negativeInteger")) = "ERR" := by decide
example : summ (b3 .mul (tl "3" "unsignedLong") (tl "-4" "negativeInteger")) = "-12^^integer" := by decide
example : summ (b3 .sub (tl "7" "positiveInteger") (d "0.5")) = "6.5^^decimal" := by decide
example : summ (b3 .eq (tl "5" "nonNegativeInteger") (flt "5.0")) = "true^^boolean" := by decide
example : summ (b3 .lt (tl "-1" "nonPositiveInteger") (tl "0" "unsignedInt")) = "true^^boolean" := by decide
/-- A value outside the value space of the derived type is not a numeric operand. -/
example : summ (b3 .add (tl "200" "byte") (i 1)) = "ERR" := by decide
example : summ (b3 .add (tl "abc" "int") (i 1)) = "ERR" := by decide
/-- Wrong-typed operands give a type error. -/
example : summ (b3 .add (s "1") (i 1)) = "ERR" := by decide
example : summ (b3 .lt (s "a") (i 1)) = "ERR" := by decide
example : summ (b3 .lt (u "http://a") (u "http://b")) = "ERR" := by decide
example : summ (b3 .gt (xs "a") (s "b")) = "ERR" := by decide

/-- Rows 40 and 41: RDFterm-equal for all other pairs. -/
example : b3 .eq (u "http://a") (u "http://a") = some tr := by decide
example : b3 .eq (u "http://a") (u "http://b") = some fa := by decide
example : b3 .ne (u "http://a") (u "http://b") = some tr := by decide
example : b3 .eq (.bnode "x") (.bnode "x") = some tr := by decide
example : b3 .eq (.bnode "x") (.bnode "y") = some fa := by decide
example : b3 .eq (u "http://a") (s "a") = some fa := by decide
example : b3 .ne (u "http://a") (s "a") = some tr := by decide
example : b3 .eq (sl "a" "en") (sl "a" "en") = some tr := by decide
example : b3 .eq (sl "a" "en") (sl "b" "en") = none := by decide
example : b3 .ne (sl "a" "en") (sl "b" "en") = none := by decide
example : b3 .eq (s "a") (sl "a" "en") = none := by decide
/-- The most specific row wins: numeric equal, not RDFterm-equal, for `2 = 2.0`. -/
example : b3 .eq (i 2) (d "2.0") = some tr := by decide
/-- Unary operators, rows 1 to 3. -/
example : summ (applyUnary testP3 .not (some tr)) = "false^^boolean" := by decide
example : summ (applyUnary testP3 .not (some (i 0))) = "true^^boolean" := by decide
example : summ (applyUnary testP3 .not (some (u "http://a"))) = "ERR" := by decide
example : summ (applyUnary testP3 .not none) = "ERR" := by decide
example : summ (applyUnary testP3 .uplus (some (d "-1.5"))) = "-1.5^^decimal" := by decide
example : summ (applyUnary testP3 .uminus (some (d "1.5"))) = "-1.5^^decimal" := by decide
example : summ (applyUnary testP3 .uminus (some (flt "2.5"))) = "-2.5^^float" := by decide
example : summ (applyUnary testP3 .uminus (some (s "x"))) = "ERR" := by decide
/-- Rows 4 and 5 (`||`, `&&`) take the effective boolean value of their operands. -/
example : summ (b3 .or (i 0) (s "x")) = "true^^boolean" := by decide
example : summ (b3 .and (i 0) (s "x")) = "false^^boolean" := by decide
example : summ (b3 .or (u "http://a") (s "")) = "ERR" := by decide
example : summ (b3 .and (u "http://a") (s "")) = "false^^boolean" := by decide

/-! ## 17.2.2 effective boolean value -/

example : ebv testP3 (.lit (.typed "1" xsdBoolean)) = some true := by decide
example : ebv testP3 (.lit (.typed "0" xsdBoolean)) = some false := by decide
example : ebv testP3 (.lit (.typed "false" xsdBoolean)) = some false := by decide
example : ebv testP3 (.lit (.typed "True" xsdBoolean)) = some false := by decide
example : ebv testP3 (sl "x" "en") = some true := by decide
example : ebv testP3 (sl "" "en") = some false := by decide
example : ebv testP3 (xs "") = some false := by decide
example : ebv testP3 (tl "0" "byte") = some false := by decide
example : ebv testP3 (tl "5" "unsignedByte") = some true := by decide
example : ebv testP3 (tl "300" "byte") = some false := by decide
example : ebv testP3 (flt "0.0") = some false := by decide
example : ebv testP3 (dbl "1.5") = some true := by decide
example : ebv testP3 (dbl "abc") = some false := by decide
example : ebv testP3 (d "0.000") = some false := by decide
example : ebv testP3 (dt "2005-01-01T00:00:00Z") = none := by decide
example : ebv testP3 (.bnode "x") = none := by decide

/-! ## 17.5 the casting table, all 63 cells -/

def castSources : List (String × Term) :=
  [ ("str", xs "3"), ("flt", flt "2.5"), ("dbl", dbl "2.5"), ("dec", d "2.5"), ("int", i 3),
    ("dT", dt "2005-01-01T00:00:00Z"), ("bool", tr), ("iri", u "http://e/x"), ("ltrl", s "3") ]
def castTargets : List (String × CastTarget) :=
  [ ("str", .str), ("flt", .flt), ("dbl", .dbl), ("dec", .dec), ("int", .int), ("dT", .dT), ("bool", .bool) ]

/-- For each source type, the result of casting a valid value to each target (columns str flt dbl dec
int dT bool): a value in every Y cell, an error in every N cell, and for the M cells the result of
a value that is valid for the target. -/
def castExpected : List (List String) :=
  [ ["3^^string", "3.0^^float", "3.0^^double", "3.0^^decimal", "3^^integer", "ERR", "ERR"],
    ["2.5^^string", "2.5^^float", "2.5^^double", "2.5^^decimal", "2^^integer", "ERR", "true^^boolean"],
    ["2.5^^string", "2.5^^float", "2.5^^double", "2.5^^decimal", "2^^integer", "ERR", "true^^boolean"],
    ["2.5^^string", "2.5^^float", "2.5^^double", "2.5^^decimal", "2^^integer", "ERR", "true^^boolean"],
    ["3^^string", "3.0^^float", "3.0^^double", "3.0^^decimal", "3^^integer", "ERR", "true^^boolean"],
    ["2005-01-01T00:00:00Z^^string", "ERR", "ERR", "ERR", "ERR", "2005-01-01T00:00:00Z^^dateTime", "ERR"],
    ["true^^string", "1.0^^float", "1.0^^double", "1.0^^decimal", "1^^integer", "ERR", "true^^boolean"],
    ["http://e/x^^string", "ERR", "ERR", "ERR", "ERR", "ERR", "ERR"],
    ["3^^string", "3.0^^float", "3.0^^double", "3.0^^decimal", "3^^integer", "ERR", "ERR"] ]

theorem cast_table_values :
    castSources.map (fun p => castTargets.map (fun q => summ (castTo testP3 q.2 p.2))) = castExpected := by
  decide +kernel

/-- Every N cell is an error and every Y cell has a value (for the sample source value). -/
theorem cast_N_and_Y_cells :
    (castSources.zip [CastSrc.str, .flt, .dbl, .dec, .int, .dT, .bool, .iri, .ltrl]).all (fun p =>
      castTargets.all (fun q =>
        match castTable p.2 q.2 with
        | .N => (castTo testP3 q.2 p.1.2).isNone
        | .Y => (castTo testP3 q.2 p.1.2).isSome
        | .M => true)) = true := by
  decide +kernel

/-- The M cells depend on the lexical value: a value that is not in the lexical space of the target
is an error (for a string or a simple literal source). -/
def castBadSources : List Term := [xs "abc", s "abc", xs "2005-13-01T00:00:00Z", s "tru"]
theorem cast_M_invalid :
    castBadSources.all (fun t =>
      [CastTarget.flt, .dbl, .dec, .int, .dT, .bool].all (fun g => (castTo testP3 g t).isNone)) = true := by
  decide +kernel
/-- ... and a valid value gives a value: lexical forms of the target types, from a string. -/
example : summ (castTo testP3 .int (xs "+007")) = "7^^integer" := by decide
example : summ (castTo testP3 .dec (s ".5")) = "0.5^^decimal" := by decide
example : summ (castTo testP3 .bool (s "false")) = "false^^boolean" := by decide
example : summ (castTo testP3 .bool (xs "0")) = "false^^boolean" := by decide
example : summ (castTo testP3 .dT (s "2011-01-10T14:45:13.815-05:00")) = "2011-01-10T14:45:13.815-05:00^^dateTime" := by decide
example : summ (castTo testP3 .str (u "http://e/x")) = "http://e/x^^string" := by decide
/-- A simple literal is cast as the xsd:string with the same lexical form; a language-tagged literal
and a blank node are no cast source at all. -/
example : summ (castTo testP3 .int (sl "3" "en")) = "ERR" := by decide
example : summ (castTo testP3 .str (.bnode "b")) = "ERR" := by decide
/-- A source of a type outside the table is an error (no row). -/
example : summ (castTo testP3 .str (.lit (.typed "x" "http://my/t"))) = "ERR" := by decide
/-- The constructor functions are invoked by IRI: xsd:integer("42") etc. -/
example : (Expr.ext xsdInteger [Expr.term (s "42")] : Expr Unit).eval testP3 (ctx0 muX) = some (i 42) := by decide
example : (Expr.ext xsdDateTime [Expr.term (s "2005-01-01T00:00:00Z")] : Expr Unit).eval testP3 (ctx0 muX)
    = some (dt "2005-01-01T00:00:00Z") := by decide
example : (Expr.ext xsdString [Expr.term (u "http://e/")] : Expr Unit).eval testP3 (ctx0 muX) = some (xs "http://e/") := by decide

/-! ## 17.3.1 and 17.6 operator and function extensibility -/

/-- An extension: `=` on two values of the unsupported datatype my:romanNumeral compares the lexical
forms with a fixed table of equivalent numerals; and an extension function. -/
def romanValue : String → Option Nat
  | "iiii" => some 4 | "iv" => some 4 | "v" => some 5 | _ => none

def testPx : Params :=
  { testP3 with
    extErr := fun n args =>
      match n, args with
      | "=", [.lit (.typed a "http://my/romanNumeral"), .lit (.typed b "http://my/romanNumeral")] =>
          match romanValue a, romanValue b with
          | some x, some y => some (boolTerm (x == y))
          | _, _ => none
      | _, _ => none
    extFun := fun n args =>
      match n, args with
      | "http://my/double", [t] => (asNum testP3 t).bind (fun v => (NumVal.arith testP3 .mul v (.int 2)).map (NumVal.toTerm testP3))
      | _, _ => none }

def rn (x : String) : Term := .lit (.typed x "http://my/romanNumeral")

/-- Without the extension the comparison of the document ("iiii" = "iv") is a type error; with it
the extension supplies the result. -/
example : applyBinary testP3 .eq (some (rn "iiii")) (some (rn "iv")) = none := by decide
example : applyBinaryExt testP3 .eq (some (rn "iiii")) (some (rn "iv")) = none := by decide
example : applyBinaryExt testPx .eq (some (rn "iiii")) (some (rn "iv")) = some tr := by decide
example : applyBinaryExt testPx .eq (some (rn "iiii")) (some (rn "v")) = some fa := by decide
/-- Non-error results are not replaced ("no additional operator may yield a result that replaces any
result other than a type error"), and errors in the operands are not repaired. -/
example : applyBinaryExt testPx .eq (some (i 2)) (some (d "2.0")) = some tr := by decide
example : applyBinaryExt testPx .eq (some (rn "iiii")) none = none := by decide
example : applyBinaryExt testPx .eq (some (s "a")) (some (s "a")) = some tr := by decide
/-- Extension functions named by an IRI, and the constructor functions among them. -/
example : (Expr.ext "http://my/double" [Expr.term (i 21)] : Expr Unit).eval testPx (ctx0 muX) = some (i 42) := by decide
example : (Expr.ext "http://my/double" [Expr.term (s "x")] : Expr Unit).eval testPx (ctx0 muX) = none := by decide
example : (Expr.ext "http://my/unknown" [Expr.term (i 1)] : Expr Unit).eval testPx (ctx0 muX) = none := by decide
/-- 17.6: any error case is an extension point; a function the document leaves as an error may be
given a value by `extErr` (here a hypothetical STRLEN of an IRI) but never changes a value. -/
def testPy : Params := { testP3 with extErr := fun n args => if n == "STRLEN" then (match args with | [.iri x] => some (i x.length) | _ => none) else none }
example : withExt testPy "STRLEN" [u "http://a"] (callBuiltin testPy 0 0 .strlen [u "http://a"]) = some (i 8) := by decide
example : withExt testPy "STRLEN" [s "abc"] (callBuiltin testPy 0 0 .strlen [s "abc"]) = some (i 3) := by decide

/-! ## xsd:dateTime order (17.3, F&O op:dateTime-equal and -less-than) -/

def dtEq (tz : Int) (a b : String) : Option Bool :=
  match parseDateTime a, parseDateTime b with
  | some x, some y => (dtCompareImplicit tz x y).map (· == .eq)
  | _, _ => none
def dtLt (tz : Int) (a b : String) : Option Bool :=
  match parseDateTime a, parseDateTime b with
  | some x, some y => (dtCompareImplicit tz x y).map (· == .lt)
  | _, _ => none

/-- The examples of op:dateTime-equal in F&O (implicit timezone -05:00). -/
theorem fo_dateTime_equal :
    [ dtEq (-300) "2002-04-02T12:00:00-01:00" "2002-04-02T17:00:00+04:00",
      dtEq (-300) "2002-04-02T12:00:00" "2002-04-02T23:00:00+06:00",
      dtEq (-300) "2002-04-02T12:00:00" "2002-04-02T17:00:00",
      dtEq (-300) "2002-04-02T12:00:00" "2002-04-02T12:00:00",
      dtEq (-300) "2002-04-02T23:00:00-04:00" "2002-04-03T02:00:00-01:00",
      dtEq (-300) "1999-12-31T24:00:00" "2000-01-01T00:00:00",
      dtEq (-300) "2005-04-04T24:00:00" "2005-04-04T00:00:00" ]
    = [some true, some true, some false, some true, some true, some true, some false] := by
  decide +kernel

/-- The example of 17.3 ("equivalent values"): 2004-12-31T19:00:00-05:00 is 2005-01-01T00:00:00Z. -/
example : dtEq 0 "2004-12-31T19:00:00-05:00" "2005-01-01T00:00:00Z" = some true := by decide +kernel
example : dtLt 0 "2004-12-31T19:00:00-05:00" "2005-01-01T00:00:00Z" = some false := by decide +kernel
example : dtLt 0 "2004-12-31T19:00:00-05:00" "2005-01-01T00:00:01Z" = some true := by decide +kernel
/-- The 17.1 example: `?date > "2005-01-01T00:00:00Z"^^xsd:dateTime` for the two dc:date values. -/
example : dtLt 0 "2005-01-01T00:00:00Z" "2004-12-31T19:01:00-05:00" = some true := by decide +kernel
/-- Leap years and month ends. -/
example : dtLt 0 "2000-02-28T23:59:59Z" "2000-02-29T00:00:00Z" = some true := by decide +kernel
example : dtEq 0 "1900-02-28T24:00:00Z" "1900-03-01T00:00:00Z" = some true := by decide +kernel
example : dtEq 0 "2000-02-28T24:00:00Z" "2000-03-01T00:00:00Z" = some false := by decide +kernel
example : dtEq 0 "2000-12-31T24:00:00Z" "2001-01-01T00:00:00Z" = some true := by decide +kernel
/-- Fractional seconds. -/
example : dtLt 0 "2011-01-10T14:45:13.815Z" "2011-01-10T14:45:13.8151Z" = some true := by decide +kernel

end Validation4
end Owl2Verify.SemWeb.Full.SparqlExpressions
