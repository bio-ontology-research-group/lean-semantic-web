import Owl2Verify.SemWeb.Full.Swrl.Numeric
import Owl2Verify.SemWeb.Full.Swrl.Calendar
import Owl2Verify.SemWeb.Full.Swrl.Uri

/-!
  Owl2Verify.SemWeb.Full.Swrl.Builtins
  Complete Lean translation, part 1 of 3, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  This part covers Section 8 (Built-Ins).  All 79 built-ins listed in Sections
  8.1 to 8.7 are enumerated (`Builtin`), with their identifying URI, their
  argument-count condition and a relation on data values.

  Completion pass (December 2026).  The relation of every built-in is now
  defined from the XQuery 1.0 / XPath 2.0 functions it is "from":

  * 8.1 comparisons and 8.2 maths: exact for `xsd:integer` and `xsd:decimal`
    (`Numeric.lean`), with the numeric functions of F&O Section 6;
  * 8.4 strings: F&O Section 7 (`fn:substring` with its rounding, `fn:translate`,
    ...); 8.5 dates, times, durations: XML Schema Appendix E and F&O Section 10
    (`Calendar.lean`); 8.6 URIs: RFC 3986 Section 5 (`Uri.lean`); 8.7 lists;
  * what stays a PARAMETER (`Context`, `External`): `xsd:float`/`xsd:double`
    arguments (IEEE rounding), `sin`/`cos`/`tan` and non-integer powers (real
    transcendental functions), the XPath regular-expression dialect, the Unicode
    case mapping tables, the implicit timezone of the evaluation context, and
    values of datatypes this module does not know.

  Core Lean only; no sorry, no axiom, no native_decide.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## Data values (the value space the built-ins range over) -/

/-- Modelling note (not in the specification, which leaves value spaces to the
  datatype map D of OWL S&AS).  The values the concrete built-ins of Section 8
  talk about.  `int` is xsd:integer, `bool` xsd:boolean, `str` xsd:string (a
  string without language tag), `plain` an untyped literal with optional
  language tag, `list` an RDF-style list (Section 8.7), and `ext` a value of
  any other datatype (decimal, float, dateTime, duration, anyURI, ...), kept
  abstract: its built-ins are PARAMETERS (see `External`). -/
inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | plain (s : String) (lang : Option String)
  | list (vs : List Value)
  | ext (datatype : String) (lex : String)
  deriving Repr

mutual
/-- Structural equality on values (written by hand because `decide` cannot
  evaluate the derived equality of a nested inductive type). -/
def Value.beq : Value → Value → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .plain a l, .plain b m => a == b && l == m
  | .list xs, .list ys => Value.beqList xs ys
  | .ext d x, .ext e y => d == e && x == y
  | _, _ => false
/-- Structural equality on lists of values. -/
def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => Value.beq x y && Value.beqList xs ys
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

/-- Is the value of a datatype outside the concrete fragment? -/
def Value.isExt : Value → Bool
  | .ext _ _ => true
  | _ => false

/-! ## Parameters -/

/-- PARAMETER (Section 8.4: `swrlb:matches`, `swrlb:replace`,
  `swrlb:tokenize` are "from XQuery fn:matches / fn:replace / fn:tokenize",
  i.e. they use the XPath/XQuery regular-expression dialect, which is not
  implemented here).  `isMatch pattern input`, `replace input pattern
  replacement`, `tokenize input pattern`. -/
structure RegexEngine where
  isMatch : String → String → Bool
  replace : String → String → String → String
  tokenize : String → String → List String

/-- PARAMETER: the Unicode case mapping of `fn:upper-case` and `fn:lower-case`
  ("The precise mapping is the default case mapping defined in section 3.13 of
  [The Unicode Standard]", F&O 7.4.7); it needs the Unicode character database. -/
structure CaseMapping where
  upper : String → String
  lower : String → String

/-- The evaluation context of the functions Section 8 borrows from XQuery:
  the regular-expression engine (`RegexEngine`), the Unicode case mapping, and
  "an implicit timezone, provided by the evaluation context" (F&O 10.3, 10.7),
  in minutes.  All computable parameters, so the built-in relations on values
  that need only these can be evaluated. -/
structure Context where
  regex : RegexEngine
  caseMap : CaseMapping
  implicitTimezone : Int

/-- Everything Section 8 delegates to other specifications that cannot be
  written in core Lean: the computable `Context`, and one relation on values
  (`rel`, keyed by the built-in's URI) that is consulted only where the text
  borrows a function this module does not define: `xsd:float`/`xsd:double`
  arithmetic (IEEE 754 rounding), `sin`, `cos`, `tan`, non-integer powers, and
  values of datatypes unknown here (`Builtin.usesParameter`). -/
structure External where
  ctx : Context
  rel : String → List Value → Prop

/-! ## The built-ins of Section 8 -/

/-- Section 8 ("Built-Ins"): "SWRL built-ins are identified using the
  http://www.w3.org/2003/11/swrlb namespace."  The examples of Section 5.1
  write `&swrlb;#multiply`, i.e. with a `#` separator; we follow the examples
  (see the coverage file, Observations). -/
def swrlbNS : String := "http://www.w3.org/2003/11/swrlb#"

/-- All built-in relations of Sections 8.1 to 8.7 (79 of them), named as in the
  specification (`swrlb:equal` is `Builtin.equal`, ...). -/
inductive Builtin where
  -- 8.1 Built-Ins for Comparisons
  | equal | notEqual | lessThan | lessThanOrEqual | greaterThan | greaterThanOrEqual
  -- 8.2 Math Built-Ins
  | add | subtract | multiply | divide | integerDivide | mod | pow
  | unaryPlus | unaryMinus | abs | ceiling | floor | round | roundHalfToEven
  | sin | cos | tan
  -- 8.3 Built-Ins for Boolean Values
  | booleanNot
  -- 8.4 Built-Ins for Strings
  | stringEqualIgnoreCase | stringConcat | substring | stringLength | normalizeSpace
  | upperCase | lowerCase | translate | contains | containsIgnoreCase | startsWith
  | endsWith | substringBefore | substringAfter | «matches» | replace | tokenize
  -- 8.5 Built-Ins for Date, Time and Duration
  | yearMonthDuration | dayTimeDuration | dateTime | date | time
  | addYearMonthDurations | subtractYearMonthDurations | multiplyYearMonthDuration
  | divideYearMonthDurations | addDayTimeDurations | subtractDayTimeDurations
  | multiplyDayTimeDurations | divideDayTimeDuration | subtractDates | subtractTimes
  | addYearMonthDurationToDateTime | addDayTimeDurationToDateTime
  | subtractYearMonthDurationFromDateTime | subtractDayTimeDurationFromDateTime
  | addYearMonthDurationToDate | addDayTimeDurationToDate
  | subtractYearMonthDurationFromDate | subtractDayTimeDurationFromDate
  | addDayTimeDurationToTime | subtractDayTimeDurationFromTime
  | subtractDateTimesYieldingYearMonthDuration | subtractDateTimesYieldingDayTimeDuration
  -- 8.6 Built-Ins for URIs
  | resolveURI | anyURI
  -- 8.7 Built-Ins for Lists
  | listConcat | listIntersection | listSubtraction | member | length | first | rest
  | sublist | empty
  deriving DecidableEq, Repr

/-- The sections of Section 8. -/
inductive Builtin.Category where
  | comparison | math | boolean | string | dateTime | uri | list
  deriving DecidableEq, Repr

/-- The section (8.1 to 8.7) a built-in is listed in. -/
def Builtin.category : Builtin → Builtin.Category
  | .equal | .notEqual | .lessThan | .lessThanOrEqual | .greaterThan
  | .greaterThanOrEqual => .comparison
  | .add | .subtract | .multiply | .divide | .integerDivide | .mod | .pow
  | .unaryPlus | .unaryMinus | .abs | .ceiling | .floor | .round | .roundHalfToEven
  | .sin | .cos | .tan => .math
  | .booleanNot => .boolean
  | .stringEqualIgnoreCase | .stringConcat | .substring | .stringLength
  | .normalizeSpace | .upperCase | .lowerCase | .translate | .contains
  | .containsIgnoreCase | .startsWith | .endsWith | .substringBefore
  | .substringAfter | .«matches» | .replace | .tokenize => .string
  | .yearMonthDuration | .dayTimeDuration | .dateTime | .date | .time
  | .addYearMonthDurations | .subtractYearMonthDurations | .multiplyYearMonthDuration
  | .divideYearMonthDurations | .addDayTimeDurations | .subtractDayTimeDurations
  | .multiplyDayTimeDurations | .divideDayTimeDuration | .subtractDates | .subtractTimes
  | .addYearMonthDurationToDateTime | .addDayTimeDurationToDateTime
  | .subtractYearMonthDurationFromDateTime | .subtractDayTimeDurationFromDateTime
  | .addYearMonthDurationToDate | .addDayTimeDurationToDate
  | .subtractYearMonthDurationFromDate | .subtractDayTimeDurationFromDate
  | .addDayTimeDurationToTime | .subtractDayTimeDurationFromTime
  | .subtractDateTimesYieldingYearMonthDuration
  | .subtractDateTimesYieldingDayTimeDuration => .dateTime
  | .resolveURI | .anyURI => .uri
  | .listConcat | .listIntersection | .listSubtraction | .member | .length | .first
  | .rest | .sublist | .empty => .list

/-- The local name of the built-in in the swrlb namespace. -/
def Builtin.name : Builtin → String
  | .equal => "equal" | .notEqual => "notEqual" | .lessThan => "lessThan"
  | .lessThanOrEqual => "lessThanOrEqual" | .greaterThan => "greaterThan"
  | .greaterThanOrEqual => "greaterThanOrEqual"
  | .add => "add" | .subtract => "subtract" | .multiply => "multiply"
  | .divide => "divide" | .integerDivide => "integerDivide" | .mod => "mod"
  | .pow => "pow" | .unaryPlus => "unaryPlus" | .unaryMinus => "unaryMinus"
  | .abs => "abs" | .ceiling => "ceiling" | .floor => "floor" | .round => "round"
  | .roundHalfToEven => "roundHalfToEven" | .sin => "sin" | .cos => "cos"
  | .tan => "tan"
  | .booleanNot => "booleanNot"
  | .stringEqualIgnoreCase => "stringEqualIgnoreCase" | .stringConcat => "stringConcat"
  | .substring => "substring" | .stringLength => "stringLength"
  | .normalizeSpace => "normalizeSpace" | .upperCase => "upperCase"
  | .lowerCase => "lowerCase" | .translate => "translate" | .contains => "contains"
  | .containsIgnoreCase => "containsIgnoreCase" | .startsWith => "startsWith"
  | .endsWith => "endsWith" | .substringBefore => "substringBefore"
  | .substringAfter => "substringAfter" | .«matches» => "matches"
  | .replace => "replace" | .tokenize => "tokenize"
  | .yearMonthDuration => "yearMonthDuration" | .dayTimeDuration => "dayTimeDuration"
  | .dateTime => "dateTime" | .date => "date" | .time => "time"
  | .addYearMonthDurations => "addYearMonthDurations"
  | .subtractYearMonthDurations => "subtractYearMonthDurations"
  | .multiplyYearMonthDuration => "multiplyYearMonthDuration"
  | .divideYearMonthDurations => "divideYearMonthDurations"
  | .addDayTimeDurations => "addDayTimeDurations"
  | .subtractDayTimeDurations => "subtractDayTimeDurations"
  | .multiplyDayTimeDurations => "multiplyDayTimeDurations"
  | .divideDayTimeDuration => "divideDayTimeDuration"
  | .subtractDates => "subtractDates" | .subtractTimes => "subtractTimes"
  | .addYearMonthDurationToDateTime => "addYearMonthDurationToDateTime"
  | .addDayTimeDurationToDateTime => "addDayTimeDurationToDateTime"
  | .subtractYearMonthDurationFromDateTime => "subtractYearMonthDurationFromDateTime"
  | .subtractDayTimeDurationFromDateTime => "subtractDayTimeDurationFromDateTime"
  | .addYearMonthDurationToDate => "addYearMonthDurationToDate"
  | .addDayTimeDurationToDate => "addDayTimeDurationToDate"
  | .subtractYearMonthDurationFromDate => "subtractYearMonthDurationFromDate"
  | .subtractDayTimeDurationFromDate => "subtractDayTimeDurationFromDate"
  | .addDayTimeDurationToTime => "addDayTimeDurationToTime"
  | .subtractDayTimeDurationFromTime => "subtractDayTimeDurationFromTime"
  | .subtractDateTimesYieldingYearMonthDuration =>
      "subtractDateTimesYieldingYearMonthDuration"
  | .subtractDateTimesYieldingDayTimeDuration =>
      "subtractDateTimesYieldingDayTimeDuration"
  | .resolveURI => "resolveURI" | .anyURI => "anyURI"
  | .listConcat => "listConcat" | .listIntersection => "listIntersection"
  | .listSubtraction => "listSubtraction" | .member => "member" | .length => "length"
  | .first => "first" | .rest => "rest" | .sublist => "sublist" | .empty => "empty"

/-- The identifying URI of the built-in (`swrlb:name`). -/
def Builtin.uri (b : Builtin) : String := swrlbNS ++ b.name

/-- Every built-in, in the order of Sections 8.1 to 8.7. -/
def Builtin.all : List Builtin :=
  [ .equal, .notEqual, .lessThan, .lessThanOrEqual, .greaterThan, .greaterThanOrEqual,
    .add, .subtract, .multiply, .divide, .integerDivide, .mod, .pow, .unaryPlus,
    .unaryMinus, .abs, .ceiling, .floor, .round, .roundHalfToEven, .sin, .cos, .tan,
    .booleanNot,
    .stringEqualIgnoreCase, .stringConcat, .substring, .stringLength, .normalizeSpace,
    .upperCase, .lowerCase, .translate, .contains, .containsIgnoreCase, .startsWith,
    .endsWith, .substringBefore, .substringAfter, .«matches», .replace, .tokenize,
    .yearMonthDuration, .dayTimeDuration, .dateTime, .date, .time,
    .addYearMonthDurations, .subtractYearMonthDurations, .multiplyYearMonthDuration,
    .divideYearMonthDurations, .addDayTimeDurations, .subtractDayTimeDurations,
    .multiplyDayTimeDurations, .divideDayTimeDuration, .subtractDates, .subtractTimes,
    .addYearMonthDurationToDateTime, .addDayTimeDurationToDateTime,
    .subtractYearMonthDurationFromDateTime, .subtractDayTimeDurationFromDateTime,
    .addYearMonthDurationToDate, .addDayTimeDurationToDate,
    .subtractYearMonthDurationFromDate, .subtractDayTimeDurationFromDate,
    .addDayTimeDurationToTime, .subtractDayTimeDurationFromTime,
    .subtractDateTimesYieldingYearMonthDuration,
    .subtractDateTimesYieldingDayTimeDuration,
    .resolveURI, .anyURI,
    .listConcat, .listIntersection, .listSubtraction, .member, .length, .first, .rest,
    .sublist, .empty ]

/-- Look a built-in up by its full URI. -/
def Builtin.ofURI? (u : String) : Option Builtin :=
  Builtin.all.find? (fun b => b.uri == u)

/-- Argument-count conditions.  The specification's wording ("the first argument
  ... the second argument through the last argument", "the fourth argument"
  for the optional length of `substring`) fixes them; they are collected here.
  `atLeast n` is used for the n-ary built-ins (`add`, `multiply`,
  `stringConcat`, ...), where at least one operand is required (modelling
  choice; the text does not say what an empty operand list means). -/
inductive Arity where
  | exactly (n : Nat)
  | atLeast (n : Nat)
  | between (lo hi : Nat)
  deriving DecidableEq, Repr

/-- Does an argument list of this length satisfy the arity condition? -/
def Arity.ok : Arity → Nat → Bool
  | .exactly n, k => k == n
  | .atLeast n, k => decide (n ≤ k)
  | .between lo hi, k => decide (lo ≤ k) && decide (k ≤ hi)

/-- The arity of each built-in as read off the text of Section 8.  Note
  (Section 3): "It is not necessary for a built-in relation to have a fixed
  arity, nor is it an error to use a built-in relation with a fixed arity with
  the wrong number of arguments"; the wrong number simply makes it
  unsatisfiable (`builtinCore` below). `roundHalfToEven` is stated as
  "rounded to the given precision" without listing a precision argument; we
  accept two or three arguments (see Observations). -/
def Builtin.arity : Builtin → Arity
  | .equal | .notEqual | .lessThan | .lessThanOrEqual | .greaterThan
  | .greaterThanOrEqual => .exactly 2
  | .add | .multiply => .atLeast 2
  | .subtract | .divide | .integerDivide | .mod | .pow => .exactly 3
  | .unaryPlus | .unaryMinus | .abs | .ceiling | .floor | .round | .sin | .cos
  | .tan => .exactly 2
  | .roundHalfToEven => .between 2 3
  | .booleanNot => .exactly 2
  | .stringEqualIgnoreCase | .stringLength | .normalizeSpace | .upperCase
  | .lowerCase | .contains | .containsIgnoreCase | .startsWith | .endsWith
  | .«matches» => .exactly 2
  | .stringConcat => .atLeast 2
  | .substring => .between 3 4
  | .translate | .replace => .exactly 4
  | .substringBefore | .substringAfter | .tokenize => .exactly 3
  | .yearMonthDuration => .exactly 3
  | .dayTimeDuration | .date | .time => .exactly 5
  | .dateTime => .exactly 8
  | .addYearMonthDurations | .addDayTimeDurations => .atLeast 2
  | .subtractYearMonthDurations | .multiplyYearMonthDuration
  | .divideYearMonthDurations | .subtractDayTimeDurations
  | .multiplyDayTimeDurations | .divideDayTimeDuration | .subtractDates
  | .subtractTimes | .addYearMonthDurationToDateTime | .addDayTimeDurationToDateTime
  | .subtractYearMonthDurationFromDateTime | .subtractDayTimeDurationFromDateTime
  | .addYearMonthDurationToDate | .addDayTimeDurationToDate
  | .subtractYearMonthDurationFromDate | .subtractDayTimeDurationFromDate
  | .addDayTimeDurationToTime | .subtractDayTimeDurationFromTime
  | .subtractDateTimesYieldingYearMonthDuration
  | .subtractDateTimesYieldingDayTimeDuration => .exactly 3
  | .resolveURI => .exactly 3
  | .anyURI => .exactly 7
  | .listConcat => .atLeast 2
  | .listIntersection | .listSubtraction => .exactly 3
  | .member | .length | .first | .rest | .sublist => .exactly 2
  | .empty => .exactly 1

/-- Built-ins whose relation is always a PARAMETER (`External.rel`): `sin`, `cos`
  and `tan` (real transcendental functions; "the sine of the radian value").
  Every other built-in is defined here; it consults the parameter only for
  arguments outside the datatypes of this module (`builtinCoreO`). -/
def Builtin.delegated (b : Builtin) : Bool := b == .sin || b == .cos || b == .tan

/-! ## String helpers (character lists) -/

/-- Upper-casing character by character (`Char.toUpper`; ASCII only, see the coverage file). -/
def upperStr (s : String) : String := String.ofList (s.toList.map Char.toUpper)
/-- Lower-casing character by character (`Char.toLower`; ASCII only). -/
def lowerStr (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Position of the first occurrence of `pat` in a character list, if any. -/
def findInfix (pat : List Char) : List Char → Nat → Option Nat
  | [], i => if pat.isPrefixOf [] then some i else none
  | c :: t, i => if pat.isPrefixOf (c :: t) then some i else findInfix pat t (i + 1)

/-- Does the first character list contain the second one as a contiguous block? -/
def containsList (s pat : List Char) : Bool := (findInfix pat s 0).isSome

/-- The whitespace characters of XML 1.0, which `fn:normalize-space` uses
  (F&O 7.4.5): TAB (#x9), LINE FEED (#xA), CARRIAGE RETURN (#xD) and SPACE (#x20). -/
def isXmlSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Split a character list into maximal runs of non-whitespace characters. -/
def words : List Char → List (List Char) → List Char → List (List Char)
  | [], acc, cur => if cur.isEmpty then acc.reverse else (cur.reverse :: acc).reverse
  | c :: cs, acc, cur =>
      if isXmlSpace c then
        (if cur.isEmpty then words cs acc [] else words cs (cur.reverse :: acc) [])
      else words cs acc (c :: cur)

/-- XQuery `fn:normalize-space`: strip leading and trailing whitespace and
  replace internal whitespace runs by one space. -/
def normalizeSpaceStr (s : String) : String :=
  String.ofList (((words s.toList [] []).map (fun w => w ++ [' '])).foldr (· ++ ·) [] |>.dropLast)

/-- XQuery `fn:substring(s, start[, len])` for integer arguments: the
  characters at 1-based positions `p` with `start ≤ p` and (when given)
  `p < start + len`. -/
def substringStr (s : String) (start : Int) (len : Option Int) : String :=
  let idx := List.range s.length
  let kept := (s.toList.zip idx).filter (fun (_, i) =>
    let p : Int := (i : Int) + 1
    decide (start ≤ p) && (match len with | none => true | some l => decide (p < start + l)))
  String.ofList (kept.map (·.1))

/-- XQuery `fn:translate(s, map, trans)`: each character of `s` that occurs in
  `map` at position i is replaced by the character at position i of `trans`,
  or removed if `trans` is shorter. -/
def translateStr (s m t : String) : String :=
  let ml := m.toList
  let tl := t.toList
  let idxOf (c : Char) : Option Nat := (ml.zip (List.range ml.length)).find? (·.1 == c) |>.map (·.2)
  String.ofList (s.toList.flatMap (fun c =>
    match idxOf c with
    | none => [c]
    | some i => match tl[i]? with | some d => [d] | none => []))

/-- XQuery `fn:substring-before`. -/
def substringBeforeStr (s t : String) : String :=
  if t.isEmpty then "" else
  match findInfix t.toList s.toList 0 with
  | none => ""
  | some i => String.ofList (s.toList.take i)

/-- XQuery `fn:substring-after`. -/
def substringAfterStr (s t : String) : String :=
  if t.isEmpty then s else
  match findInfix t.toList s.toList 0 with
  | none => ""
  | some i => String.ofList (s.toList.drop (i + t.length))

/-! ## Integer helpers -/

/-- XQuery `fn:round-half-to-even(v, -k)` for an integer `v` and the modulus
  `m = 10^k` (m > 0): the multiple of `m` nearest to `v`; a tie goes to the
  even multiple. -/
def roundHalfEven (v : Int) (m : Nat) : Int :=
  let q := v / (m : Int)
  let r := v % (m : Int)
  if 2 * r < (m : Int) then q * m
  else if 2 * r > (m : Int) then (q + 1) * m
  else if q % 2 == 0 then q * m else (q + 1) * m

/-- Integer power with possibly negative exponent, as a relation target:
  `some` the integer result, `none` when the result is not an integer
  (e.g. 2^-1) or undefined (0^-1). -/
def intPow (b e : Int) : Option Int :=
  if 0 ≤ e then some (b ^ e.toNat)
  else if b == 1 then some 1
  else if b == -1 then some (if e.natAbs % 2 == 0 then 1 else -1)
  else none

/-- All arguments are integers? -/
def ints (args : List Value) : Option (List Int) :=
  args.mapM (fun | .int n => some n | _ => none)

/-- All arguments are xsd:strings? -/
def strs (args : List Value) : Option (List String) :=
  args.mapM (fun | .str s => some s | _ => none)

/-! ## Lists -/

/-- Is `b` a contiguous block of `a`? -/
def isInfixV : List Value → List Value → Bool
  | a, b => (b.isPrefixOf a) || (match a with | [] => false | _ :: t => isInfixV t b)

/-! ## The relation of each built-in -/

/-- Section 8.1, `swrlb:lessThan`, structural fragment kept from the first
  translation: integers, xsd:strings, untyped literals.  The relation of the
  built-in itself is `Sem.lt` below, which also covers decimals, durations,
  dates and times. -/
def Value.lt : Value → Value → Bool
  | .int a, .int b => decide (a < b)
  | .str a, .str b => decide (a < b)
  | .plain a l, .plain b m => l == m && decide (a < b)
  | _, _ => false

/-! ### The values the relations are defined on -/

/-- The value (in the sense of the datatype map) a `Value` denotes, for the
  datatypes the relations of Section 8 are defined on here: numbers (exact),
  booleans, strings (also the types derived from `xsd:string`, F&O 7.1),
  untyped literals, lists, durations (`xdt:yearMonthDuration`,
  `xdt:dayTimeDuration`, `xsd:duration`), dateTime, date, time, the `g` types,
  URIs.  `param`: a value of `xsd:float`/`xsd:double` or of a datatype this
  module does not know, whose relations are PARAMETERS.  `bad`: a literal of a
  known datatype outside its lexical space; it has no value, so no relation
  holds of it. -/
inductive Sem where
  | num (q : Q)
  | bool (b : Bool)
  | str (s : String)
  | plain (s : String) (lang : Option String)
  | list (vs : List Value)
  | ym (months : Int)
  | dtd (seconds : Q)
  | dur (months : Int) (seconds : Q)
  | dateTime (e : DT)
  | date (e : DT)
  | time (e : DT)
  | g (k : ExtKind) (e : DT)
  | uri (s : String)
  | param
  | bad

/-- `Value` to `Sem`. -/
def Value.sem : Value → Sem
  | .int n => .num (Q.ofInt n)
  | .bool b => .bool b
  | .str s => .str s
  | .plain s l => .plain s l
  | .list vs => .list vs
  | .ext dt lex =>
    match extKind dt with
    | .decimal => (parseDecimal? lex).elim .bad .num
    | .integer => (parseInt? lex).elim .bad (fun n => .num (Q.ofInt n))
    | .float => .param
    | .dateTime => (parseDateTime? lex).elim .bad .dateTime
    | .date => (parseDate? lex).elim .bad .date
    | .time => (parseTime? lex).elim .bad .time
    | .gYearMonth => (parseGYearMonth? lex).elim .bad (.g .gYearMonth)
    | .gYear => (parseGYear? lex).elim .bad (.g .gYear)
    | .gMonthDay => (parseGMonthDay? lex).elim .bad (.g .gMonthDay)
    | .gMonth => (parseGMonth? lex).elim .bad (.g .gMonth)
    | .gDay => (parseGDay? lex).elim .bad (.g .gDay)
    | .duration => (parseDuration? lex).elim .bad (fun p => .dur p.1 p.2)
    | .yearMonthDuration => (parseYearMonthDuration? lex).elim .bad .ym
    | .dayTimeDuration => (parseDayTimeDuration? lex).elim .bad .dtd
    | .anyURI => .uri lex
    | .stringLike => .str lex
    | .unknown => .param

def Sem.isParam : Sem → Bool
  | .param => true
  | _ => false

def Sem.isBad : Sem → Bool
  | .bad => true
  | _ => false

/-- "Satisfied iff the first argument and the second argument are the same"
  (8.1), from `op:numeric-equal`, `op:compare`, `op:boolean-equal`,
  `op:yearMonthDuration-equal`, `op:dayTimeDuration-equal`, `op:dateTime-equal`,
  `op:date-equal`, `op:time-equal`, `op:gYearMonth-equal`, `op:gYear-equal`,
  `op:gMonthDay-equal`, `op:gMonth-equal`, `op:gDay-equal`, `op:anyURI-equal`:
  equality of VALUES within one family (so the integer 1 and the decimal 1.0 are
  the same: Observations); values of different families are not the same.
  `itz` is the implicit timezone. -/
def Sem.eqv (itz : Int) : Sem → Sem → Bool
  | .num a, .num b => Q.eq a b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .plain a l, .plain b m => a == b && l == m
  | .list a, .list b => Value.beqList a b
  | .ym a, .ym b => a == b
  | .dtd a, .dtd b => Q.eq a b
  | .dur m s, .dur m' s' => m == m' && Q.eq s s'
  | .dateTime a, .dateTime b => DT.eqv itz a b
  | .date a, .date b => DT.eqv itz a b
  | .time a, .time b => DT.timeEqv itz a b
  | .g k a, .g k' b => k == k' && DT.eqv itz a b
  | .uri a, .uri b => a == b
  | _, _ => false

/-- Section 8.1, `swrlb:lessThan`: "Satisfied iff the first argument and the
  second argument are both in some implemented type and the first argument is
  less than the second argument according to a type-specific ordering (partial
  or total), if there is one defined for the type.  The ordering function for the
  type of untyped literals is the partial order defined as string ordering when
  the language tags are the same (or both missing) and incomparable otherwise."
  Orderings: numbers (`op:numeric-less-than`), strings (`op:compare`, code point
  collation), untyped literals, `op:yearMonthDuration-less-than`,
  `op:dayTimeDuration-less-than`, `op:dateTime-less-than`, `op:date-less-than`,
  `op:time-less-than`.  Booleans, lists, URIs and the `g` types have none. -/
def Sem.lt (itz : Int) : Sem → Sem → Bool
  | .num a, .num b => Q.lt a b
  | .str a, .str b => decide (a < b)
  | .plain a l, .plain b m => l == m && decide (a < b)
  | .ym a, .ym b => decide (a < b)
  | .dtd a, .dtd b => Q.lt a b
  | .dateTime a, .dateTime b => DT.ltv itz a b
  | .date a, .date b => DT.ltv itz a b
  | .time a, .time b => DT.timeLtv itz a b
  | _, _ => false

def Sem.num? : Sem → Option Q
  | .num q => some q
  | _ => none

/-- A timezone given as an argument of `swrlb:dateTime`, `swrlb:date`,
  `swrlb:time` (the text does not say how; modelling choice, Observations): an
  integer number of minutes, a string `Z` or `+hh:mm` (the empty string meaning
  "no timezone"), or a `xdt:dayTimeDuration`. -/
def Sem.tz? : Sem → Option (Option Int)
  | .num q => if q.isInt then some (some q.floor) else none
  | .str s => parseTz s.toList
  | .dtd t =>
    let m := Q.mul t ⟨1, 60⟩
    if m.isInt then some (some m.floor) else none
  | _ => none

def Sem.uriStr? : Sem → Option String
  | .str s => some s
  | .uri s => some s
  | _ => none

/-- Does the component list `[y, mo, d, h, mi, s]` of an argument list equal the
  fields of the dateTime `e` (the "representation consisting of" the year, month,
  day, hours, minutes, seconds)? -/
def DT.hasFields (e : DT) (y mo d h mi s : Q) : Bool :=
  Q.eq (Q.ofInt e.year) y && Q.eq (Q.ofInt e.month) mo && Q.eq (Q.ofInt e.day) d &&
  Q.eq (Q.ofInt e.hour) h && Q.eq (Q.ofInt e.minute) mi && Q.eq e.second s

/-- The relations on lists (8.7), on raw values. -/
def listCore (b : Builtin) (args : List Value) : Bool :=
  match b, args with
  | .listConcat, x :: ls =>
      let parts := ls.mapM (fun | .list l => some l | _ => none)
      match parts with
      | some ps => x == .list (ps.foldr (· ++ ·) [])
      | none => false
  | .listIntersection, [.list r, .list a, .list c] =>
      r.all (fun e => a.contains e && c.contains e)
        && a.all (fun e => !(c.contains e) || r.contains e)
  | .listSubtraction, [.list r, .list a, .list c] =>
      r.all (fun e => a.contains e && !(c.contains e))
        && a.all (fun e => c.contains e || r.contains e)
  | .member, [x, .list l] => l.contains x
  | .length, [.int n, .list l] => n == (l.length : Int)
  | .first, [x, .list l] => l.head? == some x
  | .rest, [.list r, .list l] => !l.isEmpty && r == l.tail
  | .sublist, [.list a, .list c] => isInfixV a c
  | .empty, [.list l] => l.isEmpty
  | _, _ => false

/-- The relation of a built-in on `Sem` values, for argument lists of the right
  length, none of them `param` or `bad`.  `none` is "defined by the parameter":
  a non-integer power (a real-number function). -/
def semCore (c : Context) (b : Builtin) (args : List Value) (ss : List Sem) : Option Bool :=
  let itz := c.implicitTimezone
  let sumQ (l : List Q) : Q := l.foldl Q.add Q.zero
  let prodQ (l : List Q) : Q := l.foldl Q.mul Q.one
  match b, ss with
  -- 8.1
  | .equal, [x, y] => some (x.eqv itz y)
  | .notEqual, [x, y] => some (!(x.eqv itz y))
  | .lessThan, [x, y] => some (x.lt itz y)
  | .lessThanOrEqual, [x, y] => some (x.lt itz y || x.eqv itz y)
  | .greaterThan, [x, y] => some (y.lt itz x)
  | .greaterThanOrEqual, [x, y] => some (y.lt itz x || x.eqv itz y)
  -- 8.2: "the arguments all have to belong to some numeric type"
  | .add, ss => some (match ss.mapM Sem.num? with
      | some (a :: bs) => Q.eq a (sumQ bs)
      | _ => false)
  | .multiply, ss => some (match ss.mapM Sem.num? with
      | some (a :: bs) => Q.eq a (prodQ bs)
      | _ => false)
  | .subtract, [.num a, .num x, .num y] => some (Q.eq a (Q.sub x y))
  | .divide, [.num a, .num x, .num y] =>
      some (match Q.div? x y with | some q => Q.eq a q | none => false)
  | .integerDivide, [.num a, .num x, .num y] =>
      some (match numIdiv x y with | some k => Q.eq a (Q.ofInt k) | none => false)
  | .mod, [.num a, .num x, .num y] =>
      some (match numMod x y with | some r => Q.eq a r | none => false)
  | .pow, [.num a, .num x, .num y] =>
      if y.isInt then some (match powInt x y.floor with | some r => Q.eq a r | none => false)
      else none
  | .unaryPlus, [.num a, .num x] => some (Q.eq a x)
  | .unaryMinus, [.num a, .num x] => some (Q.eq a (Q.neg x))
  | .abs, [.num a, .num x] => some (Q.eq a (Q.abs x))
  | .ceiling, [.num a, .num x] => some (Q.eq a (Q.ofInt (Q.ceil x)))
  | .floor, [.num a, .num x] => some (Q.eq a (Q.ofInt (Q.floor x)))
  | .round, [.num a, .num x] => some (Q.eq a (Q.ofInt (fnRound x)))
  | .roundHalfToEven, [.num a, .num x] => some (Q.eq a (fnRoundHalfToEven x 0))
  | .roundHalfToEven, [.num a, .num x, .num p] =>
      some (p.isInt && Q.eq a (fnRoundHalfToEven x p.floor))
  -- 8.3
  | .booleanNot, [.bool a, .bool b] => some (a != b)
  -- 8.4 (strings only)
  | .stringEqualIgnoreCase, [.str x, .str y] => some (c.caseMap.lower x == c.caseMap.lower y)
  | .stringConcat, .str x :: ys =>
      some (match ys.mapM (fun | .str s => some s | _ => none) with
        | some strs => x == String.join strs
        | none => false)
  | .substring, [.str x, .str s, .num st] => some (x == substringStr s (fnRound st) none)
  | .substring, [.str x, .str s, .num st, .num ln] =>
      some (x == substringStr s (fnRound st) (some (fnRound ln)))
  | .stringLength, [.num n, .str s] => some (Q.eq n (Q.ofNat s.length))
  | .normalizeSpace, [.str x, .str s] => some (x == normalizeSpaceStr s)
  | .upperCase, [.str x, .str s] => some (x == c.caseMap.upper s)
  | .lowerCase, [.str x, .str s] => some (x == c.caseMap.lower s)
  | .translate, [.str x, .str s, .str m, .str t] => some (x == translateStr s m t)
  | .contains, [.str x, .str y] => some (containsList x.toList y.toList)
  | .containsIgnoreCase, [.str x, .str y] =>
      some (containsList (c.caseMap.lower x).toList (c.caseMap.lower y).toList)
  | .startsWith, [.str x, .str y] => some (y.toList.isPrefixOf x.toList)
  | .endsWith, [.str x, .str y] => some (y.toList.reverse.isPrefixOf x.toList.reverse)
  | .substringBefore, [.str x, .str s, .str t] => some (x == substringBeforeStr s t)
  | .substringAfter, [.str x, .str s, .str t] => some (x == substringAfterStr s t)
  | .«matches», [.str x, .str p] => some (c.regex.isMatch p x)
  | .replace, [.str x, .str s, .str p, .str r] => some (x == c.regex.replace s p r)
  | .tokenize, [_, .str s, .str p] =>
      some (match args with
        | x :: _ => x == .list ((c.regex.tokenize s p).map Value.str)
        | [] => false)
  -- 8.5
  | .yearMonthDuration, [r, .num y, .num m] =>
      let target := Q.add (Q.mul y (Q.ofInt 12)) m
      some (match r with
        | .ym n => Q.eq (Q.ofInt n) target
        | .dur n s => s.isZero && Q.eq (Q.ofInt n) target
        | _ => false)
  | .dayTimeDuration, [r, .num d, .num h, .num mi, .num s] =>
      let target := Q.add (Q.add (Q.mul d (Q.ofInt 86400)) (Q.mul h (Q.ofInt 3600)))
        (Q.add (Q.mul mi (Q.ofInt 60)) s)
      some (match r with
        | .dtd t => Q.eq t target
        | .dur n t => n == 0 && Q.eq t target
        | _ => false)
  | .dateTime, [.dateTime e, .num y, .num mo, .num d, .num h, .num mi, .num s, tz] =>
      some (match tz.tz? with
        | some z => e.hasFields y mo d h mi s && e.tz == z
        | none => false)
  | .date, [.date e, .num y, .num mo, .num d, tz] =>
      some (match tz.tz? with
        | some z => e.hasFields y mo d Q.zero Q.zero Q.zero && e.tz == z
        | none => false)
  | .time, [.time e, .num h, .num mi, .num s, tz] =>
      some (match tz.tz? with
        | some z => Q.eq (Q.ofInt e.hour) h && Q.eq (Q.ofInt e.minute) mi && Q.eq e.second s
            && e.tz == z
        | none => false)
  | .addYearMonthDurations, ss => some (match ss with
      | .ym r :: rest =>
        match rest.mapM (fun | .ym n => some n | _ => none) with
        | some ns => r == ns.foldl (· + ·) 0
        | none => false
      | _ => false)
  | .subtractYearMonthDurations, [.ym r, .ym a, .ym b] => some (r == a - b)
  | .multiplyYearMonthDuration, [.ym r, .ym a, .num k] =>
      some (r == fnRound (Q.mul (Q.ofInt a) k))
  | .divideYearMonthDurations, [.ym r, .ym a, .num k] =>
      some (match Q.div? (Q.ofInt a) k with | some q => r == fnRound q | none => false)
  | .addDayTimeDurations, ss => some (match ss with
      | .dtd r :: rest =>
        match rest.mapM (fun | .dtd n => some n | _ => none) with
        | some ns => Q.eq r (ns.foldl Q.add Q.zero)
        | none => false
      | _ => false)
  | .subtractDayTimeDurations, [.dtd r, .dtd a, .dtd b] => some (Q.eq r (Q.sub a b))
  | .multiplyDayTimeDurations, [.dtd r, .dtd a, .num k] => some (Q.eq r (Q.mul a k))
  | .divideDayTimeDuration, [.dtd r, .dtd a, .num k] =>
      some (match Q.div? a k with | some q => Q.eq r q | none => false)
  | .subtractDates, [.dtd r, .date a, .date b] =>
      some (Q.eq r (subtractDateTimesSeconds itz a b))
  | .subtractTimes, [.dtd r, .time a, .time b] => some (Q.eq r (subtractTimesSeconds itz a b))
  | .addYearMonthDurationToDateTime, [.dateTime r, .dateTime s, .ym d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofMonths d)))
  | .addDayTimeDurationToDateTime, [.dateTime r, .dateTime s, .dtd d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofSeconds d)))
  | .subtractYearMonthDurationFromDateTime, [.dateTime r, .dateTime s, .ym d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofMonths d).neg))
  | .subtractDayTimeDurationFromDateTime, [.dateTime r, .dateTime s, .dtd d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofSeconds d).neg))
  | .addYearMonthDurationToDate, [.date r, .date s, .ym d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofMonths d)).dropTime)
  | .addDayTimeDurationToDate, [.date r, .date s, .dtd d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofSeconds d)).dropTime)
  | .subtractYearMonthDurationFromDate, [.date r, .date s, .ym d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofMonths d).neg).dropTime)
  | .subtractDayTimeDurationFromDate, [.date r, .date s, .dtd d] =>
      some (DT.eqv itz r (s.addDur (Dur.ofSeconds d).neg).dropTime)
  | .addDayTimeDurationToTime, [.time r, .time s, .dtd d] =>
      some (DT.timeEqv itz r (s.addToTime d))
  | .subtractDayTimeDurationFromTime, [.time r, .time s, .dtd d] =>
      some (DT.timeEqv itz r (s.addToTime (Q.neg d)))
  | .subtractDateTimesYieldingYearMonthDuration, [.ym r, .dateTime a, .dateTime b] =>
      some (r == subtractDateTimesMonths itz a b)
  | .subtractDateTimesYieldingDayTimeDuration, [.dtd r, .dateTime a, .dateTime b] =>
      some (Q.eq r (subtractDateTimesSeconds itz a b))
  -- 8.6
  | .resolveURI, [r, rel, base] =>
      some (match r.uriStr?, rel.uriStr?, base.uriStr? with
        | some r', some rel', some base' => resolveUri? base' rel' == some r'
        | _, _, _ => false)
  | .anyURI, [r, .str sch, .str host, port, .str path, .str query, .str frag] =>
      let portStr : Option String := match port with
        | .str p => some p
        | .num q => if q.isInt && !(q.floor < 0) then some (toString q.floor) else none
        | _ => none
      some (match r.uriStr?, portStr with
        | some r', some p => composeUri? sch host p path query frag == some r'
        | _, _ => false)
  | _, _ => some false

/-- The relation of a built-in on a tuple of values, with `none` meaning "decided
  by the parameter `External.rel`".  Wrong-numbered arguments (Section 3: "simply
  unsatisfiable, and not a syntax error"), arguments outside the lexical space of
  their datatype and arguments of the wrong type give `some false`; `none` only for
  `sin`/`cos`/`tan`, non-integer powers, and tuples with an `xsd:float`,
  `xsd:double` or unknown-datatype value (outside the list built-ins of 8.7). -/
def builtinCoreO (c : Context) (b : Builtin) (args : List Value) : Option Bool :=
  if !(b.arity.ok args.length) then some false
  else if b.category == .list then some (listCore b args)
  else if b.delegated then none
  else
    let ss := args.map Value.sem
    if ss.any Sem.isParam then none
    else if ss.any Sem.isBad then some false
    else semCore c b args ss

/-- The built-in relation as a Boolean, `false` where the parameter decides. -/
def builtinCore (c : Context) (b : Builtin) (args : List Value) : Bool :=
  (builtinCoreO c b args).getD false

/-- The relation of a built-in on a tuple of values, concrete part: `none` means
  "outside the concrete fragment, use the parameter". -/
def builtinConcrete (c : Context) (b : Builtin) (args : List Value) : Option Bool :=
  builtinCoreO c b args

/-- Does the relation of `b` on `args` consult the parameter `External.rel`? -/
def Builtin.usesParameter (c : Context) (b : Builtin) (args : List Value) : Bool :=
  (builtinCoreO c b args).isNone

/-- The relation `swrlb:b` on values: defined here where possible, the parameter
  `External.rel` (keyed by the built-in's URI) elsewhere.  Where the parameter
  decides, the derived comparisons keep the connection the text states:
  `notEqual` is "the negation of swrlb:equal", `lessThanOrEqual` is "less than
  ... or equal", `greaterThan` is "similarly" `lessThan` with the arguments
  swapped. -/
def builtinRel (E : External) (b : Builtin) (args : List Value) : Prop :=
  match builtinConcrete E.ctx b args with
  | some v => v = true
  | none =>
    match b, args with
    | .notEqual, [x, y] => ¬ E.rel Builtin.equal.uri [x, y]
    | .lessThanOrEqual, [x, y] => E.rel Builtin.lessThan.uri [x, y] ∨ E.rel Builtin.equal.uri [x, y]
    | .greaterThan, [x, y] => E.rel Builtin.lessThan.uri [y, x]
    | .greaterThanOrEqual, [x, y] =>
        E.rel Builtin.lessThan.uri [y, x] ∨ E.rel Builtin.equal.uri [x, y]
    | _, _ => E.rel b.uri args

/-! ## Checks -/

/-- A regular-expression engine that treats the pattern as a literal string.
  Only used to exercise the plumbing in examples; NOT the XQuery dialect. -/
def literalEngine : RegexEngine where
  isMatch p s := p == s
  replace s _ _ := s
  tokenize s _ := [s]

/-- The ASCII case mapping (`Char.toUpper`, `Char.toLower`): a stand-in for the
  Unicode tables, correct on ASCII only. -/
def asciiCaseMapping : CaseMapping where
  upper := upperStr
  lower := lowerStr

/-- The context used by the examples: literal regular expressions, ASCII case
  mapping, implicit timezone UTC. -/
def defaultContext : Context where
  regex := literalEngine
  caseMap := asciiCaseMapping
  implicitTimezone := 0

private def n (k : Int) : Value := .int k
private def s (x : String) : Value := .str x
private def sat (b : Builtin) (args : List Value) : Bool := builtinCore defaultContext b args
private def dec (x : String) : Value := .ext (xsdNS ++ "decimal") x
private def xs (t x : String) : Value := .ext (xsdNS ++ t) x
private def xdt (t x : String) : Value := .ext (xdtNS ++ t) x
private def satTz (itz : Int) (b : Builtin) (args : List Value) : Bool :=
  builtinCore { defaultContext with implicitTimezone := itz } b args

/-- Section 8: 79 built-ins are listed (8.1: 6, 8.2: 17, 8.3: 1, 8.4: 17,
  8.5: 27, 8.6: 2, 8.7: 9). -/
theorem builtin_count : Builtin.all.length = 79 := by decide

/-- URIs identify built-ins uniquely and `ofURI?` inverts `uri`. -/
theorem ofURI_uri : Builtin.all.all (fun b => Builtin.ofURI? b.uri == some b) = true := by
  decide

example : Builtin.ofURI? "http://www.w3.org/2003/11/swrlb#multiply" = some .multiply := by decide

/-- Example 5.1-5 (`multiply`): inches = feet * 12. -/
example : sat .multiply [n 24, n 2, n 12] = true := by decide
/-- Example 5.1-6 (`greaterThanOrEqual`): total >= 500. -/
example : sat .greaterThanOrEqual [n 700, n 500] = true := by decide
example : sat .greaterThanOrEqual [n 100, n 500] = false := by decide
/-- Section 3: `builtIn(op:numeric-add ?x 5)` is simply unsatisfiable (wrong
  number of arguments); here the analogue for `swrlb:add`. -/
example : sat .add [n 5] = false := by decide
example : sat .add [n 5, n 2, n 3] = true := by decide
example : sat .add [n 6, n 2, n 3] = false := by decide
example : sat .subtract [n (-1), n 2, n 3] = true := by decide
/-- `mod`: "the sign of the result is the sign of the dividend". -/
example : sat .mod [n (-1), n (-7), n 2] = true := by decide
example : sat .mod [n 1, n 7, n (-2)] = true := by decide
example : sat .integerDivide [n (-3), n (-7), n 2] = true := by decide
/-- "(a idiv b)*b+(a mod b) is equal to a". -/
theorem idiv_mod_identity (a b : Int) (_h : b ≠ 0) :
    Int.tdiv a b * b + Int.tmod a b = a := by
  rw [Int.mul_comm]; exact Int.mul_tdiv_add_tmod a b
example : sat .mod [n 0, n 5, n 0] = false := by decide
example : sat .pow [n 8, n 2, n 3] = true := by decide
example : sat .pow [n 1, n 1, n (-3)] = true := by decide
example : sat .pow [n 0, n 2, n (-3)] = false := by decide
example : sat .unaryMinus [n (-4), n 4] = true := by decide
example : sat .abs [n 4, n (-4)] = true := by decide
example : sat .divide [n 3, n 6, n 2] = true := by decide
example : sat .roundHalfToEven [n 40, n 35, n (-1)] = true := by decide
example : sat .roundHalfToEven [n 20, n 25, n (-1)] = true := by decide
/-- comparisons and strings, untyped literals -/
example : sat .lessThan [s "a", s "b"] = true := by decide
example : sat .lessThan [.plain "a" (some "en"), .plain "b" (some "de")] = false := by decide
example : sat .lessThan [.plain "a" (some "en"), .plain "b" (some "en")] = true := by decide
example : sat .lessThan [.bool false, .bool true] = false := by decide
example : sat .equal [.list [n 1], .list [n 1]] = true := by decide
example : sat .notEqual [n 1, n 2] = true := by decide
example : sat .booleanNot [.bool true, .bool false] = true := by decide
example : sat .booleanNot [.bool true, .bool true] = false := by decide
/-- 8.4, with the XQuery F&O reference examples of the underlying functions. -/
example : sat .stringConcat [s "abc", s "a", s "bc"] = true := by decide
example : sat .substring [s " car", s "motor car", n 6] = true := by decide
example : sat .substring [s "ada", s "metadata", n 4, n 3] = true := by decide
example : sat .stringLength [n 3, s "abc"] = true := by decide
example : sat .normalizeSpace [s "a b c", s "  a   b c "] = true := by decide
example : sat .upperCase [s "ABC", s "abc"] = true := by decide
example : sat .translate [s "BAr", s "bar", s "abc", s "ABC"] = true := by decide
example : sat .translate [s "AAA", s "--aaa--", s "abc-", s "ABC"] = true := by decide
example : sat .contains [s "tattoo", s "tat"] = true := by decide
example : sat .containsIgnoreCase [s "tattoo", s "TAT"] = true := by decide
example : sat .startsWith [s "tattoo", s "tat"] = true := by decide
example : sat .endsWith [s "tattoo", s "too"] = true := by decide
example : sat .substringBefore [s "t", s "tattoo", s "attoo"] = true := by decide
example : sat .substringAfter [s "too", s "tattoo", s "tat"] = true := by decide
example : sat .stringEqualIgnoreCase [s "Ab", s "aB"] = true := by decide
example : sat .«matches» [s "ab", s "ab"] = true := by decide
/-- 8.4 built-ins hold of xsd:strings only: an untyped literal does not
  satisfy `upperCase`. -/
example : sat .upperCase [.plain "ABC" none, .plain "abc" none] = false := by decide
/-- 8.7 lists. -/
example : sat .listConcat [.list [n 1, n 2, n 3], .list [n 1], .list [n 2, n 3]] = true := by decide
example : sat .member [n 2, .list [n 1, n 2]] = true := by decide
example : sat .length [n 2, .list [n 1, n 2]] = true := by decide
example : sat .first [n 1, .list [n 1, n 2]] = true := by decide
example : sat .rest [.list [n 2], .list [n 1, n 2]] = true := by decide
example : sat .rest [.list [], .list []] = false := by decide
example : sat .empty [.list []] = true := by decide
example : sat .sublist [.list [n 1, n 2, n 3], .list [n 2, n 3]] = true := by decide
example : sat .listIntersection [.list [n 2], .list [n 1, n 2], .list [n 2, n 3]] = true := by decide
example : sat .listSubtraction [.list [n 1], .list [n 1, n 2], .list [n 2, n 3]] = true := by decide

/-- A parameter instance in which every parametric relation is false. -/
def External.empty : External where
  ctx := defaultContext
  rel _ _ := False

/-- Delegated built-ins are decided by the parameter. -/
example : ¬ builtinRel External.empty .sin [n 0, n 0] := by
  have h : builtinConcrete External.empty.ctx .sin [n 0, n 0] = none := by
    show builtinCoreO defaultContext .sin [n 0, n 0] = none
    decide +kernel
  unfold builtinRel
  rw [h]
  intro h'; exact h'

/-- A concrete built-in is not influenced by the parameter. -/
theorem concrete_independent_of_rel (E F : External) (h : E.ctx = F.ctx) (b : Builtin)
    (args : List Value) (hc : (builtinConcrete E.ctx b args).isSome = true) :
    builtinRel E b args ↔ builtinRel F b args := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
  unfold builtinRel
  rw [← h, hv]

/-- Every built-in is in `Builtin.all`. -/
theorem Builtin.mem_all (b : Builtin) : b ∈ Builtin.all := by
  cases b <;> simp [Builtin.all]

/-- Lookup by URI inverts `Builtin.uri`. -/
theorem Builtin.ofURI?_uri (b : Builtin) : Builtin.ofURI? b.uri = some b := by
  have h := List.all_eq_true.mp ofURI_uri b (Builtin.mem_all b)
  exact beq_iff_eq.mp h

/-- Section 3: "it is not an error to use a built-in relation with a fixed
  arity with the wrong number of arguments ... simply unsatisfiable". -/
theorem builtinCore_wrong_arity (c : Context) (b : Builtin) (args : List Value)
    (h : b.arity.ok args.length = false) : builtinCore c b args = false := by
  unfold builtinCore builtinCoreO
  simp [h]

/-- A built-in with the wrong number of arguments is unsatisfiable, whatever
  the parameters. -/
theorem builtinRel_wrong_arity (E : External) (b : Builtin) (args : List Value)
    (h : b.arity.ok args.length = false) : ¬ builtinRel E b args := by
  unfold builtinRel builtinConcrete builtinCoreO
  simp [h]

/-- The relation of `greaterThanOrEqual` on two integers (used for Example 5.1-6). -/
theorem builtinCoreO_ge_int (c : Context) (a b : Int) :
    builtinCoreO c .greaterThanOrEqual [.int a, .int b] = some (decide (b ≤ a)) := by
  have h1 : builtinCoreO c .greaterThanOrEqual [.int a, .int b]
      = some (Q.lt (Q.ofInt b) (Q.ofInt a) || Q.eq (Q.ofInt a) (Q.ofInt b)) := rfl
  rw [h1]
  have : (Q.lt (Q.ofInt b) (Q.ofInt a) || Q.eq (Q.ofInt a) (Q.ofInt b)) = decide (b ≤ a) := by
    simp only [Q.lt, Q.eq, Q.ofInt, Int.natCast_one, Int.mul_one]
    rcases Int.lt_trichotomy b a with h | h | h
    · simp [h, Int.le_of_lt h]
    · subst h; simp
    · have h1 : ¬ b ≤ a := by omega
      have h2 : ¬ b < a := by omega
      have h3 : ¬ a = b := by omega
      simp [h1, h2, h3]
  rw [this]
end Owl2Verify.SemWeb.Full.Swrl
