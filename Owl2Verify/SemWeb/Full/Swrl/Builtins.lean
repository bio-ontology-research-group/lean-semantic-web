/-!
  Owl2Verify.SemWeb.Full.Swrl.Builtins
  Complete Lean translation, part 1 of 3, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  This part covers Section 8 (Built-Ins).  All 79 built-ins listed in Sections
  8.1 to 8.7 are enumerated (`Builtin`), with their identifying URI, their
  argument-count condition and a relation on data values.

  * Concrete (executable, decidable): comparisons (8.1), maths on integers (8.2),
    booleans (8.3), strings (8.4, the regular-expression ones through a
    parameter `RegexEngine`), lists (8.7).
  * Parameters (fields of `External`): maths on numeric types other than
    integers, `sin`/`cos`/`tan`, every built-in of 8.5 (date, time, duration)
    and 8.6 (URIs), the regular-expression engine, and the comparison/maths/
    string built-ins applied to values of types outside the concrete fragment.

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

/-- Everything Section 8 delegates to other specifications (XQuery/XPath
  Functions and Operators, XML Schema datatypes, RFC 3986) and that cannot be
  written in core Lean: the regular-expression engine and one relation on
  values for every built-in that has no concrete definition here
  (`Builtin.delegated`), or that is applied to an `ext` value. -/
structure External where
  regex : RegexEngine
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

/-- Built-ins whose relation is a PARAMETER (`External.rel`): all of 8.5 and
  8.6 (dates, times, durations, URIs; they need calendars and RFC 3986), and
  `sin`, `cos`, `tan` (they need real numbers). -/
def Builtin.delegated (b : Builtin) : Bool :=
  match b.category with
  | .dateTime | .uri => true
  | _ => b == .sin || b == .cos || b == .tan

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

/-- Split a character list into maximal runs of non-whitespace characters. -/
def words : List Char → List (List Char) → List Char → List (List Char)
  | [], acc, cur => if cur.isEmpty then acc.reverse else (cur.reverse :: acc).reverse
  | c :: cs, acc, cur =>
      if c.isWhitespace then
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

/-- Section 8.1, `swrlb:lessThan`: "Satisfied iff the first argument and the
  second argument are both in some implemented type and the first argument is
  less than the second argument according to a type-specific ordering ... The
  ordering function for the type of untyped literals is the partial order
  defined as string ordering when the language tags are the same (or both
  missing) and incomparable otherwise."  Implemented concretely: integers,
  xsd:strings (string ordering), untyped literals.  Booleans and lists have no
  ordering here. -/
def Value.lt : Value → Value → Bool
  | .int a, .int b => decide (a < b)
  | .str a, .str b => decide (a < b)
  | .plain a l, .plain b m => l == m && decide (a < b)
  | _, _ => false

/-- The concrete definitions.  Wrong-typed or wrong-numbered arguments give
  `false` (Section 3: "simply unsatisfiable, and not a syntax error"). -/
def builtinCore (re : RegexEngine) (b : Builtin) (args : List Value) : Bool :=
  if !(b.arity.ok args.length) then false else
  match b, args with
  -- 8.1
  | .equal, [x, y] => x == y
  | .notEqual, [x, y] => !(x == y)
  | .lessThan, [x, y] => Value.lt x y
  | .lessThanOrEqual, [x, y] => Value.lt x y || x == y
  | .greaterThan, [x, y] => Value.lt y x
  | .greaterThanOrEqual, [x, y] => Value.lt y x || x == y
  -- 8.2 (integers)
  | .add, x :: ys => match ints (x :: ys) with
      | some (a :: bs) => a == bs.foldl (· + ·) 0
      | _ => false
  | .multiply, x :: ys => match ints (x :: ys) with
      | some (a :: bs) => a == bs.foldl (· * ·) 1
      | _ => false
  | .subtract, [x, y, z] => match ints [x, y, z] with
      | some [a, b, c] => a == b - c
      | _ => false
  | .divide, [x, y, z] => match ints [x, y, z] with
      | some [a, b, c] => c != 0 && a * c == b
      | _ => false
  | .integerDivide, [x, y, z] => match ints [x, y, z] with
      | some [a, b, c] => c != 0 && a == Int.tdiv b c
      | _ => false
  | .mod, [x, y, z] => match ints [x, y, z] with
      | some [a, b, c] => c != 0 && a == Int.tmod b c
      | _ => false
  | .pow, [x, y, z] => match ints [x, y, z] with
      | some [a, b, c] => (intPow b c) == some a
      | _ => false
  | .unaryPlus, [x, y] => match ints [x, y] with
      | some [a, b] => a == b
      | _ => false
  | .unaryMinus, [x, y] => match ints [x, y] with
      | some [a, b] => a == -b
      | _ => false
  | .abs, [x, y] => match ints [x, y] with
      | some [a, b] => a == (b.natAbs : Int)
      | _ => false
  | .ceiling, [x, y] | .floor, [x, y] | .round, [x, y] => match ints [x, y] with
      | some [a, b] => a == b
      | _ => false
  | .roundHalfToEven, [x, y] => match ints [x, y] with
      | some [a, b] => a == b
      | _ => false
  | .roundHalfToEven, [x, y, p] => match ints [x, y, p] with
      | some [a, b, c] =>
          if 0 ≤ c then a == b else a == roundHalfEven b (10 ^ c.natAbs)
      | _ => false
  -- 8.3
  | .booleanNot, [.bool a, .bool b] => a != b
  -- 8.4 (xsd:strings only)
  | .stringEqualIgnoreCase, [.str x, .str y] => lowerStr x == lowerStr y
  | .stringConcat, .str x :: ys => match strs ys with
      | some ss => x == String.join ss
      | none => false
  | .substring, [.str x, .str s, .int st] => x == substringStr s st none
  | .substring, [.str x, .str s, .int st, .int ln] => x == substringStr s st (some ln)
  | .stringLength, [.int n, .str s] => n == (s.length : Int)
  | .normalizeSpace, [.str x, .str s] => x == normalizeSpaceStr s
  | .upperCase, [.str x, .str s] => x == upperStr s
  | .lowerCase, [.str x, .str s] => x == lowerStr s
  | .translate, [.str x, .str s, .str m, .str t] => x == translateStr s m t
  | .contains, [.str x, .str y] => containsList x.toList y.toList
  | .containsIgnoreCase, [.str x, .str y] =>
      containsList (lowerStr x).toList (lowerStr y).toList
  | .startsWith, [.str x, .str y] => y.toList.isPrefixOf x.toList
  | .endsWith, [.str x, .str y] => y.toList.reverse.isPrefixOf x.toList.reverse
  | .substringBefore, [.str x, .str s, .str t] => x == substringBeforeStr s t
  | .substringAfter, [.str x, .str s, .str t] => x == substringAfterStr s t
  | .«matches», [.str x, .str p] => re.isMatch p x
  | .replace, [.str x, .str s, .str p, .str r] => x == re.replace s p r
  | .tokenize, [x, .str s, .str p] =>
      x == .list ((re.tokenize s p).map Value.str)
  -- 8.7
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

/-- The relation of a built-in on a tuple of values, concrete part: `none`
  means "outside the concrete fragment, use the parameter".  That happens for
  the delegated built-ins (`Builtin.delegated`) and for comparison, maths and
  string built-ins with an `ext` argument (a value of a datatype outside the
  concrete fragment, e.g. a decimal). -/
def builtinConcrete (re : RegexEngine) (b : Builtin) (args : List Value) : Option Bool :=
  if b.delegated then none
  else if (b.category == .comparison || b.category == .math || b.category == .string)
      && args.any Value.isExt then none
  else some (builtinCore re b args)

/-- The relation `swrlb:b` on values: concrete where defined here, the
  parameter `External.rel` (keyed by the built-in's URI) elsewhere. -/
def builtinRel (E : External) (b : Builtin) (args : List Value) : Prop :=
  match builtinConcrete E.regex b args with
  | some v => v = true
  | none => E.rel b.uri args

/-! ## Checks -/

/-- A regular-expression engine that treats the pattern as a literal string.
  Only used to exercise the plumbing in examples; NOT the XQuery dialect. -/
def literalEngine : RegexEngine where
  isMatch p s := p == s
  replace s _ _ := s
  tokenize s _ := [s]

private def n (k : Int) : Value := .int k
private def s (x : String) : Value := .str x
private def sat (b : Builtin) (args : List Value) : Bool := builtinCore literalEngine b args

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

/-- A parameter instance in which every delegated built-in is unsatisfiable. -/
def External.empty : External where
  regex := literalEngine
  rel _ _ := False

/-- Delegated built-ins are decided by the parameter. -/
example : ¬ builtinRel External.empty .date [.ext "xsd:date" "2004-05-21", n 2004, n 5, n 21, n 0] := by
  intro h; exact h

/-- A concrete built-in is not influenced by the parameter. -/
theorem concrete_independent_of_rel (E F : External) (h : E.regex = F.regex) (b : Builtin)
    (args : List Value) (hb : b.delegated = false)
    (hx : args.any Value.isExt = false) :
    builtinRel E b args ↔ builtinRel F b args := by
  unfold builtinRel builtinConcrete
  rw [← h]
  simp [hb, hx]

/-- Every built-in is in `Builtin.all`. -/
theorem Builtin.mem_all (b : Builtin) : b ∈ Builtin.all := by
  cases b <;> simp [Builtin.all]

/-- Lookup by URI inverts `Builtin.uri`. -/
theorem Builtin.ofURI?_uri (b : Builtin) : Builtin.ofURI? b.uri = some b := by
  have h := List.all_eq_true.mp ofURI_uri b (Builtin.mem_all b)
  exact beq_iff_eq.mp h

/-- Section 3: "it is not an error to use a built-in relation with a fixed
  arity with the wrong number of arguments ... simply unsatisfiable". -/
theorem builtinCore_wrong_arity (re : RegexEngine) (b : Builtin) (args : List Value)
    (h : b.arity.ok args.length = false) : builtinCore re b args = false := by
  unfold builtinCore
  simp [h]

/-- A concrete built-in with the wrong number of arguments is unsatisfiable,
  whatever the parameters. -/
theorem builtinRel_wrong_arity (E : External) (b : Builtin) (args : List Value)
    (hd : b.delegated = false) (hx : args.any Value.isExt = false)
    (h : b.arity.ok args.length = false) : ¬ builtinRel E b args := by
  unfold builtinRel builtinConcrete
  simp [hd, hx, builtinCore_wrong_arity E.regex b args h]

end Owl2Verify.SemWeb.Full.Swrl
