import Owl2Verify.SemWeb.Full.Swrl.Builtins

/-!
  Owl2Verify.SemWeb.Full.Swrl.BuiltinChecks
  Complete Lean translation (completion pass), part 1b, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Checks of the relations of Section 8 against the worked examples of the XQuery 1.0
  and XPath 2.0 Functions and Operators draft (23 July 2004) and of RFC 3986, stated through
  the built-ins of SWRL.  Every example is closed by the kernel (`decide +kernel`).
-/

namespace Owl2Verify.SemWeb.Full.Swrl

private def n (k : Int) : Value := .int k
private def s (x : String) : Value := .str x
private def sat (b : Builtin) (args : List Value) : Bool := builtinCore defaultContext b args
private def dec (x : String) : Value := .ext (xsdNS ++ "decimal") x
private def xs (t x : String) : Value := .ext (xsdNS ++ t) x
private def xdt (t x : String) : Value := .ext (xdtNS ++ t) x
private def satTz (itz : Int) (b : Builtin) (args : List Value) : Bool :=
  builtinCore { defaultContext with implicitTimezone := itz } b args

/-! ### Completion pass: decimals, rounding, the F&O examples -/

/-- 8.1 on values: the integer 1 and the decimal 1.0 are the same (and not the
  string "1"); decimals compare by value. -/
example : sat .equal [n 1, dec "1.0"] = true := by decide +kernel
example : sat .notEqual [n 1, dec "1.0"] = false := by decide +kernel
example : sat .equal [n 1, s "1"] = false := by decide +kernel
example : sat .lessThan [dec "0.5", n 1] = true := by decide +kernel
example : sat .lessThanOrEqual [n 1, dec "1.00"] = true := by decide +kernel
example : sat .greaterThan [dec "2.5", dec "2.49"] = true := by decide +kernel
/-- A literal outside the lexical space has no value. -/
example : sat .equal [dec "1e3", dec "1e3"] = false := by decide +kernel
/-- 8.2 on decimals: F&O 6.2.6.1 `op:numeric-mod(4.5,1.2)` is 0.9; 6.2.5.1 `(-3.5, 3)` idiv is -1. -/
example : sat .mod [dec "0.9", dec "4.5", dec "1.2"] = true := by decide +kernel
example : sat .integerDivide [n (-1), dec "-3.5", n 3] = true := by decide +kernel
example : sat .divide [dec "0.5", n 1, n 2] = true := by decide +kernel
example : sat .divide [n 1, n 1, n 0] = false := by decide +kernel
example : sat .add [dec "0.3", dec "0.1", dec "0.2"] = true := by decide +kernel
example : sat .multiply [dec "0.06", dec "0.2", dec "0.3"] = true := by decide +kernel
example : sat .subtract [dec "0.1", dec "0.3", dec "0.2"] = true := by decide +kernel
example : sat .pow [dec "0.25", dec "0.5", n 2] = true := by decide +kernel
example : sat .pow [n 4, dec "0.5", n (-2)] = true := by decide +kernel
example : sat .unaryMinus [dec "-1.5", dec "1.5"] = true := by decide +kernel
example : sat .abs [dec "10.5", dec "-10.5"] = true := by decide +kernel
/-- F&O 6.4: ceiling and floor of ±10.5; `fn:round(2.5)=3`, `fn:round(-2.5)=-2`,
  `fn:round(2.4999)=2`. -/
example : sat .ceiling [n 11, dec "10.5"] = true ∧ sat .ceiling [n (-10), dec "-10.5"] = true := by decide +kernel
example : sat .floor [n 10, dec "10.5"] = true ∧ sat .floor [n (-11), dec "-10.5"] = true := by decide +kernel
example : sat .round [n 3, dec "2.5"] = true ∧ sat .round [n (-2), dec "-2.5"] = true ∧
    sat .round [n 2, dec "2.4999"] = true := by decide +kernel
/-- F&O 6.4.5.1: `fn:round-half-to-even(0.5)=0`, `(1.5)=2`, `(2.5)=2`,
  `(35612.25, -2)=35600`; with a decimal precision it is not satisfied. -/
example : sat .roundHalfToEven [n 0, dec "0.5"] = true ∧ sat .roundHalfToEven [n 2, dec "1.5"] = true ∧
    sat .roundHalfToEven [n 2, dec "2.5"] = true ∧
    sat .roundHalfToEven [n 35600, dec "35612.25", n (-2)] = true := by decide +kernel
example : sat .roundHalfToEven [dec "3567.81", dec "3567.812", n 2] = true := by decide +kernel
/-- The transcendental functions are parameters. -/
example : Builtin.usesParameter defaultContext .sin [n 0, n 0] = true := by decide +kernel
/-- `xsd:float` and `xsd:double` are parameters (IEEE 754 rounding). -/
example : Builtin.usesParameter defaultContext .add [xs "double" "0.3", xs "double" "0.1", xs "double" "0.2"]
    = true := by decide +kernel
/-- The same holds for a datatype unknown here. -/
example : Builtin.usesParameter defaultContext .equal [.ext "http://example.org/dt" "a", n 1] = true := by decide +kernel
/-- Non-integer powers are parameters, integer powers are not. -/
example : Builtin.usesParameter defaultContext .pow [n 2, n 4, dec "0.5"] = true := by decide +kernel
example : Builtin.usesParameter defaultContext .pow [n 16, n 4, n 2] = false := by decide +kernel

/-! 8.4 with `fn:substring` rounding (F&O 7.4.3.1) -/
example : sat .substring [s "234", s "12345", dec "1.5", dec "2.6"] = true := by decide +kernel
example : sat .substring [s "12", s "12345", n 0, n 3] = true := by decide +kernel
example : sat .substring [s "", s "12345", n 5, n (-3)] = true := by decide +kernel
example : sat .substring [s "1", s "12345", n (-3), n 5] = true := by decide +kernel
example : sat .substring [s "12345", s "12345", n (-42)] = true := by decide +kernel
/-- F&O 7.4.9.1 `fn:translate("abcdabc", "abc", "AB")` is "ABdAB". -/
example : sat .translate [s "ABdAB", s "abcdabc", s "abc", s "AB"] = true := by decide +kernel
/-- F&O 7.4.5.1 `fn:normalize-space`. -/
example : sat .normalizeSpace [s "The wealthy curled darlings of our nation.",
    s " The  wealthy curled darlings of   our  nation. "] = true := by decide +kernel
/-- Types derived from xsd:string are strings (F&O 7.1). -/
example : sat .stringLength [n 3, xs "token" "abc"] = true := by decide +kernel
/-- `fn:starts-with`/`ends-with`/`contains` with the empty string. -/
example : sat .contains [s "abc", s ""] = true ∧ sat .startsWith [s "", s ""] = true := by decide +kernel

/-! 8.5: durations (F&O 10.5), dates and times (F&O 10.3, 10.7) -/
example : sat .yearMonthDuration [xdt "yearMonthDuration" "P14M", n 1, n 2] = true := by decide +kernel
example : sat .yearMonthDuration [xs "duration" "P1Y2M", n 1, n 2] = true := by decide +kernel
example : sat .dayTimeDuration [xdt "dayTimeDuration" "P3DT10H30M", n 3, n 10, n 30, n 0] = true := by decide +kernel
example : sat .dayTimeDuration [xdt "dayTimeDuration" "PT90M", n 0, n 1, n 30, n 0] = true := by decide +kernel
example : sat .dateTime [xs "dateTime" "2002-10-10T12:00:00-05:00", n 2002, n 10, n 10, n 12, n 0, n 0, s "-05:00"]
    = true := by decide +kernel
example : sat .dateTime [xs "dateTime" "2002-10-10T12:00:00", n 2002, n 10, n 10, n 12, n 0, n 0, s ""]
    = true := by decide +kernel
example : sat .date [xs "date" "2004-05-21Z", n 2004, n 5, n 21, s "Z"] = true := by decide +kernel
example : sat .time [xs "time" "13:20:00.5+01:00", n 13, n 20, dec "0.5", n 60] = true := by decide +kernel
/-- F&O 10.5.1.1 (`P2Y11M + P3Y3M` is 6 years 2 months), 10.5.2.1 (minus 4 months). -/
example : sat .addYearMonthDurations [xdt "yearMonthDuration" "P6Y2M", xdt "yearMonthDuration" "P2Y11M",
    xdt "yearMonthDuration" "P3Y3M"] = true := by decide +kernel
example : sat .subtractYearMonthDurations [xdt "yearMonthDuration" "-P4M", xdt "yearMonthDuration" "P2Y11M",
    xdt "yearMonthDuration" "P3Y3M"] = true := by decide +kernel
/-- F&O 10.5.3.1: `P2Y11M * 2.3` is 6 years 9 months (with the exact decimal 2.3). -/
example : sat .multiplyYearMonthDuration [xdt "yearMonthDuration" "P6Y9M", xdt "yearMonthDuration" "P2Y11M", dec "2.3"]
    = true := by decide +kernel
/-- F&O 10.5.4.1: `P2Y11M div 1.5` is 1 year 11 months. -/
example : sat .divideYearMonthDurations [xdt "yearMonthDuration" "P1Y11M", xdt "yearMonthDuration" "P2Y11M", dec "1.5"]
    = true := by decide +kernel
/-- F&O 10.5.6.1 to 10.5.9.1. -/
example : sat .addDayTimeDurations [xdt "dayTimeDuration" "P8DT5M", xdt "dayTimeDuration" "P2DT12H5M",
    xdt "dayTimeDuration" "P5DT12H"] = true := by decide +kernel
example : sat .subtractDayTimeDurations [xdt "dayTimeDuration" "P1DT1H30M", xdt "dayTimeDuration" "P2DT12H",
    xdt "dayTimeDuration" "P1DT10H30M"] = true := by decide +kernel
example : sat .multiplyDayTimeDurations [xdt "dayTimeDuration" "PT4H33M", xdt "dayTimeDuration" "PT2H10M", dec "2.1"]
    = true := by decide +kernel
example : sat .divideDayTimeDuration [xdt "dayTimeDuration" "PT17H40M7S", xdt "dayTimeDuration" "P1DT2H30M10.5S",
    dec "1.5"] = true := by decide +kernel
/-- F&O 10.3.7.1 `op:dateTime-equal` (implicit timezone -5:00) through `swrlb:equal`. -/
example : satTz (-300) .equal [xs "dateTime" "2002-04-02T12:00:00", xs "dateTime" "2002-04-02T23:00:00+06:00"]
    = true := by decide +kernel
example : satTz (-300) .equal [xs "dateTime" "2002-04-02T12:00:00", xs "dateTime" "2002-04-02T17:00:00"]
    = false := by decide +kernel
example : satTz (-300) .lessThan [xs "time" "11:00:00", xs "time" "17:00:00"] = true := by decide +kernel
example : satTz (-300) .lessThan [xs "time" "23:00:00", xs "time" "01:00:00-01:00"] = false := by decide +kernel
example : sat .lessThan [xdt "dayTimeDuration" "PT1H", xdt "dayTimeDuration" "PT61M"] = true := by decide +kernel
example : sat .equal [xdt "yearMonthDuration" "P1Y", xdt "yearMonthDuration" "P12M"] = true := by decide +kernel
example : sat .equal [xs "gYear" "2004", xs "gYear" "2004"] = true ∧
    sat .equal [xs "gMonthDay" "--02-29", xs "gMonthDay" "--02-29"] = true := by decide +kernel
/-- Different families are not the same, and `g` types have no order. -/
example : sat .equal [xs "date" "2004-05-21Z", xs "dateTime" "2004-05-21T00:00:00Z"] = false := by decide +kernel
example : sat .lessThan [xs "gYear" "2003", xs "gYear" "2004"] = false := by decide +kernel
/-- F&O 10.7.6.1 to 10.7.9.1. -/
example : sat .addYearMonthDurationToDateTime [xs "dateTime" "2001-12-30T11:12:00", xs "dateTime" "2000-10-30T11:12:00",
    xdt "yearMonthDuration" "P1Y2M"] = true := by decide +kernel
example : sat .addDayTimeDurationToDateTime [xs "dateTime" "2000-11-02T12:27:00", xs "dateTime" "2000-10-30T11:12:00",
    xdt "dayTimeDuration" "P3DT1H15M"] = true := by decide +kernel
example : sat .subtractYearMonthDurationFromDateTime [xs "dateTime" "1999-08-30T11:12:00",
    xs "dateTime" "2000-10-30T11:12:00", xdt "yearMonthDuration" "P1Y2M"] = true := by decide +kernel
example : sat .subtractDayTimeDurationFromDateTime [xs "dateTime" "2000-10-27T09:57:00",
    xs "dateTime" "2000-10-30T11:12:00", xdt "dayTimeDuration" "P3DT1H15M"] = true := by decide +kernel
/-- F&O 10.7.10.1 to 10.7.13.1. -/
example : sat .addYearMonthDurationToDate [xs "date" "2001-12-30", xs "date" "2000-10-30",
    xdt "yearMonthDuration" "P1Y2M"] = true := by decide +kernel
example : sat .addDayTimeDurationToDate [xs "date" "2004-11-01", xs "date" "2004-10-30",
    xdt "dayTimeDuration" "P2DT2H30M0S"] = true := by decide +kernel
example : sat .subtractYearMonthDurationFromDate [xs "date" "1999-02-28", xs "date" "2000-02-29",
    xdt "yearMonthDuration" "P1Y"] = true := by decide +kernel
example : sat .subtractDayTimeDurationFromDate [xs "date" "2000-10-26", xs "date" "2000-10-30",
    xdt "dayTimeDuration" "P3DT1H15M"] = true := by decide +kernel
/-- F&O 10.7.14.1 and 10.7.15.1. -/
example : sat .addDayTimeDurationToTime [xs "time" "12:27:00", xs "time" "11:12:00",
    xdt "dayTimeDuration" "P3DT1H15M"] = true := by decide +kernel
example : sat .addDayTimeDurationToTime [xs "time" "02:27:00", xs "time" "23:12:00",
    xdt "dayTimeDuration" "P1DT3H15M"] = true := by decide +kernel
example : sat .subtractDayTimeDurationFromTime [xs "time" "22:10:00", xs "time" "08:20:00",
    xdt "dayTimeDuration" "P23DT10H10M"] = true := by decide +kernel
/-- F&O 10.7.1.1 (first two examples), 10.7.2.1, 10.7.4.1 and 10.7.5.1. -/
example : sat .subtractDateTimesYieldingYearMonthDuration [xdt "yearMonthDuration" "P11M",
    xs "dateTime" "2000-10-30T11:12:00", xs "dateTime" "1999-11-28T09:00:00"] = true := by decide +kernel
example : sat .subtractDateTimesYieldingYearMonthDuration [xdt "yearMonthDuration" "P0M",
    xs "dateTime" "2004-04-30T00:00:00", xs "dateTime" "2004-03-31T09:00:00"] = true := by decide +kernel
example : satTz (-300) .subtractDateTimesYieldingDayTimeDuration [xdt "dayTimeDuration" "P337DT2H12M",
    xs "dateTime" "2000-10-30T06:12:00", xs "dateTime" "1999-11-28T09:00:00Z"] = true := by decide +kernel
example : sat .subtractDates [xdt "dayTimeDuration" "P337D", xs "date" "2000-10-30", xs "date" "1999-11-28"]
    = true := by decide +kernel
/-- F&O 10.7.4.1, second example: the draft says 336 days; the definition gives
  336 days 19 hours (the later Recommendation says so too; Observations). -/
example : satTz 300 .subtractDates [xdt "dayTimeDuration" "P336DT19H", xs "date" "2000-10-30", xs "date" "1999-11-28Z"]
    = true := by decide +kernel
example : satTz (-300) .subtractTimes [xdt "dayTimeDuration" "PT2H12M", xs "time" "11:12:00Z", xs "time" "04:00:00"]
    = true := by decide +kernel

/-! 8.6: RFC 3986 -/
example : sat .resolveURI [.ext (xsdNS ++ "anyURI") "http://a/b/g", .ext (xsdNS ++ "anyURI") "../g",
    .ext (xsdNS ++ "anyURI") "http://a/b/c/d;p?q"] = true := by decide +kernel
example : sat .resolveURI [s "http://a/g", s "../../../g", s "http://a/b/c/d;p?q"] = true := by decide +kernel
example : sat .anyURI [s "http://example.org:8080/a?q#f", s "http", s "example.org", n 8080, s "/a", s "q", s "f"]
    = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Swrl
