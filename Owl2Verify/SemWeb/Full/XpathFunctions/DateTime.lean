import Owl2Verify.SemWeb.Full.XpathFunctions.Lexical

/-!
# F&O 3.1 §8 and §9: durations, dates and times

§8.2 comparisons, §8.3 component extraction, §8.4 arithmetic on durations; §9.3 fn:dateTime,
§9.4 comparisons, §9.5 component extraction, §9.6 timezone adjustment, §9.7 arithmetic.

Modelling notes.
* The implicit timezone of the dynamic context (XPath C.2) is an explicit argument `itz` (minutes).
* Values are unbounded: the overflow errors FODT0001 / FODT0002 of §9.1.1 / §9.7.1 arise only
  from multiplying or dividing a duration by an infinity or a zero, where the text says "the
  result overflows".
* xs:dayTimeDuration division by a double whose exact quotient is not a decimal uses the
  implementation-defined decimal precision `DecimalModel.divRound`.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §8.2 comparison operators on durations -/

/-- §8.2.1 op:yearMonthDuration-less-than: "If the number of months in the value of $arg1 is
numerically less than the number of months in the value of $arg2, the function returns true." -/
def yearMonthDurationLessThan (a b : Duration) : Bool := a.months < b.months
/-- §8.2.2 op:yearMonthDuration-greater-than = less-than with the arguments swapped. -/
def yearMonthDurationGreaterThan (a b : Duration) : Bool := yearMonthDurationLessThan b a
/-- §8.2.3 op:dayTimeDuration-less-than: compares the numbers of seconds. -/
def dayTimeDurationLessThan (a b : Duration) : Bool := decide (a.seconds < b.seconds)
/-- §8.2.4 op:dayTimeDuration-greater-than. -/
def dayTimeDurationGreaterThan (a b : Duration) : Bool := dayTimeDurationLessThan b a
/-- §8.2.5 op:duration-equal: "the function returns true if the months and seconds values of the
two durations are equal". -/
def durationEqual (a b : Duration) : Bool := a.months == b.months && decide (a.seconds = b.seconds)

/-- §8.2.5 examples: P1Y = P12M, PT24H = P1D, P1Y ≠ P365D, yMD P0Y = dTD P0D, yMD P1Y ≠
dTD P365D, P2Y = P24M, P10D = PT240H, P2Y0M0DT0H0M0S = P24M, P0Y0M10D = PT240H. -/
theorem duration_equal_examples :
    durationEqual (du "P1Y") (du "P12M") = true ∧
    durationEqual (du "PT24H") (du "P1D") = true ∧
    durationEqual (du "P1Y") (du "P365D") = false ∧
    durationEqual (du "P0Y") (du "P0D") = true ∧
    durationEqual (du "P1Y") (du "P365D") = false ∧
    durationEqual (du "P2Y") (du "P24M") = true ∧
    durationEqual (du "P10D") (du "PT240H") = true ∧
    durationEqual (du "P2Y0M0DT0H0M0S") (du "P24M") = true ∧
    durationEqual (du "P0Y0M10D") (du "PT240H") = true := by
  decide +kernel

/-! ## §8.3 component extraction functions on durations -/

/-- §8.3.1 fn:years-from-duration "($months idiv 12)". -/
def yearsFromDuration (d : Duration) : Int := d.fields.year
/-- §8.3.2 fn:months-from-duration "($months mod 12)". -/
def monthsFromDuration (d : Duration) : Int := d.fields.month
/-- §8.3.3 fn:days-from-duration "($seconds idiv 86400)". -/
def daysFromDuration (d : Duration) : Int := d.fields.day
/-- §8.3.4 fn:hours-from-duration "($seconds mod 86400) idiv 3600". -/
def hoursFromDuration (d : Duration) : Int := d.fields.hour
/-- §8.3.5 fn:minutes-from-duration "($seconds mod 3600) idiv 60". -/
def minutesFromDuration (d : Duration) : Int := d.fields.minute
/-- §8.3.6 fn:seconds-from-duration "($seconds mod 60) as an xs:decimal". -/
def secondsFromDuration (d : Duration) : Rat := d.fields.second

/-- §8.3 examples: years-from-duration(P20Y15M) = 21, (-P15M) = -1, (-P2DT15H) = 0;
months-from-duration(P20Y15M) = 3, (-P20Y18M) = -6, (-P2DT15H0M0S) = 0; days-from-duration
(P3DT10H) = 3, (P3DT55H) = 5, (P3Y5M) = 0; hours-from-duration(P3DT10H) = 10,
(P3DT12H32M12S) = 12, (PT123H) = 3, (-P3DT10H) = -10; minutes-from-duration(P3DT10H) = 0,
(-P5DT12H30M) = -30; seconds-from-duration(P3DT10H12.5S) = 12.5, (-PT256S) = -16.0. -/
theorem duration_component_examples :
    yearsFromDuration (du "P20Y15M") = 21 ∧ yearsFromDuration (du "-P15M") = -1 ∧
    yearsFromDuration (du "-P2DT15H") = 0 ∧
    monthsFromDuration (du "P20Y15M") = 3 ∧ monthsFromDuration (du "-P20Y18M") = -6 ∧
    monthsFromDuration (du "-P2DT15H0M0S") = 0 ∧
    daysFromDuration (du "P3DT10H") = 3 ∧ daysFromDuration (du "P3DT55H") = 5 ∧
    daysFromDuration (du "P3Y5M") = 0 ∧
    hoursFromDuration (du "P3DT10H") = 10 ∧ hoursFromDuration (du "P3DT12H32M12S") = 12 ∧
    hoursFromDuration (du "PT123H") = 3 ∧ hoursFromDuration (du "-P3DT10H") = -10 ∧
    minutesFromDuration (du "P3DT10H") = 0 ∧ minutesFromDuration (du "-P5DT12H30M") = -30 ∧
    secondsFromDuration (du "P3DT10H12.5S") = 25/2 ∧ secondsFromDuration (du "-PT256S") = -16 := by
  decide +kernel

/-! ## §8.4 arithmetic operators on durations -/

/-- §8.4.1 op:add-yearMonthDurations. -/
def addYearMonthDurations (a b : Duration) : Duration := ⟨a.months + b.months, 0⟩
/-- §8.4.2 op:subtract-yearMonthDurations. -/
def subtractYearMonthDurations (a b : Duration) : Duration := ⟨a.months - b.months, 0⟩

/-- The value of a double operand (§8.4.3–8.4.4, 8.4.8–8.4.9 take `$arg2 as xs:double`): NaN
raises FOCA0005 ("A dynamic error is raised [err:FOCA0005] if $arg2 is NaN"). -/
inductive DblArg where
  | zero
  | inf
  | fin (q : Rat)
  deriving DecidableEq, Repr

/-- Classify a double operand. -/
def dblArg (x : FVal) : Res DblArg :=
  match x with
  | .nan => .err .FOCA0005
  | .zero _ => .ok .zero
  | .posInf => .ok .inf
  | .negInf => .ok .inf
  | .finite q => .ok (.fin q)

/-- §8.4.3 op:multiply-yearMonthDuration: "the xs:yearMonthDuration whose length in months is
equal to the result of applying the fn:round function to the value obtained by multiplying the
length in months of $arg1 by the value of $arg2. If $arg2 is positive or negative zero, the
result is a zero-length duration. If $arg2 is positive or negative infinity, the result
overflows" (FODT0002, §9.7.1). -/
def multiplyYearMonthDuration (a : Duration) (x : FVal) : Res Duration := do
  match ← dblArg x with
  | .zero => pure ⟨0, 0⟩
  | .inf => .err .FODT0002
  | .fin q => pure ⟨(roundHalfUp (a.months * q) 0).num, 0⟩

/-- §8.4.4 op:divide-yearMonthDuration: "the result of applying the fn:round function to the value
obtained by dividing the length in months of $arg1 by the value of $arg2. If $arg2 is positive or
negative infinity, the result is a zero-length duration. If $arg2 is positive or negative zero,
the result overflows". -/
def divideYearMonthDuration (a : Duration) (x : FVal) : Res Duration := do
  match ← dblArg x with
  | .zero => .err .FODT0002
  | .inf => pure ⟨0, 0⟩
  | .fin q => pure ⟨(roundHalfUp (a.months / q) 0).num, 0⟩

/-- §8.4.5 op:divide-yearMonthDuration-by-yearMonthDuration: "dividing the length in months of
$arg1 by the length in months of $arg2, according to the rules of the op:numeric-divide function
for integer operands". -/
def divideYearMonthDurationByYearMonthDuration (P : NumParams) (a b : Duration) : Res NumV :=
  numericDivide P (.int a.months) (.int b.months)

/-- §8.4.6 op:add-dayTimeDurations. -/
def addDayTimeDurations (a b : Duration) : Duration := ⟨0, a.seconds + b.seconds⟩
/-- §8.4.7 op:subtract-dayTimeDurations. -/
def subtractDayTimeDurations (a b : Duration) : Duration := ⟨0, a.seconds - b.seconds⟩

/-- §8.4.8 op:multiply-dayTimeDuration: "the xs:dayTimeDuration whose length in seconds is equal
to the length in seconds of $arg1 multiplied by the numeric value $arg2"; zero gives a
zero-length duration, an infinity overflows. -/
def multiplyDayTimeDuration (a : Duration) (x : FVal) : Res Duration := do
  match ← dblArg x with
  | .zero => pure ⟨0, 0⟩
  | .inf => .err .FODT0002
  | .fin q => pure ⟨0, a.seconds * q⟩

/-- §8.4.9 op:divide-dayTimeDuration: "the length in seconds of $arg1 divided by the numeric
value $arg2"; an infinity gives a zero-length duration, a zero overflows; a non-decimal quotient
is brought to the implementation's decimal precision. -/
def divideDayTimeDuration (P : NumParams) (a : Duration) (x : FVal) : Res Duration := do
  match ← dblArg x with
  | .zero => .err .FODT0002
  | .inf => pure ⟨0, 0⟩
  | .fin q => pure ⟨0, P.dm.divRound (a.seconds / q)⟩

/-- §8.4.10 op:divide-dayTimeDuration-by-dayTimeDuration: "The calculation is performed by
applying op:numeric-divide to the two xs:decimal operands." -/
def divideDayTimeDurationByDayTimeDuration (P : NumParams) (a b : Duration) : Res NumV :=
  numericDivide P (.dec a.seconds) (.dec b.seconds)

/-- §8.4 examples: P2Y11M + P3Y3M = P6Y2M; P2Y11M − P3Y3M = −P4M; P2Y11M × 2.3 = P6Y9M;
P2Y11M div 1.5 = P1Y11M; P3Y4M div −P1Y4M = −2.5; P3Y4M div P1M = 40; P2DT12H5M + P5DT12H =
P8DT5M; P2DT12H − P1DT10H30M = P1DT1H30M; PT2H10M × 2.1 = PT4H33M; P1DT2H30M10.5S div 1.5 =
PT17H40M7S; round-half-to-even(P2DT53M11S div P1DT10H, 4) = 1.4378; P2DT53M11S div PT1S =
175991.0. Doubles are read with the exact test model (2.3, 1.5, 2.1 taken at face value). -/
theorem duration_arithmetic_examples :
    addYearMonthDurations (du "P2Y11M") (du "P3Y3M") = du "P6Y2M" ∧
    subtractYearMonthDurations (du "P2Y11M") (du "P3Y3M") = du "-P4M" ∧
    multiplyYearMonthDuration (du "P2Y11M") (.finite (23/10)) = .ok (du "P6Y9M") ∧
    divideYearMonthDuration (du "P2Y11M") (.finite (3/2)) = .ok (du "P1Y11M") ∧
    divideYearMonthDurationByYearMonthDuration testNum (du "P3Y4M") (du "-P1Y4M")
      = .ok (.dec (-5/2)) ∧
    divideYearMonthDurationByYearMonthDuration testNum (du "P3Y4M") (du "P1M") = .ok (.dec 40) ∧
    addDayTimeDurations (du "P2DT12H5M") (du "P5DT12H") = du "P8DT5M" ∧
    subtractDayTimeDurations (du "P2DT12H") (du "P1DT10H30M") = du "P1DT1H30M" ∧
    multiplyDayTimeDuration (du "PT2H10M") (.finite (21/10)) = .ok (du "PT4H33M") ∧
    divideDayTimeDuration testNum (du "P1DT2H30M10.5S") (.finite (3/2)) = .ok (du "PT17H40M7S") ∧
    ((divideDayTimeDurationByDayTimeDuration testNum (du "P2DT53M11S") (du "P1DT10H")).toOption.map
      (fnRoundHalfToEven testNum · 4)) = some (.dec (14378/10000)) ∧
    divideDayTimeDurationByDayTimeDuration testNum (du "P2DT53M11S") (du "PT1S")
      = .ok (.dec 175991) := by
  decide +kernel

/-- §8.4.3 / §8.4.8 error and edge rules: NaN raises FOCA0005, zero gives a zero-length
duration, infinity overflows (FODT0002); §8.4.4 / §8.4.9: division by infinity gives zero,
division by zero overflows. -/
theorem duration_arithmetic_edges :
    multiplyYearMonthDuration (du "P1Y") .nan = .err .FOCA0005 ∧
    multiplyYearMonthDuration (du "P1Y") (.zero true) = .ok ⟨0, 0⟩ ∧
    multiplyDayTimeDuration (du "PT1S") .posInf = .err .FODT0002 ∧
    divideYearMonthDuration (du "P1Y") .negInf = .ok ⟨0, 0⟩ ∧
    divideDayTimeDuration testNum (du "PT1S") (.zero false) = .err .FODT0002 := by
  decide +kernel

/-! ## §9.3 constructing a dateTime -/

/-- §9.3.1 fn:dateTime: "an xs:dateTime whose date component is equal to $arg1 and whose time
component is equal to $arg2"; "If neither argument has a timezone, the result has no timezone. If
exactly one of the arguments has a timezone, or if both arguments have the same timezone, the
result has this timezone"; "[err:FORG0008] if the two arguments both have timezones and the
timezones are different". -/
def fnDateTime (date time : DT7) : Res DT7 :=
  let tz : Res (Option Int) :=
    match date.tz, time.tz with
    | none, none => .ok none
    | some a, none => .ok (some a)
    | none, some b => .ok (some b)
    | some a, some b => if a = b then .ok (some a) else .err .FORG0008
  tz.bind fun tz => .ok ⟨date.year, date.month, date.day, time.hour, time.minute, time.second, tz⟩

/-- §9.3.1 examples: dateTime(1999-12-31, 12:00:00) = 1999-12-31T12:00:00;
dateTime(1999-12-31, 24:00:00) = 1999-12-31T00:00:00; and the FORG0008 rule. -/
theorem fnDateTime_examples :
    fnDateTime (dA "1999-12-31") (tI "12:00:00") = .ok (dT "1999-12-31T12:00:00") ∧
    fnDateTime (dA "1999-12-31") (tI "24:00:00") = .ok (dT "1999-12-31T00:00:00") ∧
    fnDateTime (dA "1999-12-31Z") (tI "12:00:00+01:00") = .err .FORG0008 ∧
    fnDateTime (dA "1999-12-31Z") (tI "12:00:00") = .ok (dT "1999-12-31T12:00:00Z") := by
  decide +kernel

/-! ## §9.4 comparison operators on duration, date and time values -/

/-- §9.4.1 "If either $arg1 or $arg2 has no timezone component, the effective value of the
argument is obtained by substituting the implicit timezone from the dynamic evaluation context". -/
def effective (itz : Int) (v : DT7) : DT7 := if v.tz.isNone then { v with tz := some itz } else v

/-- §9.4.1 op:dateTime-equal: equality of the effective values "according to the algorithm defined
in section 3.2.7.4 of [XML Schema Part 2] ... for xs:dateTime values with timezones". -/
def dateTimeEqual (itz : Int) (a b : DT7) : Bool := xsdOrder (effective itz a) (effective itz b) == .eq
/-- §9.4.2 op:dateTime-less-than. -/
def dateTimeLessThan (itz : Int) (a b : DT7) : Bool :=
  xsdOrder (effective itz a) (effective itz b) == .lt
/-- §9.4.3 op:dateTime-greater-than = less-than with the arguments swapped. -/
def dateTimeGreaterThan (itz : Int) (a b : DT7) : Bool := dateTimeLessThan itz b a

/-- §9.4.4 "The starting instant of an xs:date is the xs:dateTime at time 00:00:00 on that date"
(the cast xs:dateTime($arg) of §19.1.4). -/
def dateStart (v : DT7) : DT7 := { v with hour := some 0, minute := some 0, second := some 0 }

/-- §9.4.4 op:date-equal "op:dateTime-equal(xs:dateTime($arg1), xs:dateTime($arg2))". -/
def dateEqual (itz : Int) (a b : DT7) : Bool := dateTimeEqual itz (dateStart a) (dateStart b)
/-- §9.4.5 op:date-less-than. -/
def dateLessThan (itz : Int) (a b : DT7) : Bool := dateTimeLessThan itz (dateStart a) (dateStart b)
/-- §9.4.6 op:date-greater-than. -/
def dateGreaterThan (itz : Int) (a b : DT7) : Bool := dateLessThan itz b a

/-- §9.4.7 "fn:dateTime(xs:date('1972-12-31'), $arg)": a time on the reference date. -/
def timeOnRefDate (v : DT7) : DT7 := { v with year := some 1972, month := some 12, day := some 31 }

/-- §9.4.7 op:time-equal. -/
def timeEqual (itz : Int) (a b : DT7) : Bool := dateTimeEqual itz (timeOnRefDate a) (timeOnRefDate b)
/-- §9.4.8 op:time-less-than. -/
def timeLessThan (itz : Int) (a b : DT7) : Bool :=
  dateTimeLessThan itz (timeOnRefDate a) (timeOnRefDate b)
/-- §9.4.9 op:time-greater-than. -/
def timeGreaterThan (itz : Int) (a b : DT7) : Bool := timeLessThan itz b a

/-- Fill the missing components of a g-type value from a template (§9.4.10–9.4.14): year, month,
day default to the template's, time to 00:00:00, timezone never filled in. -/
def fillFrom (y mo d : Int) (v : DT7) : DT7 :=
  ⟨some (v.year.getD y), some (v.month.getD mo), some (v.day.getD d), some 0, some 0, some 0, v.tz⟩

/-- §9.4.10 op:gYearMonth-equal: template "xxxx-xx-01T00:00:00". -/
def gYearMonthEqual (itz : Int) (a b : DT7) : Bool :=
  dateTimeEqual itz (fillFrom 1972 1 1 a) (fillFrom 1972 1 1 b)
/-- §9.4.11 op:gYear-equal: template "xxxx-01-01T00:00:00". -/
def gYearEqual (itz : Int) (a b : DT7) : Bool :=
  dateTimeEqual itz (fillFrom 1972 1 1 a) (fillFrom 1972 1 1 b)
/-- §9.4.12 op:gMonthDay-equal: template "1972-xx-xxT00:00:00". -/
def gMonthDayEqual (itz : Int) (a b : DT7) : Bool :=
  dateTimeEqual itz (fillFrom 1972 1 1 a) (fillFrom 1972 1 1 b)
/-- §9.4.13 op:gMonth-equal: template "1972-xx-01T00:00:00". -/
def gMonthEqual (itz : Int) (a b : DT7) : Bool :=
  dateTimeEqual itz (fillFrom 1972 1 1 a) (fillFrom 1972 1 1 b)
/-- §9.4.14 op:gDay-equal: template "1972-12-xxT00:00:00". -/
def gDayEqual (itz : Int) (a b : DT7) : Bool :=
  dateTimeEqual itz (fillFrom 1972 12 1 a) (fillFrom 1972 12 1 b)

/-- An implicit timezone of −05:00. -/
def tzm5 : Int := -300

/-- §9.4.1 examples (implicit timezone −05:00). -/
theorem dateTime_equal_examples :
    dateTimeEqual tzm5 (dT "2002-04-02T12:00:00-01:00") (dT "2002-04-02T17:00:00+04:00") = true ∧
    dateTimeEqual tzm5 (dT "2002-04-02T12:00:00") (dT "2002-04-02T23:00:00+06:00") = true ∧
    dateTimeEqual tzm5 (dT "2002-04-02T12:00:00") (dT "2002-04-02T17:00:00") = false ∧
    dateTimeEqual tzm5 (dT "2002-04-02T12:00:00") (dT "2002-04-02T12:00:00") = true ∧
    dateTimeEqual tzm5 (dT "2002-04-02T23:00:00-04:00") (dT "2002-04-03T02:00:00-01:00") = true ∧
    dateTimeEqual tzm5 (dT "1999-12-31T24:00:00") (dT "2000-01-01T00:00:00") = true ∧
    dateTimeEqual tzm5 (dT "2005-04-04T24:00:00") (dT "2005-04-04T00:00:00") = false := by
  decide +kernel

/-- §9.4.4–9.4.6 examples (date-equal, date-less-than, date-greater-than). -/
theorem date_comparison_examples :
    dateEqual tzm5 (dA "2004-12-25Z") (dA "2004-12-25+07:00") = false ∧
    dateEqual tzm5 (dA "2004-12-25-12:00") (dA "2004-12-26+12:00") = true ∧
    dateLessThan tzm5 (dA "2004-12-25Z") (dA "2004-12-25-05:00") = true ∧
    dateLessThan tzm5 (dA "2004-12-25-12:00") (dA "2004-12-26+12:00") = false ∧
    dateGreaterThan tzm5 (dA "2004-12-25Z") (dA "2004-12-25+07:00") = true ∧
    dateGreaterThan tzm5 (dA "2004-12-25-12:00") (dA "2004-12-26+12:00") = false := by
  decide +kernel

/-- §9.4.7–9.4.9 examples (time-equal, time-less-than with implicit timezone −05:00,
time-greater-than). -/
theorem time_comparison_examples :
    timeEqual tzm5 (tI "08:00:00+09:00") (tI "17:00:00-06:00") = false ∧
    timeEqual tzm5 (tI "21:30:00+10:30") (tI "06:00:00-05:00") = true ∧
    timeEqual tzm5 (tI "24:00:00+01:00") (tI "00:00:00+01:00") = true ∧
    timeLessThan tzm5 (tI "12:00:00") (tI "23:00:00+06:00") = false ∧
    timeLessThan tzm5 (tI "11:00:00") (tI "17:00:00Z") = true ∧
    timeLessThan tzm5 (tI "23:59:59") (tI "24:00:00") = false ∧
    timeGreaterThan tzm5 (tI "08:00:00+09:00") (tI "17:00:00-06:00") = false := by
  decide +kernel

/-- §9.4.10–9.4.14 examples (implicit timezone −05:00). -/
theorem g_equal_examples :
    gYearMonthEqual tzm5 (pDT .gYearMonth "1986-02") (pDT .gYearMonth "1986-03") = false ∧
    gYearMonthEqual tzm5 (pDT .gYearMonth "1978-03") (pDT .gYearMonth "1986-03Z") = false ∧
    gYearEqual tzm5 (pDT .gYear "2005-12:00") (pDT .gYear "2005+12:00") = false ∧
    gYearEqual tzm5 (pDT .gYear "1976-05:00") (pDT .gYear "1976") = true ∧
    gMonthDayEqual tzm5 (pDT .gMonthDay "--12-25-14:00") (pDT .gMonthDay "--12-26+10:00") = true ∧
    gMonthDayEqual tzm5 (pDT .gMonthDay "--12-25") (pDT .gMonthDay "--12-26Z") = false ∧
    gMonthEqual tzm5 (pDT .gMonth "--12-14:00") (pDT .gMonth "--12+10:00") = false ∧
    gMonthEqual tzm5 (pDT .gMonth "--12") (pDT .gMonth "--12Z") = false ∧
    gDayEqual tzm5 (pDT .gDay "---25-14:00") (pDT .gDay "---25+10:00") = false ∧
    gDayEqual tzm5 (pDT .gDay "---12") (pDT .gDay "---12Z") = false := by
  decide +kernel

/-- §9.4 "Implementations may use other reference xs:dateTime values as long as they yield the
same results": time-equal with reference date 1972-01-01 (the reference of the §9.4 intro) agrees
with 1972-12-31 on the examples. -/
theorem time_reference_date_agree :
    let ref (v : DT7) : DT7 := { v with year := some 1972, month := some 1, day := some 1 }
    [(tI "08:00:00+09:00", tI "17:00:00-06:00"), (tI "21:30:00+10:30", tI "06:00:00-05:00"),
      (tI "24:00:00+01:00", tI "00:00:00+01:00")].all
      (fun (a, b) => (xsdOrder (effective tzm5 (ref a)) (effective tzm5 (ref b)) == .eq) ==
        timeEqual tzm5 a b) = true := by
  decide +kernel

/-! ## §9.5 component extraction functions on dates and times -/

/-- §9.5.1 fn:year-from-dateTime (and §9.5.8 fn:year-from-date): the year component of the local
value. -/
def yearFrom (v : DT7) : Option Int := v.year
/-- §9.5.2 / §9.5.9 month component. -/
def monthFrom (v : DT7) : Option Int := v.month
/-- §9.5.3 / §9.5.10 day component. -/
def dayFrom (v : DT7) : Option Int := v.day
/-- §9.5.4 / §9.5.12 hours component. -/
def hoursFrom (v : DT7) : Option Int := v.hour
/-- §9.5.5 / §9.5.13 minutes component. -/
def minutesFrom (v : DT7) : Option Int := v.minute
/-- §9.5.6 / §9.5.14 seconds (an xs:decimal). -/
def secondsFrom (v : DT7) : Option Rat := v.second
/-- §9.5.7 / §9.5.11 / §9.5.15 timezone: "the result is an xs:dayTimeDuration that indicates
deviation from UTC ... If $arg has no timezone component, the result is the empty sequence". -/
def timezoneFrom (v : DT7) : Option Duration := v.tz.map fun t => ⟨0, (t * 60 : Int)⟩

/-! ## §9.6 timezone adjustment -/

/-- §9.6.1 "[err:FODT0003] if $timezone is less than -PT14H or greater than PT14H or is not an
integral number of minutes": the timezone in minutes. -/
def checkTimezone (tz : Duration) : Res Int :=
  if tz.months ≠ 0 ∨ tz.seconds < -50400 ∨ tz.seconds > 50400 ∨ ¬ isIntR (tz.seconds / 60) then
    .err .FODT0003
  else .ok (tz.seconds / 60).num

/-- §9.6.1 fn:adjust-dateTime-to-timezone($arg, $timezone); `tz = none` is the empty sequence.
"If $arg does not have a timezone component and $timezone is the empty sequence, then the result
is $arg. If $arg does not have a timezone component and $timezone is not the empty sequence, then
the result is $arg with $timezone as the timezone component. If $arg has a timezone component
and $timezone is the empty sequence, then the result is the local value of $arg without its
timezone component. If $arg has a timezone component and $timezone is not the empty sequence,
then the result is the xs:dateTime value that is equal to $arg and that has a timezone component
equal to $timezone." The last value is obtained by adding (new − old) minutes with Appendix E. -/
def adjustDateTimeToTimezone (v : DT7) (tz : Option Duration) : Res DT7 := do
  match v.tz, tz with
  | none, none => pure v
  | none, some t => let m ← checkTimezone t; pure { v with tz := some m }
  | some _, none => pure { v with tz := none }
  | some old, some t =>
    let m ← checkTimezone t
    pure { addDuration { v with tz := some m } ⟨0, ((m - old) * 60 : Int)⟩ with tz := some m }

/-- The one-argument form uses the implicit timezone. -/
def adjustDateTimeToImplicit (itz : Int) (v : DT7) : Res DT7 :=
  adjustDateTimeToTimezone v (some ⟨0, (itz * 60 : Int)⟩)

/-- §9.6.2 fn:adjust-date-to-timezone: the first three cases as for dateTime; otherwise "Let $dt
be the value of fn:dateTime($arg, xs:time('00:00:00')). Let $adt be the value of
fn:adjust-dateTime-to-timezone($dt, $timezone). The function returns the value of
xs:date($adt)". -/
def adjustDateToTimezone (v : DT7) (tz : Option Duration) : Res DT7 := do
  match v.tz, tz with
  | some _, some _ =>
    let adt ← adjustDateTimeToTimezone (dateStart v) tz
    pure { adt with hour := none, minute := none, second := none }
  | _, _ => adjustDateTimeToTimezone v tz

/-- §9.6.3 fn:adjust-time-to-timezone: otherwise "Let $dt be the xs:dateTime value
fn:dateTime(xs:date('1972-12-31'), $arg). Let $adt be the value of
fn:adjust-dateTime-to-timezone($dt, $timezone). The function returns the xs:time value
xs:time($adt)". -/
def adjustTimeToTimezone (v : DT7) (tz : Option Duration) : Res DT7 := do
  match v.tz, tz with
  | some _, some _ =>
    let adt ← adjustDateTimeToTimezone (timeOnRefDate v) tz
    pure { adt with year := none, month := none, day := none }
  | _, _ => adjustDateTimeToTimezone v tz

/-- A timezone given in hours. -/
def tzH (h : Int) : Option Duration := some ⟨0, (h * 3600 : Int)⟩

/-- §9.6.1 examples (implicit timezone −05:00, $tz-10 = −PT10H). -/
theorem adjust_dateTime_examples :
    adjustDateTimeToImplicit tzm5 (dT "2002-03-07T10:00:00") = .ok (dT "2002-03-07T10:00:00-05:00") ∧
    adjustDateTimeToImplicit tzm5 (dT "2002-03-07T10:00:00-07:00")
      = .ok (dT "2002-03-07T12:00:00-05:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T10:00:00") (tzH (-10))
      = .ok (dT "2002-03-07T10:00:00-10:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T10:00:00-07:00") (tzH (-10))
      = .ok (dT "2002-03-07T07:00:00-10:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T10:00:00-07:00") (tzH 10)
      = .ok (dT "2002-03-08T03:00:00+10:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T00:00:00+01:00") (tzH (-8))
      = .ok (dT "2002-03-06T15:00:00-08:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T10:00:00") none = .ok (dT "2002-03-07T10:00:00") ∧
    adjustDateTimeToTimezone (dT "2002-03-07T10:00:00-07:00") none
      = .ok (dT "2002-03-07T10:00:00") := by
  decide +kernel

/-- §9.6.2 examples. -/
theorem adjust_date_examples :
    adjustDateToTimezone (dA "2002-03-07") (tzH (-5)) = .ok (dA "2002-03-07-05:00") ∧
    adjustDateToTimezone (dA "2002-03-07-07:00") (tzH (-5)) = .ok (dA "2002-03-07-05:00") ∧
    adjustDateToTimezone (dA "2002-03-07") (tzH (-10)) = .ok (dA "2002-03-07-10:00") ∧
    adjustDateToTimezone (dA "2002-03-07-07:00") (tzH (-10)) = .ok (dA "2002-03-06-10:00") ∧
    adjustDateToTimezone (dA "2002-03-07") none = .ok (dA "2002-03-07") ∧
    adjustDateToTimezone (dA "2002-03-07-07:00") none = .ok (dA "2002-03-07") := by
  decide +kernel

/-- §9.6.3 examples, and the FODT0003 rule. -/
theorem adjust_time_examples :
    adjustTimeToTimezone (tI "10:00:00") (tzH (-5)) = .ok (tI "10:00:00-05:00") ∧
    adjustTimeToTimezone (tI "10:00:00-07:00") (tzH (-5)) = .ok (tI "12:00:00-05:00") ∧
    adjustTimeToTimezone (tI "10:00:00") (tzH (-10)) = .ok (tI "10:00:00-10:00") ∧
    adjustTimeToTimezone (tI "10:00:00-07:00") (tzH (-10)) = .ok (tI "07:00:00-10:00") ∧
    adjustTimeToTimezone (tI "10:00:00") none = .ok (tI "10:00:00") ∧
    adjustTimeToTimezone (tI "10:00:00-07:00") none = .ok (tI "10:00:00") ∧
    adjustTimeToTimezone (tI "10:00:00-07:00") (tzH 10) = .ok (tI "03:00:00+10:00") ∧
    adjustTimeToTimezone (tI "10:00:00") (tzH 15) = .err .FODT0003 ∧
    adjustTimeToTimezone (tI "10:00:00") (some ⟨0, 30⟩) = .err .FODT0003 := by
  decide +kernel

/-- §9.5 examples, including those that go through §9.6 (implicit timezone −05:00). -/
theorem component_examples :
    yearFrom (dT "1999-05-31T13:20:00-05:00") = some 1999 ∧
    yearFrom (dT "1999-05-31T21:30:00-05:00") = some 1999 ∧
    yearFrom (dT "1999-12-31T19:20:00") = some 1999 ∧
    yearFrom (dT "1999-12-31T24:00:00") = some 2000 ∧
    yearFrom (dT "-0002-06-06T00:00:00") = some (-2) ∧
    monthFrom (dT "1999-05-31T13:20:00-05:00") = some 5 ∧
    monthFrom (dT "1999-12-31T19:20:00-05:00") = some 12 ∧
    ((adjustDateTimeToTimezone (dT "1999-12-31T19:20:00-05:00") (tzH 0)).toOption.bind monthFrom)
      = some 1 ∧
    dayFrom (dT "1999-05-31T13:20:00-05:00") = some 31 ∧
    dayFrom (dT "1999-12-31T20:00:00-05:00") = some 31 ∧
    ((adjustDateTimeToTimezone (dT "1999-12-31T19:20:00-05:00") (tzH 0)).toOption.bind dayFrom)
      = some 1 ∧
    hoursFrom (dT "1999-05-31T08:20:00-05:00") = some 8 ∧
    hoursFrom (dT "1999-12-31T21:20:00-05:00") = some 21 ∧
    ((adjustDateTimeToTimezone (dT "1999-12-31T21:20:00-05:00") (tzH 0)).toOption.bind hoursFrom)
      = some 2 ∧
    hoursFrom (dT "1999-12-31T12:00:00") = some 12 ∧
    hoursFrom (dT "1999-12-31T24:00:00") = some 0 ∧
    minutesFrom (dT "1999-05-31T13:20:00-05:00") = some 20 ∧
    minutesFrom (dT "1999-05-31T13:30:00+05:30") = some 30 ∧
    secondsFrom (dT "1999-05-31T13:20:00-05:00") = some 0 ∧
    timezoneFrom (dT "1999-05-31T13:20:00-05:00") = some (du "-PT5H") ∧
    timezoneFrom (dT "2000-06-12T13:20:00Z") = some (du "PT0S") ∧
    timezoneFrom (dT "2004-08-27T00:00:00") = none := by
  decide +kernel

/-- §9.5.8–9.5.15 examples. -/
theorem component_examples_date_time :
    yearFrom (dA "1999-05-31") = some 1999 ∧ yearFrom (dA "2000-01-01+05:00") = some 2000 ∧
    yearFrom (dA "-0002-06-01") = some (-2) ∧
    monthFrom (dA "1999-05-31-05:00") = some 5 ∧ monthFrom (dA "2000-01-01+05:00") = some 1 ∧
    dayFrom (dA "1999-05-31-05:00") = some 31 ∧ dayFrom (dA "2000-01-01+05:00") = some 1 ∧
    timezoneFrom (dA "1999-05-31-05:00") = some (du "-PT5H") ∧
    timezoneFrom (dA "2000-06-12Z") = some (du "PT0S") ∧
    hoursFrom (tI "11:23:00") = some 11 ∧ hoursFrom (tI "21:23:00") = some 21 ∧
    hoursFrom (tI "01:23:00+05:00") = some 1 ∧
    ((adjustTimeToTimezone (tI "01:23:00+05:00") (tzH 0)).toOption.bind hoursFrom) = some 20 ∧
    hoursFrom (tI "24:00:00") = some 0 ∧
    minutesFrom (tI "13:00:00Z") = some 0 ∧
    secondsFrom (tI "13:20:10.5") = some (21/2) ∧
    timezoneFrom (tI "13:20:00-05:00") = some (du "-PT5H") ∧
    timezoneFrom (tI "13:20:00") = none := by
  decide +kernel

/-! ## §9.7 arithmetic operators on durations, dates and times -/

/-- The number of days from 0000-12-31 (proleptic Gregorian, integer years) to the given date,
used to measure elapsed time (the inverse of the day loop of Appendix E). -/
def daysBeforeYear (y : Int) : Int :=
  let p := y - 1
  365 * p + Int.fdiv p 4 - Int.fdiv p 100 + Int.fdiv p 400

/-- Days before the first of a month within a year. -/
def daysBeforeMonth (y mo : Int) : Int :=
  ((List.range (mo.toNat - 1)).map fun i => maximumDayInMonthFor y (i + 1 : Nat)).foldl (· + ·) 0

/-- The position of a normalized (UTC) dateTime on the time line, in seconds. -/
def instantSeconds (v : DT7) : Rat :=
  let w := normalizeToZ v
  let y := w.year.getD 1
  let mo := w.month.getD 1
  let d := w.day.getD 1
  ((86400 * (daysBeforeYear y + daysBeforeMonth y mo + (d - 1)) + 3600 * w.hour.getD 0 +
    60 * w.minute.getD 0 : Int) : Rat) + w.second.getD 0

/-- §9.7.2 op:subtract-dateTimes: "If either $arg1 or $arg2 do not contain an explicit timezone
then ... the implicit timezone ... is assumed"; "the elapsed time between the date/time instant
arg2 and the date/time instant arg1 ... expressed as a xs:dayTimeDuration". Appendix E defines
only addition; the elapsed time is the dayTimeDuration D with arg2 + D = arg1 (checked on the
examples by `subtract_adds_back`). -/
def subtractDateTimes (itz : Int) (a b : DT7) : Duration :=
  ⟨0, instantSeconds (effective itz a) - instantSeconds (effective itz b)⟩

/-- §9.7.3 op:subtract-dates: subtracting the two starting instants. -/
def subtractDates (itz : Int) (a b : DT7) : Duration := subtractDateTimes itz (dateStart a) (dateStart b)

/-- §9.7.4 op:subtract-times "op-subtract-dateTimes(fn:dateTime(xs:date('1972-12-31'), $arg1),
fn:dateTime(xs:date('1972-12-31'), $arg2))". -/
def subtractTimes (itz : Int) (a b : DT7) : Duration :=
  subtractDateTimes itz (timeOnRefDate a) (timeOnRefDate b)

/-- §9.7.5 op:add-yearMonthDuration-to-dateTime: Appendix E; "The result has the same timezone as
$arg1". -/
def addYearMonthDurationToDateTime (v : DT7) (d : Duration) : DT7 := addDuration v ⟨d.months, 0⟩
/-- §9.7.6 op:add-dayTimeDuration-to-dateTime. -/
def addDayTimeDurationToDateTime (v : DT7) (d : Duration) : DT7 := addDuration v ⟨0, d.seconds⟩
/-- §9.7.7 op:subtract-yearMonthDuration-from-dateTime: "negating $arg2 and adding". -/
def subtractYearMonthDurationFromDateTime (v : DT7) (d : Duration) : DT7 :=
  addYearMonthDurationToDateTime v d.neg
/-- §9.7.8 op:subtract-dayTimeDuration-from-dateTime. -/
def subtractDayTimeDurationFromDateTime (v : DT7) (d : Duration) : DT7 :=
  addDayTimeDurationToDateTime v d.neg

/-- The cast xs:date(xs:dateTime) of §19.1.4: drop the time components. -/
def dateOf (v : DT7) : DT7 := { v with hour := none, minute := none, second := none }

/-- §9.7.9 op:add-yearMonthDuration-to-date: "casting $arg1 to an xs:dateTime, adding $arg2 using
the function op:add-yearMonthDuration-to-dateTime, and casting the result back to an xs:date". -/
def addYearMonthDurationToDate (v : DT7) (d : Duration) : DT7 :=
  dateOf (addYearMonthDurationToDateTime (dateStart v) d)
/-- §9.7.10 op:add-dayTimeDuration-to-date. -/
def addDayTimeDurationToDate (v : DT7) (d : Duration) : DT7 :=
  dateOf (addDayTimeDurationToDateTime (dateStart v) d)
/-- §9.7.11 op:subtract-yearMonthDuration-from-date. -/
def subtractYearMonthDurationFromDate (v : DT7) (d : Duration) : DT7 :=
  addYearMonthDurationToDate v d.neg
/-- §9.7.12 op:subtract-dayTimeDuration-from-date. -/
def subtractDayTimeDurationFromDate (v : DT7) (d : Duration) : DT7 :=
  addDayTimeDurationToDate v d.neg

/-- §9.7.13 op:add-dayTimeDuration-to-time: "the days component in the canonical lexical
representation of $arg2 is set to zero (0) ... This value is added to the value of $arg1
converted to an xs:dateTime using a reference date such as 1972-12-31, and the time component of
the result is returned. ... The result has the same timezone as $arg1." -/
def addDayTimeDurationToTime (v : DT7) (d : Duration) : DT7 :=
  let s := d.seconds - (truncR (d.seconds / 86400) : Rat) * 86400
  let r := addDuration (timeOnRefDate v) ⟨0, s⟩
  { r with year := none, month := none, day := none }
/-- §9.7.14 op:subtract-dayTimeDuration-from-time. -/
def subtractDayTimeDurationFromTime (v : DT7) (d : Duration) : DT7 :=
  addDayTimeDurationToTime v d.neg

/-- §9.7.2–9.7.4 examples: 2000-10-30T06:12:00 − 1999-11-28T09:00:00Z = P337DT2H12M (implicit
−05:00); 2000-10-30 − 1999-11-28 = P337D (implicit Z); 2000-10-30 − 1999-11-28Z = P336DT19H
(implicit +05:00); 2000-10-15-05:00 − 2000-10-10+02:00 = P5DT7H; 11:12:00Z − 04:00:00 = PT2H12M
(implicit −05:00); 11:00:00-05:00 − 21:30:00+05:30 = PT0S; 17:00:00-06:00 − 08:00:00+09:00 =
P1D; 24:00:00 − 23:59:59 = −PT23H59M59S. -/
theorem subtraction_examples :
    subtractDateTimes tzm5 (dT "2000-10-30T06:12:00") (dT "1999-11-28T09:00:00Z")
      = du "P337DT2H12M" ∧
    subtractDates 0 (dA "2000-10-30") (dA "1999-11-28") = du "P337D" ∧
    subtractDates 300 (dA "2000-10-30") (dA "1999-11-28Z") = du "P336DT19H" ∧
    subtractDates 0 (dA "2000-10-15-05:00") (dA "2000-10-10+02:00") = du "P5DT7H" ∧
    subtractTimes tzm5 (tI "11:12:00Z") (tI "04:00:00") = du "PT2H12M" ∧
    subtractTimes tzm5 (tI "11:00:00-05:00") (tI "21:30:00+05:30") = du "PT0S" ∧
    subtractTimes tzm5 (tI "17:00:00-06:00") (tI "08:00:00+09:00") = du "P1D" ∧
    subtractTimes tzm5 (tI "24:00:00") (tI "23:59:59") = du "-PT23H59M59S" := by
  decide +kernel

/-- The elapsed time is the duration that Appendix E adds back: arg2 + (arg1 − arg2) equals arg1
(on normalized values) for the §9.7.2–9.7.3 examples. -/
theorem subtract_adds_back :
    let chk (itz : Int) (a b : DT7) : Bool :=
      xsdOrder (addDuration (effective itz b) (subtractDateTimes itz a b)) (effective itz a) == .eq
    chk tzm5 (dT "2000-10-30T06:12:00") (dT "1999-11-28T09:00:00Z") &&
    chk 300 (dateStart (dA "2000-10-30")) (dateStart (dA "1999-11-28Z")) &&
    chk 0 (dT "2000-03-01T00:00:00") (dT "1999-02-28T23:59:59.5") = true := by
  decide +kernel

/-- §9.7.5–9.7.14 examples. -/
theorem add_subtract_duration_examples :
    addYearMonthDurationToDateTime (dT "2000-10-30T11:12:00") (du "P1Y2M") = dT "2001-12-30T11:12:00" ∧
    addDayTimeDurationToDateTime (dT "2000-10-30T11:12:00") (du "P3DT1H15M")
      = dT "2000-11-02T12:27:00" ∧
    subtractYearMonthDurationFromDateTime (dT "2000-10-30T11:12:00") (du "P1Y2M")
      = dT "1999-08-30T11:12:00" ∧
    subtractDayTimeDurationFromDateTime (dT "2000-10-30T11:12:00") (du "P3DT1H15M")
      = dT "2000-10-27T09:57:00" ∧
    addYearMonthDurationToDate (dA "2000-10-30") (du "P1Y2M") = dA "2001-12-30" ∧
    addDayTimeDurationToDate (dA "2004-10-30Z") (du "P2DT2H30M0S") = dA "2004-11-01Z" ∧
    subtractYearMonthDurationFromDate (dA "2000-10-30") (du "P1Y2M") = dA "1999-08-30" ∧
    subtractYearMonthDurationFromDate (dA "2000-02-29Z") (du "P1Y") = dA "1999-02-28Z" ∧
    subtractYearMonthDurationFromDate (dA "2000-10-31-05:00") (du "P1Y1M") = dA "1999-09-30-05:00" ∧
    subtractDayTimeDurationFromDate (dA "2000-10-30") (du "P3DT1H15M") = dA "2000-10-26" ∧
    addDayTimeDurationToTime (tI "11:12:00") (du "P3DT1H15M") = tI "12:27:00" ∧
    addDayTimeDurationToTime (tI "23:12:00+03:00") (du "P1DT3H15M") = tI "02:27:00+03:00" ∧
    subtractDayTimeDurationFromTime (tI "11:12:00") (du "P3DT1H15M") = tI "09:57:00" ∧
    subtractDayTimeDurationFromTime (tI "08:20:00-05:00") (du "P23DT10H10M") = tI "22:10:00-05:00" := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
