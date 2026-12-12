import Owl2Verify.SemWeb.Full.Swrl.Numeric

/-!
  Owl2Verify.SemWeb.Full.Swrl.Calendar
  Complete Lean translation (completion pass), part 0b, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Dates, times and durations for Section 8.5.  Transcribed from
  * XML Schema Part 2 (first edition, Recommendation), Appendix E "Adding
    durations to dateTimes" (the algorithm, step by step) and the lexical forms
    of dateTime, date, time, gYearMonth, gYear, gMonthDay, gMonth, gDay;
  * XQuery 1.0 and XPath 2.0 Functions and Operators, working draft of 23 July
    2004, Section 10 (duration, date and time comparison and arithmetic).
  The "implicit timezone" those functions take from the evaluation context is
  an argument (`itz`, in minutes), supplied by `External.implicitTimezone`.
  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## Appendix E helpers -/

/-- `fQuotient(a, b)` (E): the greatest integer less than or equal to a/b (b > 0). -/
def fQuotient (a b : Int) : Int := Int.fdiv a b
/-- `modulo(a, b) = a - fQuotient(a,b)*b` (E). -/
def modulo (a b : Int) : Int := a - fQuotient a b * b
/-- `fQuotient(a, low, high) = fQuotient(a - low, high - low)` (E). -/
def fQuotientR (a low high : Int) : Int := fQuotient (a - low) (high - low)
/-- `modulo(a, low, high) = modulo(a - low, high - low) + low` (E). -/
def moduloR (a low high : Int) : Int := modulo (a - low) (high - low) + low

/-- `fQuotient` on a rational `a` and a positive natural `b`. -/
def Q.fQuotient (a : Q) (b : Nat) : Int := Q.floor ⟨a.num, a.den * b⟩
/-- `modulo` on a rational `a` and a positive natural `b`: `modulo(3.123,3) = 0.123`. -/
def Q.modulo (a : Q) (b : Nat) : Q := Q.sub a (Q.ofInt (Q.fQuotient a b * (b : Int)))

/-- Is `y` a leap year (rule of `maximumDayInMonthFor`)? -/
def isLeapYear (y : Int) : Bool :=
  modulo y 400 == 0 || (modulo y 100 != 0 && modulo y 4 == 0)

/-- `maximumDayInMonthFor(yearValue, monthValue)` (E): "M := modulo(monthValue,
  1, 13); Y := yearValue + fQuotient(monthValue, 1, 13)"; 31, 30, 29 or 28. -/
def maximumDayInMonthFor (yearValue monthValue : Int) : Int :=
  let m := moduloR monthValue 1 13
  let y := yearValue + fQuotientR monthValue 1 13
  if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then 31
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else if m == 2 && isLeapYear y then 29
  else 28

/-! ## Values -/

/-- The seven-property model of a dateTime (XML Schema, 3.2.7), also used for
  date, time and the `g` types with the unused fields set to reference values:
  `year`, `month`, `day`, `hour`, `minute`, `second` (a decimal) and the
  optional timezone offset in minutes. -/
structure DT where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Q
  tz : Option Int
  deriving Repr

/-- The fields of a duration `D` as Appendix E uses them: `D[month]` (the
  years folded in), `D[day]`, `D[hour]`, `D[minute]`, `D[second]`; a negative
  duration has all fields negative. -/
structure Dur where
  months : Int
  day : Int
  hour : Int
  minute : Int
  second : Q
  deriving Repr

/-- The negated duration. -/
def Dur.neg (d : Dur) : Dur := ⟨-d.months, -d.day, -d.hour, -d.minute, Q.neg d.second⟩

/-- A `xdt:yearMonthDuration` given by its value, a number of months. -/
def Dur.ofMonths (n : Int) : Dur := ⟨n, 0, 0, 0, Q.zero⟩

/-- A `xdt:dayTimeDuration` given by its value in seconds, split as in its
  canonical representation (F&O 10.2.2.3): days, hours, minutes and seconds of
  the absolute value, the sign carried by every field. -/
def Dur.ofSeconds (t : Q) : Dur :=
  let s := Q.abs t
  let days := Q.floor ⟨s.num, s.den * 86400⟩
  let r1 := Q.sub s (Q.ofInt (days * 86400))
  let hours := Q.floor ⟨r1.num, r1.den * 3600⟩
  let r2 := Q.sub r1 (Q.ofInt (hours * 3600))
  let minutes := Q.floor ⟨r2.num, r2.den * 60⟩
  let r3 := Q.sub r2 (Q.ofInt (minutes * 60))
  if t.num < 0 then ⟨0, -days, -hours, -minutes, Q.neg r3⟩
  else ⟨0, days, hours, minutes, r3⟩

/-! ## Appendix E: adding a duration to a dateTime -/

/-- The loop of the "Days" step of Appendix E ("START LOOP ... GOTO START
  LOOP"), with fuel (modelling note: every iteration moves the day by at least
  28, so `|day| + 2` iterations are always enough).  Returns year, month, day. -/
def dayLoop : Nat → Int → Int → Int → Int × Int × Int
  | 0, d, m, y => (y, m, d)
  | n + 1, d, m, y =>
    if d < 1 then
      let d' := d + maximumDayInMonthFor y (m - 1)
      let t := m + (-1)
      dayLoop n d' (moduloR t 1 13) (y + fQuotientR t 1 13)
    else if d > maximumDayInMonthFor y m then
      let d' := d - maximumDayInMonthFor y m
      let t := m + 1
      dayLoop n d' (moduloR t 1 13) (y + fQuotientR t 1 13)
    else (y, m, d)

/-- Appendix E, "E = S + D", the steps in the order of the text: months, years,
  zone, seconds, minutes, hours, days (with the day pinned into range first). -/
def DT.addDur (S : DT) (D : Dur) : DT :=
  let tmpM := S.month + D.months
  let eM := moduloR tmpM 1 13
  let carryM := fQuotientR tmpM 1 13
  let eY := S.year + carryM
  let tS := Q.add S.second D.second
  let eS := Q.modulo tS 60
  let c1 := Q.fQuotient tS 60
  let tMi := S.minute + D.minute + c1
  let eMi := modulo tMi 60
  let c2 := fQuotient tMi 60
  let tH := S.hour + D.hour + c2
  let eH := modulo tH 24
  let c3 := fQuotient tH 24
  let tempDays :=
    if S.day > maximumDayInMonthFor eY eM then maximumDayInMonthFor eY eM
    else if S.day < 1 then 1 else S.day
  let d0 := tempDays + D.day + c3
  let (y, m, d) := dayLoop (d0.natAbs + 2) d0 eM eY
  ⟨y, m, d, eH, eMi, eS, S.tz⟩

/-! ## The timeline -/

/-- Days since 1970-01-01 of a proleptic Gregorian date (astronomical year
  numbering; the standard civil-calendar day count). -/
def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := Int.fdiv y' 400
  let yoe := y' - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := Int.fdiv (153 * mp + 2) 5 + d - 1
  let doe := yoe * 365 + Int.fdiv yoe 4 - Int.fdiv yoe 100 + doy
  era * 146097 + doe - 719468

/-- The normalised value of a dateTime: seconds on the UTC timeline.  "If
  either operand ... does not have an explicit timezone then ... an implicit
  timezone, provided by the evaluation context, is assumed" (F&O 10.3):
  `itz`, in minutes. -/
def DT.instant (itz : Int) (e : DT) : Q :=
  Q.sub (Q.add (Q.ofInt (daysFromCivil e.year e.month e.day * 86400 + e.hour * 3600
      + e.minute * 60)) e.second) (Q.ofInt (60 * e.tz.getD itz))

/-- The normalised value of a time: seconds since midnight UTC, modulo a day. -/
def DT.timeOfDay (itz : Int) (e : DT) : Q :=
  Q.modulo (Q.sub (Q.add (Q.ofInt (e.hour * 3600 + e.minute * 60)) e.second)
    (Q.ofInt (60 * e.tz.getD itz))) 86400

/-- Normalisation to timezone Z, by Appendix E (adding the negated offset). -/
def DT.toUTC (itz : Int) (e : DT) : DT :=
  { e.addDur (Dur.ofSeconds (Q.ofInt (-(60 * e.tz.getD itz)))) with tz := some 0 }

/-- A reference date for times (the time-only values of F&O have no date). -/
def timeReference (h m : Int) (s : Q) (tz : Option Int) : DT := ⟨1972, 12, 31, h, m, s, tz⟩

/-! ## Lexical forms (XML Schema Part 2, 3.2.7 to 3.2.14) -/

/-- Exactly `n` digits. -/
def readFixed (n : Nat) (l : List Char) : Option (Nat × List Char) :=
  if (l.take n).length == n && (l.take n).all Char.isDigit then some (natOfDigits (l.take n), l.drop n)
  else none

/-- `'-'? yyyy`: "four-or-more digit ... if more than four digits, leading zeros
  are prohibited, and '0000' is prohibited". -/
def readYear (l : List Char) : Option (Int × List Char) :=
  let (neg, l') : Bool × List Char := match l with | '-' :: r => (true, r) | _ => (false, l)
  let (ds, r) := digitsSplit l'
  if ds.length < 4 then none
  else if ds.length > 4 && ds.head? == some '0' then none
  else if natOfDigits ds == 0 then none
  else some (if neg then -(natOfDigits ds : Int) else (natOfDigits ds : Int), r)

/-- `(zzzzzz)?`: `Z` or `(+|-) hh ':' mm` with the offset at most 14:00. -/
def parseTz (l : List Char) : Option (Option Int) :=
  match l with
  | [] => some none
  | ['Z'] => some (some 0)
  | s :: r =>
    if s == '+' || s == '-' then
      match r with
      | [h1, h2, ':', m1, m2] =>
        if [h1, h2, m1, m2].all Char.isDigit then
          let hh : Int := (natOfDigits [h1, h2] : Nat)
          let mm : Int := (natOfDigits [m1, m2] : Nat)
          if (hh < 14 && mm < 60) || (hh == 14 && mm == 0) then
            some (some (if s == '-' then -(hh * 60 + mm) else hh * 60 + mm))
          else none
        else none
      | _ => none
    else none

/-- `ss ('.' s+)?`: whole seconds below 60 and an optional fraction. -/
def readSeconds (l : List Char) : Option (Q × List Char) :=
  match readFixed 2 l with
  | none => none
  | some (w, r) =>
    if w ≥ 60 then none
    else match r with
      | '.' :: r' =>
        let (fp, r'') := digitsSplit r'
        if fp.isEmpty then none
        else some (⟨((w * 10 ^ fp.length + natOfDigits fp : Nat) : Int), 10 ^ fp.length⟩, r'')
      | _ => some (⟨(w : Int), 1⟩, r)

/-- `'-'? yyyy '-' mm '-' dd` with a valid day of the month. -/
def readDate (l : List Char) : Option (Int × Int × Int × List Char) := do
  let (y, r) ← readYear l
  match r with
  | '-' :: r1 =>
    let (m, r2) ← readFixed 2 r1
    match r2 with
    | '-' :: r3 =>
      let (d, r4) ← readFixed 2 r3
      if 1 ≤ m && m ≤ 12 && 1 ≤ d && (d : Int) ≤ maximumDayInMonthFor y m then
        some (y, (m : Int), (d : Int), r4)
      else none
    | _ => none
  | _ => none

/-- `hh ':' mm ':' ss ('.' s+)?`; hour 24 is "permitted if the minutes and seconds
  represented are zero" and denotes 00:00:00 of the following day: the flag is
  true then. -/
def readTimeOfDay (l : List Char) : Option (Int × Int × Q × Bool × List Char) := do
  let (hh, r1) ← readFixed 2 l
  match r1 with
  | ':' :: r2 =>
    let (mi, r3) ← readFixed 2 r2
    match r3 with
    | ':' :: r4 =>
      let (sec, r5) ← readSeconds r4
      if hh < 24 && mi < 60 then some ((hh : Int), (mi : Int), sec, false, r5)
      else if hh == 24 && mi == 0 && sec.isZero then some (0, 0, Q.zero, true, r5)
      else none
    | _ => none
  | _ => none

/-- `xsd:dateTime`. -/
def parseDateTime? (s : String) : Option DT := do
  let (y, m, d, r) ← readDate s.toList
  match r with
  | 'T' :: r1 =>
    let (h, mi, sec, carry, r2) ← readTimeOfDay r1
    let tz ← parseTz r2
    let e : DT := ⟨y, m, d, h, mi, sec, tz⟩
    some (if carry then e.addDur ⟨0, 1, 0, 0, Q.zero⟩ else e)
  | _ => none

/-- `xsd:date`. -/
def parseDate? (s : String) : Option DT := do
  let (y, m, d, r) ← readDate s.toList
  let tz ← parseTz r
  some ⟨y, m, d, 0, 0, Q.zero, tz⟩

/-- `xsd:time` (the date part is the reference date of `timeReference`). -/
def parseTime? (s : String) : Option DT := do
  let (h, mi, sec, _, r) ← readTimeOfDay s.toList
  let tz ← parseTz r
  some (timeReference h mi sec tz)

/-- `xsd:gYearMonth` (`CCYY-MM`), as its starting instant's fields. -/
def parseGYearMonth? (s : String) : Option DT := do
  let (y, r) ← readYear s.toList
  match r with
  | '-' :: r1 =>
    let (m, r2) ← readFixed 2 r1
    let tz ← parseTz r2
    if 1 ≤ m && m ≤ 12 then some ⟨y, (m : Int), 1, 0, 0, Q.zero, tz⟩ else none
  | _ => none

/-- `xsd:gYear` (`CCYY`). -/
def parseGYear? (s : String) : Option DT := do
  let (y, r) ← readYear s.toList
  let tz ← parseTz r
  some ⟨y, 1, 1, 0, 0, Q.zero, tz⟩

/-- `xsd:gMonthDay` (`--MM-DD`), "in an arbitrary leap year" (1972). -/
def parseGMonthDay? (s : String) : Option DT :=
  match s.toList with
  | '-' :: '-' :: r => do
    let (m, r1) ← readFixed 2 r
    match r1 with
    | '-' :: r2 =>
      let (d, r3) ← readFixed 2 r2
      let tz ← parseTz r3
      if 1 ≤ m && m ≤ 12 && 1 ≤ d && (d : Int) ≤ maximumDayInMonthFor 1972 m then
        some ⟨1972, (m : Int), (d : Int), 0, 0, Q.zero, tz⟩
      else none
    | _ => none
  | _ => none

/-- `xsd:gMonth` (`--MM`). -/
def parseGMonth? (s : String) : Option DT :=
  match s.toList with
  | '-' :: '-' :: r => do
    let (m, r1) ← readFixed 2 r
    let tz ← parseTz r1
    if 1 ≤ m && m ≤ 12 then some ⟨1972, (m : Int), 1, 0, 0, Q.zero, tz⟩ else none
  | _ => none

/-- `xsd:gDay` (`---DD`), "in an arbitrary month that has 31 days" (December). -/
def parseGDay? (s : String) : Option DT :=
  match s.toList with
  | '-' :: '-' :: '-' :: r => do
    let (d, r1) ← readFixed 2 r
    let tz ← parseTz r1
    if 1 ≤ d && d ≤ 31 then some ⟨1972, 12, (d : Int), 0, 0, Q.zero, tz⟩ else none
  | _ => none

/-- A duration as written: sign, months (years times 12 plus months), seconds
  (days, hours, minutes and seconds), and whether year-month designators and
  day-time designators occur. -/
structure DurLex where
  neg : Bool
  months : Nat
  seconds : Q
  hasYM : Bool
  hasDT : Bool
  deriving Repr

/-- One component `number designator`; absent (the list unchanged) if the
  designator is another one.  Fractions only for seconds ("(\.[0-9]*)?S"). -/
def takeComp (des : Char) (allowFrac : Bool) (l : List Char) : Option Q × List Char :=
  let (ip, r) := digitsSplit l
  let (fp?, r') : Option (List Char) × List Char :=
    match r with
    | '.' :: r1 => let (fp, r2) := digitsSplit r1; (some fp, r2)
    | _ => (none, r)
  match r' with
  | c :: rest =>
    if c == des && (!ip.isEmpty || (fp?.map (fun f => !f.isEmpty)).getD false)
        && (allowFrac || fp?.isNone) then
      let fl := fp?.getD []
      (some ⟨((natOfDigits (ip ++ fl) : Nat) : Int), 10 ^ fl.length⟩, rest)
    else (none, l)
  | [] => (none, l)

/-- The lexical forms of `xsd:duration` and its two subtypes of F&O 10.2:
  `-? 'P' (nY)? (nM)? (nD)? ('T' (nH)? (nM)? (nS)?)?`, at least one component, and
  `T` exactly when a time component is present. -/
def parseDurationLex? (s : String) : Option DurLex :=
  let (neg, l) : Bool × List Char :=
    match s.toList with | '-' :: r => (true, r) | r => (false, r)
  match l with
  | 'P' :: l0 =>
    let (y, l1) := takeComp 'Y' false l0
    let (mo, l2) := takeComp 'M' false l1
    let (d, l3) := takeComp 'D' false l2
    let ymM : Nat := ((y.map Q.floor).getD 0).toNat * 12 + ((mo.map Q.floor).getD 0).toNat
    let dayS : Q := (d.map (fun q => Q.mul q (Q.ofInt 86400))).getD Q.zero
    match l3 with
    | [] =>
      if y.isSome || mo.isSome || d.isSome then
        some ⟨neg, ymM, dayS, y.isSome || mo.isSome, d.isSome⟩ else none
    | 'T' :: l4 =>
      let (h, l5) := takeComp 'H' false l4
      let (mi, l6) := takeComp 'M' false l5
      let (sc, l7) := takeComp 'S' true l6
      if l7.isEmpty && (h.isSome || mi.isSome || sc.isSome) then
        let ts := Q.add (Q.mul ((h.getD Q.zero)) (Q.ofInt 3600))
          (Q.add (Q.mul (mi.getD Q.zero) (Q.ofInt 60)) (sc.getD Q.zero))
        some ⟨neg, ymM, Q.add dayS ts, y.isSome || mo.isSome, true⟩
      else none
    | _ => none
  | _ => none

/-- Value of a `xdt:yearMonthDuration`: "the set of xs:integer month values"
  (F&O 10.2.1.2); no day-time designator allowed. -/
def parseYearMonthDuration? (s : String) : Option Int :=
  (parseDurationLex? s).bind (fun d =>
    if d.hasDT then none else some (if d.neg then -(d.months : Int) else (d.months : Int)))

/-- Value of a `xdt:dayTimeDuration`: fractional seconds (F&O 10.2.2.2); no
  year or month designator allowed. -/
def parseDayTimeDuration? (s : String) : Option Q :=
  (parseDurationLex? s).bind (fun d =>
    if d.hasYM then none else some (if d.neg then Q.neg d.seconds else d.seconds))

/-- Value of an `xsd:duration`: a pair (months, seconds). -/
def parseDuration? (s : String) : Option (Int × Q) :=
  (parseDurationLex? s).map (fun d =>
    if d.neg then (-(d.months : Int), Q.neg d.seconds) else ((d.months : Int), d.seconds))

/-! ## Comparison and arithmetic (F&O 10.3, 10.5, 10.7) -/

/-- `op:dateTime-equal`, `op:date-equal`: equality of normalised values. -/
def DT.eqv (itz : Int) (a b : DT) : Bool := Q.eq (a.instant itz) (b.instant itz)
/-- `op:dateTime-less-than`, `op:date-less-than`. -/
def DT.ltv (itz : Int) (a b : DT) : Bool := Q.lt (a.instant itz) (b.instant itz)
/-- `op:time-equal`. -/
def DT.timeEqv (itz : Int) (a b : DT) : Bool := Q.eq (a.timeOfDay itz) (b.timeOfDay itz)
/-- `op:time-less-than`. -/
def DT.timeLtv (itz : Int) (a b : DT) : Bool := Q.lt (a.timeOfDay itz) (b.timeOfDay itz)

/-- Largest `k ≤ n` with `p k`, or 0. -/
def findMaxNat (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else findMaxNat p n

/-- `fn:subtract-dateTimes-yielding-yearMonthDuration` (F&O 10.7.1): "first the
  duration is calculated ... Then, starting from $arg2 and counting towards
  $arg1, the maximum number of actual whole months in the duration is
  calculated rounding towards zero.  If there are a remaining number of days,
  they are discarded."  Months are counted by Appendix E. -/
def subtractDateTimesMonths (itz : Int) (a1 a2 : DT) : Int :=
  let u1 := a1.toUTC itz
  let u2 := a2.toUTC itz
  let est := (u1.year * 12 + u1.month) - (u2.year * 12 + u2.month)
  let i1 := u1.instant 0
  let i2 := u2.instant 0
  if Q.le i2 i1 then
    (findMaxNat (fun k => Q.le ((u2.addDur (Dur.ofMonths k)).instant 0) i1) (est.natAbs + 1) : Nat)
  else
    -(findMaxNat (fun k => Q.le i1 ((u2.addDur (Dur.ofMonths (-(k : Int)))).instant 0))
        (est.natAbs + 1) : Nat)

/-- `fn:subtract-dateTimes-yielding-dayTimeDuration` (F&O 10.7.2): the
  difference of the normalised values, in seconds. -/
def subtractDateTimesSeconds (itz : Int) (a1 a2 : DT) : Q := Q.sub (a1.instant itz) (a2.instant itz)

/-- `op:subtract-times` (F&O 10.7.5): the difference of the normalised values. -/
def subtractTimesSeconds (itz : Int) (a1 a2 : DT) : Q := Q.sub (a1.timeOfDay itz) (a2.timeOfDay itz)

/-- The date obtained from a dateTime result: the date part, with the zone of the
  argument (F&O: "The result has the same timezone as arg1"). -/
def DT.dropTime (e : DT) : DT := { e with hour := 0, minute := 0, second := Q.zero }

/-- `op:add-dayTimeDuration-to-time` (F&O 10.7.14): "the days component ... is set
  to zero ... This value is added to the normalised value of $arg1"; the result
  wraps around within the day and keeps the zone of `$arg1`.  `t` is the value
  of the duration in seconds; the shift keeps its sign. -/
def DT.addToTime (e : DT) (t : Q) : DT :=
  let shiftAbs := Q.modulo (Q.abs t) 86400
  let shift := if t.num < 0 then Q.neg shiftAbs else shiftAbs
  let tod := Q.modulo (Q.add (Q.add (Q.ofInt (e.hour * 3600 + e.minute * 60)) e.second) shift) 86400
  let d := Dur.ofSeconds tod
  timeReference d.hour d.minute d.second e.tz

/-! ## Checks: the examples of Appendix E and of F&O Section 10 -/

private def dtOf (s : String) : DT :=
  (parseDateTime? s).getD ⟨0, 0, 0, 0, 0, Q.zero, none⟩
private def key (e : DT) : Int × Int × Int × Int × Int × Int × Option Int :=
  (e.year, e.month, e.day, e.hour, e.minute, e.second.num * 10 / (e.second.den : Int), e.tz)
private def secDec (n : Int) (d : Nat) : Q := ⟨n, d⟩

/-- Appendix E: `2000-01-12T12:13:14Z + P1Y3M5DT7H10M3.3S = 2001-04-17T19:23:17.3Z`. -/
example : key ((dtOf "2000-01-12T12:13:14Z").addDur ⟨15, 5, 7, 10, secDec 33 10⟩)
    = key (dtOf "2001-04-17T19:23:17.3Z") := by decide
/-- Appendix E: `2000-01-12` plus `PT33H` is `2000-01-13` (date part). -/
example : (parseDate? "2000-01-12").map (fun d => (d.addDur (Dur.ofSeconds (Q.ofInt (33 * 3600)))).day)
    = some 13 := by decide
/-- Appendix E: month end is pinned: `2000-03-31 + P1M = 2000-04-30`; and the
  order matters: `(2000-03-30 + P1D) + P1M = 2000-04-30`, `(2000-03-30 + P1M) + P1D
  = 2000-05-01`. -/
example : key ((dtOf "2000-03-31T00:00:00").addDur (Dur.ofMonths 1)) = key (dtOf "2000-04-30T00:00:00") := by
  decide
example : key (((dtOf "2000-03-30T00:00:00").addDur (Dur.ofSeconds (Q.ofInt 86400))).addDur (Dur.ofMonths 1))
    = key (dtOf "2000-04-30T00:00:00") := by decide
example : key (((dtOf "2000-03-30T00:00:00").addDur (Dur.ofMonths 1)).addDur (Dur.ofSeconds (Q.ofInt 86400)))
    = key (dtOf "2000-05-01T00:00:00") := by decide
/-- F&O 10.7.6.1-10.7.9.1: dateTime plus/minus durations. -/
example : key ((dtOf "2000-10-30T11:12:00").addDur (Dur.ofMonths 14)) = key (dtOf "2001-12-30T11:12:00") := by
  decide
example : key ((dtOf "2000-10-30T11:12:00").addDur (Dur.ofSeconds (Q.ofInt (3 * 86400 + 3600 + 900))))
    = key (dtOf "2000-11-02T12:27:00") := by decide
example : key ((dtOf "2000-10-30T11:12:00").addDur (Dur.ofMonths 14).neg) = key (dtOf "1999-08-30T11:12:00") := by
  decide
example : key ((dtOf "2000-10-30T11:12:00").addDur (Dur.ofSeconds (Q.ofInt (3 * 86400 + 3600 + 900))).neg)
    = key (dtOf "2000-10-27T09:57:00") := by decide
/-- F&O 10.7.12.1: `2000-02-29 - P1Y = 1999-02-28`, `2000-10-31 - P1Y1M = 1999-09-30`. -/
example : key ((dtOf "2000-02-29T00:00:00").addDur (Dur.ofMonths 12).neg) = key (dtOf "1999-02-28T00:00:00") := by
  decide
example : key ((dtOf "2000-10-31T00:00:00").addDur (Dur.ofMonths 13).neg) = key (dtOf "1999-09-30T00:00:00") := by
  decide
/-- F&O 10.3.7.1, implicit timezone -5:00: the first, second, third and fifth
  `op:dateTime-equal` examples. -/
example : DT.eqv (-300) (dtOf "2002-04-02T12:00:00-01:00") (dtOf "2002-04-02T17:00:00+04:00") = true := by decide
example : DT.eqv (-300) (dtOf "2002-04-02T12:00:00") (dtOf "2002-04-02T23:00:00+06:00") = true := by decide
example : DT.eqv (-300) (dtOf "2002-04-02T12:00:00") (dtOf "2002-04-02T17:00:00") = false := by decide
example : DT.eqv (-300) (dtOf "2002-04-02T23:00:00-04:00") (dtOf "2002-04-03T02:00:00-01:00") = true := by decide
/-- F&O 10.3.14.1, implicit timezone -5:00: the three `op:time-less-than` examples. -/
example : (do let a ← parseTime? "12:00:00"; let b ← parseTime? "23:00:00+06:00"
              pure (DT.timeLtv (-300) a b)) = some false := by decide
example : (do let a ← parseTime? "11:00:00"; let b ← parseTime? "17:00:00"
              pure (DT.timeLtv (-300) a b)) = some true := by decide
example : (do let a ← parseTime? "23:00:00"; let b ← parseTime? "01:00:00-01:00"
              pure (DT.timeLtv (-300) a b)) = some false := by decide
/-- F&O 10.7.1.1: the first two examples of `fn:subtract-dateTimes-yielding-yearMonthDuration`
  (11 and 0 months).  The third example of the draft claims -1 month; the definition
  ("counting towards $arg1 ... rounding towards zero") gives +1 (Observations). -/
example : subtractDateTimesMonths 0 (dtOf "2000-10-30T11:12:00") (dtOf "1999-11-28T09:00:00") = 11 := by decide
example : subtractDateTimesMonths 0 (dtOf "2004-04-30T00:00:00") (dtOf "2004-03-31T09:00:00") = 0 := by decide
example : subtractDateTimesMonths 0 (dtOf "2004-04-30T00:00:00") (dtOf "2004-03-28T09:00:00") = 1 := by decide
example : subtractDateTimesMonths 0 (dtOf "2004-03-28T09:00:00") (dtOf "2004-04-30T00:00:00") = -1 := by decide
/-- F&O draft 10.7.3.1 (`fn:subtract-dates-yielding-yearMonthDuration`, defined as the dateTime
  function on the dates cast to dateTimes): the draft says "10 months" for 2000-10-30 minus
  1999-11-28; by the definition 1999-11-28 plus 11 months is 2000-10-28, not after 2000-10-30,
  so the value is 11 months (second slip found by review XRULE-36; Observation 21). -/
example : subtractDateTimesMonths 0 (dtOf "2000-10-30T00:00:00") (dtOf "1999-11-28T00:00:00") = 11 := by decide
/-- F&O 10.7.2.1 (implicit timezone -5:00): 337 days, 2 hours and 12 minutes. -/
example : Q.eq (subtractDateTimesSeconds (-300) (dtOf "2000-10-30T06:12:00") (dtOf "1999-11-28T09:00:00Z"))
    (Q.ofInt (337 * 86400 + 2 * 3600 + 12 * 60)) = true := by decide
/-- F&O 10.7.5.1 (implicit timezone -5:00): `op:subtract-times(11:12:00Z, 04:00:00)`
  is 2 hours 12 minutes. -/
example : (do let a ← parseTime? "11:12:00Z"; let b ← parseTime? "04:00:00"
              pure (Q.eq (subtractTimesSeconds (-300) a b) (Q.ofInt (2 * 3600 + 12 * 60)))) = some true := by decide
/-- F&O 10.7.14.1 and 10.7.15.1: time plus and minus durations (wrapping). -/
example : (do let a ← parseTime? "23:12:00"
              pure ((a.addToTime (Q.ofInt (86400 + 3 * 3600 + 900))).hour,
                    (a.addToTime (Q.ofInt (86400 + 3 * 3600 + 900))).minute)) = some (2, 27) := by decide
example : (do let a ← parseTime? "08:20:00"
              pure ((a.addToTime (Q.neg (Q.ofInt (23 * 86400 + 10 * 3600 + 600)))).hour,
                    (a.addToTime (Q.neg (Q.ofInt (23 * 86400 + 10 * 3600 + 600)))).minute)) = some (22, 10) := by decide
/-- Lexical forms of durations (F&O 10.2.1.1 and 10.2.2.1): `P1Y2M`, `-P13M`, `P13D`,
  `PT47H`, `P3DT2H`, `-PT35.89S` are allowed; `P-134D`, `P1Y2MT`, `PY43M`, `P` are not. -/
example : parseYearMonthDuration? "P1Y2M" = some 14 ∧ parseYearMonthDuration? "-P13M" = some (-13) := by decide
example : (parseDayTimeDuration? "P3DT2H").map (Q.eq · (Q.ofInt (3 * 86400 + 7200))) = some true := by decide
example : (parseDayTimeDuration? "-PT35.89S").map (Q.eq · (⟨-3589, 100⟩)) = some true := by decide
example : (parseDayTimeDuration? "P4D").isSome && (parseDayTimeDuration? "PT47H").isSome = true := by decide
example : (parseYearMonthDuration? "P-134D").isNone && (parseYearMonthDuration? "P1Y2MT").isNone &&
    (parseYearMonthDuration? "PY43M").isNone && (parseYearMonthDuration? "P").isNone = true := by decide
/-- XML Schema, dateTime lexical form: `24:00:00` is the next day; year 0000 and a plus sign are rejected. -/
example : (parseDateTime? "2002-10-10T24:00:00").map (fun e => key e == key (dtOf "2002-10-11T00:00:00"))
    = some true := by decide
example : (parseDateTime? "0000-01-01T00:00:00").isNone && (parseDateTime? "2001-02-29T00:00:00").isNone &&
    (parseDateTime? "+2001-02-28T00:00:00").isNone = true := by decide
example : (parseDate? "2004-02-29Z").isSome && (parseGMonthDay? "--02-29").isSome &&
    (parseGDay? "---31").isSome && (parseGMonth? "--12").isSome && (parseGYear? "-0045").isSome &&
    (parseGYearMonth? "1999-10").isSome = true := by decide

end Owl2Verify.SemWeb.Full.Swrl
