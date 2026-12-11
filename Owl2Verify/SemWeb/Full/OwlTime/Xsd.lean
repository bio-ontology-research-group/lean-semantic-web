import Owl2Verify.SemWeb.Full.OwlTime.Positions
/-!
# Time Ontology in OWL: the XML Schema date/time and duration datatypes it uses

OWL-Time gives positions and extents with XML Schema datatypes: 3.2 ("The duration of a
TemporalEntity may be given using the datatype xsd:duration and the position of an Instant may be
given using the datatype xsd:dateTimeStamp"), 3.3 ("Other XSD types such as xsd:date, xsd:gYear and
xsd:gYearMonth [xmlschema11-2] are also commonly used"), 4.1.1 (`year only xsd:gYear`,
`month only xsd:gMonth`, `day only xsd:gDay`), 4.1.8 (the seven position properties of an instant),
4.2.15 (`hasXSDDuration`, range `xsd:duration`) and 4.2.37 to 4.2.41, 4.2.56.

The datatypes are defined in XML Schema 1.1 Part 2 (W3C Recommendation, 5 April 2012,
`https://www.w3.org/TR/xmlschema11-2/`, saved in the scratch directory of the completion pass).
This file transcribes from that document, for the eight datatypes OWL-Time names:

* the lexical spaces, as the regular expressions the document gives for `dateTime` (3.3.7.2),
  `date` (3.3.9.2), `gYearMonth` (3.3.10.2), `gYear` (3.3.11.2), `gDay` (3.3.13.2), `gMonth`
  (3.3.14.2), `dateTimeStamp` (3.4.28.1, `timezoneFrag` required) and the productions [6] to [15]
  of `duration` (3.3.6.2), with the constraint "Day-of-month Representations";
* the seven-property model (D.2.1) and the lexical mappings (`dateTimeLexicalMap`, `dateLexicalMap`,
  ..., `durationMap`, E.3.5 and 3.3.6.2), including `endOfDayFrag` ("24:00:00") as the first moment
  of the next day;
* `daysInMonth` (E.3.2) and `timeOnTimeline` (E.3.4), the position of a value on the time line.

OWL-Time itself says nothing about values without a time zone; XML Schema leaves the "implicit
timezone" to the processor.  Here it is a PARAMETER (`implicitTz`, minutes from UTC).
The extent of a `date`, `gYearMonth` or `gYear` value on the time line (a day, a month, a year)
follows 3.3 of OWL-Time: "even a time position has a finite extent, corresponding to the precision".
-/
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
namespace Xsd
open Timeline

/-! ## Lexical spaces (XML Schema 1.1 Part 2, regular expressions transcribed) -/

private def dig : Re := Re.rng '0' '9'
private def digits1 : Re := Re.atLeast 1 dig
private def two (a b : Re) : Re := Re.seq a b

/-- [56] `yearFrag`: `-?([1-9][0-9]{3,}|0[0-9]{3})` -/
def yearFragRe : Re :=
  Re.seq (Re.opt (Re.chr '-'))
    (Re.alt (Re.seq (Re.rng '1' '9') (Re.atLeast 3 dig)) (Re.seq (Re.chr '0') (Re.pow 3 dig)))
/-- [57] `monthFrag`: `(0[1-9])|(1[0-2])` -/
def monthFragRe : Re := Re.alt (two (Re.chr '0') (Re.rng '1' '9')) (two (Re.chr '1') (Re.rng '0' '2'))
/-- [58] `dayFrag`: `(0[1-9])|([12][0-9])|(3[01])` -/
def dayFragRe : Re :=
  Re.alt (two (Re.chr '0') (Re.rng '1' '9'))
    (Re.alt (two (Re.rng '1' '2') dig) (two (Re.chr '3') (Re.rng '0' '1')))
/-- [59] `hourFrag`: `([01][0-9])|(2[0-3])` -/
def hourFragRe : Re := Re.alt (two (Re.rng '0' '1') dig) (two (Re.chr '2') (Re.rng '0' '3'))
/-- [60] `minuteFrag`: `[0-5][0-9]` -/
def minuteFragRe : Re := two (Re.rng '0' '5') dig
/-- [61] `secondFrag`: `([0-5][0-9])(\.[0-9]+)?` -/
def secondFragRe : Re := Re.seq (two (Re.rng '0' '5') dig) (Re.opt (Re.seq (Re.chr '.') digits1))
/-- [62] `endOfDayFrag`: `'24:00:00' ('.' '0'+)?` -/
def endOfDayFragRe : Re := Re.seq (Re.lit "24:00:00") (Re.opt (Re.seq (Re.chr '.') (Re.atLeast 1 (Re.chr '0'))))
/-- [63] `timezoneFrag`: `Z|(\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00)` -/
def timezoneFragRe : Re :=
  Re.alt (Re.chr 'Z')
    (Re.seq (Re.alt (Re.chr '+') (Re.chr '-'))
      (Re.alt (Re.seq (Re.alt (two (Re.chr '0') dig) (two (Re.chr '1') (Re.rng '0' '3')))
                (Re.seq (Re.chr ':') minuteFragRe))
              (Re.lit "14:00")))

/-- `(hourFrag ':' minuteFrag ':' secondFrag) | endOfDayFrag` -/
def timeOfDayRe : Re :=
  Re.alt (Re.seq hourFragRe (Re.seq (Re.chr ':') (Re.seq minuteFragRe (Re.seq (Re.chr ':') secondFragRe))))
    endOfDayFragRe

private def ymd : Re :=
  Re.seq yearFragRe (Re.seq (Re.chr '-') (Re.seq monthFragRe (Re.seq (Re.chr '-') dayFragRe)))

/-- 3.3.7.2 [16] `dateTimeLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag 'T' ((hourFrag ':'
minuteFrag ':' secondFrag) | endOfDayFrag) timezoneFrag?` -/
def dateTimeRe : Re := Re.seq ymd (Re.seq (Re.chr 'T') (Re.seq timeOfDayRe (Re.opt timezoneFragRe)))
/-- 3.4.28.1 [44] `dateTimeStampLexicalRep`: as `dateTimeLexicalRep` with `timezoneFrag` required. -/
def dateTimeStampRe : Re := Re.seq ymd (Re.seq (Re.chr 'T') (Re.seq timeOfDayRe timezoneFragRe))
/-- 3.3.9.2 [18] `dateLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag timezoneFrag?` -/
def dateRe : Re := Re.seq ymd (Re.opt timezoneFragRe)
/-- 3.3.10.2 [19] `gYearMonthLexicalRep ::= yearFrag '-' monthFrag timezoneFrag?` -/
def gYearMonthRe : Re := Re.seq yearFragRe (Re.seq (Re.chr '-') (Re.seq monthFragRe (Re.opt timezoneFragRe)))
/-- 3.3.11.2 [20] `gYearLexicalRep ::= yearFrag timezoneFrag?` -/
def gYearRe : Re := Re.seq yearFragRe (Re.opt timezoneFragRe)
/-- 3.3.14.2 [23] `gMonthLexicalRep ::= '--' monthFrag timezoneFrag?` -/
def gMonthRe : Re := Re.seq (Re.lit "--") (Re.seq monthFragRe (Re.opt timezoneFragRe))
/-- 3.3.13.2 [22] `gDayLexicalRep ::= '---' dayFrag timezoneFrag?` -/
def gDayRe : Re := Re.seq (Re.lit "---") (Re.seq dayFragRe (Re.opt timezoneFragRe))

/-! ### `duration` (3.3.6.2, productions [6] to [15]) -/

/-- `unsignedNoDecimalPtNumeral` followed by a designator -/
private def du (c : Char) : Re := Re.seq digits1 (Re.chr c)
/-- [11] `duSecondFrag ::= (unsignedNoDecimalPtNumeral | unsignedDecimalPtNumeral) 'S'`
(`[0-9]+(\.[0-9]+)?S`, as in the document's regular expression) -/
def duSecondFragRe : Re := Re.seq digits1 (Re.seq (Re.opt (Re.seq (Re.chr '.') digits1)) (Re.chr 'S'))
/-- [12] `duYearMonthFrag ::= (duYearFrag duMonthFrag?) | duMonthFrag` -/
def duYearMonthFragRe : Re := Re.alt (Re.seq (du 'Y') (Re.opt (du 'M'))) (du 'M')
/-- [13] `duTimeFrag ::= 'T' ((duHourFrag duMinuteFrag? duSecondFrag?) | (duMinuteFrag
duSecondFrag?) | duSecondFrag)` -/
def duTimeFragRe : Re :=
  Re.seq (Re.chr 'T')
    (Re.alt (Re.seq (du 'H') (Re.seq (Re.opt (du 'M')) (Re.opt duSecondFragRe)))
      (Re.alt (Re.seq (du 'M') (Re.opt duSecondFragRe)) duSecondFragRe))
/-- [14] `duDayTimeFrag ::= (duDayFrag duTimeFrag?) | duTimeFrag` -/
def duDayTimeFragRe : Re := Re.alt (Re.seq (du 'D') (Re.opt duTimeFragRe)) duTimeFragRe
/-- [15] `durationLexicalRep ::= '-'? 'P' ((duYearMonthFrag duDayTimeFrag?) | duDayTimeFrag)` -/
def durationRe : Re :=
  Re.seq (Re.opt (Re.chr '-'))
    (Re.seq (Re.chr 'P') (Re.alt (Re.seq duYearMonthFragRe (Re.opt duDayTimeFragRe)) duDayTimeFragRe))

/-! ## The seven-property model (D.2.1) and `daysInMonth` (E.3.2) -/

/-- A value of the date/time seven-property model: `year`, `month`, `day`, `hour`, `minute`, `second`,
`timezoneOffset` (minutes), each optional. -/
structure SevenProp where
  year : Option Int := none
  month : Option Nat := none
  day : Option Nat := none
  hour : Option Nat := none
  minute : Option Nat := none
  second : Option Frac := none
  timezoneOffset : Option Int := none

/-- E.3.2 `daysInMonth (y, m)`: 28 when m is 2 and y is not a leap year "or is absent", 29 when m is 2
and y is a leap year, 30 when m is 4, 6, 9 or 11, 31 otherwise. -/
def daysInMonth (y : Option Int) (m : Nat) : Nat :=
  if m = 2 then (match y with | some y => if isLeap y then 29 else 28 | none => 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The lexical constraint "Day-of-month Representations" (3.3.7.2, 3.3.9.2): "a dayFrag must not
begin with the digit '3' or be '29' unless the value to which it would map would satisfy the value
constraint on day values"; equivalently, the day is at most `daysInMonth`. -/
def dayOfMonthOk (y : Int) (m d : Nat) : Bool := decide (d ≤ daysInMonth (some y) m)

/-! ## Lexical mappings (E.3.5) -/

/-- The maximal runs of decimal digits of a string, in order (the fragments of a lexical
representation that has already been checked against its regular expression). -/
def digitRunsAux : List Char → List Nat → List (List Nat)
  | [], cur => if cur = [] then [] else [cur.reverse]
  | c :: cs, cur =>
    if c.isDigit then digitRunsAux cs ((c.toNat - 48) :: cur)
    else if cur = [] then digitRunsAux cs [] else cur.reverse :: digitRunsAux cs []

def digitRuns (l : List Char) : List (List Nat) := digitRunsAux l []

/-- `timezoneFragValue` (E.3.5): split a trailing `timezoneFrag` off; 'Z' is offset 0,
`(+|-)hh:mm` is `±(60 hh + mm)` minutes. -/
def splitTz (l : List Char) : List Char × Option Int :=
  match l.reverse with
  | 'Z' :: r => (r.reverse, some 0)
  | m2 :: m1 :: ':' :: h2 :: h1 :: s :: r =>
    if (s = '+' ∨ s = '-') ∧ m2.isDigit ∧ m1.isDigit ∧ h2.isDigit ∧ h1.isDigit then
      let v : Int := (digitsVal [h1.toNat - 48, h2.toNat - 48] : Int) * 60 +
        (digitsVal [m1.toNat - 48, m2.toNat - 48] : Int)
      (r.reverse, some (if s = '-' then -v else v))
    else (l, none)
  | _ => (l, none)

/-- `yearFragValue` (E.3.5): an optional '-' and the digits. -/
def yearFragValue (l : List Char) : Int × List Char :=
  match l with
  | '-' :: r => let (ds, r') := takeDigits r; (-(digitsVal ds : Int), r')
  | _ => let (ds, r') := takeDigits l; ((digitsVal ds : Int), r')

/-- `secondFragValue`: whole seconds and the optional fraction digits. -/
def secondValue (whole frac : List Nat) : Frac :=
  Frac.ofInt (digitsVal whole : Nat) + (if frac = [] then 0 else Frac.decimal (digitsVal frac) frac.length)

/-- The day after `y-m-d` (used for `endOfDayFrag`: "midnight of the day, which is the first moment
of the next day", 3.3.7.2; `newDateTime` with hour 24 normalises to the next day, E.3.3). -/
def nextDay (y : Int) (m d : Nat) : Int × Nat × Nat :=
  if d < daysInMonth (some y) m then (y, m, d + 1) else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)

/-- Build the `dateTime` value from the fragments (with the endOfDay normalisation). -/
def mkDateTime (y : Int) (mo d h mi : Nat) (se : Frac) (tz : Option Int) : Option SevenProp :=
  if dayOfMonthOk y mo d then
    if h = 24 then
      let (y', m', d') := nextDay y mo d
      some { year := some y', month := some m', day := some d', hour := some 0, minute := some 0,
             second := some 0, timezoneOffset := tz }
    else
      some { year := some y, month := some mo, day := some d, hour := some h, minute := some mi,
             second := some se, timezoneOffset := tz }
  else none

private def dtFields (s : String) : Option SevenProp :=
  let (core, tz) := splitTz s.toList
  let (y, rest) := yearFragValue core
  match digitRuns rest with
  | [mo, d, h, mi, se] => mkDateTime y (digitsVal mo) (digitsVal d) (digitsVal h) (digitsVal mi) (secondValue se []) tz
  | [mo, d, h, mi, se, fr] =>
      mkDateTime y (digitsVal mo) (digitsVal d) (digitsVal h) (digitsVal mi) (secondValue se fr) tz
  | _ => none

/-- `dateTimeLexicalMap` (E.3.5): `none` when the string is not in the lexical space. -/
def dateTimeLexicalMap (s : String) : Option SevenProp :=
  if dateTimeRe.accepts s then dtFields s else none

/-- `dateTimeStamp`: "the lexical mapping is that of dateTime restricted to the dateTimeStamp lexical
space" (3.4.28.1). -/
def dateTimeStampLexicalMap (s : String) : Option SevenProp :=
  if dateTimeStampRe.accepts s then dtFields s else none

/-- `dateLexicalMap` (E.3.5). -/
def dateLexicalMap (s : String) : Option SevenProp :=
  if dateRe.accepts s then
    let (core, tz) := splitTz s.toList
    let (y, rest) := yearFragValue core
    match digitRuns rest with
    | [mo, d] =>
      if dayOfMonthOk y (digitsVal mo) (digitsVal d) then
        some { year := some y, month := some (digitsVal mo), day := some (digitsVal d), timezoneOffset := tz }
      else none
    | _ => none
  else none

/-- `gYearMonthLexicalMap` (E.3.5). -/
def gYearMonthLexicalMap (s : String) : Option SevenProp :=
  if gYearMonthRe.accepts s then
    let (core, tz) := splitTz s.toList
    let (y, rest) := yearFragValue core
    match digitRuns rest with
    | [mo] => some { year := some y, month := some (digitsVal mo), timezoneOffset := tz }
    | _ => none
  else none

/-- `gYearLexicalMap` (E.3.5). -/
def gYearLexicalMap (s : String) : Option SevenProp :=
  if gYearRe.accepts s then
    let (core, tz) := splitTz s.toList
    some { year := some (yearFragValue core).1, timezoneOffset := tz }
  else none

/-- `gMonthLexicalMap` (E.3.5). -/
def gMonthLexicalMap (s : String) : Option SevenProp :=
  if gMonthRe.accepts s then
    let (core, tz) := splitTz s.toList
    match digitRuns core with
    | [mo] => some { month := some (digitsVal mo), timezoneOffset := tz }
    | _ => none
  else none

/-- `gDayLexicalMap` (E.3.5). -/
def gDayLexicalMap (s : String) : Option SevenProp :=
  if gDayRe.accepts s then
    let (core, tz) := splitTz s.toList
    match digitRuns core with
    | [d] => some { day := some (digitsVal d), timezoneOffset := tz }
    | _ => none
  else none

/-! ## `timeOnTimeline` (E.3.4) -/

/-- E.3.4 `timeOnTimeline (dt)`, transcribed step by step: `yr` is 1971 when the year is absent and
`year − 1` otherwise, `mo` is 12 or the month, `da` is `daysInMonth(yr+1, mo) − 1` or `day − 1`, `hr`,
`mi`, `se` are 0 or the value; the time-zone offset is subtracted from `mi`;
`ToTl = 31536000 yr + 86400 (yr div 400 − yr div 100 + yr div 4) + 86400 Σ_{m < mo} daysInMonth(yr+1, m)
+ 86400 da + 3600 hr + 60 mi + se`.  (`div` is floor division; Lean's `Int` division by a positive
number is the same.) -/
def timeOnTimeline (dt : SevenProp) : Frac :=
  let yr : Int := match dt.year with | none => 1971 | some y => y - 1
  let mo : Nat := dt.month.getD 12
  let da : Int := match dt.day with
    | none => (daysInMonth (some (yr + 1)) mo : Int) - 1
    | some d => (d : Int) - 1
  let hr : Int := (dt.hour.getD 0 : Nat)
  let mi : Int := (dt.minute.getD 0 : Nat) - dt.timezoneOffset.getD 0
  let se : Frac := dt.second.getD 0
  let monthDays : Int := ((List.range (mo - 1)).map fun i => (daysInMonth (some (yr + 1)) (i + 1) : Int)).foldl (· + ·) 0
  Frac.ofInt (31536000 * yr + 86400 * (yr / 400 - yr / 100 + yr / 4) + 86400 * monthDays + 86400 * da +
    3600 * hr + 60 * mi) + se

/-- `timeOnTimeline` of 1970-01-01T00:00:00Z: the origin of the global line of this module (seconds
since 1970-01-01T00:00:00Z) is at 62135596800 on the XML Schema time line. -/
def unixOriginOnTimeline : Int := 62135596800

/-! ## Positions and extents on the global line (OWL-Time 3.3, 4.1.8, 4.2.37 to 4.2.41) -/

/-- First moment of a value on the global line (seconds since 1970-01-01T00:00:00Z); absent month and
day are the first; an absent offset is the implicit time zone (parameter).  No position for values
without a year (`gMonth`, `gDay` recur every year). -/
def SevenProp.start (implicitTz : Int) (v : SevenProp) : Option Frac :=
  v.year.map fun y =>
    Frac.ofInt (daysFromCivil y (v.month.getD 1) (v.day.getD 1) * 86400 + ((v.hour.getD 0 : Nat) : Int) * 3600 +
      ((v.minute.getD 0 : Nat) : Int) * 60 - v.timezoneOffset.getD implicitTz * 60) + v.second.getD 0

/-- Extent of a value, by its finest property (OWL-Time 3.3: "even a time position has a finite
extent, corresponding to the precision"): a `dateTime` is an instant (0), a `date` a day, a
`gYearMonth` its month, a `gYear` its year. -/
def SevenProp.extent (v : SevenProp) : Option Frac :=
  if v.second.isSome then some 0 else
  match v.year, v.month, v.day with
  | some _, some _, some _ => some 86400
  | some y, some m, none => some (Frac.ofInt ((daysInMonth (some y) m : Int) * 86400))
  | some y, none, none => some (Frac.ofInt ((if isLeap y then 366 else 365) * 86400))
  | _, _, _ => none

/-- Limits on the global line. -/
def SevenProp.span (implicitTz : Int) (v : SevenProp) : Option (Frac × Frac) :=
  match v.start implicitTz, v.extent with
  | some b, some e => some (b, b + e)
  | _, _ => none

/-! ## Instants with all seven position properties (4.1.8) -/

/-- 4.1.8: "Seven properties, :inXSDDate, :inXSDDateTime (deprecated), :inXSDDateTimeStamp,
:inXSDgYear, :inXSDgYearMonth, :inTimePosition, and :inDateTime provide alternative ways to describe the
temporal position of an :Instant."  (`inTimePosition` and `inDateTime` are sub-properties of
`inTemporalPosition`, 4.2.18, 4.2.36, and are given as `TemporalPosition`s.) -/
structure InstantDescFull where
  inXSDDate : List String := []
  inXSDDateTime : List String := []
  inXSDDateTimeStamp : List String := []
  inXSDgYear : List String := []
  inXSDgYearMonth : List String := []
  inTemporalPosition : List TemporalPosition := []

/-- The number of descriptions. -/
def InstantDescFull.count (i : InstantDescFull) : Nat :=
  i.inXSDDate.length + i.inXSDDateTime.length + i.inXSDDateTimeStamp.length + i.inXSDgYear.length +
    i.inXSDgYearMonth.length + i.inTemporalPosition.length

/-- Limits on the global line of all descriptions (4.2.37 to 4.2.41 by the lexical maps). -/
def InstantDescFull.values (env : TREnv) (implicitTz : Int) (i : InstantDescFull) : List (Frac × Frac) :=
  i.inXSDDate.filterMap (fun s => (dateLexicalMap s).bind (SevenProp.span implicitTz)) ++
  i.inXSDDateTime.filterMap (fun s => (dateTimeLexicalMap s).bind (SevenProp.span implicitTz)) ++
  i.inXSDDateTimeStamp.filterMap (fun s => (dateTimeStampLexicalMap s).bind (SevenProp.span implicitTz)) ++
  i.inXSDgYear.filterMap (fun s => (gYearLexicalMap s).bind (SevenProp.span implicitTz)) ++
  i.inXSDgYearMonth.filterMap (fun s => (gYearMonthLexicalMap s).bind (SevenProp.span implicitTz)) ++
  i.inTemporalPosition.filterMap (TemporalPosition.resolve env)

/-- As `InstantDesc.consistent` (5.2), for all seven properties: every description resolves and of
any two the finer lies within the coarser. -/
def InstantDescFull.consistent (env : TREnv) (implicitTz : Int) (i : InstantDescFull) : Prop :=
  (i.values env implicitTz).length = i.count ∧
  ∀ a ∈ i.values env implicitTz, ∀ b ∈ i.values env implicitTz, Posn.within a b ∨ Posn.within b a

instance (env : TREnv) (tz : Int) (i : InstantDescFull) : Decidable (i.consistent env tz) := by
  unfold InstantDescFull.consistent; infer_instance

/-! ## `duration` values (3.3.6.1) and `durationMap` (3.3.6.2) -/

/-- A `duration` value: `months` (an integer) and `seconds` (a decimal). -/
structure DurationValue where
  months : Int
  seconds : Frac

/-- The integer value of a parsed numeral (the fields other than seconds are integers; their
denominator is 1). -/
def Frac.intPart (f : Frac) : Int := f.num / (f.den : Int)

/-- `duYearMonthFragmentMap`: 12 × years + months. -/
def duYearMonthFragmentMap (d : DurDesc) : Int :=
  12 * (d.years.map Frac.intPart).getD 0 + (d.months.map Frac.intPart).getD 0

/-- `duDayTimeFragmentMap`: 86400 × days + 3600 × hours + 60 × minutes + seconds. -/
def duDayTimeFragmentMap (d : DurDesc) : Frac :=
  Frac.ofInt (86400 * (d.days.map Frac.intPart).getD 0 + 3600 * (d.hours.map Frac.intPart).getD 0 +
    60 * (d.minutes.map Frac.intPart).getD 0) + d.seconds.getD 0

/-- `durationMap` (3.3.6.2): on a string of the lexical space, months and seconds, both negated when
'-' is present.  The fields are read by `parseISODuration` (Calendar) once the string has passed
`durationRe`, which fixes their order and forbids weeks and fractions other than in seconds. -/
def durationMap (s : String) : Option DurationValue :=
  if durationRe.accepts s then
    let (neg, rest) : Bool × List Char := match s.toList with | '-' :: r => (true, r) | l => (false, l)
    (parseISODuration (String.ofList rest)).map fun d =>
      if neg then ⟨-(duYearMonthFragmentMap d), -(duDayTimeFragmentMap d)⟩
      else ⟨duYearMonthFragmentMap d, duDayTimeFragmentMap d⟩
  else none

/-- Length in seconds when there are no months (3.4, 4.1.5: months are not comparable with days). -/
def DurationValue.toSeconds (d : DurationValue) : Option Frac := if d.months = 0 then some d.seconds else none

/-- 3.4 "these must all describe the same amount of time", with `hasXSDDuration` (4.2.15) values
included: every comparable description has the same length in seconds. -/
def durationsAgreeFull (xs : List String) (ds : List DurDesc) (us : List Dur) : Prop :=
  ∀ a ∈ xs.filterMap (fun s => (durationMap s).bind DurationValue.toSeconds) ++ ds.filterMap DurDesc.toSeconds ++
      us.filterMap Dur.toSeconds,
  ∀ b ∈ xs.filterMap (fun s => (durationMap s).bind DurationValue.toSeconds) ++ ds.filterMap DurDesc.toSeconds ++
      us.filterMap Dur.toSeconds, Frac.eqv a b

end Xsd
end Owl2Verify.SemWeb.Full.OwlTime
