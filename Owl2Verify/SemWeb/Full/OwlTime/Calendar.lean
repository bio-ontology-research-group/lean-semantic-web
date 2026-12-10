import Owl2Verify.SemWeb.Full.OwlTime.Vocabulary
import Owl2Verify.SemWeb.Full.OwlTime.Composition
/-!
# Time Ontology in OWL: the Gregorian calendar and clock, date-time descriptions, durations

Sections 3.2 to 3.4 and 4.1.1, 4.1.4 to 4.1.7, 4.1.10, 4.1.15, 4.2.3 to 4.2.6, 4.2.15 to 4.2.17,
4.2.37 to 4.2.46, 4.2.48 to 4.2.58.

The conventional calendar and clock are implemented here so that the document's examples can be
checked: day numbers (proleptic Gregorian, days since 1970-01-01), day of week, day of year, ISO 8601
week, an `xsd:dateTimeStamp` lexical parser, an `xsd:duration` lexical parser.  Leap seconds are
ignored, as the document says ("ignoring leap seconds", 3.2).  Time zones are a PARAMETER: the class
`time:TimeZone` is a stub; a zone is represented by its offset in minutes from UTC.

Instants of the model are seconds since 1970-01-01T00:00:00Z as `Frac`, so all temporal positions in
all reference systems are mapped into one time line (`Timeline Frac`).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

/-! ## Decimal numbers (xsd:decimal) as fractions -/

namespace Frac
instance : Add Frac := ⟨fun a b => ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul Frac := ⟨fun a b => ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : Neg Frac := ⟨fun a => ⟨-a.num, a.den, a.pos⟩⟩
instance : Sub Frac := ⟨fun a b => a + -b⟩
instance (n : Nat) : OfNat Frac n := ⟨⟨n, 1, by decide⟩⟩
/-- equality of the values -/
def eqv (a b : Frac) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
instance (a b : Frac) : Decidable (eqv a b) := Int.decEq _ _
/-- a decimal `m / 10^k`, as written in lexical forms -/
def decimal (m : Int) (k : Nat) : Frac := ⟨m, 10 ^ k, Nat.pow_pos (by decide)⟩
end Frac

/-! ## The Gregorian calendar -/

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def monthLength (y : Int) : Nat → Nat
  | 1 => 31 | 2 => if isLeap y then 29 else 28 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- Days since 1970-01-01 of the date `y-m-d` (proleptic Gregorian calendar). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- 0 = Sunday, ..., 6 = Saturday; 1970-01-01 was a Thursday. -/
def weekdayIndex (days : Int) : Nat := ((days + 4) % 7).toNat

def dayOfYearOf (y : Int) (m d : Nat) : Nat := (daysFromCivil y m d - daysFromCivil y 1 1 + 1).toNat

/-- ISO 8601 weekday, Monday = 1 ... Sunday = 7. -/
def isoWeekday (days : Int) : Nat := if weekdayIndex days = 0 then 7 else weekdayIndex days

/-- Number of ISO weeks of year `y`: 53 if 1 January is a Thursday, or a Wednesday in a leap year. -/
def weeksInIsoYear (y : Int) : Nat :=
  let w := weekdayIndex (daysFromCivil y 1 1)
  if w = 4 ∨ (isLeap y = true ∧ w = 3) then 53 else 52

/-- ISO 8601 week number ("week 1 is the week that contains the first Thursday in the year", 4.2.54). -/
def isoWeekOf (y : Int) (m d : Nat) : Nat :=
  let w : Int := ((dayOfYearOf y m d : Int) - (isoWeekday (daysFromCivil y m d) : Int) + 10) / 7
  if w < 1 then weeksInIsoYear (y - 1) else if w > (weeksInIsoYear y : Int) then 1 else w.toNat

/-- The seven individuals of `time:DayOfWeek` (4.1.3). -/
inductive Weekday | sunday | monday | tuesday | wednesday | thursday | friday | saturday
deriving DecidableEq, Repr

def Weekday.ofIndex : Nat → Weekday
  | 0 => .sunday | 1 => .monday | 2 => .tuesday | 3 => .wednesday | 4 => .thursday
  | 5 => .friday | _ => .saturday

def Weekday.iri : Weekday → IRI
  | .sunday => "time:Sunday" | .monday => "time:Monday" | .tuesday => "time:Tuesday"
  | .wednesday => "time:Wednesday" | .thursday => "time:Thursday" | .friday => "time:Friday"
  | .saturday => "time:Saturday"

def weekdayOf (days : Int) : Weekday := Weekday.ofIndex (weekdayIndex days)

/-- The twelve individuals of the Gregorian ontology (4.1.10): month number to IRI. -/
def monthIRI (m : Nat) : IRI := "greg:" ++ (monthNames.getD (m - 1) "")

/-- `time:TemporalUnit` individuals (4.1.15, 4.4). -/
inductive TUnit | second | minute | hour | day | week | month | year | decade | century | millenium
deriving DecidableEq, Repr

def TUnit.iri : TUnit → IRI
  | .second => "time:unitSecond" | .minute => "time:unitMinute" | .hour => "time:unitHour"
  | .day => "time:unitDay" | .week => "time:unitWeek" | .month => "time:unitMonth"
  | .year => "time:unitYear" | .decade => "time:unitDecade" | .century => "time:unitCentury"
  | .millenium => "time:unitMillenium"

/-- Length in seconds of the units that have a fixed length (not month, year and multiples:
"the length of the month is not fixed", 4.1.5). -/
def TUnit.fixedSeconds : TUnit → Option Nat
  | .second => some 1 | .minute => some 60 | .hour => some 3600 | .day => some 86400
  | .week => some 604800 | _ => none

/-! ## Date-time descriptions with the Gregorian calendar (`time:DateTimeDescription`) -/

/-- An individual of `time:DateTimeDescription` (4.1.1): the elements of the Gregorian
calendar-clock; each of `year` ... `monthOfYear` is optional (cardinality `max 1`), `unitType` is
mandatory (`exactly 1`); `timeZone` is given as its UTC offset in minutes (parameter, 4.1.17). -/
structure GregDTD where
  unitType : TUnit
  year : Option Int := none
  month : Option Nat := none
  day : Option Nat := none
  hour : Option Nat := none
  minute : Option Nat := none
  second : Option Frac := none
  week : Option Nat := none
  dayOfYear : Option Nat := none
  dayOfWeek : Option Weekday := none
  monthOfYear : Option Nat := none
  tzMinutes : Option Int := none

namespace GregDTD

/-- 4.1.6: "Individual values SHOULD be consistent with each other and the calendar": values in range,
the day exists in the month, and day of year, day of week, ISO week and month name agree with
year-month-day when those are present. -/
def consistentB (d : GregDTD) : Bool :=
  (match d.month with | some m => decide (1 ≤ m ∧ m ≤ 12) | none => true) &&
  (match d.hour with | some h => decide (h < 24) | none => true) &&
  (match d.minute with | some m => decide (m < 60) | none => true) &&
  (match d.second with | some s => decide (Frac.lt s 60) | none => true) &&
  (match d.day, d.month, d.year with
   | some dd, some m, some y => decide (1 ≤ dd ∧ dd ≤ monthLength y m)
   | some dd, some m, none => decide (1 ≤ dd ∧ dd ≤ monthLength 2000 m)
   | some dd, none, _ => decide (1 ≤ dd ∧ dd ≤ 31)
   | _, _, _ => true) &&
  (match d.year, d.month, d.day with
   | some y, some m, some dd =>
       (match d.dayOfYear with | some n => decide (n = dayOfYearOf y m dd) | none => true) &&
       (match d.dayOfWeek with | some w => decide (w = weekdayOf (daysFromCivil y m dd)) | none => true) &&
       (match d.week with | some w => decide (w = isoWeekOf y m dd) | none => true)
   | _, _, _ => true) &&
  (match d.month, d.monthOfYear with | some m, some n => decide (m = n) | _, _ => true)

def consistent (d : GregDTD) : Prop := d.consistentB = true

/-- 5.3: "the :unitType - which determines the precision - is set to :unitYear, and only the :year
element is provided in the value": the finest element present matches the unit. -/
def precisionB (d : GregDTD) : Bool :=
  match d.unitType with
  | .second => d.second.isSome
  | .minute => d.minute.isSome && d.second.isNone
  | .hour => d.hour.isSome && d.minute.isNone && d.second.isNone
  | .day => d.day.isSome && d.hour.isNone && d.minute.isNone && d.second.isNone
  | .week => d.week.isSome && d.day.isNone && d.hour.isNone && d.minute.isNone && d.second.isNone
  | .month => d.month.isSome && d.day.isNone && d.hour.isNone && d.minute.isNone && d.second.isNone
  | .year | .decade | .century | .millenium =>
      d.year.isSome && d.month.isNone && d.day.isNone && d.hour.isNone && d.minute.isNone && d.second.isNone

def secOfDay (d : GregDTD) : Frac :=
  Frac.ofInt ((d.hour.getD 0 : Nat) * 3600 + (d.minute.getD 0 : Nat) * 60) + d.second.getD 0

/-- Start of the date-time element, as seconds since 1970-01-01T00:00:00Z (a missing time zone is UTC). -/
def start (d : GregDTD) : Option Frac :=
  match d.year with
  | none => none
  | some y =>
    let tz : Int := d.tzMinutes.getD 0
    let days : Int :=
      match d.unitType, d.week with
      | .week, some w =>
          let j4 := daysFromCivil y 1 4
          j4 - ((isoWeekday j4 : Nat) - 1 : Int) + 7 * ((w : Int) - 1)
      | _, _ => daysFromCivil y (d.month.getD 1) (d.day.getD 1)
    some (Frac.ofInt (days * 86400 - tz * 60) + d.secOfDay)

/-- The desired extent of a unit starting at the given date (in seconds): months and years are
calendar-dependent. -/
def extentSeconds (d : GregDTD) : Option Frac :=
  match d.unitType with
  | .second => some 1 | .minute => some 60 | .hour => some 3600 | .day => some 86400
  | .week => some 604800
  | .month =>
    match d.year, d.month with
    | some y, some m =>
      some (Frac.ofInt (((daysFromCivil (if m = 12 then y + 1 else y) (if m = 12 then 1 else m + 1) 1)
        - daysFromCivil y m 1) * 86400))
    | _, _ => none
  | .year => d.year.map fun y => Frac.ofInt ((daysFromCivil (y + 1) 1 1 - daysFromCivil y 1 1) * 86400)
  | .decade => d.year.map fun y => Frac.ofInt ((daysFromCivil (y + 10) 1 1 - daysFromCivil y 1 1) * 86400)
  | .century => d.year.map fun y => Frac.ofInt ((daysFromCivil (y + 100) 1 1 - daysFromCivil y 1 1) * 86400)
  | .millenium => d.year.map fun y => Frac.ofInt ((daysFromCivil (y + 1000) 1 1 - daysFromCivil y 1 1) * 86400)

/-- 3.3: "a GeneralDateTimeDescription or DateTimeDescription has a duration corresponding to the
value of its :unitType"; 4.2.8: "The beginning and end of the interval coincide with the limits of
the shortest element in the description". -/
def limits (d : GregDTD) : Option (Frac × Frac) :=
  match d.start, d.extentSeconds with
  | some b, some e => some (b, b + e)
  | _, _ => none

/-- `DateTimeInterval` of a description (4.1.2): the proper interval with those limits. -/
def toInterval (d : GregDTD) : Option (PInterval Frac) :=
  match d.limits with
  | some (b, e) => if h : Frac.lt b e then some ⟨b, e, h⟩ else none
  | none => none

end GregDTD

/-! ## `xsd:dateTimeStamp` and `xsd:duration` lexical forms (delegated to XML Schema; a concrete parser) -/

def takeDigits : List Char → List Nat × List Char
  | [] => ([], [])
  | c :: cs =>
    if c.isDigit then
      let r := takeDigits cs
      ((c.toNat - 48) :: r.1, r.2)
    else ([], c :: cs)

def digitsVal (ds : List Nat) : Nat := ds.foldl (fun a d => a * 10 + d) 0

/-- A parsed `xsd:dateTimeStamp` (time-zone offset mandatory). -/
structure XsdDT where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Frac
  tzMinutes : Int

/-- Parser of the `xsd:dateTimeStamp` lexical form
`-?yyyy-mm-ddThh:mm:ss(.s+)?(Z|(+|-)hh:mm)`, with range checks. -/
def parseDateTimeStamp (s : String) : Option XsdDT :=
  let l := s.toList
  let (neg, l) := match l with | '-' :: r => (true, r) | _ => (false, l)
  let (ys, l) := takeDigits l
  match l with
  | '-' :: l =>
    let (ms, l) := takeDigits l
    match l with
    | '-' :: l =>
      let (ds, l) := takeDigits l
      match l with
      | 'T' :: l =>
        let (hs, l) := takeDigits l
        match l with
        | ':' :: l =>
          let (mis, l) := takeDigits l
          match l with
          | ':' :: l =>
            let (ss, l) := takeDigits l
            let (fr, l) := match l with
              | '.' :: l' => let r := takeDigits l'; (r.1, r.2)
              | _ => ([], l)
            let tz? : Option Int :=
              match l with
              | ['Z'] => some 0
              | sgn :: l' =>
                if sgn = '+' ∨ sgn = '-' then
                  let (hh, l'') := takeDigits l'
                  match l'' with
                  | ':' :: l3 =>
                    let (mm, l4) := takeDigits l3
                    if hh.length = 2 ∧ mm.length = 2 ∧ l4 = [] ∧ digitsVal hh ≤ 14 ∧ digitsVal mm < 60 then
                      let v : Int := (digitsVal hh : Int) * 60 + (digitsVal mm : Int)
                      some (if sgn = '-' then -v else v)
                    else none
                  | _ => none
                else none
              | [] => none
            let y : Int := if neg then -(digitsVal ys : Int) else (digitsVal ys : Int)
            if h : ys.length ≥ 4 ∧ ms.length = 2 ∧ ds.length = 2 ∧ hs.length = 2 ∧ mis.length = 2 ∧
                ss.length = 2 then
              match tz? with
              | some tz =>
                let m := digitsVal ms
                let d := digitsVal ds
                if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLength y m ∧ digitsVal hs < 24 ∧
                    digitsVal mis < 60 ∧ digitsVal ss < 60 then
                  some ⟨y, m, d, digitsVal hs, digitsVal mis,
                    Frac.ofInt (digitsVal ss : Nat) + (if fr = [] then 0 else Frac.decimal (digitsVal fr) fr.length),
                    tz⟩
                else none
              | none => none
            else none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The position of the described instant on the global line (seconds since 1970-01-01T00:00:00Z). -/
def XsdDT.epoch (t : XsdDT) : Frac :=
  Frac.ofInt (daysFromCivil t.year t.month t.day * 86400 + (t.hour : Int) * 3600 +
    (t.minute : Int) * 60 - t.tzMinutes * 60) + t.second

/-! ## Durations (`time:DurationDescription`, `time:Duration`, `xsd:duration`) -/

/-- An individual of `time:GeneralDurationDescription` / `time:DurationDescription` (4.1.5, 4.1.7):
the seven properties are optional decimals. -/
structure DurDesc where
  years : Option Frac := none
  months : Option Frac := none
  weeks : Option Frac := none
  days : Option Frac := none
  hours : Option Frac := none
  minutes : Option Frac := none
  seconds : Option Frac := none

namespace DurDesc
def isZero (o : Option Frac) : Bool := match o with | none => true | some f => decide (Frac.eqv f 0)

/-- Length in seconds, when comparable: "a value like 2.5 months cannot be exactly compared with a
similar duration expressed in terms of weeks or days" (4.1.5), so a description with non-zero years
or months has no length in seconds. -/
def toSeconds (d : DurDesc) : Option Frac :=
  if isZero d.years && isZero d.months then
    some (d.weeks.getD 0 * 604800 + d.days.getD 0 * 86400 + d.hours.getD 0 * 3600 +
      d.minutes.getD 0 * 60 + d.seconds.getD 0)
  else none
end DurDesc

/-- An individual of `time:Duration` (4.1.4): `numericDuration` and `unitType`. -/
structure Dur where
  numericDuration : Frac
  unitType : TUnit

/-- Length in seconds when the unit has a fixed length. -/
def Dur.toSeconds (d : Dur) : Option Frac := d.unitType.fixedSeconds.map fun u => d.numericDuration * Frac.ofInt u

/-- Parser of the `xsd:duration` lexical form `PnYnMnWnDTnHnMnS` (integers and decimal seconds
only; negative durations are not parsed). -/
def parseISODuration (s : String) : Option DurDesc :=
  let rec go : Nat → Bool → List Char → DurDesc → Option DurDesc
    | 0, _, _, _ => none
    | fuel + 1, inTime, l, acc =>
      match l with
      | [] => some acc
      | 'T' :: r => if inTime then none else go fuel true r acc
      | c :: _ =>
        if c.isDigit then
          let (ds, r) := takeDigits l
          let (fr, r) := match r with
            | '.' :: r' => let q := takeDigits r'; (q.1, q.2)
            | _ => ([], r)
          let v : Frac := Frac.ofInt (digitsVal ds : Nat) +
            (if fr = [] then 0 else Frac.decimal (digitsVal fr) fr.length)
          match r with
          | u :: r' =>
            match inTime, u with
            | false, 'Y' => go fuel inTime r' { acc with years := some v }
            | false, 'M' => go fuel inTime r' { acc with months := some v }
            | false, 'W' => go fuel inTime r' { acc with weeks := some v }
            | false, 'D' => go fuel inTime r' { acc with days := some v }
            | true, 'H' => go fuel inTime r' { acc with hours := some v }
            | true, 'M' => go fuel inTime r' { acc with minutes := some v }
            | true, 'S' => go fuel inTime r' { acc with seconds := some v }
            | _, _ => none
          | [] => none
        else none
  match s.toList with
  | 'P' :: r => go (s.length + 2) false r {}
  | _ => none

end Owl2Verify.SemWeb.Full.OwlTime
