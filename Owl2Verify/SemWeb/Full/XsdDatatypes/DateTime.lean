import Owl2Verify.SemWeb.Full.XsdDatatypes.Numerals

/-!
# XSD 1.1 Part 2 — the seven-property date/time model (3.3.7–3.3.14, 3.4.28, D.2, E.3)

* D.2.1 the seven-property model, property ranges, per-datatype absence rules and the
  day-of-month value constraint;
* D.2.2 / E.3.5 fragment productions [56]–[63], datatype productions [16]–[23], [44], the
  day-of-month representation constraint, fragment value maps and the eight lexical mappings;
* E.3.1 normalisation procedures, E.3.2 ·daysInMonth· and ·newDateTime·, E.3.4 ·timeOnTimeline·;
* the order of D.2.1 (with the ±14:00 imputation for values without time zone offset);
* E.3.6 the fragment canonical maps and the eight canonical mappings.

E.3.3 (·dateTimePlusDuration·) is in `Duration.lean`, after the duration datatype.

Modelling notes.
* "call by location" procedures of E.3.1 are functions returning the updated tuple.
* The loop of ·normalizeDay· ("Repeat until ...") runs with fuel |da| + 2; each round moves da
  by at least 28 towards the range or stops, so the fuel is never exhausted.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

open Gram

/-! ## D.2.1 the seven-property model -/

/-- D.2.1 "Properties of Date/time Seven-property Models": year, month, day, hour, minute,
second, timezoneOffset; `none` is the distinguished value ·absent·. -/
structure DT7 where
  year : Option Int
  month : Option Int
  day : Option Int
  hour : Option Int
  minute : Option Int
  second : Option Rat
  timezoneOffset : Option Int
  deriving DecidableEq, Repr

/-- E.3.2 ·daysInMonth· (y, m): 28 when m is 2 and y is not divisible by 4, or is divisible by
100 but not by 400, or is absent; 29 when m is 2 and y is divisible by 400, or by 4 but not by
100; 30 when m is 4, 6, 9 or 11; 31 otherwise. -/
def daysInMonth (y : Option Int) (m : Int) : Int :=
  if m = 2 then
    match y with
    | none => 28
    | some y => if (y % 400 = 0) ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else 31

/-- D.2.1 the property ranges: month 1–12, day 1–31, hour 0–23, minute 0–59, second a decimal
number with 0 ≤ s < 60, timezoneOffset −840–840 (each only when present). -/
def DT7.propertiesInRange (v : DT7) : Bool :=
  (v.month.all fun m => 1 ≤ m && m ≤ 12) &&
  (v.day.all fun d => 1 ≤ d && d ≤ 31) &&
  (v.hour.all fun h => 0 ≤ h && h ≤ 23) &&
  (v.minute.all fun m => 0 ≤ m && m ≤ 59) &&
  (v.second.all fun s => decide (0 ≤ s) && decide (s < 60) && isDecimalNumber s) &&
  (v.timezoneOffset.all fun t => -840 ≤ t && t ≤ 840)

/-- The eight primitive datatypes that use the seven-property model. -/
inductive DTKind where
  | dateTime | time | date | gYearMonth | gYear | gMonthDay | gDay | gMonth
  deriving DecidableEq, Repr

/-- Which of the six primary properties are required (true) or required to be absent (false):
3.3.7.1 "with no properties except timezoneOffset permitted to be absent", 3.3.8.1 "year, month,
and day required to be absent", 3.3.9.1 "hour, minute, and second required to be absent",
3.3.10.1 – 3.3.14.1 likewise. -/
def DTKind.present : DTKind → Bool × Bool × Bool × Bool × Bool × Bool
  | .dateTime => (true, true, true, true, true, true)
  | .time => (false, false, false, true, true, true)
  | .date => (true, true, true, false, false, false)
  | .gYearMonth => (true, true, false, false, false, false)
  | .gYear => (true, false, false, false, false, false)
  | .gMonthDay => (false, true, true, false, false, false)
  | .gDay => (false, false, true, false, false, false)
  | .gMonth => (false, true, false, false, false, false)

/-- Constraint: Day-of-month Values (3.3.7.1, 3.3.9.1): "The day value must be no more than 30 if
month is one of 4, 6, 9, or 11; no more than 28 if month is 2 and year is not divisible by 4, or
is divisible by 100 but not by 400; and no more than 29 if month is 2 and year is divisible by
400, or by 4 but not by 100." For gMonthDay (3.3.12.1): "no more than 29 if month is 2". -/
def dayOfMonthOK (k : DTKind) (v : DT7) : Bool :=
  match v.month, v.day with
  | some m, some d =>
    match k with
    | .gMonthDay => d ≤ (if m = 2 then 29 else daysInMonth none m)
    | _ => d ≤ daysInMonth v.year m
  | _, _ => true

/-- Value space of a date/time datatype: the presence pattern, the property ranges and the
day-of-month constraint. -/
def DTKind.inValueSpace (k : DTKind) (v : DT7) : Bool :=
  let (y, mo, d, h, mi, s) := k.present
  v.year.isSome == y && v.month.isSome == mo && v.day.isSome == d && v.hour.isSome == h &&
  v.minute.isSome == mi && v.second.isSome == s && v.propertiesInRange && dayOfMonthOK k v

/-! ## E.3.1 normalisation of property values -/

/-- E.3.1 ·normalizeMonth· (yr, mo): "Add (mo − 1) ·div· 12 to yr. Set mo to (mo − 1) ·mod· 12
+ 1." -/
def normalizeMonth (yr mo : Int) : Int × Int :=
  (yr + Int.fdiv (mo - 1) 12, Int.fmod (mo - 1) 12 + 1)

/-- The "Repeat until da is positive and not greater than ·daysInMonth·(yr, mo)" loop of
·normalizeDay·, one round per fuel unit; a round performs step 2.1 and then step 2.2 on the
updated values, as printed. -/
def normalizeDayLoop : Nat → Int → Int → Int → Int × Int × Int
  | 0, yr, mo, da => (yr, mo, da)
  | f + 1, yr, mo, da =>
    if 0 < da ∧ da ≤ daysInMonth (some yr) mo then (yr, mo, da)
    else
      -- 2.1 If da exceeds ·daysInMonth·(yr, mo): subtract that limit, add 1 to mo, normalizeMonth
      let (yr, mo, da) :=
        if da > daysInMonth (some yr) mo then
          let da' := da - daysInMonth (some yr) mo
          let (yr', mo') := normalizeMonth yr (mo + 1)
          (yr', mo', da')
        else (yr, mo, da)
      -- 2.2 If da is not positive: subtract 1 from mo, normalizeMonth, add the new limit to da
      let (yr, mo, da) :=
        if da ≤ 0 then
          let (yr', mo') := normalizeMonth yr (mo - 1)
          (yr', mo', da + daysInMonth (some yr') mo')
        else (yr, mo, da)
      normalizeDayLoop f yr mo da

/-- E.3.1 ·normalizeDay· (yr, mo, da): normalizeMonth, then the loop. -/
def normalizeDay (yr mo da : Int) : Int × Int × Int :=
  let (yr, mo) := normalizeMonth yr mo
  normalizeDayLoop (da.natAbs + 2) yr mo da

/-- E.3.1 ·normalizeMinute· (yr, mo, da, hr, mi): carry minutes into hours and hours into days,
then ·normalizeDay·. -/
def normalizeMinute (yr mo da hr mi : Int) : Int × Int × Int × Int × Int :=
  let hr := hr + Int.fdiv mi 60
  let mi := Int.fmod mi 60
  let da := da + Int.fdiv hr 24
  let hr := Int.fmod hr 24
  let (yr, mo, da) := normalizeDay yr mo da
  (yr, mo, da, hr, mi)

/-- E.3.1 ·normalizeSecond· (yr, mo, da, hr, mi, se): "Add se ·div· 60 to mi. Set se to se ·mod·
60. ·normalizeMinute·(yr, mo, da, hr, mi)." -/
def normalizeSecond (yr mo da hr mi : Int) (se : Rat) : Int × Int × Int × Int × Int × Rat :=
  let mi := mi + div se 60
  let se := mod se 60
  let (yr, mo, da, hr, mi) := normalizeMinute yr mo da hr mi
  (yr, mo, da, hr, mi, se)

/-! ## E.3.2 ·newDateTime· -/

/-- E.3.2 ·newDateTime· (Yr, Mo, Da, Hr, Mi, Se, Tz): absent arguments are replaced by
1, 1, 1, 0, 0, 0 for the computation, ·normalizeSecond· is applied, and each property is set to
absent when its argument was absent, otherwise to the normalised value. -/
def newDateTime (Yr Mo Da Hr Mi : Option Int) (Se : Option Rat) (Tz : Option Int) : DT7 :=
  let yr := Yr.getD 1
  let mo := Mo.getD 1
  let da := Da.getD 1
  let hr := Hr.getD 0
  let mi := Mi.getD 0
  let se := Se.getD 0
  let (yr, mo, da, hr, mi, se) := normalizeSecond yr mo da hr mi se
  { year := Yr.map fun _ => yr
    month := Mo.map fun _ => mo
    day := Da.map fun _ => da
    hour := Hr.map fun _ => hr
    minute := Mi.map fun _ => mi
    second := Se.map fun _ => se
    timezoneOffset := Tz }

/-! ## E.3.4 time on timeline -/

/-- E.3.4 ·timeOnTimeline· (dt): with yr = 1971 or year − 1, mo = 12 or month, da =
·daysInMonth·(yr+1, mo) − 1 or day − 1, hr, mi, se = 0 or the property;
"Subtract ·timezoneOffset· from mi when ·timezoneOffset· is not absent";
ToTl = 31536000 × yr + 86400 × (yr ·div· 400 − yr ·div· 100 + yr ·div· 4)
       + 86400 × Σ_{m < mo} ·daysInMonth·(yr + 1, m) + 86400 × da + 3600 × hr + 60 × mi + se. -/
def timeOnTimeline (dt : DT7) : Rat :=
  let yr : Int := match dt.year with | none => 1971 | some y => y - 1
  let mo : Int := dt.month.getD 12
  let da : Int := match dt.day with | none => daysInMonth (some (yr + 1)) mo - 1 | some d => d - 1
  let hr : Int := dt.hour.getD 0
  let mi0 : Int := dt.minute.getD 0
  let se : Rat := dt.second.getD 0
  let mi : Int := match dt.timezoneOffset with | none => mi0 | some t => mi0 - t
  let monthDays : Int :=
    ((List.range (mo.toNat - 1)).map fun i => daysInMonth (some (yr + 1)) (i + 1 : Nat)).foldl (· + ·) 0
  ((31536000 * yr + 86400 * (Int.fdiv yr 400 - Int.fdiv yr 100 + Int.fdiv yr 4)
    + 86400 * monthDays + 86400 * da + 3600 * hr + 60 * mi : Int) : Rat) + se

/-! ## D.2.1 equality and order -/

/-- Compare two rationals. -/
def ratCompare (x y : Rat) : Ordering := if x < y then .lt else if x = y then .eq else .gt

/-- D.2.1 "Values from any one date/time datatype using the seven-component model (all except
duration) are ordered the same as their ·timeOnTimeline· values, except that if one value's
·timezoneOffset· is absent and the other's is not, and using maximum and minimum
·timezoneOffset· values for the one whose ·timezoneOffset· is actually absent changes the
resulting (strict) inequality, the original two values are incomparable." -/
def dtCompare (a b : DT7) : PartialOrdering :=
  match a.timezoneOffset, b.timezoneOffset with
  | none, some _ =>
    let r1 := ratCompare (timeOnTimeline { a with timezoneOffset := some 840 }) (timeOnTimeline b)
    let r2 := ratCompare (timeOnTimeline { a with timezoneOffset := some (-840) }) (timeOnTimeline b)
    if r1 = r2 then some r1 else none
  | some _, none =>
    let r1 := ratCompare (timeOnTimeline a) (timeOnTimeline { b with timezoneOffset := some 840 })
    let r2 := ratCompare (timeOnTimeline a) (timeOnTimeline { b with timezoneOffset := some (-840) })
    if r1 = r2 then some r1 else none
  | _, _ => some (ratCompare (timeOnTimeline a) (timeOnTimeline b))

/-- D.2.1 equality: equal iff they are at the same position on the time line (compared as
above). -/
def dtEqual (a b : DT7) : Bool := dtCompare a b == some .eq

/-! ## D.2.2 fragment productions [56]–[63] -/

/-- `[1-9]` -/
def nzDigit : Gram := chr fun c => '1' ≤ c && c ≤ '9'
/-- A character range `[lo-hi]`. -/
def range (lo hi : Char) : Gram := chr fun c => lo ≤ c && c ≤ hi

/-- [56] `yearFrag ::= '-'? (([1-9] digit digit digit+)) | ('0' digit digit digit))`. The
printed parentheses are unbalanced; the production is read as
`'-'? (([1-9] digit digit digit+) | ('0' digit digit digit))`, which is what the regular
expression of 3.3.7.2 (`-?([1-9][0-9]{3,}|0[0-9]{3})`) says (Observation). -/
def yearFrag : Gram :=
  seq (opt (ch '-')) (alt (seqs [nzDigit, digit, digit, plus digit]) (seqs [ch '0', digit, digit, digit]))
/-- [57] `monthFrag ::= ('0' [1-9]) | ('1' [0-2])` -/
def monthFrag : Gram := alt (seq (ch '0') nzDigit) (seq (ch '1') (range '0' '2'))
/-- [58] `dayFrag ::= ('0' [1-9]) | ([12] digit) | ('3' [01])` -/
def dayFrag : Gram := alts [seq (ch '0') nzDigit, seq (range '1' '2') digit, seq (ch '3') (range '0' '1')]
/-- [59] `hourFrag ::= ([01] digit) | ('2' [0-3])` -/
def hourFrag : Gram := alt (seq (range '0' '1') digit) (seq (ch '2') (range '0' '3'))
/-- [60] `minuteFrag ::= [0-5] digit` -/
def minuteFrag : Gram := seq (range '0' '5') digit
/-- [61] `secondFrag ::= ([0-5] digit) ('.' digit+)?` -/
def secondFrag : Gram := seq (seq (range '0' '5') digit) (opt (seq (ch '.') (plus digit)))
/-- [62] `endOfDayFrag ::= '24:00:00' ('.' '0'+)?` -/
def endOfDayFrag : Gram := seq (lit "24:00:00".toList) (opt (seq (ch '.') (plus (ch '0'))))
/-- [63] `timezoneFrag ::= 'Z' | ('+' | '-') (('0' digit | '1' [0-3]) ':' minuteFrag | '14:00')` -/
def timezoneFrag : Gram :=
  alt (ch 'Z') (seq (alt (ch '+') (ch '-'))
    (alt (seqs [alt (seq (ch '0') digit) (seq (ch '1') (range '0' '3')), ch ':', minuteFrag])
      (lit "14:00".toList)))

/-- The time-of-day part `((hourFrag ':' minuteFrag ':' secondFrag) | endOfDayFrag)`. -/
def timeOfDayPart : Gram := alt (seqs [hourFrag, ch ':', minuteFrag, ch ':', secondFrag]) endOfDayFrag

/-! ## Splitting literals into fragments (used by the constraint and the lexical maps) -/

/-- Leading run of digits. -/
def spanDigits : Str → Str × Str
  | c :: cs => if isDigitChar c then let (a, b) := spanDigits cs; (c :: a, b) else ([], c :: cs)
  | [] => ([], [])

/-- The yearFrag at the start of a literal: optional '-' and the maximal run of digits. -/
def takeYearFrag : Str → Str × Str
  | '-' :: r => let (d, rest) := spanDigits r; ('-' :: d, rest)
  | s => spanDigits s

/-- Split a time-of-day part followed by an optional timezoneFrag: returns
(hourFrag, minuteFrag, secondFrag or none for endOfDayFrag, timezoneFrag text). -/
def splitTimePart (s : Str) : Str × Str × Option Str × Str :=
  if s.take 2 = "24".toList then
    -- endOfDayFrag '24:00:00' ('.' '0'+)?
    let rest := s.drop 8
    let rest := match rest with
      | '.' :: r => (spanDigits r).2
      | r => r
    ("24".toList, "00".toList, none, rest)
  else
    let H := s.take 2
    let MI := (s.drop 3).take 2
    let afterMin := s.drop 6
    let (S0, rest) := spanDigits afterMin
    let (S, rest) := match rest with
      | '.' :: r => let (f, rest') := spanDigits r; (S0 ++ '.' :: f, rest')
      | r => (S0, r)
    (H, MI, some S, rest)

/-- Fragments of a date/time literal (each `none` when absent from the literal). -/
structure DTParts where
  Y : Option Str := none
  MO : Option Str := none
  D : Option Str := none
  H : Option Str := none
  MI : Option Str := none
  S : Option Str := none
  endOfDay : Bool := false
  T : Option Str := none
  deriving Repr

/-- Timezone text to an optional fragment. -/
def tzPart (rest : Str) : Option Str := if rest.isEmpty then none else some rest

/-- Split a literal of the given kind into fragments (assumes the literal matches the
production; used only on such literals). -/
def splitParts : DTKind → Str → DTParts
  | .dateTime, s =>
    let (Y, r) := takeYearFrag s
    let MO := (r.drop 1).take 2
    let D := (r.drop 4).take 2
    let (H, MI, S, rest) := splitTimePart (r.drop 7)
    { Y := some Y, MO := some MO, D := some D, H := some H, MI := some MI, S := S,
      endOfDay := S.isNone, T := tzPart rest }
  | .time, s =>
    let (H, MI, S, rest) := splitTimePart s
    { H := some H, MI := some MI, S := S, endOfDay := S.isNone, T := tzPart rest }
  | .date, s =>
    let (Y, r) := takeYearFrag s
    { Y := some Y, MO := some ((r.drop 1).take 2), D := some ((r.drop 4).take 2), T := tzPart (r.drop 6) }
  | .gYearMonth, s =>
    let (Y, r) := takeYearFrag s
    { Y := some Y, MO := some ((r.drop 1).take 2), T := tzPart (r.drop 3) }
  | .gYear, s =>
    let (Y, r) := takeYearFrag s
    { Y := some Y, T := tzPart r }
  | .gMonthDay, s =>
    { MO := some ((s.drop 2).take 2), D := some ((s.drop 5).take 2), T := tzPart (s.drop 7) }
  | .gDay, s => { D := some ((s.drop 3).take 2), T := tzPart (s.drop 5) }
  | .gMonth, s => { MO := some ((s.drop 2).take 2), T := tzPart (s.drop 4) }

/-! ## E.3.5 partial date/time lexical mappings -/

/-- E.3.5 ·yearFragValue· (YR) = ·noDecimalMap·(YR). -/
def yearFragValue (YR : Str) : Int := noDecimalMap YR
/-- E.3.5 ·monthFragValue· (MO) = ·unsignedNoDecimalMap·(MO). -/
def monthFragValue (MO : Str) : Int := unsignedNoDecimalMap MO
/-- E.3.5 ·dayFragValue· (DA) = ·unsignedNoDecimalMap·(DA). -/
def dayFragValue (DA : Str) : Int := unsignedNoDecimalMap DA
/-- E.3.5 ·hourFragValue· (HR) = ·unsignedNoDecimalMap·(HR). -/
def hourFragValue (HR : Str) : Int := unsignedNoDecimalMap HR
/-- E.3.5 ·minuteFragValue· (MI) = ·unsignedNoDecimalMap·(MI). -/
def minuteFragValue (MI : Str) : Int := unsignedNoDecimalMap MI
/-- E.3.5 ·secondFragValue· (SE): ·unsignedNoDecimalMap·(SE) when no decimal point occurs,
·unsignedDecimalPtMap·(SE) otherwise. -/
def secondFragValue (SE : Str) : Rat :=
  if SE.contains '.' then unsignedDecimalPtMap SE else (unsignedNoDecimalMap SE : Rat)
/-- E.3.5 ·timezoneFragValue· (TZ): 0 for 'Z', otherwise ±(H × 60 + M); the printed text applies
·unsignedDecimalPtMap· to the hour and minute fragments, which have no decimal point; that
function returns the integer value for such input here. -/
def timezoneFragValue (TZ : Str) : Int :=
  if TZ = ['Z'] then 0
  else
    let sign := TZ.head?
    let H := (TZ.drop 1).take 2
    let M := (TZ.drop 4).take 2
    let v : Int := (unsignedDecimalPtMap H * 60 + unsignedDecimalPtMap M).floor
    if sign = some '-' then -v else v

/-! ## Datatype productions [16]–[23], [44] and the day-of-month representation constraint -/

/-- [16] `dateTimeLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag 'T' ((hourFrag ':'
minuteFrag ':' secondFrag) | endOfDayFrag) timezoneFrag?` (grammar only). -/
def dateTimeLexicalRepGrammar : Gram :=
  seqs [yearFrag, ch '-', monthFrag, ch '-', dayFrag, ch 'T', timeOfDayPart, opt timezoneFrag]
/-- [17] `timeLexicalRep ::= ((hourFrag ':' minuteFrag ':' secondFrag) | endOfDayFrag)
timezoneFrag?` -/
def timeLexicalRep : Gram := seq timeOfDayPart (opt timezoneFrag)
/-- [18] `dateLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag timezoneFrag?` (grammar only) -/
def dateLexicalRepGrammar : Gram := seqs [yearFrag, ch '-', monthFrag, ch '-', dayFrag, opt timezoneFrag]
/-- [19] `gYearMonthLexicalRep ::= yearFrag '-' monthFrag timezoneFrag?` -/
def gYearMonthLexicalRep : Gram := seqs [yearFrag, ch '-', monthFrag, opt timezoneFrag]
/-- [20] `gYearLexicalRep ::= yearFrag timezoneFrag?` -/
def gYearLexicalRep : Gram := seq yearFrag (opt timezoneFrag)
/-- [21] `gMonthDayLexicalRep ::= '--' monthFrag '-' dayFrag timezoneFrag?` (grammar only) -/
def gMonthDayLexicalRepGrammar : Gram := seqs [lit "--".toList, monthFrag, ch '-', dayFrag, opt timezoneFrag]
/-- [22] `gDayLexicalRep ::= '---' dayFrag timezoneFrag?` -/
def gDayLexicalRep : Gram := seqs [lit "---".toList, dayFrag, opt timezoneFrag]
/-- [23] `gMonthLexicalRep ::= '--' monthFrag timezoneFrag?` -/
def gMonthLexicalRep : Gram := seqs [lit "--".toList, monthFrag, opt timezoneFrag]

/-- Constraint: Day-of-month Representations (3.3.7.2, 3.3.9.2, 3.3.12.2): "a dayFrag must not
begin with the digit '3' or be '29' unless the value to which it would map would satisfy the
value constraint on day values". -/
def dayOfMonthRepOK (k : DTKind) (s : Str) : Bool :=
  let p := splitParts k s
  match p.D, p.MO with
  | some D, some MO =>
    if D.head? = some '3' ∨ D = "29".toList then
      dayOfMonthOK k { year := p.Y.map yearFragValue, month := some (monthFragValue MO),
                       day := some (dayFragValue D), hour := none, minute := none,
                       second := none, timezoneOffset := none }
    else true
  | _, _ => true

/-- Lexical space of dateTime: [16] with the day-of-month representation constraint. -/
def dateTimeLexicalRep : Rec := Rec.inter dateTimeLexicalRepGrammar.accepts (dayOfMonthRepOK .dateTime)
/-- Lexical space of date: [18] with the constraint. -/
def dateLexicalRep : Rec := Rec.inter dateLexicalRepGrammar.accepts (dayOfMonthRepOK .date)
/-- Lexical space of gMonthDay: [21] with the constraint. -/
def gMonthDayLexicalRep : Rec := Rec.inter gMonthDayLexicalRepGrammar.accepts (dayOfMonthRepOK .gMonthDay)
/-- [44] `dateTimeStampLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag 'T' ((hourFrag ':'
minuteFrag ':' secondFrag) | endOfDayFrag) timezoneFrag` (with the inherited constraint). -/
def dateTimeStampLexicalRep : Rec :=
  Rec.inter (seqs [yearFrag, ch '-', monthFrag, ch '-', dayFrag, ch 'T', timeOfDayPart, timezoneFrag]).accepts
    (dayOfMonthRepOK .dateTime)

/-- The lexical space of each kind. -/
def DTKind.lexicalRep : DTKind → Rec
  | .dateTime => dateTimeLexicalRep
  | .time => timeLexicalRep.accepts
  | .date => dateLexicalRep
  | .gYearMonth => gYearMonthLexicalRep.accepts
  | .gYear => gYearLexicalRep.accepts
  | .gMonthDay => gMonthDayLexicalRep
  | .gDay => gDayLexicalRep.accepts
  | .gMonth => gMonthLexicalRep.accepts

/-! ## E.3.5 lexical mappings -/

/-- E.3.5 ·dateTimeLexicalMap· (LEX): "·newDateTime·(·yearFragValue·(Y), ·monthFragValue·(MO),
·dayFragValue·(D), 24, 0, 0, tz) when endOfDayFrag is present, and ·newDateTime·(..., ·hourFragValue·(H),
·minuteFragValue·(MI), ·secondFragValue·(S), tz) otherwise". -/
def dateTimeLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .dateTime LEX
  let tz := p.T.map timezoneFragValue
  let Y := (p.Y.getD []); let MO := p.MO.getD []; let D := p.D.getD []
  if p.endOfDay then
    newDateTime (some (yearFragValue Y)) (some (monthFragValue MO)) (some (dayFragValue D))
      (some 24) (some 0) (some 0) tz
  else
    newDateTime (some (yearFragValue Y)) (some (monthFragValue MO)) (some (dayFragValue D))
      (some (hourFragValue (p.H.getD []))) (some (minuteFragValue (p.MI.getD [])))
      (some (secondFragValue (p.S.getD []))) tz

/-- E.3.5 ·timeLexicalMap· (LEX): "·newDateTime·(absent, absent, absent, 0, 0, 0, tz) when
endOfDayFrag is present, and ·newDateTime·(absent, absent, absent, ·hourFragValue·(H),
·minuteFragValue·(MI), ·secondFragValue·(S), tz) otherwise." -/
def timeLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .time LEX
  let tz := p.T.map timezoneFragValue
  if p.endOfDay then newDateTime none none none (some 0) (some 0) (some 0) tz
  else newDateTime none none none (some (hourFragValue (p.H.getD []))) (some (minuteFragValue (p.MI.getD [])))
    (some (secondFragValue (p.S.getD []))) tz

/-- E.3.5 ·dateLexicalMap· (LEX). -/
def dateLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .date LEX
  newDateTime (some (yearFragValue (p.Y.getD []))) (some (monthFragValue (p.MO.getD [])))
    (some (dayFragValue (p.D.getD []))) none none none (p.T.map timezoneFragValue)

/-- E.3.5 ·gYearMonthLexicalMap· (LEX). -/
def gYearMonthLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .gYearMonth LEX
  newDateTime (some (yearFragValue (p.Y.getD []))) (some (monthFragValue (p.MO.getD [])))
    none none none none (p.T.map timezoneFragValue)

/-- E.3.5 ·gYearLexicalMap· (LEX). -/
def gYearLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .gYear LEX
  newDateTime (some (yearFragValue (p.Y.getD []))) none none none none none (p.T.map timezoneFragValue)

/-- E.3.5 ·gMonthDayLexicalMap· (LEX): "·newDateTime·(absent, ·monthFragValue·(M),
·dayFragValue·(D), absent, absent, absent, tz". -/
def gMonthDayLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .gMonthDay LEX
  newDateTime none (some (monthFragValue (p.MO.getD []))) (some (dayFragValue (p.D.getD [])))
    none none none (p.T.map timezoneFragValue)

/-- E.3.5 ·gDayLexicalMap· (LEX): the second of the two printed "Return" lines,
"·newDateTime·(absent, absent, ·dayFragValue·(D), absent, absent, absent, tz)" (the first,
with eight arguments and an unbound `gD`, cannot be read; Observation). -/
def gDayLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .gDay LEX
  newDateTime none none (some (dayFragValue (p.D.getD []))) none none none (p.T.map timezoneFragValue)

/-- E.3.5 ·gMonthLexicalMap· (LEX). -/
def gMonthLexicalMap (LEX : Str) : DT7 :=
  let p := splitParts .gMonth LEX
  newDateTime none (some (monthFragValue (p.MO.getD []))) none none none none (p.T.map timezoneFragValue)

/-- The lexical mapping of each kind, defined on the lexical space. -/
def DTKind.lexicalMap (k : DTKind) (s : Str) : Option DT7 :=
  if !(k.lexicalRep s) then none else
  some (match k with
    | .dateTime => dateTimeLexicalMap s
    | .time => timeLexicalMap s
    | .date => dateLexicalMap s
    | .gYearMonth => gYearMonthLexicalMap s
    | .gYear => gYearLexicalMap s
    | .gMonthDay => gMonthDayLexicalMap s
    | .gDay => gDayLexicalMap s
    | .gMonth => gMonthLexicalMap s)

/-! ## E.3.6 canonical mappings -/

/-- E.3.6 ·unsTwoDigitCanonicalFragmentMap· (i): "·digit·(i ·div· 10) & ·digit·(i ·mod· 10)". -/
def unsTwoDigitCanonicalFragmentMap (i : Int) : Str :=
  [digitChar (Int.fdiv i 10).toNat, digitChar (Int.fmod i 10).toNat]

/-- E.3.6 ·fourDigitCanonicalFragmentMap· (i). -/
def fourDigitCanonicalFragmentMap (i : Int) : Str :=
  if i < 0 then '-' :: (unsTwoDigitCanonicalFragmentMap (Int.fdiv (-i) 100) ++
    unsTwoDigitCanonicalFragmentMap (Int.fmod (-i) 100))
  else unsTwoDigitCanonicalFragmentMap (Int.fdiv i 100) ++ unsTwoDigitCanonicalFragmentMap (Int.fmod i 100)

/-- E.3.6 ·yearCanonicalFragmentMap· (y): ·noDecimalPtCanonicalMap·(y) when |y| > 9999,
·fourDigitCanonicalFragmentMap·(y) otherwise. -/
def yearCanonicalFragmentMap (y : Int) : Str :=
  if y.natAbs > 9999 then noDecimalPtCanonicalMap y else fourDigitCanonicalFragmentMap y
/-- E.3.6 ·monthCanonicalFragmentMap· (m). -/
def monthCanonicalFragmentMap (m : Int) : Str := unsTwoDigitCanonicalFragmentMap m
/-- E.3.6 ·dayCanonicalFragmentMap· (d). -/
def dayCanonicalFragmentMap (d : Int) : Str := unsTwoDigitCanonicalFragmentMap d
/-- E.3.6 ·hourCanonicalFragmentMap· (h). -/
def hourCanonicalFragmentMap (h : Int) : Str := unsTwoDigitCanonicalFragmentMap h
/-- E.3.6 ·minuteCanonicalFragmentMap· (m). -/
def minuteCanonicalFragmentMap (m : Int) : Str := unsTwoDigitCanonicalFragmentMap m
/-- E.3.6 ·secondCanonicalFragmentMap· (s): ·unsTwoDigitCanonicalFragmentMap·(s) when s is an
integer, otherwise ·unsTwoDigitCanonicalFragmentMap·(s ·div· 1) & '.' &
·fractionDigitsCanonicalFragmentMap·(s ·mod· 1). -/
def secondCanonicalFragmentMap (s : Rat) : Str :=
  if isInt s then unsTwoDigitCanonicalFragmentMap s.num
  else unsTwoDigitCanonicalFragmentMap (div s 1) ++ '.' :: fractionDigitsCanonicalFragmentMap (mod s 1)
/-- E.3.6 ·timezoneCanonicalFragmentMap· (t): 'Z' when t is zero, otherwise sign & hh ':' mm. -/
def timezoneCanonicalFragmentMap (t : Int) : Str :=
  if t = 0 then ['Z']
  else if t < 0 then '-' :: (unsTwoDigitCanonicalFragmentMap (Int.fdiv (-t) 60) ++ ':' ::
    unsTwoDigitCanonicalFragmentMap (Int.fmod (-t) 60))
  else '+' :: (unsTwoDigitCanonicalFragmentMap (Int.fdiv t 60) ++ ':' :: unsTwoDigitCanonicalFragmentMap (Int.fmod t 60))

/-- Append the timezone fragment when present ("DT when ... absent, and DT &
·timezoneCanonicalFragmentMap·(...) otherwise"). -/
def withTz (s : Str) : Option Int → Str
  | none => s
  | some t => s ++ timezoneCanonicalFragmentMap t

/-- E.3.6 ·dateTimeCanonicalMap· (dt) (the printed result type "dateLexicalRep" is read as
dateTimeLexicalRep). -/
def dateTimeCanonicalMap (dt : DT7) : Str :=
  withTz (yearCanonicalFragmentMap (dt.year.getD 0) ++ '-' :: monthCanonicalFragmentMap (dt.month.getD 0) ++
    '-' :: dayCanonicalFragmentMap (dt.day.getD 0) ++ 'T' :: hourCanonicalFragmentMap (dt.hour.getD 0) ++
    ':' :: minuteCanonicalFragmentMap (dt.minute.getD 0) ++ ':' :: secondCanonicalFragmentMap (dt.second.getD 0))
    dt.timezoneOffset
/-- E.3.6 ·timeCanonicalMap· (ti). -/
def timeCanonicalMap (ti : DT7) : Str :=
  withTz (hourCanonicalFragmentMap (ti.hour.getD 0) ++ ':' :: minuteCanonicalFragmentMap (ti.minute.getD 0) ++
    ':' :: secondCanonicalFragmentMap (ti.second.getD 0)) ti.timezoneOffset
/-- E.3.6 ·dateCanonicalMap· (da). -/
def dateCanonicalMap (da : DT7) : Str :=
  withTz (yearCanonicalFragmentMap (da.year.getD 0) ++ '-' :: monthCanonicalFragmentMap (da.month.getD 0) ++
    '-' :: dayCanonicalFragmentMap (da.day.getD 0)) da.timezoneOffset
/-- E.3.6 ·gYearMonthCanonicalMap· (ym). -/
def gYearMonthCanonicalMap (ym : DT7) : Str :=
  withTz (yearCanonicalFragmentMap (ym.year.getD 0) ++ '-' :: monthCanonicalFragmentMap (ym.month.getD 0))
    ym.timezoneOffset
/-- E.3.6 ·gYearCanonicalMap· (gY). -/
def gYearCanonicalMap (gY : DT7) : Str := withTz (yearCanonicalFragmentMap (gY.year.getD 0)) gY.timezoneOffset
/-- E.3.6 ·gMonthDayCanonicalMap· (md). -/
def gMonthDayCanonicalMap (md : DT7) : Str :=
  withTz ('-' :: '-' :: monthCanonicalFragmentMap (md.month.getD 0) ++ '-' :: dayCanonicalFragmentMap (md.day.getD 0))
    md.timezoneOffset
/-- E.3.6 ·gDayCanonicalMap· (gD). -/
def gDayCanonicalMap (gD : DT7) : Str :=
  withTz ('-' :: '-' :: '-' :: dayCanonicalFragmentMap (gD.day.getD 0)) gD.timezoneOffset
/-- E.3.6 ·gMonthCanonicalMap· (gM) as printed: "'--' & ·monthCanonicalFragmentMap·(gM's ·day·)".
A gMonth value has no day (it is absent), so the printed text cannot be applied. -/
def gMonthCanonicalMapLiteral (gM : DT7) : Option Str :=
  gM.day.map fun d => withTz ('-' :: '-' :: monthCanonicalFragmentMap d) gM.timezoneOffset
/-- E.3.6 ·gMonthCanonicalMap· (gM), reading "gM's ·day·" as "gM's ·month·" (Observation). -/
def gMonthCanonicalMap (gM : DT7) : Str :=
  withTz ('-' :: '-' :: monthCanonicalFragmentMap (gM.month.getD 0)) gM.timezoneOffset

/-- The canonical mapping of each kind. -/
def DTKind.canonicalMap : DTKind → DT7 → Str
  | .dateTime => dateTimeCanonicalMap
  | .time => timeCanonicalMap
  | .date => dateCanonicalMap
  | .gYearMonth => gYearMonthCanonicalMap
  | .gYear => gYearCanonicalMap
  | .gMonthDay => gMonthDayCanonicalMap
  | .gDay => gDayCanonicalMap
  | .gMonth => gMonthCanonicalMap

/-- The datatype of each kind (3.3.7–3.3.14): seven-property values, the lexical space and
mapping above, equality and order of D.2.1, the canonical mapping of E.3.6. -/
def DTKind.datatype (k : DTKind) : Datatype DT7 :=
  Datatype.ofFunctions k.inValueSpace k.lexicalRep k.lexicalMap dtEqual dtCompare
    (some fun v => some (k.canonicalMap v))

/-- 3.4.28 dateTimeStamp: dateTime with explicitTimezone = required. -/
def dateTimeStampDatatype : Datatype DT7 :=
  Datatype.ofFunctions (fun v => DTKind.dateTime.inValueSpace v && v.timezoneOffset.isSome)
    dateTimeStampLexicalRep (fun s => if dateTimeStampLexicalRep s then some (dateTimeLexicalMap s) else none)
    dtEqual dtCompare (some fun v => some (dateTimeCanonicalMap v))

/-! ## Validation -/

/-- Lexing helper for the examples. -/
def lx (k : DTKind) (s : String) : Option DT7 := k.lexicalMap s.toList

/-- 3.3.7.2 "2002-10-10T12:00:00−05:00 (noon on 10 October 2002, Central Daylight Savings Time as
well as Eastern Standard Time in the U.S.) is equal to 2002-10-10T17:00:00Z, five hours later
than 2002-10-10T12:00:00Z." -/
theorem dateTime_timezone_example :
    (match lx .dateTime "2002-10-10T12:00:00-05:00", lx .dateTime "2002-10-10T17:00:00Z",
        lx .dateTime "2002-10-10T12:00:00Z" with
     | some a, some b, some c =>
       dtEqual a b && a != b && dtCompare c a == some .lt &&
       timeOnTimeline a - timeOnTimeline c == 5 * 3600
     | _, _, _ => false) = true := by
  decide +kernel

/-- dateTime order with and without time zone offset (3.3.7.1 note: "many such combinations will
be ·incomparable· because the two imputed time zone offsets yield different orders"): the same
local time with and without 'Z' is incomparable, and so is a value without offset and a
timezoned value 12 hours later; a value without offset is below a timezoned value more than 14
hours later. -/
theorem dateTime_mixed_timezone_order :
    (match lx .dateTime "2000-01-01T12:00:00", lx .dateTime "2000-01-01T12:00:00Z",
        lx .dateTime "2000-01-02T12:00:00Z", lx .dateTime "2000-01-01T00:00:00" with
     | some a, some b, some c, some d =>
       dtCompare a b == none && dtCompare b a == none && !(dtEqual a b) &&
       dtCompare d c == some .lt && dtCompare a c == some .lt && dtCompare d b == none
     | _, _, _, _ => false) = true := by
  decide +kernel

/-- 3.3.8.2 note: "The ·lexical mapping· maps '00:00:00' and '24:00:00' to the same value,
namely midnight (·hour· = 0, ·minute· = 0, ·second· = 0)." -/
theorem time_midnight :
    lx .time "00:00:00" = lx .time "24:00:00" ∧
    lx .time "24:00:00" = some ⟨none, none, none, some 0, some 0, some 0, none⟩ := by
  decide +kernel

/-- 3.3.8.1: "'05:00:00-03:00' and '10:00:00+02:00', now denote equal though distinct values ...;
'23:00:00-03:00' and '02:00:00Z', now denote unequal values (23:00:00−03:00 > 02:00:00Z ...)". -/
theorem time_examples :
    (match lx .time "05:00:00-03:00", lx .time "10:00:00+02:00", lx .time "23:00:00-03:00",
        lx .time "02:00:00Z" with
     | some a, some b, some c, some d => dtEqual a b && a != b && dtCompare c d == some .gt
     | _, _, _, _ => false) = true := by
  decide +kernel

/-- dateTime with endOfDayFrag: '1999-12-31T24:00:00' denotes the first moment of 2000-01-01. -/
theorem dateTime_end_of_day :
    lx .dateTime "1999-12-31T24:00:00" = lx .dateTime "2000-01-01T00:00:00" := by
  decide +kernel

/-- 3.3.9.1: "2000-01-01+13:00 and 1999-12-31−11:00 are ... equal ... but are not identical". -/
theorem date_example :
    (match lx .date "2000-01-01+13:00", lx .date "1999-12-31-11:00" with
     | some a, some b => dtEqual a b && a != b
     | _, _ => false) = true := by
  decide +kernel

/-- 3.3.12.1: "--12-12+13:00 < --12-12+11:00". -/
theorem gMonthDay_example :
    (match lx .gMonthDay "--12-12+13:00", lx .gMonthDay "--12-12+11:00" with
     | some a, some b => dtCompare a b == some .lt
     | _, _ => false) = true := by
  decide +kernel

/-- 3.3.13.1 the gDay examples "that may appear anomalous":
"---15 < ---16, but ---15−13:00 > ---16+13:00"; "---15−11:00 = ---16+13:00";
"---15−13:00 <> ---16, because ---15−13:00 > ---16+14:00 and ---15−13:00 < 16−14:00";
and the note "---01+13:00 < ---31−13:00". -/
theorem gDay_examples :
    (match lx .gDay "---15", lx .gDay "---16", lx .gDay "---15-13:00", lx .gDay "---16+13:00",
        lx .gDay "---15-11:00", lx .gDay "---16+14:00", lx .gDay "---16-14:00",
        lx .gDay "---01+13:00", lx .gDay "---31-13:00" with
     | some a, some b, some c, some d, some e, some f, some g, some h, some i =>
       dtCompare a b == some .lt && dtCompare c d == some .gt && dtEqual e d &&
       dtCompare c b == none && dtCompare c f == some .gt && dtCompare c g == some .lt &&
       dtCompare h i == some .lt
     | _, _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

/-- Day-of-month constraints: leap years in the proleptic Gregorian calendar with year 0 = 1 BCE
(3.3.7.1 "1 BCE, 5 BCE, and so on (years 0000, -0004, etc.) are leap years"). -/
theorem day_of_month_cases :
    dateLexicalRep "2000-02-29".toList = true ∧ dateLexicalRep "2001-02-29".toList = false ∧
    dateLexicalRep "1900-02-29".toList = false ∧ dateLexicalRep "0000-02-29".toList = true ∧
    dateLexicalRep "-0004-02-29".toList = true ∧ dateLexicalRep "-0001-02-29".toList = false ∧
    dateLexicalRep "2001-04-31".toList = false ∧ dateTimeLexicalRep "2001-02-29T00:00:00".toList = false ∧
    gMonthDayLexicalRep "--02-29".toList = true ∧ gMonthDayLexicalRep "--04-31".toList = false ∧
    gDayLexicalRep "---31".toList = true := by
  decide +kernel

/-- yearFrag: four digits at least, leading zeros only to reach four digits. -/
theorem year_fragment_cases :
    gYearLexicalRep "0000".toList = true ∧ gYearLexicalRep "00000".toList = false ∧
    gYearLexicalRep "10000".toList = true ∧ gYearLexicalRep "999".toList = false ∧
    gYearLexicalRep "-0001Z".toList = true ∧ gYearLexicalRep "2000+14:00".toList = true ∧
    gYearLexicalRep "2000+14:01".toList = false ∧ gYearLexicalRep "2000-13:59".toList = true := by
  decide +kernel

/-- The canonical mapping is a right inverse of the lexical mapping on sample values of each
kind. -/
theorem dateTime_canonical_right_inverse_sample :
    ([("2002-10-10T12:00:00-05:00", DTKind.dateTime), ("2002-10-10T12:00:00.5Z", .dateTime),
      ("-0044-03-15T00:00:00", .dateTime), ("12345-01-01T23:59:59.999+14:00", .dateTime),
      ("13:20:00", .time), ("13:20:00.25-00:30", .time),
      ("2000-02-29", .date), ("0000-01-01Z", .date),
      ("1999-05", .gYearMonth), ("2000", .gYear), ("-10000+01:00", .gYear),
      ("--12-25", .gMonthDay), ("---07", .gDay), ("--11Z", .gMonth)].all fun (s, k) =>
        match k.lexicalMap s.toList with
        | some v => k.lexicalMap (k.canonicalMap v) == some v && k.inValueSpace v
        | none => false) = true := by
  decide +kernel

/-- Canonical forms drop redundancy: '+00:00' and '-00:00' become 'Z', trailing fractional
zeros are dropped (D.2.2 note on the only redundancies). -/
theorem dateTime_canonical_examples :
    ((lx .dateTime "2002-10-10T12:00:00.500+00:00").map dateTimeCanonicalMap =
      some "2002-10-10T12:00:00.5Z".toList) ∧
    ((lx .time "24:00:00.000-00:00").map timeCanonicalMap = some "00:00:00Z".toList) := by
  decide +kernel

/-- Possible specification defect. 3.3.12 allows the gMonthDay literal '--02-29' ("February 29
... is permitted"), but E.3.6 ·gMonthDayLexicalMap· calls ·newDateTime·(absent, 2, 29, ...),
and ·newDateTime· replaces the absent year by 1 ("yr be Yr when Yr is not absent, otherwise 1")
and calls ·normalizeSecond·, which normalises day 29 of February of the non-leap year 1 to
March 1. Read literally, '--02-29' denotes --03-01. -/
theorem gMonthDay_feb29_literal :
    gMonthDayLexicalRep "--02-29".toList = true ∧
    gMonthDayLexicalMap "--02-29".toList = ⟨none, some 3, some 1, none, none, none, none⟩ := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
