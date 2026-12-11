import Owl2Verify.SemWeb.Full.XsdDatatypes.DateTime

/-!
# XSD 1.1 Part 2 — duration and its derivatives (3.3.6, 3.4.26, 3.4.27, E.2, E.3.3)

* 3.3.6.1 the two-property value space and its sign condition;
* productions [6]–[15], [42], [43];
* every function of E.2, transcribed function by function, including the lexical mappings
  ·durationMap·, ·yearMonthDurationMap·, ·dayTimeDurationMap· and the canonical mappings;
* E.3.3 ·dateTimePlusDuration· and its extension to the other date/time datatypes;
* the partial order of 3.3.6.1 (comparison after adding to four reference dateTimes).
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

open Gram

/-! ## 3.3.6.1 value space -/

/-- 3.3.6.1 "Duration values can be modelled as two-property tuples. Each value consists of an
integer number of months and a decimal number of seconds." -/
structure Duration where
  months : Int
  seconds : Rat
  deriving DecidableEq, Repr

/-- 3.3.6.1 "The ·seconds· value must not be negative if the ·months· value is positive and must
not be positive if the ·months· is negative" (and seconds is a decimal number). -/
def Duration.inValueSpace (d : Duration) : Bool :=
  isDecimalNumber d.seconds && !(d.months > 0 && d.seconds < 0) && !(d.months < 0 && d.seconds > 0)

/-! ## 3.3.6.2 productions [6]–[15] -/

/-- [6] `duYearFrag ::= unsignedNoDecimalPtNumeral 'Y'` -/
def duYearFrag : Gram := seq unsignedNoDecimalPtNumeral (ch 'Y')
/-- [7] `duMonthFrag ::= unsignedNoDecimalPtNumeral 'M'` -/
def duMonthFrag : Gram := seq unsignedNoDecimalPtNumeral (ch 'M')
/-- [8] `duDayFrag ::= unsignedNoDecimalPtNumeral 'D'` -/
def duDayFrag : Gram := seq unsignedNoDecimalPtNumeral (ch 'D')
/-- [9] `duHourFrag ::= unsignedNoDecimalPtNumeral 'H'` -/
def duHourFrag : Gram := seq unsignedNoDecimalPtNumeral (ch 'H')
/-- [10] `duMinuteFrag ::= unsignedNoDecimalPtNumeral 'M'` -/
def duMinuteFrag : Gram := seq unsignedNoDecimalPtNumeral (ch 'M')
/-- [11] `duSecondFrag ::= (unsignedNoDecimalPtNumeral | unsignedDecimalPtNumeral) 'S'` -/
def duSecondFrag : Gram := seq (alt unsignedNoDecimalPtNumeral unsignedDecimalPtNumeral) (ch 'S')
/-- [12] `duYearMonthFrag ::= (duYearFrag duMonthFrag?) | duMonthFrag` -/
def duYearMonthFrag : Gram := alt (seq duYearFrag (opt duMonthFrag)) duMonthFrag
/-- [13] `duTimeFrag ::= 'T' ((duHourFrag duMinuteFrag? duSecondFrag?) | (duMinuteFrag
duSecondFrag?) | duSecondFrag)` -/
def duTimeFrag : Gram :=
  seq (ch 'T') (alts [seqs [duHourFrag, opt duMinuteFrag, opt duSecondFrag],
    seq duMinuteFrag (opt duSecondFrag), duSecondFrag])
/-- [14] `duDayTimeFrag ::= (duDayFrag duTimeFrag?) | duTimeFrag` -/
def duDayTimeFrag : Gram := alt (seq duDayFrag (opt duTimeFrag)) duTimeFrag
/-- [15] `durationLexicalRep ::= '-'? 'P' ((duYearMonthFrag duDayTimeFrag?) | duDayTimeFrag)` -/
def durationLexicalRep : Gram :=
  seqs [opt (ch '-'), ch 'P', alt (seq duYearMonthFrag (opt duDayTimeFrag)) duDayTimeFrag]
/-- [42] `yearMonthDurationLexicalRep ::= '-'? 'P' duYearMonthFrag` -/
def yearMonthDurationLexicalRep : Gram := seqs [opt (ch '-'), ch 'P', duYearMonthFrag]
/-- [43] `dayTimeDurationLexicalRep ::= '-'? 'P' duDayTimeFrag` -/
def dayTimeDurationLexicalRep : Gram := seqs [opt (ch '-'), ch 'P', duDayTimeFrag]

example : durationLexicalRep "P1Y2M3DT10H30M".toList = true := by decide +kernel
example : durationLexicalRep "-P120D".toList = true := by decide +kernel
example : durationLexicalRep "PT1.5S".toList = true := by decide +kernel
example : durationLexicalRep "P".toList = false := by decide +kernel
example : durationLexicalRep "PT".toList = false := by decide +kernel
example : durationLexicalRep "P1DT".toList = false := by decide +kernel
example : durationLexicalRep "P-1D".toList = false := by decide +kernel
example : durationLexicalRep "P1.5D".toList = false := by decide +kernel
example : durationLexicalRep "P1M1Y".toList = false := by decide +kernel
example : durationLexicalRep "PT1S2M".toList = false := by decide +kernel

/-! ## E.2 auxiliary functions operating on representation fragments -/

/-- Drop the final designator letter of a fragment (the printed algorithms say "Y is necessarily
the letter 'Y' followed by a numeral N"; the production has the numeral first, Observation). -/
def numeralOf (frag : Str) : Str := frag.dropLast

/-- E.2 ·duYearFragmentMap· (Y) = ·noDecimalMap·(N). -/
def duYearFragmentMap (Y : Str) : Int := noDecimalMap (numeralOf Y)
/-- E.2 ·duMonthFragmentMap· (M) = ·noDecimalMap·(N) (argument printed as "matches duYearFrag"). -/
def duMonthFragmentMap (M : Str) : Int := noDecimalMap (numeralOf M)
/-- E.2 ·duDayFragmentMap· (D) = ·noDecimalMap·(N). -/
def duDayFragmentMap (D : Str) : Int := noDecimalMap (numeralOf D)
/-- E.2 ·duHourFragmentMap· (H) = ·noDecimalMap·(N) (body printed with D for H). -/
def duHourFragmentMap (H : Str) : Int := noDecimalMap (numeralOf H)
/-- E.2 ·duMinuteFragmentMap· (M) = ·noDecimalMap·(N). -/
def duMinuteFragmentMap (M : Str) : Int := noDecimalMap (numeralOf M)
/-- E.2 ·duSecondFragmentMap· (S): ·decimalPtMap·(N) when '.' occurs in N, ·noDecimalMap·(N)
otherwise. -/
def duSecondFragmentMap (S : Str) : Rat :=
  let N := numeralOf S
  if N.contains '.' then decimalPtMap N else (noDecimalMap N : Rat)

/-- Split a fragment sequence after the first occurrence of a designator letter. -/
def splitAfter (c : Char) (s : Str) : Option (Str × Str) :=
  match splitAtChar c s with
  | some (a, b) => some (a ++ [c], b)
  | none => none

/-- E.2 ·duYearMonthFragmentMap· (YM): with y = ·duYearFragmentMap·(Y) (0 if absent) and
m = ·duMonthFragmentMap·(M) (0 if absent), return 12 × y + m. -/
def duYearMonthFragmentMap (YM : Str) : Int :=
  let (y, rest) := match splitAfter 'Y' YM with
    | some (Y, r) => (duYearFragmentMap Y, r)
    | none => (0, YM)
  let m := if rest.isEmpty then 0 else duMonthFragmentMap rest
  12 * y + m

/-- E.2 ·duTimeFragmentMap· (T): 3600 × h + 60 × m + s. The printed algorithm computes h with
·duDayFragmentMap·(H); both functions read the numeral, so the value is the same. -/
def duTimeFragmentMap (T : Str) : Rat :=
  let body := T.drop 1
  let (h, r1) := match splitAfter 'H' body with
    | some (H, r) => (duHourFragmentMap H, r)
    | none => (0, body)
  let (m, r2) := match splitAfter 'M' r1 with
    | some (M, r) => (duMinuteFragmentMap M, r)
    | none => (0, r1)
  let s := if r2.isEmpty then 0 else duSecondFragmentMap r2
  ((3600 * h + 60 * m : Int) : Rat) + s

/-- E.2 ·duDayTimeFragmentMap· (DT): 86400 × d + t. -/
def duDayTimeFragmentMap (DT : Str) : Rat :=
  let (d, rest) := match splitAfter 'D' DT with
    | some (D, r) => (duDayFragmentMap D, r)
    | none => (0, DT)
  let t := if rest.isEmpty then 0 else duTimeFragmentMap rest
  ((86400 * d : Int) : Rat) + t

/-- Split a duration literal after 'P' into its year-month part and its day-time part: the
year-month part ends at the last 'Y' or the 'M' before any 'D' or 'T'. -/
def splitYMDT (body : Str) : Str × Str :=
  -- the day-time part starts at the first 'D'-terminated numeral or at 'T'
  let rec go : Str → Str → Str × Str
    | acc, [] => (acc.reverse, [])
    | acc, c :: cs =>
      if c = 'T' then
        -- everything before belongs to Y/M unless it ends in a day fragment
        (acc.reverse, c :: cs)
      else if c = 'D' then
        -- the numeral just read belongs to the day fragment
        let (num, ym) := acc.span isDigitChar
        (ym.reverse, num.reverse ++ c :: cs)
      else go (c :: acc) cs
  go [] body

/-- E.2 ·durationMap· (DUR): months = 0 / −·duYearMonthFragmentMap·(Y) / ·duYearMonthFragmentMap·(Y),
seconds = 0 / −·duDayTimeFragmentMap·(D) / ·duDayTimeFragmentMap·(D), by presence of Y, D and
the leading '-'. -/
def durationMap (DUR : Str) : Duration :=
  let (neg, rest) := match DUR with
    | '-' :: r => (true, r)
    | r => (false, r)
  let body := rest.drop 1
  let (Y, D) := splitYMDT body
  let months : Int := if Y.isEmpty then 0 else if neg then -(duYearMonthFragmentMap Y) else duYearMonthFragmentMap Y
  let seconds : Rat := if D.isEmpty then 0 else if neg then -(duDayTimeFragmentMap D) else duDayTimeFragmentMap D
  ⟨months, seconds⟩

/-- E.2 ·yearMonthDurationMap· (YM): "a restriction of ·durationMap·". -/
def yearMonthDurationMap (YM : Str) : Duration :=
  let (neg, rest) := match YM with
    | '-' :: r => (true, r)
    | r => (false, r)
  let Y := rest.drop 1
  ⟨if neg then -(duYearMonthFragmentMap Y) else duYearMonthFragmentMap Y, 0⟩

/-- E.2 ·dayTimeDurationMap· (DT): "a restriction of ·durationMap·". -/
def dayTimeDurationMap (DT : Str) : Duration :=
  let (neg, rest) := match DT with
    | '-' :: r => (true, r)
    | r => (false, r)
  let D := rest.drop 1
  ⟨0, if neg then -(duDayTimeFragmentMap D) else duDayTimeFragmentMap D⟩

/-! ## E.2 auxiliary functions producing representation fragments -/

/-- E.2 ·duYearMonthCanonicalFragmentMap· (ym): y = ym ·div· 12, m = ym ·mod· 12; 'yYmM' when
neither is zero, 'yY' when m is zero, 'mM' when y is zero. -/
def duYearMonthCanonicalFragmentMap (ym : Nat) : Str :=
  let y := ym / 12
  let m := ym % 12
  if y ≠ 0 ∧ m ≠ 0 then unsignedNoDecimalPtCanonicalMap y ++ 'Y' :: unsignedNoDecimalPtCanonicalMap m ++ ['M']
  else if y ≠ 0 then unsignedNoDecimalPtCanonicalMap y ++ ['Y']
  else unsignedNoDecimalPtCanonicalMap m ++ ['M']

/-- E.2 ·duDayCanonicalFragmentMap· (d). -/
def duDayCanonicalFragmentMap (d : Nat) : Str := if d ≠ 0 then unsignedNoDecimalPtCanonicalMap d ++ ['D'] else []
/-- E.2 ·duHourCanonicalFragmentMap· (h). -/
def duHourCanonicalFragmentMap (h : Nat) : Str := if h ≠ 0 then unsignedNoDecimalPtCanonicalMap h ++ ['H'] else []
/-- E.2 ·duMinuteCanonicalFragmentMap· (m). -/
def duMinuteCanonicalFragmentMap (m : Nat) : Str := if m ≠ 0 then unsignedNoDecimalPtCanonicalMap m ++ ['M'] else []
/-- E.2 ·duSecondCanonicalFragmentMap· (s): 'nS' for a non-zero integer, ·unsignedDecimalPtCanonicalMap·(s)
& 'S' for a non-integer, '' for zero. -/
def duSecondCanonicalFragmentMap (s : Rat) : Str :=
  if s = 0 then [] else if isInt s then unsignedNoDecimalPtCanonicalMap s.num.toNat ++ ['S']
  else unsignedDecimalPtCanonicalMap s ++ ['S']
/-- E.2 ·duTimeCanonicalFragmentMap· (h, m, s): 'T' & hours & minutes & seconds when not all
zero, '' otherwise. -/
def duTimeCanonicalFragmentMap (h m : Nat) (s : Rat) : Str :=
  if h = 0 ∧ m = 0 ∧ s = 0 then []
  else 'T' :: (duHourCanonicalFragmentMap h ++ duMinuteCanonicalFragmentMap m ++ duSecondCanonicalFragmentMap s)
/-- E.2 ·duDayTimeCanonicalFragmentMap· (ss): d = ss ·div· 86400, h = (ss ·mod· 86400) ·div· 3600,
m = (ss ·mod· 3600) ·div· 60, s = ss ·mod· 60; 'T0S' when ss is zero. -/
def duDayTimeCanonicalFragmentMap (ss : Rat) : Str :=
  if ss = 0 then "T0S".toList
  else
    let d := (div ss 86400).toNat
    let h := (div (mod ss 86400) 3600).toNat
    let m := (div (mod ss 3600) 60).toNat
    let s := mod ss 60
    duDayCanonicalFragmentMap d ++ duTimeCanonicalFragmentMap h m s

/-- E.2 ·durationCanonicalMap· (v): sgn & 'P' & year-month part & day-time part, as printed
(sgn is '-' if m or s is negative). -/
def durationCanonicalMap (v : Duration) : Str :=
  let m := v.months
  let s := v.seconds
  let sgn : Str := if m < 0 ∨ s < 0 then ['-'] else []
  if m ≠ 0 ∧ s ≠ 0 then sgn ++ 'P' :: (duYearMonthCanonicalFragmentMap m.natAbs ++ duDayTimeCanonicalFragmentMap (rabs s))
  else if m ≠ 0 then sgn ++ 'P' :: duYearMonthCanonicalFragmentMap m.natAbs
  else sgn ++ 'P' :: duDayTimeCanonicalFragmentMap (rabs s)

/-- E.2 ·yearMonthDurationCanonicalMap· (ym): "sgn & 'P' & ·duYearMonthCanonicalFragmentMap·(| m |)". -/
def yearMonthDurationCanonicalMap (ym : Duration) : Str :=
  (if ym.months < 0 then ['-'] else []) ++ 'P' :: duYearMonthCanonicalFragmentMap ym.months.natAbs

/-- E.2 ·dayTimeDurationCanonicalMap· (dt) as printed: "Let s be dt's ·months· ... Return sgn &
'P' & ·duYearMonthCanonicalFragmentMap·(| s |)". -/
def dayTimeDurationCanonicalMapLiteral (dt : Duration) : Str :=
  let s := dt.months
  (if s < 0 then ['-'] else []) ++ 'P' :: duYearMonthCanonicalFragmentMap s.natAbs

/-- E.2 ·dayTimeDurationCanonicalMap· (dt), reading the evident intent: s is dt's ·seconds· and
the fragment map is ·duDayTimeCanonicalFragmentMap· (Observation). -/
def dayTimeDurationCanonicalMap (dt : Duration) : Str :=
  (if dt.seconds < 0 then ['-'] else []) ++ 'P' :: duDayTimeCanonicalFragmentMap (rabs dt.seconds)

/-- The printed ·dayTimeDurationCanonicalMap· maps PT1H (months 0, seconds 3600) to 'P0M', which
is not even in the lexical space of dayTimeDuration; the intended reading gives 'PT1H'. -/
theorem dayTimeDurationCanonicalMap_literal_wrong :
    dayTimeDurationCanonicalMapLiteral ⟨0, 3600⟩ = "P0M".toList ∧
    dayTimeDurationLexicalRep "P0M".toList = false ∧
    dayTimeDurationCanonicalMap ⟨0, 3600⟩ = "PT1H".toList := by
  decide +kernel

/-- 3.4.26.1 says "The yearMonthDuration value whose ·months· and ·seconds· are both zero has no
·canonical representation· in this datatype since its ·canonical representation· in duration
('PT0S') is not in the ·lexical space· of yearMonthDuration", but E.2 ·yearMonthDurationCanonicalMap·
maps that value to 'P0M', which is in the lexical space (Observation). -/
theorem yearMonthDuration_zero_canonical :
    durationCanonicalMap ⟨0, 0⟩ = "PT0S".toList ∧
    yearMonthDurationCanonicalMap ⟨0, 0⟩ = "P0M".toList ∧
    yearMonthDurationLexicalRep "P0M".toList = true ∧
    yearMonthDurationMap "P0M".toList = ⟨0, 0⟩ := by
  decide +kernel

/-! ## E.3.3 adding durations to dateTimes -/

/-- E.3.3 ·dateTimePlusDuration· (du, dt): add months, ·normalizeMonth·, pin the day with
min(da, ·daysInMonth·(yr, mo)), add seconds, ·normalizeSecond·, ·newDateTime·(..., tz). -/
def dateTimePlusDuration (du : Duration) (dt : DT7) : DT7 :=
  let yr := dt.year.getD 0
  let mo := dt.month.getD 1
  let da := dt.day.getD 1
  let hr := dt.hour.getD 0
  let mi := dt.minute.getD 0
  let se := dt.second.getD 0
  let tz := dt.timezoneOffset
  let mo := mo + du.months
  let (yr, mo) := normalizeMonth yr mo
  let da := min da (daysInMonth (some yr) mo)
  let se := se + du.seconds
  let (yr, mo, da, hr, mi, se) := normalizeSecond yr mo da hr mi se
  newDateTime (some yr) (some mo) (some da) (some hr) (some mi) (some se) tz

/-- E.3.3 "This algorithm may be applied to date/time types other than dateTime, by 1. For each
absent property, supply the minimum legal value for that property (1 for years, months, days, 0
for hours, minutes, seconds). 2. Call the function. 3. For each property absent in the initial
value, set the corresponding property in the result value to absent." -/
def dtPlusDuration (du : Duration) (v : DT7) : DT7 :=
  let full : DT7 := ⟨some (v.year.getD 1), some (v.month.getD 1), some (v.day.getD 1),
    some (v.hour.getD 0), some (v.minute.getD 0), some (v.second.getD 0), v.timezoneOffset⟩
  let r := dateTimePlusDuration du full
  ⟨v.year.bind (fun _ => r.year), v.month.bind (fun _ => r.month), v.day.bind (fun _ => r.day),
    v.hour.bind (fun _ => r.hour), v.minute.bind (fun _ => r.minute),
    v.second.bind (fun _ => r.second), r.timezoneOffset⟩

/-! ## 3.3.6.1 equality and order of durations -/

/-- 3.3.6.1 the four reference dateTimes 1696-09-01T00:00:00Z, 1697-02-01T00:00:00Z,
1903-03-01T00:00:00Z, 1903-07-01T00:00:00Z. -/
def durationReferencePoints : List DT7 :=
  [⟨some 1696, some 9, some 1, some 0, some 0, some 0, some 0⟩,
   ⟨some 1697, some 2, some 1, some 0, some 0, some 0, some 0⟩,
   ⟨some 1903, some 3, some 1, some 0, some 0, some 0, some 0⟩,
   ⟨some 1903, some 7, some 1, some 0, some 0, some 0, some 0⟩]

/-- 3.3.6.1 "the equality or order of two duration values is determined by adding each duration
in the pair to each of the following four dateTime values ... If all four resulting dateTime
value pairs are ordered the same way (less than, equal, or greater than), then the original pair
of duration values is ordered the same way; otherwise the original pair is ·incomparable·." -/
def durationCompare (a b : Duration) : PartialOrdering :=
  let rs := durationReferencePoints.map fun p =>
    dtCompare (dateTimePlusDuration a p) (dateTimePlusDuration b p)
  match rs with
  | r :: rest => if rest.all (· == r) then r else none
  | [] => none

/-- 3.3.6 the duration datatype. -/
def durationDatatype : Datatype Duration :=
  Datatype.ofFunctions Duration.inValueSpace durationLexicalRep.accepts
    (fun s => if durationLexicalRep s then some (durationMap s) else none)
    (fun a b => durationCompare a b == some .eq) durationCompare
    (some fun v => some (durationCanonicalMap v))

/-- 3.4.26 yearMonthDuration: "duration restricted to those whose ·seconds· property is 0",
lexical space [42] (the formal pattern facet is '[^DT]*'). -/
def yearMonthDurationDatatype : Datatype Duration :=
  Datatype.ofFunctions (fun d => d.inValueSpace && d.seconds == 0) yearMonthDurationLexicalRep.accepts
    (fun s => if yearMonthDurationLexicalRep s then some (yearMonthDurationMap s) else none)
    (fun a b => durationCompare a b == some .eq) durationCompare
    (some fun v => some (yearMonthDurationCanonicalMap v))

/-- 3.4.27 dayTimeDuration: "duration restricted to those whose ·months· property is 0". -/
def dayTimeDurationDatatype : Datatype Duration :=
  Datatype.ofFunctions (fun d => d.inValueSpace && d.months == 0) dayTimeDurationLexicalRep.accepts
    (fun s => if dayTimeDurationLexicalRep s then some (dayTimeDurationMap s) else none)
    (fun a b => durationCompare a b == some .eq) durationCompare
    (some fun v => some (dayTimeDurationCanonicalMap v))

/-! ## Validation -/

/-- Lexing helper for the examples. -/
def du (s : String) : Duration := durationMap s.toList
/-- Date/time helper for the examples. -/
def dtOf (k : DTKind) (s : String) : DT7 := (k.lexicalMap s.toList).getD ⟨none, none, none, none, none, none, none⟩

theorem durationMap_examples :
    du "P1Y2M3DT10H30M" = ⟨14, 3 * 86400 + 10 * 3600 + 30 * 60⟩ ∧
    du "-P120D" = ⟨0, -(120 * 86400)⟩ ∧ du "PT1.5S" = ⟨0, (3 : Rat) / 2⟩ ∧
    du "P1Y" = du "P12M" ∧ du "P1D" = du "PT24H" ∧ du "-P1Y2M" = ⟨-14, 0⟩ ∧
    du "P0Y" = ⟨0, 0⟩ ∧ du "PT0S" = ⟨0, 0⟩ := by
  decide +kernel

/-- E.3.3 examples table: 2000-01-12T12:13:14Z + P1Y3M5DT7H10M3.3S = 2001-04-17T19:23:17.3Z;
2000-01 + -P3M = 1999-10; 2000-01-12 + PT33H = 2000-01-13. -/
theorem dateTimePlusDuration_examples :
    dateTimePlusDuration (du "P1Y3M5DT7H10M3.3S") (dtOf .dateTime "2000-01-12T12:13:14Z") =
      dtOf .dateTime "2001-04-17T19:23:17.3Z" ∧
    dtPlusDuration (du "-P3M") (dtOf .gYearMonth "2000-01") = dtOf .gYearMonth "1999-10" ∧
    dtPlusDuration (du "PT33H") (dtOf .date "2000-01-12") = dtOf .date "2000-01-13" := by
  decide +kernel

/-- E.3.3 non-commutativity example: "(2000-03-30 + P1D) + P1M = 2000-03-31 + P1M = 2000-04-30"
and "(2000-03-30 + P1M) + P1D = 2000-04-30 + P1D = 2000-05-01". -/
theorem dateTimePlusDuration_not_commutative :
    dtPlusDuration (du "P1M") (dtPlusDuration (du "P1D") (dtOf .date "2000-03-30")) = dtOf .date "2000-04-30" ∧
    dtPlusDuration (du "P1D") (dtPlusDuration (du "P1M") (dtOf .date "2000-03-30")) = dtOf .date "2000-05-01" := by
  decide +kernel

/-- 3.3.6.1 note: "1697-02-01T00:00:00Z + P1M < 1697-02-01T00:00:00Z + P30D, but
1903-03-01T00:00:00Z + P1M > 1903-03-01T00:00:00Z + P30D, so that P1M <> P30D"; and the §2.2.3
note "P1M is ·incomparable· with P31D". -/
theorem duration_partial_order_examples :
    dtCompare (dateTimePlusDuration (du "P1M") (dtOf .dateTime "1697-02-01T00:00:00Z"))
      (dateTimePlusDuration (du "P30D") (dtOf .dateTime "1697-02-01T00:00:00Z")) = some .lt ∧
    dtCompare (dateTimePlusDuration (du "P1M") (dtOf .dateTime "1903-03-01T00:00:00Z"))
      (dateTimePlusDuration (du "P30D") (dtOf .dateTime "1903-03-01T00:00:00Z")) = some .gt ∧
    durationCompare (du "P1M") (du "P30D") = none ∧
    durationCompare (du "P1M") (du "P31D") = none ∧
    durationCompare (du "P1Y") (du "P364D") = some .gt ∧
    durationCompare (du "P1Y") (du "P367D") = some .lt ∧
    durationCompare (du "P1D") (du "PT24H") = some .eq ∧
    durationCompare (du "PT36H") (du "P1D") = some .gt := by
  decide +kernel

/-- 3.3.6.1 "two duration values are equal if and only if they are identical", on a sample. -/
theorem duration_equal_iff_identical_sample :
    (let ds := ["P1M", "P30D", "P1Y", "P12M", "P1D", "PT24H", "-P1D", "PT0S", "P1DT1S", "PT86401S"].map du
     ds.all fun a => ds.all fun b => (durationCompare a b == some .eq) == (a == b)) = true := by
  decide +kernel

/-- Canonical mapping examples and a right-inverse sample. -/
theorem duration_canonical_examples :
    durationCanonicalMap ⟨14, 0⟩ = "P1Y2M".toList ∧
    durationCanonicalMap ⟨0, (7323 : Rat) / 2⟩ = "PT1H1M1.5S".toList ∧
    durationCanonicalMap ⟨0, 90061⟩ = "P1DT1H1M1S".toList ∧
    durationCanonicalMap ⟨-1, 0⟩ = "-P1M".toList ∧
    durationCanonicalMap ⟨0, 0⟩ = "PT0S".toList ∧
    durationCanonicalMap ⟨-13, -86400⟩ = "-P1Y1M1D".toList := by
  decide +kernel

theorem duration_canonical_right_inverse_sample :
    ([⟨0, 0⟩, ⟨14, 0⟩, ⟨-14, 0⟩, ⟨0, 1⟩, ⟨0, -(1 : Rat) / 1000⟩, ⟨1, 1⟩, ⟨-25, -90061⟩,
      ⟨0, 86400⟩, ⟨12, (7 : Rat) / 4⟩, ⟨0, 3600⟩] : List Duration).all (fun v =>
        durationLexicalRep (durationCanonicalMap v) && durationMap (durationCanonicalMap v) == v) = true := by
  decide +kernel

/-- yearMonthDuration and dayTimeDuration: the lexical spaces and the restricted maps agree
with ·durationMap· on samples (E.2: "·yearMonthDurationMap· is a restriction of
·durationMap·"). -/
theorem derived_duration_maps_restrict :
    (["P1Y", "-P2Y3M", "P5M"].all fun s => yearMonthDurationLexicalRep s.toList &&
        yearMonthDurationMap s.toList == durationMap s.toList) &&
    (["P1D", "-PT2H", "P3DT4M5.5S", "PT0S"].all fun s => dayTimeDurationLexicalRep s.toList &&
        dayTimeDurationMap s.toList == durationMap s.toList) &&
    !(yearMonthDurationLexicalRep "P1D".toList) && !(dayTimeDurationLexicalRep "P1Y".toList) = true := by
  decide +kernel

/-- The lexical mapping lands in the value space (sign condition) on samples. -/
theorem durationMap_into_value_space_sample :
    (["P1Y2M3DT10H30M", "-P1Y2M3DT10H30.5S", "PT0S", "-P0Y"].all fun s =>
        (du s).inValueSpace) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
