import Owl2Verify.SemWeb.Full.OwlDatatypes.Core
import Owl2Verify.SemWeb.Full.OwlDatatypes.Numbers

/-!
# OWL 2 Datatype Maps: Section 4.7 Time Instants

xsd:dateTime and xsd:dateTimeStamp: value space (seven-property model), lexical mapping
(`dateTimeLexicalMap`), equality and order via `timeOnTimeline` with the comparison of values
with and without time zone offsets, and the four bounding facets. The value-level definitions
(`DateTimeVal`, `timeOnTimeline`, `eqv`, `lt`) are in `Core`.
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-- A Boolean version of `DateTimeVal.valid`. -/
def DateTimeVal.validB (d : DateTimeVal) : Bool :=
  decide (1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month ∧
    d.hour ≤ 23 ∧ d.minute ≤ 59 ∧ 0 ≤ d.second ∧ d.second < 60) &&
  (match d.tz with | some t => decide (-840 ≤ t ∧ t ≤ 840) | none => true)

theorem DateTimeVal.validB_sound (d : DateTimeVal) (h : d.validB = true) : d.valid := by
  unfold DateTimeVal.validB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2, ?_⟩
  intro t ht
  rw [ht] at h2
  simpa using h2

/-! ## Lexical mapping (XSD 3.3.7.2, D.2.2) -/

def takeDigitsN (n : Nat) (s : Str) : Option (Nat × Str) :=
  if (s.take n).length = n ∧ allDigits (s.take n) = true then some (digitsToNat (s.take n), s.drop n) else none

def takeSep (c : Char) : Str → Option Str
  | x :: r => if x == c then some r else none
  | [] => none

/-- `secondFrag ::= ([0-5] digit) ('.' digit+)?`: returns the value of the second and the rest. -/
def parseSecond (s : Str) : Option (Rat × Str) := do
  let (n, r) ← takeDigitsN 2 s
  guard (n ≤ 59)
  match r with
  | '.' :: r' =>
      let frac := r'.takeWhile Char.isDigit
      guard (frac.isEmpty = false)
      pure (Rat.divInt (Int.ofNat (digitsToNat (("".toList ++ (toString n).toList) ++ frac)))
              ((10 : Int) ^ frac.length), r'.dropWhile Char.isDigit)
  | _ => pure (Rat.ofInt (Int.ofNat n), r)

/-- `timezoneFrag ::= 'Z' | ('+' | '-') (('0' digit | '1' [0-3]) ':' minuteFrag | '14:00')`:
the offset in minutes and the rest. -/
def parseTz (s : Str) : Option (Option Int × Str) :=
  match s with
  | [] => some (none, [])
  | 'Z' :: r => some (some 0, r)
  | c :: r =>
      if c = '+' ∨ c = '-' then do
        let (h, r1) ← takeDigitsN 2 r
        let r2 ← takeSep ':' r1
        let (m, r3) ← takeDigitsN 2 r2
        guard (m ≤ 59 ∧ (h ≤ 13 ∨ (h = 14 ∧ m = 0)))
        let t : Int := Int.ofNat (h * 60 + m)
        pure (some (if c = '-' then -t else t), r3)
      else none

/-- Day after a given day (for `endOfDayFrag`, "midnight of the day, which is the first moment of
the next day"). -/
def succDay (y : Int) (m d : Nat) : Int × Nat × Nat :=
  if d < daysInMonth y m then (y, m, d + 1)
  else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)

/-- `dateTimeLexicalRep ::= yearFrag '-' monthFrag '-' dayFrag 'T' ((hourFrag ':' minuteFrag ':'
secondFrag) | endOfDayFrag) timezoneFrag?` and the mapping `dateTimeLexicalMap` to the seven
properties; the day-of-month constraint is enforced by `validB`. -/
def parseDateTimeRaw (s : Str) : Option DateTimeVal := do
  let (neg, s1) : Bool × Str := match s with | '-' :: r => (true, r) | _ => (false, s)
  let yd := s1.takeWhile Char.isDigit
  let s2 := s1.dropWhile Char.isDigit
  guard (4 ≤ yd.length ∧ (yd.length = 4 ∨ yd.head? ≠ some '0'))
  let year : Int := if neg then -(Int.ofNat (digitsToNat yd)) else Int.ofNat (digitsToNat yd)
  let s3 ← takeSep '-' s2
  let (mo, s4) ← takeDigitsN 2 s3
  let s5 ← takeSep '-' s4
  let (da, s6) ← takeDigitsN 2 s5
  let s7 ← takeSep 'T' s6
  let eod := "24:00:00".toList
  let isEod := s7.take 8 == eod
  let (h, mi, sec, s8) : Nat × Nat × Rat × Str ← do
    if isEod then
      let r := s7.drop 8
      match r with
      | '.' :: zs =>
          let z := zs.takeWhile (· == '0')
          guard (z.isEmpty = false)
          pure (24, 0, 0, zs.dropWhile (· == '0'))
      | _ => pure (24, 0, 0, r)
    else do
      let (h, r1) ← takeDigitsN 2 s7
      guard (h ≤ 23)
      let r2 ← takeSep ':' r1
      let (mi, r3) ← takeDigitsN 2 r2
      let r4 ← takeSep ':' r3
      let (sec, r5) ← parseSecond r4
      pure (h, mi, sec, r5)
  let (tz, s9) ← parseTz s8
  guard (s9.isEmpty = true)
  let d : DateTimeVal :=
    if h = 24 then
      let n := succDay year mo da
      ⟨n.1, n.2.1, n.2.2, 0, 0, sec, tz⟩
    else ⟨year, mo, da, h, mi, sec, tz⟩
  -- the day-of-month constraint is checked on the lexical day for the endOfDay case as well
  guard (h ≠ 24 ∨ (1 ≤ da ∧ da ≤ daysInMonth year mo))
  pure d

/-- The lexical mapping of xsd:dateTime: the raw parse followed by the value constraints
(day-of-month, ranges of the seven properties). -/
def parseDateTime (s : Str) : Option DateTimeVal := (parseDateTimeRaw s).filter DateTimeVal.validB

/-- dateTimeStamp's lexical forms are those dateTime forms that carry a time zone offset
(XSD 1.1 3.4.28: `explicitTimezone = required`). -/
def parseDateTimeStamp (s : Str) : Option DateTimeVal :=
  (parseDateTime s).filter (fun d => d.tz.isSome)

/-- XSD 5.4 minimum for time instants: "nonnegative year values less than 10000" and "second values
to milliseconds (i.e. those expressible with three fraction digits)". -/
def MinInstant (d : DateTimeVal) : Prop :=
  0 ≤ d.year ∧ d.year < 10000 ∧ ∃ n : Nat, d.second = Rat.divInt (Int.ofNat n) 1000

def dateTimeValueSpace (M : RealModel) (v : DataValue M) : Prop := ∃ d, v = .dateTime d ∧ d.valid
def dateTimeStampValueSpace (M : RealModel) (v : DataValue M) : Prop :=
  ∃ d, v = .dateTime d ∧ d.valid ∧ d.tz.isSome = true

/-- xsd:dateTime: Section 4.7, normative facets xsd:minInclusive, xsd:maxInclusive,
xsd:minExclusive, xsd:maxExclusive; "MUST support at least the lexical forms listed in Section 5.4
of XML Schema Datatypes" (`MinInstant`). Facets are evaluated by `DataValue.eqv` and
`DataValue.lt`, i.e. `DateTimeVal.eqv`/`lt` (equality and ordering on time instants). -/
def xsdDateTime (M : RealModel) : Datatype M :=
  numericDatatype M (xsd "dateTime") (dateTimeValueSpace M) (dateTimeValueSpace M)
    (fun s => (parseDateTime s).map DataValue.dateTime)
    (fun s => ∃ d, parseDateTime s = some d ∧ MinInstant d)

def xsdDateTimeStamp (M : RealModel) : Datatype M :=
  numericDatatype M (xsd "dateTimeStamp") (dateTimeStampValueSpace M) (dateTimeStampValueSpace M)
    (fun s => (parseDateTimeStamp s).map DataValue.dateTime)
    (fun s => ∃ d, parseDateTimeStamp s = some d ∧ MinInstant d)

theorem parseDateTime_valid (s : Str) (d : DateTimeVal) (h : parseDateTime s = some d) : d.valid := by
  unfold parseDateTime at h
  cases e : parseDateTimeRaw s with
  | none => simp [e] at h
  | some d' =>
    simp [e, Option.filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact DateTimeVal.validB_sound _ h1

theorem xsdDateTime_wf (M : RealModel) : (xsdDateTime M).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    cases e : parseDateTime s with
    | none => simp [e] at h
    | some d => simp [e] at h; subst h; exact ⟨d, rfl, parseDateTime_valid s d e⟩
  · intro s ⟨d, h, _⟩; simp [h]

theorem xsdDateTimeStamp_wf (M : RealModel) : (xsdDateTimeStamp M).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    cases e : parseDateTimeStamp s with
    | none => simp [e] at h
    | some d =>
      simp [e] at h; subst h
      unfold parseDateTimeStamp at e
      cases e' : parseDateTime s with
      | none => simp [e'] at e
      | some d' =>
        simp [e', Option.filter] at e
        obtain ⟨h1, rfl⟩ := e
        exact ⟨d', rfl, parseDateTime_valid s d' e', h1⟩
  · intro s ⟨d, h, _⟩; simp [h]

/-- Every xsd:dateTimeStamp value is an xsd:dateTime value (dateTimeStamp is derived from
dateTime). -/
theorem dateTimeStamp_sub_dateTime (M : RealModel) (v : DataValue M)
    (h : dateTimeStampValueSpace M v) : dateTimeValueSpace M v := by
  obtain ⟨d, rfl, hv, _⟩ := h; exact ⟨d, rfl, hv⟩

/-! ## Validation: the examples of Section 4.7 -/

/-- Section 4.7: `"1956-06-25T04:00:00-05:00"` and `"1956-06-25T10:00:00+01:00"` "denote the same time
instants, but have different time zone offsets": equal, but not identical values. -/
def peterEST : DateTimeVal := ⟨1956, 6, 25, 4, 0, 0, some (-300)⟩
def peterCET : DateTimeVal := ⟨1956, 6, 25, 10, 0, 0, some 60⟩

example : parseDateTime "1956-06-25T04:00:00-05:00".toList = some peterEST := by decide
example : parseDateTime "1956-06-25T10:00:00+01:00".toList = some peterCET := by decide
theorem dateTime_equal_not_identical : peterEST.eqv peterCET ∧ peterEST ≠ peterCET := by decide
/-- Hence a functional data property with both values is inconsistent: two distinct data values
(the `DataValue`s differ). -/
theorem dateTime_two_values (M : RealModel) :
    (DataValue.dateTime peterEST : DataValue M) ≠ DataValue.dateTime peterCET := by
  intro h; cases h

/-- `DatatypeRestriction( xsd:dateTime xsd:minInclusive "1956-01-01T04:00:00-05:00"^^xsd:dateTime )`
contains the instants of both literals above and `"1956-01-01T10:00:00Z"`, but not
`"1956-01-01T10:00:00"` (no time zone offset: incomparable). -/
def lower1956 : DateTimeVal := ⟨1956, 1, 1, 4, 0, 0, some (-300)⟩

abbrev inMinInclusive (d : DateTimeVal) : Prop := d.eqv lower1956 ∨ lower1956.lt d

example : parseDateTime "1956-01-01T04:00:00-05:00".toList = some lower1956 := by decide
example : inMinInclusive peterEST := by decide
example : inMinInclusive peterCET := by decide
example : inMinInclusive ⟨1956, 1, 1, 10, 0, 0, some 0⟩ := by decide
example : parseDateTime "1956-01-01T10:00:00Z".toList = some ⟨1956, 1, 1, 10, 0, 0, some 0⟩ := by decide
example : parseDateTime "1956-01-01T10:00:00".toList = some ⟨1956, 1, 1, 10, 0, 0, none⟩ := by decide
example : ¬ inMinInclusive ⟨1956, 1, 1, 10, 0, 0, none⟩ := by decide
/-- "the time instant corresponding to "1956-01-01T10:00:00+14:00" is not greater than or equal to
the one corresponding to "1956-01-01T04:00:00-05:00"": the incomparable pair. -/
example : ¬ lower1956.lt ⟨1956, 1, 1, 10, 0, 0, none⟩ ∧ ¬ (⟨1956, 1, 1, 10, 0, 0, none⟩ : DateTimeVal).lt lower1956 := by decide
/-- The same fact stated through the facet map of the datatype. -/
example : ¬ (xsdDateTime ratModel).facetMap (minInclusive, .dateTime lower1956)
    (.dateTime ⟨1956, 1, 1, 10, 0, 0, none⟩) := by
  rintro ⟨_, _, h⟩
  rcases h with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd (show (⟨1956, 1, 1, 10, 0, 0, none⟩ : DateTimeVal).eqv lower1956 from h) (by decide)
  · exact absurd (show lower1956.lt ⟨1956, 1, 1, 10, 0, 0, none⟩ from h) (by decide)
  all_goals simp [minInclusive, maxInclusive, minExclusive, maxExclusive, xsd, xsdNS] at h

/-- The comparison of Section 4.7 for instants with and without offsets: with
`T2 = 2000-01-01T12:00:00` (no offset), `T1 = 1999-12-31T00:00:00Z` is smaller (even with +14:00
imputed to T2) and `T1 = 2000-01-02T12:00:00Z` is greater (even with -14:00 imputed to T2);
`T1 = 2000-01-01T12:00:00Z` is incomparable. -/
def t2 : DateTimeVal := ⟨2000, 1, 1, 12, 0, 0, none⟩
example : (⟨1999, 12, 31, 0, 0, 0, some 0⟩ : DateTimeVal).lt t2 := by decide
example : ¬ (⟨2000, 1, 1, 0, 0, 0, some 0⟩ : DateTimeVal).lt t2 := by decide
example : t2.lt ⟨2000, 1, 2, 12, 0, 0, some 0⟩ := by decide
example : ¬ (⟨2000, 1, 1, 12, 0, 0, some 0⟩ : DateTimeVal).lt t2 ∧
          ¬ t2.lt ⟨2000, 1, 1, 12, 0, 0, some 0⟩ ∧
          ¬ (⟨2000, 1, 1, 12, 0, 0, some 0⟩ : DateTimeVal).eqv t2 := by decide

/-- Lexical forms (XSD 3.3.7.2). -/
example : parseDateTime "2002-10-10T12:00:00-05:00".toList =
    some ⟨2002, 10, 10, 12, 0, 0, some (-300)⟩ := by decide
/-- "2002-10-10T12:00:00-05:00 ... is equal to 2002-10-10T17:00:00Z, five hours later than
2002-10-10T12:00:00Z." -/
example : (⟨2002, 10, 10, 12, 0, 0, some (-300)⟩ : DateTimeVal).eqv ⟨2002, 10, 10, 17, 0, 0, some 0⟩ := by decide
example : (⟨2002, 10, 10, 12, 0, 0, some 0⟩ : DateTimeVal).lt ⟨2002, 10, 10, 12, 0, 0, some (-300)⟩ := by decide
example : parseDateTime "2000-01-01T12:00:00.125".toList = some ⟨2000, 1, 1, 12, 0, Rat.divInt 1 8, none⟩ := by decide
example : parseDateTime "2000-01-01T00:00:30.5Z".toList = some ⟨2000, 1, 1, 0, 0, Rat.divInt 61 2, some 0⟩ := by decide
example : parseDateTime "0000-01-01T00:00:00".toList = some ⟨0, 1, 1, 0, 0, 0, none⟩ := by decide
example : parseDateTime "-0001-12-31T23:59:59".toList = some ⟨-1, 12, 31, 23, 59, 59, none⟩ := by decide
example : parseDateTime "12345-01-01T00:00:00".toList = some ⟨12345, 1, 1, 0, 0, 0, none⟩ := by decide
/-- endOfDayFrag: `24:00:00` is midnight at the end of the day, the first moment of the next day. -/
example : parseDateTime "2000-12-31T24:00:00".toList = some ⟨2001, 1, 1, 0, 0, 0, none⟩ := by decide
example : parseDateTime "2000-02-28T24:00:00.000Z".toList = some ⟨2000, 2, 29, 0, 0, 0, some 0⟩ := by decide
example : parseDateTime "2001-02-28T24:00:00".toList = some ⟨2001, 3, 1, 0, 0, 0, none⟩ := by decide
example : parseDateTime "2001-02-28T24:00:01".toList = none := by decide
/-- Day-of-month constraint: 2001-02-29 and 1900-02-29 do not exist; 2000-02-29 and 0000-02-29
(1 BCE, a leap year in the proleptic Gregorian calendar) do. -/
example : parseDateTime "2001-02-29T00:00:00".toList = none := by decide
example : parseDateTime "1900-02-29T00:00:00".toList = none := by decide
example : (parseDateTime "2000-02-29T00:00:00".toList).isSome = true := by decide
example : (parseDateTime "0000-02-29T00:00:00".toList).isSome = true := by decide
example : parseDateTime "2000-04-31T00:00:00".toList = none := by decide
/-- Malformed forms: year with fewer than four digits or a superfluous leading zero, hour 25, no
`T`, month 13, offset beyond +14:00, bad minute. -/
example : parseDateTime "200-01-01T00:00:00".toList = none := by decide
example : parseDateTime "02000-01-01T00:00:00".toList = none := by decide
example : parseDateTime "2000-01-01T25:00:00".toList = none := by decide
example : parseDateTime "2000-01-01 00:00:00".toList = none := by decide
example : parseDateTime "2000-13-01T00:00:00".toList = none := by decide
example : parseDateTime "2000-01-01T00:00:00+14:01".toList = none := by decide
example : parseDateTime "2000-01-01T00:00:00+14:00".toList = some ⟨2000, 1, 1, 0, 0, 0, some 840⟩ := by decide
example : parseDateTime "2000-01-01T00:60:00".toList = none := by decide
example : parseDateTime "2000-01-01T00:00:60".toList = none := by decide
example : parseDateTime "2000-01-01T00:00:00Zjunk".toList = none := by decide
/-- dateTimeStamp requires an offset. -/
example : (parseDateTimeStamp "2000-01-01T00:00:00Z".toList).isSome = true := by decide
example : (parseDateTimeStamp "2000-01-01T00:00:00".toList).isSome = false := by decide

end Owl2Verify.SemWeb.Full.OwlDatatypes
