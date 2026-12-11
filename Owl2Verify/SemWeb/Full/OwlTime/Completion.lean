import Owl2Verify.SemWeb.Full.OwlTime.XsdChecks
/-!
# Time Ontology in OWL: items translated in the completion pass (December 2026)

* 3.1, instants as zero-length intervals ("instants are point-like in that they have no interior
  points");
* 4.1.2 Note: a `DateTimeInterval` "can only be used for an interval whose limits coincide with a
  date-time element aligned to the calendar and timezone indicated";
* 4.1.6: "within a specified :year if :dayOfYear is provided then :day and :month can be computed, and
  vice versa";
* 5.5: a further consequence of the relations given in the geologic example.
-/
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

/-! ## 3.1 Instants -/

section instants
variable {T : Type} [Timeline T]

/-- 3.1: "it is generally safe to think of an instant as an interval with zero length, where the
beginning and end are the same". -/
theorem instant_zero_length (t : T) : (Ent.instant t).beg = (Ent.instant t).fin := rfl

/-- 3.1: "Instants are point-like in that they have no interior points": nothing lies strictly
between the beginning and the end of an instant. -/
theorem instant_no_interior (t s : T) : ¬ ((Ent.instant t).beg ≺ s ∧ s ≺ (Ent.instant t).fin) :=
  fun h => irrefl _ (trans _ _ _ h.1 h.2)

/-- 3.1, 4.1.11: a proper interval has interior points only if the time line is dense; it always has
distinct limits, so it is never an instant (`Ent.not_instant_and_proper`), and its beginning is
before its end. -/
theorem proper_limits_distinct (i : PInterval T) : ¬ co (Ent.proper i).beg (Ent.proper i).fin :=
  fun h => h.1 i.h

end instants

/-! ## 4.1.2 Note: alignment of a `DateTimeInterval` -/

/-- The day of `y-m-d` at offset `tz` (minutes) as a description with unit day. -/
def dayDescription (y : Int) (m d : Nat) (tz : Int) : GregDTD :=
  { unitType := .day, year := some y, month := some m, day := some d, tzMinutes := some tz }

/-- The beginnings of all day descriptions of year `y` at offset `tz` (days that exist). -/
def dayStarts (y : Int) (tz : Int) : List Frac :=
  (List.range 12).flatMap fun i => (List.range (monthLength y (i + 1))).filterMap fun j =>
    (dayDescription y (i + 1) (j + 1) tz).start

/-- 4.1.2 Note, first half: "the 24-hour interval beginning at midnight at the beginning of 8 May in
Central Europe can be expressed as a :DateTimeInterval" (year 2017, offset +02:00, Central European
Summer Time; the year and the offset are choices, the zone is a parameter). -/
theorem note412_midnight_aligned :
    ((dayDescription 2017 5 8 120).limits.map fun (b, e) =>
      Frac.eqvb b (Frac.ofInt (daysFromCivil 2017 5 8 * 86400 - 7200)) && Frac.eqvb (e - b) 86400) = some true := by
  decide

/-- 4.1.2 Note, second half: "the 24-hour interval starting at 1:30pm cannot": no day of 2017 at the same
offset begins at 13:30 local time on 8 May (checked for the 365 days of 2017 only; days of other
years are not checked). -/
theorem note412_afternoon_not_aligned :
    (dayStarts 2017 120).all (fun b => !Frac.eqvb b (Frac.ofInt (daysFromCivil 2017 5 8 * 86400 - 7200 + 48600))) = true ∧
    (dayStarts 2017 120).length = 365 := by
  decide

/-! ## 4.1.6: day of year and month/day determine each other -/

/-- Month and day of the `n`-th day of year `y` (Gregorian), by walking the months. -/
def monthDayOfDayOfYear (y : Int) (n : Nat) : Option (Nat × Nat) :=
  let rec go : Nat → Nat → Option (Nat × Nat)
    | 0, _ => none
    | fuel + 1, k =>
      let m := 13 - (fuel + 1)
      if k ≤ monthLength y m then (if k = 0 then none else some (m, k)) else go fuel (k - monthLength y m)
  go 12 n

/-- 4.1.6: "within a specified :year if :dayOfYear is provided then :day and :month can be computed,
and vice versa", checked on every day of a common year, a leap year and the century years 1900 (not
leap) and 2000 (leap). -/
theorem dayOfYear_roundtrip :
    [2001, 2004, 1900, 2000].all (fun (y : Int) =>
      ((List.range 12).all fun i => (List.range (monthLength y (i + 1))).all fun j =>
        monthDayOfDayOfYear y (dayOfYearOf y (i + 1) (j + 1)) = some (i + 1, j + 1)) &&
      ((List.range (if isLeap y then 366 else 365)).all fun k =>
        match monthDayOfDayOfYear y (k + 1) with
        | some (m, d) => dayOfYearOf y m d == k + 1
        | none => false)) = true := by
  decide

theorem dayOfYear_examples :
    monthDayOfDayOfYear 2017 102 = some (4, 12) ∧ monthDayOfDayOfYear 2001 143 = some (5, 23) ∧
    monthDayOfDayOfYear 2001 366 = none ∧ monthDayOfDayOfYear 2004 366 = some (12, 31) := by decide

/-! ## 4.2.56 `xsdDateTime` (deprecated): the implicit interval of a date-time literal -/

/-- 4.2.56: "The beginning and end of the interval coincide with the limits of the smallest non-zero
element of the value."  Day and month are never zero; "non-zero" is read as "not at its first value"
(day ≠ 1, month ≠ 1), which the Note's example "the first day of a year" requires (Observation 20). -/
def impliedUnit (v : Xsd.SevenProp) : TUnit :=
  if v.second.any (fun s => !Frac.eqvb s 0) then .second
  else if v.minute.any (· ≠ 0) then .minute
  else if v.hour.any (· ≠ 0) then .hour
  else if v.day.any (· ≠ 1) then .day
  else if v.month.any (· ≠ 1) then .month
  else .year

/-- The interval given by an `xsdDateTime` literal: the description with the implied unit (an absent
time zone is the implicit one, a parameter). -/
def xsdDateTimeInterval (implicitTz : Int) (s : String) : Option (Frac × Frac) :=
  (Xsd.dateTimeLexicalMap s).bind fun v =>
    ({ unitType := impliedUnit v, year := v.year, month := v.month, day := v.day, hour := v.hour,
       minute := v.minute, second := v.second, tzMinutes := some (v.timezoneOffset.getD implicitTz) } : GregDTD).limits

theorem xsdDateTime_examples :
    ((Xsd.dateTimeLexicalMap "2017-05-08T13:30:00Z").map impliedUnit) = some .minute ∧
    ((Xsd.dateTimeLexicalMap "2017-05-08T00:00:00Z").map impliedUnit) = some .day ∧
    ((Xsd.dateTimeLexicalMap "2017-05-01T00:00:00Z").map impliedUnit) = some .month ∧
    ((Xsd.dateTimeLexicalMap "2017-01-01T00:00:00Z").map impliedUnit) = some .year ∧
    ((xsdDateTimeInterval 0 "2017-05-08T13:30:00Z").map fun (b, e) => Frac.eqvb (e - b) 60) = some true := by
  decide

/-- 4.2.56 Note: "this rule cannot be used for ... the first minute ... of a day": when the implied
unit is the minute, the minute is present and not 0. -/
theorem impliedUnit_minute (v : Xsd.SevenProp) (h : impliedUnit v = .minute) :
    ∃ m, v.minute = some m ∧ m ≠ 0 := by
  unfold impliedUnit at h
  by_cases h1 : v.second.any (fun s => !Frac.eqvb s 0) = true
  · simp [h1] at h
  · by_cases h2 : v.minute.any (· ≠ 0) = true
    · cases hv : v.minute with
      | none => simp [hv] at h2
      | some m => exact ⟨m, rfl, by simpa [hv] using h2⟩
    · simp only [h1, h2, Bool.false_eq_true, ite_false] at h
      split at h <;> (try split at h) <;> (try split at h) <;> cases h

/-- The same for "the first hour of a month": an implied unit hour has hour ≠ 0. -/
theorem impliedUnit_hour (v : Xsd.SevenProp) (h : impliedUnit v = .hour) :
    ∃ k, v.hour = some k ∧ k ≠ 0 := by
  unfold impliedUnit at h
  by_cases h1 : v.second.any (fun s => !Frac.eqvb s 0) = true
  · simp [h1] at h
  · by_cases h2 : v.minute.any (· ≠ 0) = true
    · rw [if_neg h1, if_pos h2] at h; cases h
    · by_cases h3 : v.hour.any (· ≠ 0) = true
      · cases hv : v.hour with
        | none => simp [hv] at h3
        | some k => exact ⟨k, rfl, by simpa [hv] using h3⟩
      · simp only [h1, h2, h3, Bool.false_eq_true, ite_false] at h
        split at h <;> (try split at h) <;> cases h

/-- 4.2.56 Note, checked on literals: none of the sixty literals `2017-05-08T00:MM:00Z` gives the
first minute of 8 May as its interval (the literal with minute 00 gives the whole day). -/
theorem xsdDateTime_first_minute_ambiguous :
    ((List.range 60).all fun mm =>
      match xsdDateTimeInterval 0 ("2017-05-08T00:" ++ pad2 mm ++ ":00Z") with
      | some (b, e) => !(Frac.eqvb b (Frac.ofInt (daysFromCivil 2017 5 8 * 86400)) && Frac.eqvb (e - b) 60)
      | none => false) = true := by
  decide

/-! ## 5.5: consequences of the geologic example -/

/-- 5.5: "geol:Archean :intervalMeets geol:Proterozoic ; :intervalMetBy geol:Hadean": for any time line,
the Hadean is then before the Proterozoic ("Many other interval relationships follow logically from
the ones shown"). -/
theorem ex55_hadean_before_proterozoic {T : Type} [Timeline T] {hadean archean proterozoic : PInterval T}
    (h1 : Iv.meets archean proterozoic) (h2 : Iv.metBy archean hadean) :
    Iv.before hadean proterozoic :=
  Iv.meets_meets (x := hadean) (y := archean) (co_symm h2) h1

end Owl2Verify.SemWeb.Full.OwlTime
