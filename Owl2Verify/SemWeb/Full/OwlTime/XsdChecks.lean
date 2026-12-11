import Owl2Verify.SemWeb.Full.OwlTime.Xsd
import Owl2Verify.SemWeb.Full.OwlTime.Examples
/-!
# Time Ontology in OWL: checks of the XML Schema datatypes against both documents

Expected values come from the text of XML Schema 1.1 Part 2 (quoted in each doc comment) and from the
literals of OWL-Time Section 5.
-/
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
namespace Xsd

def startB (tz : Int) (s : Option SevenProp) : Option Frac := s.bind (SevenProp.start tz)
def sameStart (tz : Int) (a b : Option SevenProp) : Bool :=
  match startB tz a, startB tz b with
  | some x, some y => Frac.eqvb x y
  | _, _ => false
def sameTimeline (a b : Option SevenProp) : Bool :=
  match a, b with
  | some x, some y => Frac.eqvb (timeOnTimeline x) (timeOnTimeline y)
  | _, _ => false

/-! ## XML Schema 1.1 Part 2: its own examples -/

/-- 3.3.7.2: "2002-10-10T12:00:00−05:00 (noon on 10 October 2002, Central Daylight Savings Time as well
as Eastern Standard Time in the U.S.) is equal to 2002-10-10T17:00:00Z, five hours later than
2002-10-10T12:00:00Z". -/
theorem xsd_dateTime_example :
    sameTimeline (dateTimeLexicalMap "2002-10-10T12:00:00-05:00") (dateTimeLexicalMap "2002-10-10T17:00:00Z") = true ∧
    ((dateTimeLexicalMap "2002-10-10T12:00:00-05:00").map timeOnTimeline).map
      (fun a => ((dateTimeLexicalMap "2002-10-10T12:00:00Z").map timeOnTimeline).map
        (fun b => Frac.eqvb a (b + 18000))) = some (some true) := by decide

/-- 3.3.9.1: "2000-01-01+13:00 and 1999-12-31−11:00 ... are in this version of this specification equal
(because they begin at the same moment on the time line)". -/
theorem xsd_date_example :
    sameTimeline (dateLexicalMap "2000-01-01+13:00") (dateLexicalMap "1999-12-31-11:00") = true ∧
    sameStart 0 (dateLexicalMap "2000-01-01+13:00") (dateLexicalMap "1999-12-31-11:00") = true := by decide

/-- 3.3.7.2: `endOfDayFrag` represents "midnight of the day, which is the first moment of the next
day". -/
theorem xsd_endOfDay :
    sameTimeline (dateTimeLexicalMap "1999-12-31T24:00:00Z") (dateTimeLexicalMap "2000-01-01T00:00:00Z") = true ∧
    (dateTimeLexicalMap "1999-12-31T24:00:00Z").map (·.year) = some (some 2000) ∧
    (dateTimeLexicalMap "2000-01-01T24:00:01Z").isSome = false := by decide

/-- 3.3.7.1: "1 BCE, 5 BCE, and so on (years 0000, -0004, etc. in the lexical representation defined
here) are leap years"; "Constraint: Day-of-month Values". -/
theorem xsd_leap_years :
    (dateLexicalMap "0000-02-29").isSome = true ∧ (dateLexicalMap "-0004-02-29").isSome = true ∧
    (dateLexicalMap "-0001-02-29").isSome = false ∧ (dateLexicalMap "1900-02-29").isSome = false ∧
    (dateLexicalMap "2000-02-29").isSome = true ∧ (dateLexicalMap "2001-04-31").isSome = false ∧
    (dateTimeLexicalMap "2001-02-29T00:00:00Z").isSome = false := by decide

/-- `yearFrag`: "at least four decimal digits, optionally preceded by a minus sign; leading '0' digits
are prohibited except to bring the digit count up to four". -/
theorem xsd_yearFrag :
    (gYearLexicalMap "2017").isSome = true ∧ (gYearLexicalMap "-0044").map (·.year) = some (some (-44)) ∧
    (gYearLexicalMap "12017").isSome = true ∧ (gYearLexicalMap "02017").isSome = false ∧
    (gYearLexicalMap "17").isSome = false := by decide

/-- `timezoneFrag`: two-digit hour, at most 14:00; "'Z' is an alternative representation of the time
zone offset '00:00'". -/
theorem xsd_timezone :
    (gYearLexicalMap "2017Z").map (·.timezoneOffset) = some (some 0) ∧
    (gYearLexicalMap "2017-05:30").map (·.timezoneOffset) = some (some (-330)) ∧
    (gYearLexicalMap "2017+14:00").isSome = true ∧ (gYearLexicalMap "2017+14:30").isSome = false ∧
    (gYearLexicalMap "2017-5:00").isSome = false := by decide

/-- 3.4.28.1: `dateTimeStamp` requires the time-zone offset; it is otherwise `dateTime`. -/
theorem xsd_dateTimeStamp :
    (dateTimeStampLexicalMap "2002-10-10T12:00:00Z").isSome = true ∧
    (dateTimeStampLexicalMap "2002-10-10T12:00:00").isSome = false ∧
    (dateTimeLexicalMap "2002-10-10T12:00:00").isSome = true := by decide

/-- 3.3.6.2 durations: "one or more of a duYearFrag, duMonthFrag, duDayFrag, duHourFrag, duMinuteFrag,
and/or duSecondFrag, in order"; "if 'T' appears, something follows it"; only seconds may have a
decimal point; no week designator. -/
theorem xsd_duration_lexical :
    durationRe.accepts "P1Y2M3DT10H30M" = true ∧ durationRe.accepts "-P1Y" = true ∧
    durationRe.accepts "PT1.5S" = true ∧ durationRe.accepts "P" = false ∧
    durationRe.accepts "P1DT" = false ∧ durationRe.accepts "PT" = false ∧
    durationRe.accepts "P1D2Y" = false ∧ durationRe.accepts "P1.5Y" = false ∧
    durationRe.accepts "P2W" = false := by decide

/-- 3.3.6.2 `durationMap`: months = 12 years + months, seconds = 86400 days + 3600 hours + 60 minutes
+ seconds, both negated by '-'; "equivalent durations like P2Y and P24M" have the same value;
"P1M is incomparable with P31D". -/
theorem xsd_duration_values :
    (durationMap "P2Y").map (·.months) = some 24 ∧ (durationMap "P24M").map (·.months) = some 24 ∧
    (durationMap "-P1Y2M").map (·.months) = some (-14) ∧
    ((durationMap "PT1M").map fun d => Frac.eqvb d.seconds 60) = some true ∧
    ((durationMap "PT60S").map fun d => Frac.eqvb d.seconds 60) = some true ∧
    (durationMap "P1M").bind DurationValue.toSeconds = none ∧
    ((durationMap "P31D").bind DurationValue.toSeconds).map (fun s => Frac.eqvb s 2678400) = some true := by
  decide

/-- E.3.4 and the origin of the global line used in this module: `timeOnTimeline` of
1970-01-01T00:00:00Z is 62135596800. -/
theorem unixOrigin_value :
    (dateTimeLexicalMap "1970-01-01T00:00:00Z").map (fun v => Frac.eqvb (timeOnTimeline v) (Frac.ofInt unixOriginOnTimeline))
      = some true := by decide

/-! ## OWL-Time literals -/

/-- 5.1: the instant written (without quotes) as `2017-04-12T10:30:00+10:00` is in the lexical space
of `xsd:dateTimeStamp`; its value agrees with the earlier parser and with `timeOnTimeline`. -/
theorem ex51_dateTimeStamp :
    (dateTimeStampLexicalMap "2017-04-12T10:30:00+10:00").isSome = true ∧
    ((dateTimeStampLexicalMap "2017-04-12T10:30:00+10:00").bind (SevenProp.start 0)).map
      (fun a => ((parseDateTimeStamp "2017-04-12T10:30:00+10:00").map fun t => Frac.eqvb a t.epoch)) = some (some true) ∧
    ((dateTimeStampLexicalMap "2017-04-12T10:30:00+10:00").map fun v =>
      ((v.start 0).map fun a => Frac.eqvb (timeOnTimeline v) (a + Frac.ofInt unixOriginOnTimeline))) = some (some true) := by
  decide

/-- 5.1: the element values of `ex:meetingStartDescription` are in the lexical spaces of the ranges
`xsd:gDay`, `xsd:gMonth`, `xsd:gYear` (4.1.1). -/
theorem ex51_element_literals :
    (gDayLexicalMap "---12").map (·.day) = some (some 12) ∧
    (gMonthLexicalMap "--04").map (·.month) = some (some 4) ∧
    (gYearLexicalMap "2017").map (·.year) = some (some 2017) := by decide

/-- 4.1.10 with the Gregorian ontology: the twelve month literals are `xsd:gMonth` values 1 to 12, and
this regular expression agrees with the one used in the earlier checks (`OwlTime.gMonthRe`). -/
theorem months_gMonth :
    ∀ i : Nat, i < 12 → (gMonthLexicalMap (monthLex i)).map (·.month) = some (some (i + 1)) ∧
      Xsd.gMonthRe.accepts (monthLex i) = OwlTime.gMonthRe.accepts (monthLex i) := by decide

/-- 4.3.1, 4.3.2: `--13` is a `generalMonth` but not an `xsd:gMonth`; `---32` is a `generalDay` but
not an `xsd:gDay` (now against the transcribed XML Schema expressions). -/
theorem general_vs_xsd :
    (gMonthLexicalMap "--13").isSome = false ∧ generalMonthRe.accepts "--13" = true ∧
    (gDayLexicalMap "---32").isSome = false ∧ generalDayRe.accepts "---32" = true ∧
    (gYearLexicalMap "5761").isSome = true ∧ generalYearRe.accepts "5761" = true := by decide

/-- 5.2: the `xsd:dateTimeStamp` of Abby's birthday is 990577200 seconds after 1970-01-01T00:00:00Z
(the Unix position given in the example). -/
theorem ex52_dateTimeStamp_unix :
    ((dateTimeStampLexicalMap "2001-05-23T08:20:00+08:00").bind (SevenProp.start 0)).map
      (fun a => Frac.eqvb a 990577200) = some true := by decide

/-- 5.3: the two `dateTimeStamp` literals are valid. -/
theorem ex53_literals :
    (dateTimeStampLexicalMap "1950-01-01T00:00:00Z").isSome = true ∧
    ((dateTimeStampLexicalMap "2015-11-01T17:58:16.102Z").map fun v =>
      (v.second.map fun s => Frac.eqvb s (Frac.decimal 16102 3))) = some (some true) := by decide

/-- 5.4: `dc:date "2015-04-21T14:14:03.00"^^xsd:dateTimeStamp` is a valid `xsd:dateTime` but not an
`xsd:dateTimeStamp` (no time zone, Observation 9); the duration `P15DT5H0M20S` is 1314020 seconds. -/
theorem ex54_literals :
    (dateTimeLexicalMap "2015-04-21T14:14:03.00").isSome = true ∧
    (dateTimeStampLexicalMap "2015-04-21T14:14:03.00").isSome = false ∧
    ((durationMap "P15DT5H0M20S").map fun d => decide (d.months = 0) && Frac.eqvb d.seconds 1314020) = some true := by
  decide

/-- 5.6: both literals of the example, `-5:00` and `-8:00`, are outside the lexical space
(Observation 7); with two-digit hours both are valid. -/
theorem ex56_literals :
    (dateTimeStampLexicalMap "2006-11-05T18:00:00-5:00").isSome = false ∧
    (dateTimeStampLexicalMap "2006-11-05T14:00:00-8:00").isSome = false ∧
    (dateTimeStampLexicalMap "2006-11-05T18:00:00-05:00").isSome = true ∧
    (dateTimeStampLexicalMap "2006-11-05T14:00:00-08:00").isSome = true := by decide

/-! ## 4.1.8: an instant described by all seven properties -/

/-- Abby's birthday (5.2) described additionally by `inXSDDate`, `inXSDgYearMonth`, `inXSDgYear`
(values chosen here, not in the document) with the implicit time zone +08:00. -/
def abbyFull : InstantDescFull :=
  { inXSDDate := ["2001-05-23+08:00"], inXSDgYearMonth := ["2001-05"], inXSDgYear := ["2001"],
    inXSDDateTimeStamp := ["2001-05-23T08:20:00+08:00"],
    inTemporalPosition := [.gregorian abbyGregorian, abbyUnix] }

theorem abbyFull_consistent : abbyFull.consistent exampleEnv 480 := by decide

/-- A wrong `inXSDDate` (the next day) is detected. -/
theorem abbyFull_wrong_date :
    ¬ ({ abbyFull with inXSDDate := ["2001-05-24+08:00"] } : InstantDescFull).consistent exampleEnv 480 := by
  decide

/-- 4.2.38 (deprecated `inXSDDateTime`): without a time zone the position depends on the implicit
time zone (parameter): consistent at +08:00, not at UTC. -/
theorem inXSDDateTime_implicit_tz :
    ({ inXSDDateTime := ["2001-05-23T08:20:00"], inTemporalPosition := [abbyUnix] } : InstantDescFull).consistent exampleEnv 480 ∧
    ¬ ({ inXSDDateTime := ["2001-05-23T08:20:00"], inTemporalPosition := [abbyUnix] } : InstantDescFull).consistent exampleEnv 0 := by
  decide

/-! ## 3.4 with `hasXSDDuration` -/

/-- 3.4 "1 day 2 hours, or 26 hours, or 1560 minutes": the `xsd:duration` forms `P1DT2H`, `PT26H`,
`PT1560M` agree with each other and with the descriptions. -/
theorem ex34_xsd_durations :
    durationsAgreeFull ["P1DT2H", "PT26H", "PT1560M"] [{ days := some 1, hours := some 2 }]
      [⟨26, .hour⟩, ⟨1560, .minute⟩] := by
  unfold durationsAgreeFull; decide

/-- "2 days, 48 hours" agree; `P2D` and `PT47H` do not. -/
theorem ex34_xsd_two_days :
    durationsAgreeFull ["P2D", "PT48H"] [] [⟨2, .day⟩] ∧ ¬ durationsAgreeFull ["P2D", "PT47H"] [] [] := by
  unfold durationsAgreeFull; decide

end Xsd
end Owl2Verify.SemWeb.Full.OwlTime
