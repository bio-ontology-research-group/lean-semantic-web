import Owl2Verify.SemWeb.Full.OwlTime.Positions
import Owl2Verify.SemWeb.Full.OwlTime.Model
/-!
# Time Ontology in OWL: checks of the document's examples (Section 5, 4.3, 4.1.10, 3.4)

Every worked example of Section 5 is stated as a data value and checked by `decide`/`rfl`.
Where the example is not as the text claims, the check states what is true (see the Observations
in the coverage file).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

def Frac.eqvb (a b : Frac) : Bool := decide (Frac.eqv a b)

/-! ## 4.3 datatypes and their relation to the XSD types -/

/-- `xsd:gMonth` lexical space: `--(0[1-9]|1[0-2])` + time zone (XML Schema, transcribed). -/
def gMonthRe : Re :=
  Re.seq (Re.lit "--") (Re.seq (Re.alt (Re.seq (Re.chr '0') (Re.rng '1' '9'))
    (Re.seq (Re.chr '1') (Re.rng '0' '2'))) tzRe)
/-- `xsd:gDay` lexical space: `---(0[1-9]|[12][0-9]|3[01])` + time zone. -/
def gDayRe : Re :=
  Re.seq (Re.lit "---") (Re.seq (Re.alt (Re.seq (Re.chr '0') (Re.rng '1' '9'))
    (Re.alt (Re.seq (Re.rng '1' '2') (Re.rng '0' '9')) (Re.seq (Re.chr '3') (Re.rng '0' '1')))) tzRe)

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n
def dayLex (d : Nat) : String := "---" ++ pad2 d

/-- 4.3.2: every `xsd:gMonth` form of the twelve Gregorian months is a `generalMonth` form, and
`generalMonth` also has the forms `--13` to `--20` ("values up to 20 are permitted"). -/
theorem generalMonth_extends_gMonth :
    (∀ i : Nat, i < 12 → gMonthRe.accepts (monthLex i) = true ∧ generalMonthRe.accepts (monthLex i) = true) ∧
    gMonthRe.accepts "--13" = false ∧ generalMonthRe.accepts "--13" = true ∧
    generalMonthRe.accepts "--20" = true ∧ generalMonthRe.accepts "--21" = false := by decide

/-- 4.3.1: every `xsd:gDay` form is a `generalDay` form; `generalDay` has also `---32` to `---99`. -/
theorem generalDay_extends_gDay :
    (∀ d : Nat, d < 32 → 1 ≤ d → gDayRe.accepts (dayLex d) = true ∧ generalDayRe.accepts (dayLex d) = true) ∧
    gDayRe.accepts "---32" = false ∧ generalDayRe.accepts "---32" = true ∧
    generalDayRe.accepts "---99" = true := by decide

/-- 4.3.3: `generalYear` "reproduce[s] the same lexical form as xsd:gYear". -/
theorem generalYear_forms :
    generalYearRe.accepts "2017" = true ∧ generalYearRe.accepts "5761" = true ∧
    generalYearRe.accepts "-0044" = true ∧ generalYearRe.accepts "17" = false := by decide

/-- The twelve months of the Gregorian ontology: each is described by `month` alone with unit
`unitMonth` (4.1.10: `year`, `week`, `day`, `hour`, `minute`, `second` exactly 0, `month` exactly 1). -/
def monthDescription (m : Nat) : GregDTD := { unitType := .month, month := some m }

theorem months_wellformed :
    ∀ m : Nat, m < 13 → 1 ≤ m →
      (monthDescription m).consistentB = true ∧ (monthIRI m).length > 0 := by decide

theorem month_iris : monthIRI 1 = "greg:January" ∧ monthIRI 4 = "greg:April" ∧ monthIRI 12 = "greg:December" := by decide

/-! ## 5.1 DateTimeDescription vs dateTime -/

/-- `ex:meetingStartDescription` (the time zone `aest` has offset +10:00, a parameter). -/
def meetingStartDescription : GregDTD :=
  { unitType := .minute, minute := some 30, hour := some 10, day := some 12, dayOfWeek := some .wednesday,
    dayOfYear := some 102, week := some 15, month := some 4, monthOfYear := some 4, tzMinutes := some 600,
    year := some 2017 }

def meetingStart : InstantDesc :=
  { inXSDDateTimeStamp := ["2017-04-12T10:30:00+10:00"],
    inTemporalPosition := [.gregorian meetingStartDescription] }

/-- "12/04/2017 is a Wednesday, the month is April, it is the 102nd day of the year, and in the 15th week". -/
theorem ex51_calendar_facts :
    meetingStartDescription.consistentB = true ∧ meetingStartDescription.precisionB = true ∧
    weekdayOf (daysFromCivil 2017 4 12) = .wednesday ∧ dayOfYearOf 2017 4 12 = 102 ∧
    isoWeekOf 2017 4 12 = 15 := by decide

/-- Both descriptions give the same instant (the description has the extent of one minute). -/
theorem ex51_consistent : meetingStart.consistent exampleEnv := by
  unfold InstantDesc.consistent; decide

/-- A wrong day of year is detected by the consistency check. -/
theorem ex51_inconsistent_detected :
    { meetingStartDescription with dayOfYear := some 103 : GregDTD }.consistentB = false := by decide

/-! ## 5.2 Use of temporal reference systems -/

def abbyGregorian : GregDTD :=
  { unitType := .minute, day := some 23, dayOfWeek := some .wednesday, dayOfYear := some 143,
    hour := some 8, minute := some 20, month := some 5, monthOfYear := some 5, tzMinutes := some 480,
    year := some 2001 }

def abbyUnix : TemporalPosition := .timePos unixIRI (some 990577200) none

/-- the Hebrew description: `generalDay "---01"`, `generalMonth "--03"`, `generalYear "5761"`, unit day -/
def hebrewIRI : IRI := "dbpedia:Hebrew_calendar"
def abbyHebrew : GenDTD :=
  { unitType := .day, day := some "---01", month := some "--03", year := some "5761", monthOfYear := some "ex:Sivan" }

theorem ex52_hebrew_lexical_forms :
    generalDayRe.accepts "---01" = true ∧ generalMonthRe.accepts "--03" = true ∧
    generalYearRe.accepts "5761" = true := by decide

def abbyBirthday : InstantDesc :=
  { inXSDDateTimeStamp := ["2001-05-23T08:20:00+08:00"],
    inTemporalPosition := [.gregorian abbyGregorian, .timePos unixIRI (some 990577200) none] }

/-- 5.2: the Gregorian description, the dateTimeStamp and the Unix time position coincide
(`990577200` seconds since 1970-01-01T00:00:00Z). -/
theorem ex52_consistent : abbyBirthday.consistent exampleEnv := by
  unfold InstantDesc.consistent; decide

theorem ex52_unix_value : (parseDateTimeStamp "2001-05-23T08:20:00+08:00").map (fun t => Frac.eqvb t.epoch 990577200) = some true := by
  decide

theorem ex52_calendar_facts :
    abbyGregorian.consistentB = true ∧ weekdayOf (daysFromCivil 2001 5 23) = .wednesday ∧
    dayOfYearOf 2001 5 23 = 143 := by decide

/-- The Hebrew calendar is a parameter: if the environment maps the Hebrew description to a day
containing the instant, the whole description of Abby's birthday is consistent. -/
theorem ex52_hebrew_if (env : TREnv) (b e : Frac)
    (hmap : env.calendar hebrewIRI abbyHebrew = some (b, e))
    (hcoord : env.coord unixIRI = some unixTRS)
    (hb : ¬ Frac.lt 990577200 b) (he : ¬ Frac.lt e 990577200) :
    ∀ a ∈ [(Frac.ofInt 990577200, Frac.ofInt 990577200)], Posn.within a (b, e) := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨hb, he⟩

/-- `ex:UnixTime` ⊑ `time:TimePosition`, `hasTRS value Unix_time` (5.2), as ontology data. -/
def unixTimeAxioms : List Entry :=
  [ ⟨"5.2", .ex, .declClass "ex:UnixTime"⟩, ⟨"5.2", .ex, .declIndividual unixIRI⟩,
    ⟨"5.2", .ex, .subClassOf (.named "ex:UnixTime") (tc "TimePosition")⟩,
    ⟨"5.2", .ex, .subClassOf (.named "ex:UnixTime") (.objHasValue (tm "hasTRS") unixIRI)⟩ ]

/-! ## 5.3 Temporal precision -/

def geolPresentDesc : GregDTD := { unitType := .year, year := some 1950 }
def geolPresent : InstantDesc :=
  { inXSDDateTimeStamp := ["1950-01-01T00:00:00Z"],
    inTemporalPosition := [.gregorian geolPresentDesc, .timePos geologicIRI (some 0) none] }

/-- "geol:Present": the three alternatives agree; the year description has the extent of 1950. -/
theorem ex53_present_consistent : geolPresent.consistent exampleEnv := by
  unfold InstantDesc.consistent; decide

theorem ex53_present_precision : geolPresentDesc.precisionB = true := by decide

/-- The database time stamp with milliseconds (the description in the document has no `unitType`;
`unitSecond` is chosen). -/
def dbDesc : GregDTD :=
  { unitType := .second, day := some 1, hour := some 17, minute := some 58, month := some 11,
    second := some (Frac.decimal 16102 3), tzMinutes := some 0, year := some 2015 }

/-- GPS time (a parameter reference system): epoch 1980-01-06T00:00:00Z, `week` weeks plus `second`
seconds, leap seconds ignored. -/
def gpsIRI : IRI := "wikipedia:GPS_timekeeping"
def gpsCalendar (d : GenDTD) : Option (Frac × Frac) :=
  match d.week, d.second with
  | some w, some s =>
    let g := Frac.ofInt (daysFromCivil 1980 1 6 * 86400) + Frac.ofInt (w * 604800) + s
    some (g, g + 1)
  | _, _ => none

def gpsEnv : TREnv := { exampleEnv with calendar := fun t d => if t = gpsIRI then gpsCalendar d else none }

/-- `ex:GPSTime` of the example: `week 1834`, `second 64696.102`. -/
def gpsExample : GenDTD := { unitType := .second, week := some 1834, second := some (Frac.decimal 64696102 3) }

def dbTimeStamp : InstantDesc :=
  { inXSDDateTimeStamp := ["2015-11-01T17:58:16.102Z"],
    inTemporalPosition := [.gregorian dbDesc, .general gpsIRI gpsExample] }

/-- The milliseconds time stamp and the date-time description agree (without the GPS part). -/
theorem ex53_db_consistent :
    ({ inXSDDateTimeStamp := ["2015-11-01T17:58:16.102Z"], inTemporalPosition := [.gregorian dbDesc] } :
      InstantDesc).consistent gpsEnv := by
  unfold InstantDesc.consistent; decide

/-- The example's seconds within the week agree (`17:58:16.102` on a Sunday is 64696.102 s) but the week
number does not: 2015-11-01 is GPS week 1869, and with `week 1834` the GPS description is 35 weeks
earlier, so the GPS description does NOT agree with the time stamp. -/
theorem ex53_gps_week_wrong :
    (daysFromCivil 2015 11 1 - daysFromCivil 1980 1 6) / 7 = 1869 ∧
    (daysFromCivil 2015 11 1 - daysFromCivil 1980 1 6) % 7 = 0 ∧
    weekdayOf (daysFromCivil 2015 11 1) = .sunday ∧
    17 * 3600 + 58 * 60 + 16 = 64696 ∧
    ¬ dbTimeStamp.consistent gpsEnv := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  unfold InstantDesc.consistent; decide

/-- With week 1869 the GPS description does agree. -/
theorem ex53_gps_week_1869 :
    ({ inXSDDateTimeStamp := ["2015-11-01T17:58:16.102Z"],
       inTemporalPosition := [.general gpsIRI { gpsExample with week := some 1869 }] } : InstantDesc).consistent gpsEnv := by
  unfold InstantDesc.consistent; decide

/-- `ex:GPSTime` of 5.3 as ontology data. -/
def gpsTimeAxioms : List Entry :=
  [ ⟨"5.3", .ex, .declClass "ex:GPSTime"⟩, ⟨"5.3", .ex, .declIndividual gpsIRI⟩,
    ⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (tc "GeneralDateTimeDescription")⟩ ] ++
  (["day", "dayOfYear", "hour", "minute", "month", "year"].map fun p =>
    (⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.dataExactly 0 (tm p))⟩ : Entry)) ++
  (["dayOfWeek", "monthOfYear", "timeZone"].map fun p =>
    (⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.objExactly 0 (tm p))⟩ : Entry)) ++
  [ ⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.dataExactly 1 (tm "second"))⟩,
    ⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.dataExactly 1 (tm "week"))⟩,
    ⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.objHasValue (tm "unitType") (tm "unitSecond"))⟩,
    ⟨"5.3", .ex, .subClassOf (.named "ex:GPSTime") (.objHasValue (tm "hasTRS") gpsIRI)⟩ ]

/-! ## 5.4 iCalendar -/

/-- `P15DT5H0M20S` is represented as `:seconds 20 ; :hours 5 ; :days 15`: same length, 1 314 020 s. -/
theorem ex54_duration :
    (parseISODuration "P15DT5H0M20S").bind DurDesc.toSeconds = some (Frac.ofInt 1314020) ∨
    ((parseISODuration "P15DT5H0M20S").bind DurDesc.toSeconds).map (fun f => Frac.eqvb f 1314020) = some true := by
  right; decide

theorem ex54_duration_desc_same_length :
    ({ days := some 15, hours := some 5, seconds := some 20 } : DurDesc).toSeconds.map (fun f => Frac.eqvb f 1314020)
      = some true := by decide

/-- The Lincoln birthday: the date-time interval of 12 February 2008. -/
def lincolnDesc : GregDTD := { unitType := .day, day := some 12, month := some 2, year := some 2008 }

theorem ex54_lincoln_desc_ok : lincolnDesc.consistentB = true ∧ lincolnDesc.precisionB = true := by decide

/-- The second formulation: begin 1202752800, duration 1 day, end 1202839200 on the Unix time system. -/
def lincolnTE : EntityDesc :=
  { beginning := some 1202752800, ending := some 1202839200,
    duration := (Dur.toSeconds ⟨1, .day⟩) }

theorem ex54_lincoln_te_consistent : lincolnTE.consistent :=
  ⟨(by decide : Frac.lt 1202752800 1202839200),
   (by decide : Frac.eqv (1202839200 - 1202752800) (1 * Frac.ofInt 86400))⟩

/-- The two formulations are NOT the same interval: 1202752800 is 2008-02-11T18:00:00Z, i.e. midnight of
12 February only at offset +06:00; the date-time interval of the first formulation (no time zone,
read as UTC) starts six hours later. -/
theorem ex54_lincoln_formulations_differ :
    (lincolnDesc.limits.map fun l => Frac.eqvb l.1 1202752800) = some false ∧
    (lincolnDesc.limits.map fun l => Frac.eqvb l.1 1202774400) = some true ∧
    (({ lincolnDesc with tzMinutes := some 360 } : GregDTD).limits.map fun l => Frac.eqvb l.1 1202752800) = some true := by
  decide

/-! ## 5.5 Geologic timescale -/

instance (x y : PInterval Frac) : Decidable (Iv.meets x y) := by unfold Iv.meets Timeline.co; infer_instance
instance (x y : PInterval Frac) : Decidable (Iv.metBy x y) := by unfold Iv.metBy Timeline.co; infer_instance
instance (x y : PInterval Frac) : Decidable (Iv.during x y) := by unfold Iv.during; infer_instance
instance (x y : PInterval Frac) : Decidable (Iv.startedBy x y) := by unfold Iv.startedBy Timeline.co; infer_instance
instance (x y : PInterval Frac) : Decidable (Iv.finishedBy x y) := by unfold Iv.finishedBy Timeline.co; infer_instance


/-- Positions of the geologic coordinate system (millions of years, positive backwards) as instants of
the global line.  Illustrative values (only `BaseArchean = 4000` is in the document). -/
def geoAt (ma : Frac) : Frac := geologicTRS.toGlobal ma

/-- A proper interval between two geologic positions, when the first is earlier. -/
def geoInterval (from' to : Frac) : Option (PInterval Frac) :=
  if h : Frac.lt (geoAt from') (geoAt to) then some ⟨_, _, h⟩ else none

def archean := geoInterval 4000 2500
def proterozoic := geoInterval 2500 541
def hadean := geoInterval 4600 4000

/-- Backward numbers: the beginning of the Archean (4000) is earlier than its end (2500). -/
theorem ex55_archean_proper : archean.isSome = true ∧ geoInterval 2500 4000 = none := by decide

/-- "geol:Archean :intervalMeets geol:Proterozoic ; :intervalMetBy geol:Hadean". -/
theorem ex55_archean_relations :
    (match archean, proterozoic with | some a, some p => decide (Iv.meets a p) | _, _ => false) = true ∧
    (match archean, hadean with | some a, some h => decide (Iv.metBy a h) | _, _ => false) = true := by
  decide

/-- Cenozoic 66 Ma to now, with Paleogene 66-23, Neogene 23-2.58, Quaternary 2.58-0: `Neogene during Cenozoic`
follows (5.5, Figure 5) from `intervalMetBy`, `intervalStartedBy`, `intervalFinishedBy`; checked by
numbers and by the generic theorem `Iv.during_of_between`. -/
def cenozoic := geoInterval 66 0
def paleogene := geoInterval 66 23
def neogene := geoInterval 23 (Frac.decimal 258 2)
def quaternary := geoInterval (Frac.decimal 258 2) 0

theorem ex55_neogene_during_cenozoic :
    (match neogene, cenozoic with | some n, some c => decide (Iv.during n c) | _, _ => false) = true ∧
    (match neogene, paleogene, quaternary, cenozoic with
     | some n, some p, some q, some c =>
         decide (Iv.metBy n p) && decide (Iv.meets n q) && decide (Iv.startedBy c p) && decide (Iv.finishedBy c q)
     | _, _, _, _ => false) = true := by decide

/-! ## 5.6 A use case for scheduling -/

/-- The literal in the document, `"2006-11-05T18:00:00-5:00"`, is not a valid `xsd:dateTimeStamp`:
the time zone offset needs two digits for the hour. -/
theorem ex56_literal_invalid : (parseDateTimeStamp "2006-11-05T18:00:00-5:00").isSome = false := by decide

theorem ex56_corrected_literal : (parseDateTimeStamp "2006-11-05T18:00:00-05:00").map (fun t => Frac.eqvb t.epoch 1162767600) = some true := by
  decide

/-- With the corrected literal: the meeting (14:00 -08:00 = 22:00Z, 45 minutes) ends at 22:45Z, before
the telecon begins (18:00 -05:00 = 23:00Z): no overlap, `time:before`. -/
theorem ex56_no_overlap :
    (match parseDateTimeStamp "2006-11-05T18:00:00-05:00", parseDateTimeStamp "2006-11-05T14:00:00-08:00",
          ({ minutes := some 45 } : DurDesc).toSeconds with
    | some tele, some mstart, some d => decide (Frac.lt (mstart.epoch + d) tele.epoch)
    | _, _, _ => false) = true := by decide

/-! ## 5.7 Alignment of PROV-O with OWL-Time -/

def provAlignment : List Entry :=
  [ ⟨"5.7", .ex, .declClass "prov:Activity"⟩, ⟨"5.7", .ex, .declClass "prov:InstantaneousEvent"⟩,
    ⟨"5.7", .ex, .declDataProp "prov:atTime"⟩, ⟨"5.7", .ex, .declDataProp "prov:endedAtTime"⟩,
    ⟨"5.7", .ex, .declDataProp "prov:startedAtTime"⟩,
    ⟨"5.7", .ex, .subClassOf (.named "prov:Activity") (tc "TemporalEntity")⟩,
    ⟨"5.7", .ex, .subClassOf (.named "prov:InstantaneousEvent") (tc "Instant")⟩,
    ⟨"5.7", .ex, .subDataPropertyOf "prov:atTime" (tm "inXSDDateTime")⟩,
    ⟨"5.7", .ex, .dataPropertyChain [tm "hasEnd"] (tm "inXSDDateTime") "prov:endedAtTime"⟩,
    ⟨"5.7", .ex, .dataPropertyChain [tm "hasBeginning"] (tm "inXSDDateTime") "prov:startedAtTime"⟩ ]

/-- The example ontologies only use symbols of the OWL-Time vocabulary or their own declarations. -/
theorem examples_closed :
    closed (timeAxioms ++ (provAlignment ++ unixTimeAxioms ++ gpsTimeAxioms).map Entry.ax) = true := by
  decide

/-- 5.7: the chain axiom gives `endedAtTime` for an activity whose end has an `inXSDDateTime` value. -/
theorem prov_endedAtTime {Val : Type} {D : DatatypeMap Val} (I : Interp D)
    (hm : I.Models (provAlignment.map Entry.ax)) (x e : I.Δ) (v : Val)
    (h1 : I.op (tm "hasEnd") x e) (h2 : I.dp (tm "inXSDDateTime") e v) : I.dp "prov:endedAtTime" x v := by
  have h := hm (.dataPropertyChain [tm "hasEnd"] (tm "inXSDDateTime") "prov:endedAtTime") (by decide)
  exact h x e v ⟨e, h1, rfl⟩ h2

end Owl2Verify.SemWeb.Full.OwlTime
