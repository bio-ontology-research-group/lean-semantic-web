import Owl2Verify.SemWeb.Full.OwlTime.Completion
/-!
# Time Ontology in OWL: descriptions in a named time zone

3.3: "a :GeneralDateTimeDescription or :DateTimeDescription has a duration corresponding to the
value of its :unitType".  For a day in a named time zone with daylight saving this duration is
23 or 25 hours, which depends on the time-zone database (the IANA database, another document):
`ZoneDb.toUtc` is the argument that maps a local civil time of a zone to the UTC instant.
`GregDTD.limitsIn` gives the limits of a description in a zone; the limits of a description at a
fixed offset (`GregDTD.limits`) are the special case of a zone with constant offset.
-/
namespace Owl2Verify.SemWeb.Full.OwlTime

/-- The time-zone database: the UTC instant (seconds since 1970-01-01T00:00:00Z) at which the
named zone shows the given local civil time, counted in seconds since 1970-01-01T00:00:00 local
time. -/
structure ZoneDb where
  toUtc : String → Frac → Option Frac

namespace GregDTD

/-- Start of the element on the local civil time line of the zone (offset ignored). -/
def localStart (d : GregDTD) : Option Frac := ({ d with tzMinutes := some 0 } : GregDTD).start

/-- End of the element on the local civil time line: the calendar extent of its unit. -/
def localEnd (d : GregDTD) : Option Frac :=
  match d.localStart, d.extentSeconds with
  | some b, some e => some (b + e)
  | _, _ => none

/-- The limits on the global line of a description whose local civil times are those of the
zone `zone`. -/
def limitsIn (Z : ZoneDb) (zone : String) (d : GregDTD) : Option (Frac × Frac) :=
  match d.localStart, d.localEnd with
  | some b, some e =>
    match Z.toUtc zone b, Z.toUtc zone e with
    | some b', some e' => some (b', e')
    | _, _ => none
  | _, _ => none

end GregDTD

/-- A zone with a constant offset (minutes east of UTC). -/
def fixedZone (off : Int) : ZoneDb := ⟨fun _ t => some (t - Frac.ofInt (off * 60))⟩

/-- A zone that moves its clocks forward by an hour at 02:00 local time on 2017-03-12 (clock
offset 5 hours west before, 4 hours west after): local times 02:00-03:00 do not occur. -/
def springForward : ZoneDb :=
  ⟨fun _ t => some (if Frac.lt t (Frac.ofInt (daysFromCivil 2017 3 12 * 86400 + 7200))
    then t + Frac.ofInt 18000 else t + Frac.ofInt 14400)⟩

/-- The day 2017-03-12 in that zone lasts 23 hours; the next day, 24 hours; at a fixed offset the
limits are those of `limits` with that offset; and the day beginning at midnight of 8 May in
Central Europe (offset +02:00) has the limits of Note 4.1.2. -/
theorem zone_day_lengths :
    ((dayDescription 2017 3 12 0).limitsIn springForward "Z").map (fun (b, e) => Frac.eqvb (e - b) 82800) = some true ∧
    ((dayDescription 2017 3 13 0).limitsIn springForward "Z").map (fun (b, e) => Frac.eqvb (e - b) 86400) = some true ∧
    ((dayDescription 2017 5 8 0).limitsIn (fixedZone 120) "Z").map (fun (b, e) =>
        Frac.eqvb b (Frac.ofInt (daysFromCivil 2017 5 8 * 86400 - 7200)) && Frac.eqvb (e - b) 86400) = some true ∧
    ((dayDescription 2017 5 8 120).limits.map (fun (b, e) =>
        Frac.eqvb b (Frac.ofInt (daysFromCivil 2017 5 8 * 86400 - 7200)) && Frac.eqvb (e - b) 86400)) = some true := by
  decide

end Owl2Verify.SemWeb.Full.OwlTime
