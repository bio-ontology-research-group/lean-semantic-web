import Owl2Verify.SemWeb.Full.OwlTime.Calendar
/-!
# Time Ontology in OWL: temporal reference systems, temporal positions, instants, entities

Sections 3.2, 3.3, 4.1.6, 4.1.14 to 4.1.18, 4.2.13, 4.2.14, 4.2.18, 4.2.20, 4.2.36 to 4.2.41,
4.2.47, 4.2.49.

`time:TRS` is a stub class, "the definition of which is beyond the scope of this ontology"; the
Note of 4.1.18 names three kinds (calendar + clock, temporal coordinate system, ordinal system).
Here a reference system is a PARAMETER of the interpretation of positions: an environment `TREnv`
gives, for the IRI of a reference system, how its positions map to the global time line (seconds since
1970-01-01T00:00:00Z, the line `Frac` of the model).  The Gregorian calendar-clock and Unix time are
instantiated; the Hebrew calendar and GPS time (Section 5) are parameters (hypotheses in the
examples).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

/-- 4.1.18 Note: the three kinds of temporal reference system of ISO 19108. -/
inductive TRSKind | calendarClock | coordinate | ordinal
deriving DecidableEq, Repr

/-- A temporal coordinate system: origin, direction and scale (4.1.18, "a temporal coordinate reference
system (with an origin, direction, and scale)"). -/
structure CoordTRS where
  /-- position of coordinate 0 on the global line, in seconds since 1970-01-01T00:00:00Z -/
  origin : Frac
  /-- `true`: coordinates grow with time; `false`: "positive backwards" (5.3) -/
  forward : Bool
  /-- length of one coordinate unit in seconds -/
  unitSeconds : Frac

def CoordTRS.toGlobal (c : CoordTRS) (x : Frac) : Frac :=
  c.origin + (if c.forward then x else -x) * c.unitSeconds

/-- An ordinal temporal reference system: an ordered sequence of named intervals (earliest first). -/
structure OrdinalTRS where
  order : List String

/-- Rank of a nominal position in an ordinal reference system. -/
def OrdinalTRS.rank (o : OrdinalTRS) (name : String) : Option Nat :=
  let rec go : List String → Nat → Option Nat
    | [], _ => none
    | n :: ns, i => if n = name then some i else go ns (i + 1)
  go o.order 0

/-- `time:GeneralDateTimeDescription` (4.1.6) with any reference system: the ranges of `year`, `month`,
`day` are unspecified (4.2.3, 4.2.44, 4.2.57), so they are carried as lexical strings (of the
`generalYear`, `generalMonth`, `generalDay` datatypes in the Hebrew example). -/
structure GenDTD where
  unitType : TUnit
  year : Option String := none
  month : Option String := none
  day : Option String := none
  hour : Option Nat := none
  minute : Option Nat := none
  second : Option Frac := none
  week : Option Nat := none
  dayOfYear : Option Nat := none
  dayOfWeek : Option IRI := none
  monthOfYear : Option IRI := none
  timeZone : Option IRI := none

/-- The environment that gives meaning to reference systems (all parameters). -/
structure TREnv where
  coord : IRI → Option CoordTRS
  ordinal : IRI → Option OrdinalTRS
  /-- calendar-clock systems other than the Gregorian one: the limits of a description on the global line -/
  calendar : IRI → GenDTD → Option (Frac × Frac)

/-- `time:TemporalPosition` (4.1.14): each has exactly one `time:hasTRS`. -/
inductive TemporalPosition
  /-- `time:DateTimeDescription`: the reference system is fixed (4.1.1) -/
  | gregorian (d : GregDTD)
  /-- `time:GeneralDateTimeDescription` with an explicit `hasTRS` -/
  | general (trs : IRI) (d : GenDTD)
  /-- `time:TimePosition` (4.1.16): `numericPosition` and/or `nominalPosition` -/
  | timePos (trs : IRI) (numeric : Option Frac) (nominal : Option String)

/-- `time:hasTRS` -/
def TemporalPosition.trs : TemporalPosition → IRI
  | .gregorian _ => gregorianTRS
  | .general t _ => t
  | .timePos t _ _ => t

/-- 4.1.16: "One of these is expected to be present" (the axiom is the union of the two
`exactly 1` restrictions). -/
def TemporalPosition.wellFormed : TemporalPosition → Bool
  | .timePos _ n m => n.isSome || m.isSome
  | _ => true

/-- Limits (beginning, end) of the extent of a position on the global time line, when the reference
system maps positions to the line.  A description has the extent of its unit (3.3: "even a time
position has a finite extent, corresponding to the precision or temporal unit used"); a numeric
position of a coordinate system has no extent. -/
def TemporalPosition.resolve (env : TREnv) : TemporalPosition → Option (Frac × Frac)
  | .gregorian d => d.limits
  | .general t d => env.calendar t d
  | .timePos t (some n) _ => (env.coord t).map fun c => (c.toGlobal n, c.toGlobal n)
  | .timePos _ none _ => none

/-- Nominal positions of an ordinal reference system resolve to a rank, not to a number. -/
def TemporalPosition.rank (env : TREnv) : TemporalPosition → Option Nat
  | .timePos t _ (some nm) => (env.ordinal t).bind fun o => o.rank nm
  | _ => none

/-- The description of an instant (4.1.8): the alternative ways to give its position, each of
`inXSDDate...`, `inDateTime`, `inTimePosition` (the last two are sub-properties of
`inTemporalPosition`). -/
structure InstantDesc where
  inXSDDateTimeStamp : List String := []
  inTemporalPosition : List TemporalPosition := []

/-- The limits on the global line given by all descriptions of the instant (an `xsd:dateTimeStamp` is
an exact position). -/
def InstantDesc.values (env : TREnv) (i : InstantDesc) : List (Frac × Frac) :=
  i.inXSDDateTimeStamp.filterMap (fun s => (parseDateTimeStamp s).map fun t => (t.epoch, t.epoch)) ++
  i.inTemporalPosition.filterMap (TemporalPosition.resolve env)

/-- `a` lies within `b`: the extent of a position of finer precision lies within the extent of a
coarser one. -/
def Posn.within (a b : Frac × Frac) : Prop := ¬ Frac.lt a.1 b.1 ∧ ¬ Frac.lt b.2 a.2

instance (a b : Frac × Frac) : Decidable (Posn.within a b) := by unfold Posn.within; infer_instance

/-- 5.2: the alternative descriptions of one instant "illustrate the use of different temporal
reference systems for the same absolute time": every description resolves (a lexical form that does
not parse, or a system without a mapping, is a failure), and of any two descriptions the one of finer
precision lies within the other. -/
def InstantDesc.consistent (env : TREnv) (i : InstantDesc) : Prop :=
  (i.values env).length = i.inXSDDateTimeStamp.length + i.inTemporalPosition.length ∧
  ∀ a ∈ i.values env, ∀ b ∈ i.values env, Posn.within a b ∨ Posn.within b a

/-- The `TREnv` with the Unix time system (4.1.16 example, 5.2) and no other system. -/
def unixIRI : IRI := "dbpedia:Unix_time"
def unixTRS : CoordTRS := ⟨0, true, 1⟩
def geologicIRI : IRI := "ogc:ChronometricGeologicTime"
/-- 5.3: "the TRS is ... ChronometricGeologicTime which has units of millions of years, starting from the
present, positive backwards"; the present is conventionally 1950 (radiocarbon); a year is taken as
365.25 days (an assumption: the document does not fix the length of the year). -/
def geologicTRS : CoordTRS :=
  ⟨Frac.ofInt (daysFromCivil 1950 1 1 * 86400), false, Frac.ofInt (31557600 * 1000000)⟩

def exampleEnv : TREnv where
  coord := fun t => if t = unixIRI then some unixTRS else if t = geologicIRI then some geologicTRS else none
  ordinal := fun _ => none
  calendar := fun _ _ => none

/-- A temporal entity described by beginning, end and duration (4.1.13, 4.2.7, 4.2.9, 4.2.11):
positions on the global line. -/
structure EntityDesc where
  beginning : Option Frac := none
  ending : Option Frac := none
  duration : Option Frac := none   -- length in seconds, when known

/-- 3.4: the extent of an entity "must all describe the same amount of time": beginning, end and
duration agree when all are given. -/
def EntityDesc.consistent (e : EntityDesc) : Prop :=
  (match e.beginning, e.ending with
   | some b, some f => b ≺ f
   | _, _ => True) ∧
  (match e.beginning, e.ending, e.duration with
   | some b, some f, some d => Frac.eqv (f - b) d
   | _, _, _ => True)

/-- 3.4: several descriptions of one duration agree.  Descriptions without a length in seconds
(months, years) are not comparable (4.1.5) and are skipped. -/
def durationsAgree (ds : List DurDesc) (us : List Dur) : Prop :=
  ∀ a ∈ ds.filterMap DurDesc.toSeconds ++ us.filterMap Dur.toSeconds,
  ∀ b ∈ ds.filterMap DurDesc.toSeconds ++ us.filterMap Dur.toSeconds, Frac.eqv a b

end Owl2Verify.SemWeb.Full.OwlTime
