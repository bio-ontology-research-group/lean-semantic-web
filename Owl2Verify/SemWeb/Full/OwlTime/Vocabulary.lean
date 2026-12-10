import Owl2Verify.SemWeb.Full.OwlTime.Syntax
/-!
# Time Ontology in OWL: Section 4 (classes, properties, datatypes, individuals) as data

Every class (4.1), property (4.2), datatype (4.3) and individual (4.4) with every axiom the
document gives, plus the axioms that only the ontology file `time.ttl` contains, plus the months
of the Gregorian ontology and the worked-example ontologies of Section 5.  Each entry carries its
section number and its provenance (`Source`).
-/
namespace Owl2Verify.SemWeb.Full.OwlTime

open Axiom ClassExpr

def tm (s : String) : IRI := "time:" ++ s
def gr (s : String) : IRI := "greg:" ++ s
def xs (s : String) : IRI := "xsd:" ++ s
/-- The Gregorian calendar as a temporal reference system,
`<http://www.opengis.net/def/uom/ISO-8601/0/Gregorian>`. -/
def gregorianTRS : IRI := "trs:ISO-8601-Gregorian"
def tc (s : String) : ClassExpr := .named (tm s)
def ent (sec : String) (src : Source) (ax : Axiom) : Entry := ⟨sec, src, ax⟩
def decimalLit (s : String) : Lit := ⟨s, xs "decimal"⟩
def nnLit (s : String) : Lit := ⟨s, xs "nonNegativeInteger"⟩

/-! ## 4.1 Classes -/

/-- The eighteen classes listed at the head of Section 4.1. -/
def classNames : List String :=
  ["DateTimeDescription", "DateTimeInterval", "DayOfWeek", "Duration", "DurationDescription",
   "GeneralDateTimeDescription", "GeneralDurationDescription", "Instant", "Interval",
   "MonthOfYear", "ProperInterval", "TemporalDuration", "TemporalEntity", "TemporalPosition",
   "TemporalUnit", "TimePosition", "TimeZone", "TRS"]

def classDecls : List Entry := classNames.map fun c => ent "4.1" .both (declClass (tm c))

/-- Properties of `GeneralDateTimeDescription` with `max 1` (4.1.6); `timeZone` first as in the text. -/
def gdtdMax1Obj : List String := ["timeZone", "dayOfWeek", "monthOfYear"]
def gdtdMax1Data : List String := ["year", "month", "day", "hour", "minute", "second", "week", "dayOfYear"]
def gddMax1 : List String := ["years", "months", "weeks", "days", "hours", "minutes", "seconds"]

/-- 4.1.1 to 4.1.18: subclass axioms, restrictions, unions, disjointness. -/
def classAxioms : List Entry :=
  -- 4.1.1 Date-time description
  [ ent "4.1.1" .both (subClassOf (tc "DateTimeDescription") (tc "GeneralDateTimeDescription")),
    ent "4.1.1" .both (subClassOf (tc "DateTimeDescription") (objHasValue (tm "hasTRS") gregorianTRS)),
    ent "4.1.1" .both (subClassOf (tc "DateTimeDescription") (dataAllValuesFrom (tm "year") (xs "gYear"))),
    ent "4.1.1" .both (subClassOf (tc "DateTimeDescription") (dataAllValuesFrom (tm "month") (xs "gMonth"))),
    ent "4.1.1" .both (subClassOf (tc "DateTimeDescription") (dataAllValuesFrom (tm "day") (xs "gDay"))),
  -- 4.1.2 Date-time interval
    ent "4.1.2" .both (subClassOf (tc "DateTimeInterval") (tc "ProperInterval")),
  -- 4.1.3 Day of week  (ttl: also a subclass of owl:Thing)
    ent "4.1.3" .ttl (subClassOf (tc "DayOfWeek") thing),
  -- 4.1.4 Duration
    ent "4.1.4" .both (subClassOf (tc "Duration") (tc "TemporalDuration")),
    ent "4.1.4" .both (subClassOf (tc "Duration") (dataExactly 1 (tm "numericDuration"))),
    ent "4.1.4" .both (subClassOf (tc "Duration") (objExactly 1 (tm "unitType"))),
  -- 4.1.5 Duration description
    ent "4.1.5" .both (subClassOf (tc "DurationDescription") (tc "GeneralDurationDescription")),
    ent "4.1.5" .both (subClassOf (tc "DurationDescription") (objHasValue (tm "hasTRS") gregorianTRS)) ] ++
  (gddMax1.map fun p => ent "4.1.5" .both (subClassOf (tc "DurationDescription") (dataAllValuesFrom (tm p) (xs "decimal")))) ++
  -- 4.1.6 Generalized date-time description
  [ ent "4.1.6" .both (subClassOf (tc "GeneralDateTimeDescription") (tc "TemporalPosition")),
    ent "4.1.6" .both (subClassOf (tc "GeneralDateTimeDescription") (objMax 1 (tm "timeZone"))),
    ent "4.1.6" .both (subClassOf (tc "GeneralDateTimeDescription") (objExactly 1 (tm "unitType"))) ] ++
  ((gdtdMax1Data.map fun p => ent "4.1.6" .both (subClassOf (tc "GeneralDateTimeDescription") (dataMax 1 (tm p)))) ++
   (["dayOfWeek", "monthOfYear"].map fun p => ent "4.1.6" .both (subClassOf (tc "GeneralDateTimeDescription") (objMax 1 (tm p))))) ++
  -- 4.1.7 Generalized duration description
  [ ent "4.1.7" .both (subClassOf (tc "GeneralDurationDescription") (tc "TemporalDuration")),
    ent "4.1.7" .both (subClassOf (tc "GeneralDurationDescription") (objExactly 1 (tm "hasTRS"))) ] ++
  (gddMax1.map fun p => ent "4.1.7" .both (subClassOf (tc "GeneralDurationDescription") (dataMax 1 (tm p)))) ++
  -- 4.1.8, 4.1.9
  [ ent "4.1.8" .both (subClassOf (tc "Instant") (tc "TemporalEntity")),
    ent "4.1.9" .both (subClassOf (tc "Interval") (tc "TemporalEntity")),
  -- 4.1.10 Month of year
    ent "4.1.10" .both (subClassOf (tc "MonthOfYear") (tc "DateTimeDescription")) ] ++
  (["year", "week", "day", "hour", "minute", "second"].map fun p =>
    ent "4.1.10" .both (subClassOf (tc "MonthOfYear") (dataExactly 0 (tm p)))) ++
  [ ent "4.1.10" .both (subClassOf (tc "MonthOfYear") (dataExactly 1 (tm "month"))),
    ent "4.1.10" .both (subClassOf (tc "MonthOfYear") (objHasValue (tm "unitType") (tm "unitMonth"))),
  -- 4.1.11 Proper interval
    ent "4.1.11" .both (subClassOf (tc "ProperInterval") (tc "Interval")),
    ent "4.1.11" .both (disjointClasses (tc "ProperInterval") (tc "Instant")),
  -- 4.1.13 Temporal entity: union of Instant and Interval (ttl: also a subclass of owl:Thing)
    ent "4.1.13" .both (equivalentClasses (tc "TemporalEntity") (unionOf (tc "Instant") (tc "Interval"))),
    ent "4.1.13" .ttl (subClassOf (tc "TemporalEntity") thing),
  -- 4.1.14 Temporal position
    ent "4.1.14" .both (subClassOf (tc "TemporalPosition") (objExactly 1 (tm "hasTRS"))),
  -- 4.1.15 Temporal unit
    ent "4.1.15" .both (subClassOf (tc "TemporalUnit") (tc "TemporalDuration")),
  -- 4.1.16 Time position
    ent "4.1.16" .both (subClassOf (tc "TimePosition") (tc "TemporalPosition")),
    ent "4.1.16" .both (subClassOf (tc "TimePosition")
      (unionOf (dataExactly 1 (tm "numericPosition")) (dataExactly 1 (tm "nominalPosition")))) ]

/-- Deprecated classes that exist only in the ontology file (not in the document's Section 4):
`time:Year` and `time:January` (changelog C.2: ":Year deprecated", ":January deprecated"). -/
def deprecatedClassAxioms : List Entry :=
  [ ent "C.2" .ttl (declClass (tm "Year")), ent "C.2" .ttl (deprecated (tm "Year")),
    ent "C.2" .ttl (subClassOf (tc "Year") (tc "DurationDescription")) ] ++
  (["days", "hours", "minutes", "months", "seconds", "weeks"].map fun p =>
    ent "C.2" .ttl (subClassOf (tc "Year") (dataExactly 0 (tm p)))) ++
  [ ent "C.2" .ttl (subClassOf (tc "Year") (dataExactly 1 (tm "years"))),
    ent "C.2" .ttl (declClass (tm "January")), ent "C.2" .ttl (deprecated (tm "January")),
    ent "C.2" .ttl (subClassOf (tc "January") (tc "DateTimeDescription")),
    ent "C.2" .ttl (subClassOf (tc "January") (objHasValue (tm "unitType") (tm "unitMonth"))),
    -- the literal is a plain literal, hence of datatype xsd:string
    ent "C.2" .ttl (subClassOf (tc "January") (dataHasValue (tm "month") ⟨"--01", xs "string"⟩)) ]

/-! ## 4.2 Properties -/

inductive PKind | obj | data
deriving DecidableEq, Repr

/-- Range of a property in the specification table. -/
inductive PRange | none | cls (c : ClassExpr) | dt (d : IRI)
deriving DecidableEq, Repr

/-- A property specification of Section 4.2: section, local name, kind, domain, range. -/
structure PropSpec where
  sec : String
  name : String
  kind : PKind
  dom : Option ClassExpr
  rng : PRange

def ps (sec name : String) (k : PKind) (d : Option ClassExpr) (r : PRange) : PropSpec := ⟨sec, name, k, d, r⟩

private def TE := tc "TemporalEntity"
private def PI := tc "ProperInterval"
private def GDTD := tc "GeneralDateTimeDescription"
private def GDD := tc "GeneralDurationDescription"
private def inst := tc "Instant"

/-- The 58 property sections 4.2.1 to 4.2.58, in document order, with `Instance of`, `Domain`, `Range`. -/
def propSpecs : List PropSpec :=
  [ ps "4.2.1" "after" .obj (some TE) (.cls TE),
    ps "4.2.2" "before" .obj (some TE) (.cls TE),
    ps "4.2.3" "day" .data (some GDTD) .none,
    ps "4.2.4" "dayOfWeek" .obj (some GDTD) (.cls (tc "DayOfWeek")),
    ps "4.2.5" "dayOfYear" .data (some GDTD) (.dt (xs "nonNegativeInteger")),
    ps "4.2.6" "days" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.7" "hasBeginning" .obj (some TE) (.cls inst),
    ps "4.2.8" "hasDateTimeDescription" .obj (some (tc "DateTimeInterval")) (.cls GDTD),
    ps "4.2.9" "hasDuration" .obj none (.cls (tc "Duration")),
    ps "4.2.10" "hasDurationDescription" .obj none .none,
    ps "4.2.11" "hasEnd" .obj (some TE) (.cls inst),
    ps "4.2.12" "hasTemporalDuration" .obj (some TE) (.cls (tc "TemporalDuration")),
    ps "4.2.13" "hasTime" .obj none (.cls TE),
    ps "4.2.14" "hasTRS" .obj (some (unionOf (tc "TemporalPosition") GDD)) (.cls (tc "TRS")),
    ps "4.2.15" "hasXSDDuration" .data (some TE) (.dt (xs "duration")),
    ps "4.2.16" "hour" .data (some GDTD) (.dt (xs "nonNegativeInteger")),
    ps "4.2.17" "hours" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.18" "inDateTime" .obj (some inst) (.cls GDTD),
    ps "4.2.19" "inside" .obj (some (tc "Interval")) (.cls inst),
    ps "4.2.20" "inTemporalPosition" .obj (some inst) (.cls (tc "TemporalPosition")),
    ps "4.2.21" "intervalAfter" .obj (some PI) (.cls PI),
    ps "4.2.22" "intervalBefore" .obj (some PI) (.cls PI),
    ps "4.2.23" "intervalContains" .obj (some PI) (.cls PI),
    ps "4.2.24" "intervalDisjoint" .obj (some PI) (.cls PI),
    ps "4.2.25" "intervalDuring" .obj (some PI) (.cls PI),
    ps "4.2.26" "intervalEquals" .obj (some PI) (.cls PI),
    ps "4.2.27" "intervalFinishedBy" .obj (some PI) (.cls PI),
    ps "4.2.28" "intervalFinishes" .obj (some PI) (.cls PI),
    ps "4.2.29" "intervalIn" .obj (some PI) (.cls PI),
    ps "4.2.30" "intervalMeets" .obj (some PI) (.cls PI),
    ps "4.2.31" "intervalMetBy" .obj (some PI) (.cls PI),
    ps "4.2.32" "intervalOverlappedBy" .obj (some PI) (.cls PI),
    ps "4.2.33" "intervalOverlaps" .obj (some PI) (.cls PI),
    ps "4.2.34" "intervalStartedBy" .obj (some PI) (.cls PI),
    ps "4.2.35" "intervalStarts" .obj (some PI) (.cls PI),
    ps "4.2.36" "inTimePosition" .obj (some inst) (.cls (tc "TimePosition")),
    ps "4.2.37" "inXSDDate" .data (some inst) (.dt (xs "date")),
    ps "4.2.38" "inXSDDateTime" .data (some inst) (.dt (xs "dateTime")),
    ps "4.2.39" "inXSDDateTimeStamp" .data (some inst) (.dt (xs "dateTimeStamp")),
    ps "4.2.40" "inXSDgYear" .data (some inst) (.dt (xs "gYear")),
    ps "4.2.41" "inXSDgYearMonth" .data (some inst) (.dt (xs "gYearMonth")),
    ps "4.2.42" "minute" .data (some GDTD) (.dt (xs "nonNegativeInteger")),
    ps "4.2.43" "minutes" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.44" "month" .data (some GDTD) .none,
    ps "4.2.45" "monthOfYear" .obj (some GDTD) (.cls (tc "MonthOfYear")),
    ps "4.2.46" "months" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.47" "nominalPosition" .data (some (tc "TimePosition")) (.dt (xs "string")),
    ps "4.2.48" "numericDuration" .data (some (tc "Duration")) (.dt (xs "decimal")),
    ps "4.2.49" "numericPosition" .data (some (tc "TimePosition")) (.dt (xs "decimal")),
    ps "4.2.50" "second" .data (some GDTD) (.dt (xs "decimal")),
    ps "4.2.51" "seconds" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.52" "timeZone" .obj (some GDTD) (.cls (tc "TimeZone")),
    ps "4.2.53" "unitType" .obj (some (unionOf GDTD (tc "Duration"))) (.cls (tc "TemporalUnit")),
    ps "4.2.54" "week" .data (some GDTD) (.dt (xs "nonNegativeInteger")),
    ps "4.2.55" "weeks" .data (some GDD) (.dt (xs "decimal")),
    ps "4.2.56" "xsdDateTime" .data (some (tc "DateTimeInterval")) (.dt (xs "dateTime")),
    ps "4.2.57" "year" .data (some GDTD) .none,
    ps "4.2.58" "years" .data (some GDD) (.dt (xs "decimal")) ]

def PropSpec.entries (s : PropSpec) : List Entry :=
  let decl := match s.kind with
    | .obj => declObjProp (tm s.name)
    | .data => declDataProp (tm s.name)
  [ent s.sec .both decl] ++
  (match s.dom with
   | none => []
   | some d => [ent s.sec .both (match s.kind with
       | .obj => objPropDomain (tm s.name) d
       | .data => dataPropDomain (tm s.name) d)]) ++
  (match s.rng with
   | .none => []
   | .cls c => [ent s.sec .both (objPropRange (tm s.name) c)]
   | .dt d => [ent s.sec .both (dataPropRange (tm s.name) d)])

def propAxioms : List Entry := propSpecs.flatMap PropSpec.entries

/-- Relations between properties as stated in the bodies of 4.2.x ("Inverse of", "SubProperty of",
"Disjoint with", "Instance of owl:FunctionalProperty", deprecation). -/
def propRelations : List Entry :=
  [ ent "4.2.1" .both (inverseObjProps (tm "after") (tm "before")),
    ent "4.2.2" .both (inverseObjProps (tm "before") (tm "after")),
    ent "4.2.9" .both (subObjPropertyOf (tm "hasDuration") (tm "hasTemporalDuration")),
    ent "4.2.10" .both (subObjPropertyOf (tm "hasDurationDescription") (tm "hasTemporalDuration")),
    ent "4.2.14" .both (functionalObjProp (tm "hasTRS")),
    ent "4.2.18" .both (subObjPropertyOf (tm "inDateTime") (tm "inTemporalPosition")),
    ent "4.2.21" .both (subObjPropertyOf (tm "intervalAfter") (tm "after")),
    ent "4.2.21" .both (subObjPropertyOf (tm "intervalAfter") (tm "intervalDisjoint")),
    ent "4.2.21" .both (inverseObjProps (tm "intervalAfter") (tm "intervalBefore")),
    ent "4.2.22" .both (subObjPropertyOf (tm "intervalBefore") (tm "before")),
    ent "4.2.22" .both (subObjPropertyOf (tm "intervalBefore") (tm "intervalDisjoint")),
    ent "4.2.22" .both (inverseObjProps (tm "intervalBefore") (tm "intervalAfter")),
    ent "4.2.23" .both (inverseObjProps (tm "intervalContains") (tm "intervalDuring")),
    ent "4.2.25" .both (inverseObjProps (tm "intervalDuring") (tm "intervalContains")),
    ent "4.2.26" .both (disjointObjProps (tm "intervalEquals") (tm "intervalIn")),
    ent "4.2.27" .both (inverseObjProps (tm "intervalFinishedBy") (tm "intervalFinishes")),
    ent "4.2.28" .both (subObjPropertyOf (tm "intervalFinishes") (tm "intervalIn")),
    ent "4.2.28" .both (inverseObjProps (tm "intervalFinishes") (tm "intervalFinishedBy")),
    ent "4.2.29" .both (disjointObjProps (tm "intervalIn") (tm "intervalEquals")),
    ent "4.2.30" .both (inverseObjProps (tm "intervalMeets") (tm "intervalMetBy")),
    ent "4.2.31" .both (inverseObjProps (tm "intervalMetBy") (tm "intervalMeets")),
    ent "4.2.32" .both (inverseObjProps (tm "intervalOverlappedBy") (tm "intervalOverlaps")),
    ent "4.2.33" .both (inverseObjProps (tm "intervalOverlaps") (tm "intervalOverlappedBy")),
    ent "4.2.34" .both (inverseObjProps (tm "intervalStartedBy") (tm "intervalStarts")),
    ent "4.2.35" .both (subObjPropertyOf (tm "intervalStarts") (tm "intervalIn")),
    ent "4.2.35" .both (inverseObjProps (tm "intervalStarts") (tm "intervalStartedBy")),
    ent "4.2.36" .both (subObjPropertyOf (tm "inTimePosition") (tm "inTemporalPosition")),
    ent "4.2.38" .both (deprecated (tm "inXSDDateTime")),
    ent "4.2.56" .both (deprecated (tm "xsdDateTime")) ]

/-- Property axioms only in the ontology file, not in the body of Section 4.2:
`before` is transitive; `hasBeginning`, `hasEnd` are sub-properties of `hasTime`;
`intervalDuring` is a sub-property of `intervalIn` (the document says so only in 3.1: "In (the
union of During, Starts and Finishes)"); the range of `hasDurationDescription` is
`GeneralDurationDescription` (Section 4.2.10 says `DurationDescription`). -/
def propRelationsTtlOnly : List Entry :=
  [ ent "4.2.2" .ttl (transitiveObjProp (tm "before")),
    ent "4.2.7" .ttl (subObjPropertyOf (tm "hasBeginning") (tm "hasTime")),
    ent "4.2.11" .ttl (subObjPropertyOf (tm "hasEnd") (tm "hasTime")),
    ent "4.2.25" .ttl (subObjPropertyOf (tm "intervalDuring") (tm "intervalIn")),
    ent "4.2.10" .ttl (objPropRange (tm "hasDurationDescription") (tc "GeneralDurationDescription")) ]

/-- Section 4.2.10 gives the range `DurationDescription` (document only); Appendix A.2 and the
file give `GeneralDurationDescription`.  Appendix A.2 also gives the domain `TemporalEntity` of
`hasDuration` and `hasDurationDescription` (not in the bodies of 4.2.9, 4.2.10). -/
def propRelationsDocOnly : List Entry :=
  [ ent "4.2.10" .doc (objPropRange (tm "hasDurationDescription") (tc "DurationDescription")),
    ent "A.2" .doc (objPropRange (tm "hasDurationDescription") (tc "GeneralDurationDescription")),
    ent "A.2" .doc (objPropDomain (tm "hasDuration") (tc "TemporalEntity")),
    ent "A.2" .doc (objPropDomain (tm "hasDurationDescription") (tc "TemporalEntity")) ]

/-! ## 4.3 Datatypes -/

def datatypeAxioms : List Entry :=
  [ ent "4.3.1" .both (declDatatype (tm "generalDay")),
    ent "4.3.1" .both (datatypeDefinition (tm "generalDay") (xs "string") generalDayPattern),
    ent "4.3.2" .both (declDatatype (tm "generalMonth")),
    ent "4.3.2" .both (datatypeDefinition (tm "generalMonth") (xs "string") generalMonthPattern),
    ent "4.3.3" .both (declDatatype (tm "generalYear")),
    ent "4.3.3" .both (datatypeDefinition (tm "generalYear") (xs "string") generalYearPattern) ]

/-! ## 4.4 Individuals -/

def weekDays : List String :=
  ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
/-- The ten units of 4.1.15 (the document lists ten; the ontology file contains only the first seven). -/
def unitNames : List String :=
  ["unitSecond", "unitMinute", "unitHour", "unitDay", "unitWeek", "unitMonth", "unitYear",
   "unitDecade", "unitCentury", "unitMillenium"]
def monthNames : List String :=
  ["January", "February", "March", "April", "May", "June", "July", "August", "September",
   "October", "November", "December"]

def dayAssertions : List Entry := weekDays.flatMap fun d =>
  [ent "4.1.3" .both (declIndividual (tm d)), ent "4.1.3" .both (classAssertion (tc "DayOfWeek") (tm d))]

def unitAssertions : List Entry := unitNames.flatMap fun u =>
  let src := if u = "unitDecade" ∨ u = "unitCentury" ∨ u = "unitMillenium" then Source.doc else Source.both
  [ent "4.1.15" src (declIndividual (tm u)), ent "4.1.15" src (classAssertion (tc "TemporalUnit") (tm u))]

/-- Month `i+1` of the Gregorian ontology: `greg:M a time:MonthOfYear ; time:month "--MM"^^xsd:gMonth`. -/
def monthLex (i : Nat) : String := if i + 1 < 10 then "--0" ++ toString (i + 1) else "--" ++ toString (i + 1)

def monthAssertions : List Entry := (monthNames.zipIdx).flatMap fun (m, i) =>
  [ ent "4.1.10" .greg (declIndividual (gr m)),
    ent "4.1.10" .greg (classAssertion (tc "MonthOfYear") (gr m)),
    ent "4.1.10" .greg (dataPropAssertion (tm "month") (gr m) ⟨monthLex i, xs "gMonth"⟩) ]

/-- The Gregorian TRS named by the document as the value of `hasTRS` for `DateTimeDescription`. -/
def trsIndividual : List Entry :=
  [ ent "4.1.1" .both (declIndividual gregorianTRS), ent "4.1.1" .both (classAssertion (tc "TRS") gregorianTRS) ]

/-- ttl only: each of the seven classical units carries its length as an instance of the seven
duration-description properties, as `xsd:decimal` "0" or "1". -/
def unitLengthAssertions : List Entry :=
  ([("unitSecond", "seconds"), ("unitMinute", "minutes"), ("unitHour", "hours"), ("unitDay", "days"),
    ("unitWeek", "weeks"), ("unitMonth", "months"), ("unitYear", "years")]).flatMap fun (u, p) =>
    gddMax1.map fun q => ent "4.1.15" .ttl (dataPropAssertion (tm q) (tm u) (decimalLit (if q = p then "1" else "0")))

/-! ## The ontology -/

/-- The complete OWL-Time ontology: document and ontology file and Gregorian months. -/
def timeEntries : List Entry :=
  classDecls ++ classAxioms ++ deprecatedClassAxioms ++ propAxioms ++ propRelations ++ propRelationsTtlOnly ++ propRelationsDocOnly ++
  datatypeAxioms ++ trsIndividual ++ dayAssertions ++ unitAssertions ++ unitLengthAssertions ++ monthAssertions

def timeAxioms : List Axiom := timeEntries.map Entry.ax

/-- What the *document* states (sources `doc` and `both`, plus the greg months it describes in 4.1.10). -/
def docEntries : List Entry := timeEntries.filter fun e => e.src ≠ .ttl
def ttlEntries : List Entry := timeEntries.filter fun e => e.src ≠ .doc

/-! ## Integrity checks

Every entity used by an axiom must be declared with the right kind (object property, datatype
property, class, datatype, individual); the `xsd:` datatypes are built in. -/

inductive Sym | cls (c : IRI) | op (p : IRI) | dp (p : IRI) | dt (d : IRI) | ind (i : IRI)
deriving DecidableEq, Repr

def ClassExpr.syms : ClassExpr → List Sym
  | .named c => [.cls c]
  | .thing => []
  | .unionOf a b => a.syms ++ b.syms
  | .objAllValuesFrom p c => .op p :: c.syms
  | .dataAllValuesFrom p d => [.dp p, .dt d]
  | .objHasValue p i => [.op p, .ind i]
  | .dataHasValue p v => [.dp p, .dt v.dt]
  | .objExactly _ p => [.op p]
  | .objMax _ p => [.op p]
  | .dataExactly _ p => [.dp p]
  | .dataMax _ p => [.dp p]

/-- Symbols referred to by an axiom (declarations excluded). -/
def Axiom.syms : Axiom → List Sym
  | .declClass _ | .declObjProp _ | .declDataProp _ | .declDatatype _ | .declIndividual _ => []
  | .subClassOf c d | .equivalentClasses c d | .disjointClasses c d => c.syms ++ d.syms
  | .classAssertion c i => .ind i :: c.syms
  | .objPropAssertion p i j => [.op p, .ind i, .ind j]
  | .dataPropAssertion p i v => [.dp p, .ind i, .dt v.dt]
  | .objPropDomain p c | .objPropRange p c => .op p :: c.syms
  | .dataPropDomain p c => .dp p :: c.syms
  | .dataPropRange p d => [.dp p, .dt d]
  | .subObjPropertyOf p q | .inverseObjProps p q | .disjointObjProps p q => [.op p, .op q]
  | .subDataPropertyOf p q => [.dp p, .dp q]
  | .transitiveObjProp p | .functionalObjProp p => [.op p]
  | .subPropertyChain l p => .op p :: l.map Sym.op
  | .dataPropertyChain l d t => .dp d :: .dp t :: l.map Sym.op
  | .datatypeDefinition d b _ => [.dt d, .dt b]
  | .deprecated _ => []

def Axiom.declares : Axiom → Option Sym
  | .declClass c => some (.cls c)
  | .declObjProp p => some (.op p)
  | .declDataProp p => some (.dp p)
  | .declDatatype d => some (.dt d)
  | .declIndividual i => some (.ind i)
  | _ => none

def Sym.builtin : Sym → Bool
  | .dt d => d.toList.take 4 = "xsd:".toList
  | _ => false

/-- Every symbol used is declared (or is a built-in `xsd:` datatype). -/
def closed (as : List Axiom) : Bool :=
  let ds := as.filterMap Axiom.declares
  as.all fun a => a.syms.all fun s => s.builtin || s ∈ ds

/-- `owl:deprecated` entities are declared. -/
def deprecatedDeclared (as : List Axiom) : Bool :=
  let ds := as.filterMap Axiom.declares
  as.all fun
    | .deprecated e => (Sym.cls e) ∈ ds || (Sym.dp e) ∈ ds || (Sym.op e) ∈ ds
    | _ => true

/-! ### Checks on the vocabulary data -/

set_option maxRecDepth 100000

/-- Every symbol used by the OWL-Time axioms is declared (checked by evaluation, 15 s). -/
theorem timeAxioms_closed : closed timeAxioms = true := by decide

theorem deprecated_declared : deprecatedDeclared timeAxioms = true := by decide

theorem eighteen_classes : classNames.length = 18 := by decide
theorem fiftyeight_properties : propSpecs.length = 58 := by decide
theorem twentyeight_individuals_listed :
    weekDays.length + unitNames.length + monthNames.length = 29 := by decide
/-- Section 4.4 lists seven days, ten units and twelve months. -/
theorem individuals_4_4 : weekDays.length = 7 ∧ unitNames.length = 10 ∧ monthNames.length = 12 := by decide

/-- The ontology file has no `unitDecade`, `unitCentury`, `unitMillenium` although 4.1.15 and 4.4 list them. -/
theorem units_doc_only :
    Axiom.classAssertion (tc "TemporalUnit") (tm "unitCentury") ∈ (docEntries.map Entry.ax) ∧
    Axiom.classAssertion (tc "TemporalUnit") (tm "unitCentury") ∉ (ttlEntries.map Entry.ax) := by decide

/-- `intervalDuring ⊑ intervalIn` is only in the file; the body of 4.2.25 omits it. -/
theorem during_in_ttl_only :
    Axiom.subObjPropertyOf (tm "intervalDuring") (tm "intervalIn") ∉ (docEntries.map Entry.ax) ∧
    Axiom.subObjPropertyOf (tm "intervalDuring") (tm "intervalIn") ∈ (ttlEntries.map Entry.ax) := by decide

end Owl2Verify.SemWeb.Full.OwlTime
