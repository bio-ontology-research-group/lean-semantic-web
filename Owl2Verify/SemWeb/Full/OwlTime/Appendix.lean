import Owl2Verify.SemWeb.Full.OwlTime.Vocabulary
/-!
# Time Ontology in OWL: Section 2 (namespaces) and Appendix A (summary of classes and properties)

Appendix A is a second statement of the vocabulary; it is transcribed as data and checked against the
ontology data of `Vocabulary` (Section 4).  Differences are recorded in `a2_exceptions`.
-/
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
open Axiom ClassExpr

/-- Section 2, table of namespaces (prefix, namespace). -/
def namespaceTable : List (String × String) :=
  [ ("ex", "http://example.org/time/"), ("geol", "http://example.org/geologic/"),
    ("greg", "http://www.w3.org/ns/time/gregorian#"), ("owl", "http://www.w3.org/2002/07/owl#"),
    ("prov", "http://www.w3.org/ns/prov#"), ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"), ("time", "http://www.w3.org/2006/time#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#") ]

/-- The namespace of the Gregorian months in the ontology file `gregorian.ttl` (`@prefix greg:`). -/
def gregNamespaceInFile : String := "http://www.w3.org/ns/time/gregorian/"

theorem greg_namespace_differs :
    (namespaceTable.lookup "greg") ≠ some gregNamespaceInFile := by decide

/-! ## A.1 Classes (subclass relations) -/

/-- Direct subclass edges between named classes in the axioms of Section 4. -/
def subEdges : List (IRI × IRI) :=
  timeAxioms.filterMap fun
    | .subClassOf (.named a) (.named b) => some (a, b)
    | _ => none

/-- `a ⊑ b` by a chain of at most `fuel` named edges. -/
def reaches (fuel : Nat) (a b : IRI) : Bool :=
  match fuel with
  | 0 => a == b
  | n + 1 => a == b || subEdges.any fun e => e.1 == a && reaches n e.2 b

/-- A.1: the class hierarchy as (class, parent) pairs, one per indentation step of the list. -/
def appendixA1 : List (String × String) :=
  [ ("Instant", "TemporalEntity"), ("Interval", "TemporalEntity"), ("ProperInterval", "Interval"),
    ("DateTimeInterval", "ProperInterval"), ("TimePosition", "TemporalPosition"),
    ("GeneralDateTimeDescription", "TemporalPosition"),
    ("DateTimeDescription", "GeneralDateTimeDescription"), ("MonthOfYear", "DateTimeDescription"),
    ("Duration", "TemporalDuration"), ("GeneralDurationDescription", "TemporalDuration"),
    ("DurationDescription", "GeneralDurationDescription"), ("TemporalUnit", "TemporalDuration") ]

theorem appendixA1_entailed :
    ∀ p ∈ appendixA1, reaches 6 ("time:" ++ p.1) ("time:" ++ p.2) = true := by decide

/-- `Instant` and `Interval` are the only direct subclasses of `TemporalEntity` (3.1: "they are the only
two subclasses of :TemporalEntity"), in the sense of named edges; the union axiom also makes it exact. -/
theorem temporalEntity_children :
    (subEdges.filter fun e => e.2 == "time:TemporalEntity").map Prod.fst = ["time:Instant", "time:Interval"] := by
  decide

/-! ## A.2 Properties (sorted by domain value) -/

/-- Union members of a class expression. -/
def ClassExpr.members : ClassExpr → List String
  | .named c => [String.ofList (c.toList.drop 5)]
  | .unionOf a b => a.members ++ b.members
  | _ => []

/-- (property, domain members, range members) as in the table of A.2; `[]` when the cell is empty. -/
def appendixA2 : List (String × List String × List String) :=
  [ ("hasTime", ["TemporalEntity"], []),
    ("hasBeginning", ["TemporalEntity"], ["Instant"]), ("hasEnd", ["TemporalEntity"], ["Instant"]),
    ("hasTemporalDuration", ["TemporalEntity"], ["TemporalDuration"]),
    ("hasDuration", ["TemporalEntity"], ["Duration"]),
    ("hasDurationDescription", ["TemporalEntity"], ["GeneralDurationDescription"]),
    ("hasXSDDuration", ["TemporalEntity"], ["xsd:duration"]),
    ("before", ["TemporalEntity"], ["TemporalEntity"]), ("after", ["TemporalEntity"], ["TemporalEntity"]),
    ("inside", ["Interval"], ["Instant"]),
    ("intervalEquals", ["ProperInterval"], ["ProperInterval"]),
    ("intervalDisjoint", ["ProperInterval"], ["ProperInterval"]),
    ("intervalAfter", ["ProperInterval"], ["ProperInterval"]),
    ("intervalBefore", ["ProperInterval"], ["ProperInterval"]),
    ("intervalMeets", ["ProperInterval"], ["ProperInterval"]),
    ("intervalMetBy", ["ProperInterval"], ["ProperInterval"]),
    ("intervalOverlaps", ["ProperInterval"], ["ProperInterval"]),
    ("intervalOverlappedBy", ["ProperInterval"], ["ProperInterval"]),
    ("intervalStarts", ["ProperInterval"], ["ProperInterval"]),
    ("intervalStartedBy", ["ProperInterval"], ["ProperInterval"]),
    ("intervalFinishes", ["ProperInterval"], ["ProperInterval"]),
    ("intervalFinishedBy", ["ProperInterval"], ["ProperInterval"]),
    ("intervalContains", ["ProperInterval"], ["ProperInterval"]),
    ("intervalDuring", ["ProperInterval"], ["ProperInterval"]),
    ("intervalIn", ["ProperInterval"], ["ProperInterval"]),
    ("hasDateTimeDescription", ["DateTimeInterval"], ["GeneralDateTimeDescription"]),
    ("xsdDateTime", ["DateTimeInterval"], ["xsd:dateTime"]),
    ("inTemporalPosition", ["Instant"], ["TemporalPosition"]),
    ("inTimePosition", ["Instant"], ["TimePosition"]),
    ("inDateTime", ["Instant"], ["GeneralDateTimeDescription"]),
    ("inXSDDate", ["Instant"], ["xsd:date"]), ("inXSDDateTime", ["Instant"], ["xsd:dateTime"]),
    ("inXSDDateTimeStamp", ["Instant"], ["xsd:dateTimeStamp"]),
    ("inXSDgYearMonth", ["Instant"], ["xsd:gYearMonth"]), ("inXSDgYear", ["Instant"], ["xsd:gYear"]),
    ("numericDuration", ["Duration"], ["xsd:decimal"]),
    ("unitType", ["Duration", "GeneralDateTimeDescription"], ["TemporalUnit"]),
    ("years", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("months", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("weeks", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("days", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("hours", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("minutes", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("seconds", ["GeneralDurationDescription"], ["xsd:decimal"]),
    ("numericPosition", ["TimePosition"], ["xsd:decimal"]),
    ("nominalPosition", ["TimePosition"], ["xsd:string"]),
    ("timeZone", ["GeneralDateTimeDescription"], ["TimeZone"]),
    ("year", ["GeneralDateTimeDescription"], []), ("month", ["GeneralDateTimeDescription"], []),
    ("day", ["GeneralDateTimeDescription"], []),
    ("hour", ["GeneralDateTimeDescription"], ["xsd:nonNegativeInteger"]),
    ("minute", ["GeneralDateTimeDescription"], ["xsd:nonNegativeInteger"]),
    ("second", ["GeneralDateTimeDescription"], ["xsd:decimal"]),
    ("week", ["GeneralDateTimeDescription"], ["xsd:nonNegativeInteger"]),
    ("dayOfYear", ["GeneralDateTimeDescription"], ["xsd:nonNegativeInteger"]),
    ("dayOfWeek", ["GeneralDateTimeDescription"], ["DayOfWeek"]),
    ("monthOfYear", ["GeneralDateTimeDescription"], ["MonthOfYear"]),
    ("hasTRS", ["TemporalPosition", "GeneralDurationDescription"], ["TRS"]) ]

/-- Domain and range of a property in the Section 4.2 data, as member lists (datatype ranges with
prefix `xsd:`). -/
def specRow (name : String) : Option (List String × List String) :=
  (propSpecs.find? fun s => s.name == name).map fun s =>
    (match s.dom with | some d => d.members | none => [],
     match s.rng with
     | .none => []
     | .cls c => c.members
     | .dt d => [d])

/-- Equality of lists as sets. -/
def sameSet (a b : List String) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- Where A.2 and Section 4.2 differ: `hasTime` (A.2 shows a single cell `:TemporalEntity`, the range
of 4.2.13, in the domain column), `hasDuration` and `hasDurationDescription` (A.2 gives the domain
`TemporalEntity`, not in the bodies of 4.2.9, 4.2.10), `hasDurationDescription` (range). -/
def a2_exceptions : List String := ["hasTime", "hasDuration", "hasDurationDescription"]

theorem a2_matches_section4 :
    ∀ r ∈ appendixA2, r.1 ∈ a2_exceptions ∨
      (match specRow r.1 with
       | some (d, g) => sameSet d r.2.1 && sameSet g r.2.2
       | none => false) = true := by decide

theorem a2_covers_all_properties : ∀ s ∈ propSpecs, s.name ∈ appendixA2.map Prod.fst := by decide

theorem a2_exceptions_really_differ :
    (match specRow "hasDurationDescription" with
     | some (_, g) => sameSet g ["GeneralDurationDescription"]
     | none => true) = false ∧
    (match specRow "hasDuration" with | some (d, _) => d.isEmpty | none => false) = true := by decide

end Owl2Verify.SemWeb.Full.OwlTime
