/-
RDFa Core 1.1 / HTML+RDFa 1.1, helper part: the lexical forms of the XML Schema datatypes that
HTML+RDFa 1.1 §3.1 names for the HTML5 `@datetime` attribute: "if the value of @datetime
lexically matches a valid xsd:date, xsd:time, xsd:dateTime, xsd:duration, xsd:gYear, or
xsd:gYearMonth a typed literal must be generated, with its datatype set to the matching xsd
datatype".

The lexical mappings are those of XML Schema 1.1 Part 2 (Appendix D, "Lexical mappings" of the
date/time datatypes, and the regular expression of `xsd:duration`), transcribed as recognisers
over character lists. This is the only part of XML Schema the translation needs; the rest of
XML Schema is not modelled.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Syntax

namespace Owl2Verify.SemWeb.Full.Rdfa

def isDigitC (c : Char) : Bool := inRange c 0x30 0x39

/-- Split off exactly `n` decimal digits. -/
def takeDigitsN : Nat → List Char → Option (Nat × List Char)
  | 0, l => some (0, l)
  | n + 1, c :: cs =>
    if isDigitC c then
      match takeDigitsN n cs with
      | some (v, rest) => some ((c.toNat - 0x30) * 10 ^ n + v, rest)
      | none => none
    else none
  | _ + 1, [] => none

/-- Split off a maximal run of decimal digits (the run may be empty): `(digits, rest)`. -/
def spanDigits : List Char → List Char × List Char
  | c :: cs => if isDigitC c then (let r := spanDigits cs; (c :: r.1, r.2)) else ([], c :: cs)
  | [] => ([], [])

/-- Numeric value of a digit string. -/
def digitsVal (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0

/-- `yearFrag ::= '-'? (([1-9] digit digit digit+) | ('0' digit digit digit))`. Returns the
year (as a signed number is not needed; the sign is dropped) and the rest. -/
def yearFrag (l : List Char) : Option (Nat × List Char) :=
  let l := match l with | '-' :: r => r | r => r
  let (ds, rest) := spanDigits l
  if ds.length ≥ 4 && (ds.head? != some '0' || ds.length == 4) then some (digitsVal ds, rest) else none

/-- `monthFrag ::= ('0' [1-9]) | ('1' [0-2])`. -/
def monthFrag (l : List Char) : Option (Nat × List Char) :=
  match takeDigitsN 2 l with
  | some (v, rest) => if 1 ≤ v && v ≤ 12 then some (v, rest) else none
  | none => none

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- `dayFrag`, valid for the given year and month (XML Schema 1.1: "the day must be valid for
the month"). -/
def dayFrag (y m : Nat) (l : List Char) : Option (Nat × List Char) :=
  match takeDigitsN 2 l with
  | some (v, rest) => if 1 ≤ v && v ≤ daysInMonth y m then some (v, rest) else none
  | none => none

/-- `timezoneFrag ::= 'Z' | ('+' | '-') (('0' digit | '1' [0-3]) ':' minuteFrag | '14:00')`; the
whole remaining input must be consumed by an optional timezone. -/
def tzOk : List Char → Bool
  | [] => true
  | ['Z'] => true
  | s :: rest =>
    if s == '+' || s == '-' then
      match takeDigitsN 2 rest with
      | some (h, ':' :: m) =>
        match takeDigitsN 2 m with
        | some (mi, []) => (h ≤ 13 && mi ≤ 59) || (h == 14 && mi == 0)
        | _ => false
      | _ => false
    else false

/-- The time-of-day part with an optional timezone: `hourFrag ':' minuteFrag ':' secondFrag`
or `endOfDayFrag` (`24:00:00` with an optional all-zero fraction), then `timezoneFrag?`. -/
def timeOfDayOk (l : List Char) : Bool :=
  match takeDigitsN 2 l with
  | some (h, ':' :: l1) =>
    match takeDigitsN 2 l1 with
    | some (mi, ':' :: l2) =>
      match takeDigitsN 2 l2 with
      | some (sec, l3) =>
        let (frac, tz) :=
          match l3 with
          | '.' :: r => let p := spanDigits r; (some p.1, p.2)
          | r => (none, r)
        let fracOk := match frac with | some d => !d.isEmpty | none => true
        let fracZero := match frac with | some d => d.all (· == '0') | none => true
        fracOk && tzOk tz &&
          ((h ≤ 23 && mi ≤ 59 && sec ≤ 59) || (h == 24 && mi == 0 && sec == 0 && fracZero))
      | none => false
    | _ => false
  | _ => false

/-- `xsd:gYear`: `yearFrag timezoneFrag?`. -/
def isGYear (l : List Char) : Bool :=
  match yearFrag l with | some (_, rest) => tzOk rest | none => false

/-- `xsd:gYearMonth`: `yearFrag '-' monthFrag timezoneFrag?`. -/
def isGYearMonth (l : List Char) : Bool :=
  match yearFrag l with
  | some (_, '-' :: r) => match monthFrag r with | some (_, rest) => tzOk rest | none => false
  | _ => false

/-- The date part `yearFrag '-' monthFrag '-' dayFrag`; returns the rest. -/
def dateFrag (l : List Char) : Option (List Char) :=
  match yearFrag l with
  | some (y, '-' :: r1) =>
    match monthFrag r1 with
    | some (m, '-' :: r2) =>
      match dayFrag y m r2 with | some (_, rest) => some rest | none => none
    | _ => none
  | _ => none

/-- `xsd:date`: `yearFrag '-' monthFrag '-' dayFrag timezoneFrag?`. -/
def isDate (l : List Char) : Bool := match dateFrag l with | some rest => tzOk rest | none => false

/-- `xsd:time`. -/
def isTime (l : List Char) : Bool := timeOfDayOk l

/-- `xsd:dateTime`: a date, `'T'`, a time of day. -/
def isDateTime (l : List Char) : Bool :=
  match dateFrag l with | some ('T' :: rest) => timeOfDayOk rest | _ => false

/-- One duration component: digits, optionally (seconds only) a fraction, then the designator. -/
def durComp (frac : Bool) (d : Char) (l : List Char) : Option (List Char) :=
  let (ds, r) := spanDigits l
  if ds.isEmpty then none
  else match r with
    | '.' :: r2 =>
      if frac then
        let (fs, r3) := spanDigits r2
        match r3 with | c :: r4 => if !fs.isEmpty && c == d then some r4 else none | [] => none
      else none
    | c :: r2 => if c == d then some r2 else none
    | [] => none

/-- Time part of a duration (after `T`): `nH nM nS` with at least one component, in order. -/
def durTimePart (l : List Char) : Option (List Char × Bool) :=
  let (l1, h) := match durComp false 'H' l with | some r => (r, true) | none => (l, false)
  let (l2, m) := match durComp false 'M' l1 with | some r => (r, true) | none => (l1, false)
  let (l3, s) := match durComp true 'S' l2 with | some r => (r, true) | none => (l2, false)
  if h || m || s then some (l3, true) else none

/-- `xsd:duration`: `-? 'P'` then years, months, days in order (each optional), optional `T`
part (with at least one component after the `T`); at least one component overall. -/
def isDuration (l : List Char) : Bool :=
  let l := match l with | '-' :: r => r | r => r
  match l with
  | 'P' :: r0 =>
    let (r1, y) := match durComp false 'Y' r0 with | some r => (r, true) | none => (r0, false)
    let (r2, mo) := match durComp false 'M' r1 with | some r => (r, true) | none => (r1, false)
    let (r3, d) := match durComp false 'D' r2 with | some r => (r, true) | none => (r2, false)
    match r3 with
    | [] => y || mo || d
    | 'T' :: r4 => match durTimePart r4 with | some ([], _) => true | _ => false
    | _ => false
  | _ => false

def xsdNS : IRI := cs% "http://www.w3.org/2001/XMLSchema#"
def xsdName (n : Str) : IRI := xsdNS ++ n

/-- HTML+RDFa §3.1: the XML Schema datatype that the `@datetime` value lexically matches,
tested in the order the text suggests: "xsd:duration, xsd:dateTime, xsd:date, xsd:time,
xsd:gYearMonth, and xsd:gYear". `none`: no match (a plain literal results). -/
def datetimeDatatype (l : Str) : Option IRI :=
  if isDuration l then some (xsdName (cs% "duration"))
  else if isDateTime l then some (xsdName (cs% "dateTime"))
  else if isDate l then some (xsdName (cs% "date"))
  else if isTime l then some (xsdName (cs% "time"))
  else if isGYearMonth l then some (xsdName (cs% "gYearMonth"))
  else if isGYear l then some (xsdName (cs% "gYear"))
  else none

end Owl2Verify.SemWeb.Full.Rdfa
