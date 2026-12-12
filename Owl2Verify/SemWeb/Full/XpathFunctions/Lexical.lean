import Owl2Verify.SemWeb.Full.XpathFunctions.Numeric

/-!
# F&O 3.1 §19.2 support: the XSD lexical mappings used when casting from xs:string

§19.2 "The supplied string is mapped to a typed value of the target type as defined in [XML
Schema Part 2]. Whitespace normalization is applied as indicated by the whiteSpace facet for the
datatype. The resulting whitespace-normalized string must be a valid lexical form for the
datatype."

This file re-states, compactly, the XSD 1.1 lexical spaces and lexical mappings of the primitive
types in scope (boolean, decimal, integer, float, double, duration and its two subtypes, the eight
date/time types and dateTimeStamp), following XSD 1.1 Part 2 §3.3 (the full transcription lives
in `Owl2Verify/SemWeb/Full/XsdDatatypes`, not imported). The float / double lexical mapping
rounds the exact decimal value with the `FloatModel` parameter.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## Whitespace (XSD 1.1 §4.3.6, applied by §19.2) -/

/-- XML whitespace characters #x20 | #x9 | #xD | #xA (the S production). -/
def isXmlSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- whiteSpace = replace: every #x9, #xA, #xD becomes #x20. -/
def wsReplace (s : Str) : Str := s.map fun c => if isXmlSpace c then ' ' else c

/-- whiteSpace = collapse: replace, then collapse runs of #x20 to one and strip leading and
trailing #x20. -/
def wsCollapse (s : Str) : Str :=
  let words := (wsReplace s).splitOn ' ' |>.filter (· ≠ [])
  ([' '].intercalate words)

/-! ## A small parser -/

/-- A parser: consumes a prefix of the input. -/
abbrev Parser (α : Type) := Str → Option (α × Str)

namespace Parser
/-- Run a parser on the whole input. -/
def full {α : Type} (p : Parser α) (s : Str) : Option α :=
  match p s with
  | some (a, []) => some a
  | _ => none
/-- One or more decimal digits. -/
def digits : Parser Str := fun s =>
  let d := s.takeWhile Char.isDigit
  if d.isEmpty then none else some (d, s.drop d.length)
/-- Exactly `n` decimal digits. -/
def nDigits (n : Nat) : Parser Str := fun s =>
  let d := s.take n
  if d.length = n ∧ d.all Char.isDigit then some (d, s.drop n) else none
/-- A given character. -/
def ch (c : Char) : Parser Unit := fun s =>
  match s with
  | x :: r => if x = c then some ((), r) else none
  | [] => none
/-- An optional character. -/
def optCh (c : Char) : Parser Bool := fun s =>
  match s with
  | x :: r => if x = c then some (true, r) else some (false, s)
  | [] => some (false, s)
end Parser

/-- The value of a digit string. -/
def digitsValue (d : Str) : Nat := d.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- The value of "d₁…dₙ" read as a fraction ".d₁…dₙ". -/
def fractionValue (d : Str) : Rat := (digitsValue d : Rat) / pow10 d.length

/-! ## boolean, decimal, integer (XSD 1.1 §3.3.2, §3.3.3, §3.4.13) -/

/-- XSD 1.1 §3.3.2.1 booleanRep "'true' | 'false' | '1' | '0'". -/
def lexBoolean (s : Str) : Option Bool :=
  if s = "true".toList ∨ s = "1".toList then some true
  else if s = "false".toList ∨ s = "0".toList then some false else none

/-- XSD 1.1 §3.3.3 decimalLexicalRep: optional sign, then digits with an optional fractional
part, or '.' followed by digits. -/
def lexDecimal (s : Str) : Option Rat :=
  let (neg, body) := match s with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let intPart := body.takeWhile Char.isDigit
  let rest := body.drop intPart.length
  let v : Option Rat :=
    match rest with
    | [] => if intPart.isEmpty then none else some (digitsValue intPart)
    | '.' :: frac =>
      if frac.all Char.isDigit ∧ (¬ intPart.isEmpty ∨ ¬ frac.isEmpty) then
        some ((digitsValue intPart : Rat) + fractionValue frac)
      else none
    | _ => none
  v.map fun q => if neg then -q else q

/-- XSD 1.1 §3.4.13 integer: decimal lexical forms without a decimal point. -/
def lexInteger (s : Str) : Option Int :=
  if s.contains '.' then none else (lexDecimal s).map (·.num)

/-! ## float, double (XSD 1.1 §3.3.4.2, §3.3.5.2) -/

/-- XSD 1.1 floatRep / doubleRep: a decimal or integer numeral, optionally followed by 'e' or
'E' and an integer exponent, or one of 'INF', '+INF', '-INF', 'NaN'. Values are rounded with
the parameter; §19.2 "the string -0 (and equivalents such as -0.0 or -000) should be converted to
the value negative zero". -/
def lexFloating (M : FloatModel) (t : FPType) (s : Str) : Option FVal :=
  if s = "INF".toList ∨ s = "+INF".toList then some .posInf
  else if s = "-INF".toList then some .negInf
  else if s = "NaN".toList then some .nan
  else
    let mant := s.takeWhile (fun c => c ≠ 'e' ∧ c ≠ 'E')
    let rest := s.drop mant.length
    let ex : Option Int := match rest with
      | [] => some 0
      | _ :: e => if e.isEmpty then none else lexInteger e
    match lexDecimal mant, ex with
    | some m, some e =>
      let q := m * zpow10 e
      if q = 0 then some (.zero (mant.head? == some '-')) else some (M.round t q)
    | _, _ => none

/-! ## Durations (XSD 1.1 §3.3.6.2, §3.4.26, §3.4.27) -/

/-- Parse "nX" where X is the designator. -/
def lexDurPart (designator : Char) (allowFrac : Bool) : Parser (Option Rat) := fun s =>
  let num := s.takeWhile (fun c => c.isDigit ∨ (allowFrac ∧ c = '.'))
  match s.drop num.length with
  | c :: r =>
    if c = designator ∧ ¬ num.isEmpty then
      match lexDecimal num with
      | some q => if (num.contains '.' ∧ ¬ allowFrac) then none else some (some q, r)
      | none => none
    else some (none, s)
  | [] => some (none, s)

/-- XSD 1.1 §3.3.6.2 durationLexicalRep "-?P((([0-9]+Y([0-9]+M)?|[0-9]+M)([0-9]+D)?|[0-9]+D)
(T(([0-9]+H)...))?|T...)": at least one field, and 'T' must be followed by at least one of H,
M, S. The result is the (months, seconds) value. `ym`/`dt` restrict to yearMonthDuration
(no D, T) and dayTimeDuration (no Y, M) forms. -/
def lexDurationGen (allowYM allowDT : Bool) (s : Str) : Option Duration :=
  let (neg, s) := match s with | '-' :: r => (true, r) | r => (false, r)
  match s with
  | 'P' :: s =>
    match lexDurPart 'Y' false s with
    | none => none
    | some (y, s) =>
    match lexDurPart 'M' false s with
    | none => none
    | some (mo, s) =>
    match lexDurPart 'D' false s with
    | none => none
    | some (d, s) =>
    let timePart : Option (Option Rat × Option Rat × Option Rat × Bool) :=
      match s with
      | [] => some (none, none, none, false)
      | 'T' :: s =>
        match lexDurPart 'H' false s with
        | none => none
        | some (h, s) =>
        match lexDurPart 'M' false s with
        | none => none
        | some (mi, s) =>
        match lexDurPart 'S' true s with
        | none => none
        | some (se, s) =>
          if s.isEmpty ∧ (h.isSome ∨ mi.isSome ∨ se.isSome) then some (h, mi, se, true) else none
      | _ => none
    match timePart with
    | none => none
    | some (h, mi, se, _) =>
      let anyYM := y.isSome ∨ mo.isSome
      let anyDT := d.isSome ∨ h.isSome ∨ mi.isSome ∨ se.isSome
      if ¬ (anyYM ∨ anyDT) then none
      else if anyYM ∧ ¬ allowYM then none
      else if anyDT ∧ ¬ allowDT then none
      else
        let months : Rat := 12 * y.getD 0 + mo.getD 0
        let secs : Rat := 86400 * d.getD 0 + 3600 * h.getD 0 + 60 * mi.getD 0 + se.getD 0
        let m : Int := months.num
        some (if neg then ⟨-m, -secs⟩ else ⟨m, secs⟩)
  | _ => none

/-- xs:duration lexical mapping. -/
def lexDuration (s : Str) : Option Duration := lexDurationGen true true s
/-- xs:yearMonthDuration lexical mapping (XSD 1.1 §3.4.26). -/
def lexYearMonthDuration (s : Str) : Option Duration := lexDurationGen true false s
/-- xs:dayTimeDuration lexical mapping (XSD 1.1 §3.4.27). -/
def lexDayTimeDuration (s : Str) : Option Duration := lexDurationGen false true s

/-! ## Date/time (XSD 1.1 §3.3.7–3.3.14, D.3) -/

/-- XSD 1.1 yearFrag "'-'? (([1-9] digit digit digit+)) | ('0' digit digit digit))". -/
def lexYear : Parser Int := fun s =>
  let (neg, s) := match s with | '-' :: r => (true, r) | r => (false, r)
  match Parser.digits s with
  | some (d, r) =>
    if d.length < 4 ∨ (d.length > 4 ∧ d.head? = some '0') then none
    else some ((if neg then -(digitsValue d : Int) else digitsValue d), r)
  | none => none

/-- A two-digit field within [lo, hi]. -/
def lexTwo (lo hi : Nat) : Parser Int := fun s =>
  match Parser.nDigits 2 s with
  | some (d, r) => let v := digitsValue d; if lo ≤ v ∧ v ≤ hi then some (v, r) else none
  | none => none

/-- XSD 1.1 timezoneFrag "'Z' | ('+' | '-') (('0' digit | '1' [0-3]) ':' minuteFrag | '14:00')":
the offset in minutes. -/
def lexTimezone : Parser (Option Int) := fun s =>
  match s with
  | [] => some (none, [])
  | 'Z' :: r => some (some 0, r)
  | c :: r =>
    if c = '+' ∨ c = '-' then
      match lexTwo 0 14 r with
      | some (h, r) =>
        match r with
        | ':' :: r =>
          match lexTwo 0 59 r with
          | some (m, r) =>
            if h = 14 ∧ m ≠ 0 then none
            else some (some (if c = '-' then -(60 * h + m) else 60 * h + m), r)
          | none => none
        | _ => none
      | none => none
    else none

/-- XSD 1.1 timeOfDay "hourFrag ':' minuteFrag ':' secondFrag | endOfDayFrag": hour, minute,
second, and whether it was '24:00:00'. -/
def lexTimeOfDay : Parser (Int × Int × Rat × Bool) := fun s =>
  match lexTwo 0 24 s with
  | some (h, ':' :: r) =>
    match lexTwo 0 59 r with
    | some (mi, ':' :: r) =>
      match lexTwo 0 59 r with
      | some (sw, r) =>
        let (frac, r) : Option Str × Str := match r with
          | '.' :: r' => let d := r'.takeWhile Char.isDigit; (some d, r'.drop d.length)
          | _ => (none, r)
        match frac with
        | some [] => none
        | _ =>
          let sec : Rat := sw + (frac.map fractionValue).getD 0
          if h = 24 then (if mi = 0 ∧ sec = 0 then some ((0, 0, 0, true), r) else none)
          else some ((h, mi, sec, false), r)
      | none => none
    | _ => none
  | _ => none

/-- The date/time lexical mappings of XSD 1.1 §3.3.7–3.3.14 into the seven-property model,
including the day-of-month constraint and the '24:00:00' rule ("for xs:dateTime, a time
component 24:00:00 translates to 00:00:00 of the following day", §9.2; for xs:time it is
00:00:00). -/
def lexDT (k : DTKind) (s : Str) : Option DT7 :=
  let fin (v : DT7) (eod : Bool) : Option DT7 :=
    let v' := if eod ∧ k = .dateTime then
        { addDuration { v with hour := some 0 } ⟨0, 86400⟩ with tz := v.tz } else v
    if v.validFor k then some v' else none
  match k with
  | .dateTime =>
    match lexYear s with
    | some (y, '-' :: r) => match lexTwo 1 12 r with
      | some (mo, '-' :: r) => match lexTwo 1 31 r with
        | some (d, 'T' :: r) => match lexTimeOfDay r with
          | some ((h, mi, se, eod), r) => match Parser.full lexTimezone r with
            | some tz => fin ⟨some y, some mo, some d, some h, some mi, some se, tz⟩ eod
            | none => none
          | none => none
        | _ => none
      | _ => none
    | _ => none
  | .time =>
    match lexTimeOfDay s with
    | some ((h, mi, se, eod), r) => match Parser.full lexTimezone r with
      | some tz => fin ⟨none, none, none, some h, some mi, some se, tz⟩ eod
      | none => none
    | none => none
  | .date =>
    match lexYear s with
    | some (y, '-' :: r) => match lexTwo 1 12 r with
      | some (mo, '-' :: r) => match lexTwo 1 31 r with
        | some (d, r) => match Parser.full lexTimezone r with
          | some tz => fin ⟨some y, some mo, some d, none, none, none, tz⟩ false
          | none => none
        | none => none
      | _ => none
    | _ => none
  | .gYearMonth =>
    match lexYear s with
    | some (y, '-' :: r) => match lexTwo 1 12 r with
      | some (mo, r) => match Parser.full lexTimezone r with
        | some tz => fin ⟨some y, some mo, none, none, none, none, tz⟩ false
        | none => none
      | none => none
    | _ => none
  | .gYear =>
    match lexYear s with
    | some (y, r) => match Parser.full lexTimezone r with
      | some tz => fin ⟨some y, none, none, none, none, none, tz⟩ false
      | none => none
    | none => none
  | .gMonthDay =>
    match s with
    | '-' :: '-' :: r => match lexTwo 1 12 r with
      | some (mo, '-' :: r) => match lexTwo 1 31 r with
        | some (d, r) => match Parser.full lexTimezone r with
          | some tz => fin ⟨none, some mo, some d, none, none, none, tz⟩ false
          | none => none
        | none => none
      | _ => none
    | _ => none
  | .gDay =>
    match s with
    | '-' :: '-' :: '-' :: r => match lexTwo 1 31 r with
      | some (d, r) => match Parser.full lexTimezone r with
        | some tz => fin ⟨none, none, some d, none, none, none, tz⟩ false
        | none => none
      | none => none
    | _ => none
  | .gMonth =>
    match s with
    | '-' :: '-' :: r => match lexTwo 1 12 r with
      | some (mo, r) => match Parser.full lexTimezone r with
        | some tz => fin ⟨none, some mo, none, none, none, none, tz⟩ false
        | none => none
      | none => none
    | _ => none

/-! ## Shorthands for examples (a failed parse gives an all-absent value) -/

/-- A date/time literal. -/
def pDT (k : DTKind) (s : String) : DT7 :=
  (lexDT k (wsCollapse s.toList)).getD ⟨none, none, none, none, none, none, none⟩
/-- An xs:dateTime literal. -/
def dT (s : String) : DT7 := pDT .dateTime s
/-- An xs:date literal. -/
def dA (s : String) : DT7 := pDT .date s
/-- An xs:time literal. -/
def tI (s : String) : DT7 := pDT .time s
/-- An xs:duration literal. -/
def du (s : String) : Duration := (lexDuration s.toList).getD ⟨0, 0⟩

/-- §9.2.1 Examples: "1999-05-31T05:00:00 is represented in the datamodel by {1999, 5, 31, 5, 0,
0.0, ()}", "1999-05-31T13:20:00-05:00 ... {1999, 5, 31, 13, 20, 0.0, -PT5H}",
"1999-12-31T24:00:00 ... {2000, 1, 1, 0, 0, 0.0, ()}", "An xs:time with lexical representation
24:00:00 is represented by {(), (), (), 0, 0, 0, ()}". -/
theorem datamodel_examples :
    dT "1999-05-31T05:00:00" = mkDT 1999 5 31 5 0 0 none ∧
    dT "1999-05-31T13:20:00-05:00" = mkDT 1999 5 31 13 20 0 (some (-300)) ∧
    dT "1999-12-31T24:00:00" = mkDT 2000 1 1 0 0 0 none ∧
    tI "24:00:00" = ⟨none, none, none, some 0, some 0, some 0, none⟩ := by
  decide +kernel

/-- §9.2.1 example "An xs:date with lexical representation 2005-02-28+8:00 is represented by
{2005, 2, 28, (), (), (), PT8H}": the string "2005-02-28+8:00" is not in the lexical space of
xs:date (the timezone hour needs two digits); "2005-02-28+08:00" is. -/
theorem datamodel_date_example :
    lexDT .date "2005-02-28+8:00".toList = none ∧
    dA "2005-02-28+08:00" = ⟨some 2005, some 2, some 28, none, none, none, some 480⟩ := by
  decide +kernel

/-- Lexical samples: day-of-month constraint, the 14:00 timezone limit, durations. -/
theorem lexical_samples :
    lexDT .date "2001-02-29".toList = none ∧ lexDT .date "2000-02-29".toList ≠ none ∧
    lexDT .time "10:00:00+14:30".toList = none ∧
    lexDuration "P1Y2M3DT4H5M6.5S".toList = some ⟨14, 3 * 86400 + 4 * 3600 + 5 * 60 + 13/2⟩ ∧
    lexDuration "P".toList = none ∧ lexDuration "P1YT".toList = none ∧
    lexDayTimeDuration "P1Y".toList = none ∧ lexYearMonthDuration "-P15M".toList = some ⟨-15, 0⟩ ∧
    lexDecimal "-.5".toList = some (-1/2) ∧ lexDecimal ".".toList = none ∧
    lexInteger "+0042".toList = some 42 ∧ lexBoolean "1".toList = some true ∧
    lexFloating exactModel .double "1.25E2".toList = some (.finite 125) ∧
    lexFloating exactModel .double "-0".toList = some (.zero true) ∧
    wsCollapse "  a \t b\n".toList = "a b".toList := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
