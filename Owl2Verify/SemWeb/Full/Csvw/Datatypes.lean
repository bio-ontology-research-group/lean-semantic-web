import Owl2Verify.SemWeb.Full.Csvw.Core

/-!
  Owl2Verify.SemWeb.Full.Csvw.Datatypes

  Model §4.6 "Datatypes" and Metadata §5.11.1 "Built-in Datatypes": the built-in datatypes,
  their names and aliases, the derivation hierarchy, the RDF datatype IRIs of csv2rdf §4.3
  and the JSON primitive types of csv2json §4.5; the lexical spaces and canonical
  representations delegated to XML Schema 1.1 Part 2 (used when no `format` is given); the
  length of a value (Model §4.6.1) and the ordering used by value constraints (Model §4.6.2).

  The hierarchy is drawn as a figure in both documents (an image, not machine-readable); the
  parent of each type below is the `{base type definition}` of XML Schema 1.1 Part 2 §3
  (fetched, saved as `src/xmlschema11-2.txt`), plus "xml, html, json, a sub-type of string".
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-- Metadata §5.11.1 / Model §4.6: the built-in datatypes (the XSD types derived from and
    including anyAtomicType that are terms of the CSVW context, plus xml, html and json). -/
inductive Builtin where
  | anyAtomicType | anyURI | base64Binary | boolean | date | dateTime | dateTimeStamp
  | decimal | integer | long | int | short | byte
  | nonNegativeInteger | positiveInteger | unsignedLong | unsignedInt | unsignedShort | unsignedByte
  | nonPositiveInteger | negativeInteger
  | double | float | duration | dayTimeDuration | yearMonthDuration
  | gDay | gMonth | gMonthDay | gYear | gYearMonth | hexBinary | QName
  | string | normalizedString | token | language | Name | NCName | NMTOKEN
  | xml | html | json | time
  deriving DecidableEq, Repr, Inhabited

def Builtin.all : List Builtin :=
  [.anyAtomicType, .anyURI, .base64Binary, .boolean, .date, .dateTime, .dateTimeStamp,
   .decimal, .integer, .long, .int, .short, .byte, .nonNegativeInteger, .positiveInteger,
   .unsignedLong, .unsignedInt, .unsignedShort, .unsignedByte, .nonPositiveInteger,
   .negativeInteger, .double, .float, .duration, .dayTimeDuration, .yearMonthDuration,
   .gDay, .gMonth, .gMonthDay, .gYear, .gYearMonth, .hexBinary, .QName, .string,
   .normalizedString, .token, .language, .Name, .NCName, .NMTOKEN, .xml, .html, .json, .time]

/-- The name of the datatype (the term of the CSVW context). -/
def Builtin.name : Builtin → String
  | .anyAtomicType => "anyAtomicType" | .anyURI => "anyURI" | .base64Binary => "base64Binary"
  | .boolean => "boolean" | .date => "date" | .dateTime => "dateTime"
  | .dateTimeStamp => "dateTimeStamp" | .decimal => "decimal" | .integer => "integer"
  | .long => "long" | .int => "int" | .short => "short" | .byte => "byte"
  | .nonNegativeInteger => "nonNegativeInteger" | .positiveInteger => "positiveInteger"
  | .unsignedLong => "unsignedLong" | .unsignedInt => "unsignedInt"
  | .unsignedShort => "unsignedShort" | .unsignedByte => "unsignedByte"
  | .nonPositiveInteger => "nonPositiveInteger" | .negativeInteger => "negativeInteger"
  | .double => "double" | .float => "float" | .duration => "duration"
  | .dayTimeDuration => "dayTimeDuration" | .yearMonthDuration => "yearMonthDuration"
  | .gDay => "gDay" | .gMonth => "gMonth" | .gMonthDay => "gMonthDay" | .gYear => "gYear"
  | .gYearMonth => "gYearMonth" | .hexBinary => "hexBinary" | .QName => "QName"
  | .string => "string" | .normalizedString => "normalizedString" | .token => "token"
  | .language => "language" | .Name => "Name" | .NCName => "NCName" | .NMTOKEN => "NMTOKEN"
  | .xml => "xml" | .html => "html" | .json => "json" | .time => "time"

/-- Metadata §5.11.1: names, including the aliases "number" (xsd:double), "binary"
    (xsd:base64Binary), "datetime" (xsd:dateTime) and "any" (xsd:anyAtomicType). -/
def Builtin.ofName (s : String) : Option Builtin :=
  if s = "number" then some .double
  else if s = "binary" then some .base64Binary
  else if s = "datetime" then some .dateTime
  else if s = "any" then some .anyAtomicType
  else Builtin.all.find? (·.name = s)

/-- The parent in the hierarchy (XML Schema 1.1 Part 2 `{base type definition}`; xml, html,
    json are sub-types of string; anyAtomicType has none). -/
def Builtin.parent : Builtin → Option Builtin
  | .anyAtomicType => none
  | .integer => some .decimal
  | .long | .nonNegativeInteger | .nonPositiveInteger => some .integer
  | .int => some .long | .short => some .int | .byte => some .short
  | .positiveInteger | .unsignedLong => some .nonNegativeInteger
  | .unsignedInt => some .unsignedLong | .unsignedShort => some .unsignedInt
  | .unsignedByte => some .unsignedShort
  | .negativeInteger => some .nonPositiveInteger
  | .dayTimeDuration | .yearMonthDuration => some .duration
  | .dateTimeStamp => some .dateTime
  | .normalizedString => some .string | .token => some .normalizedString
  | .language | .Name | .NMTOKEN => some .token | .NCName => some .Name
  | .xml | .html | .json => some .string
  | _ => some .anyAtomicType

/-- Ancestors-or-self (fuel 8 exceeds the depth 7 of the hierarchy). -/
def Builtin.ancestorsAux : Nat → Builtin → List Builtin
  | 0, b => [b]
  | f + 1, b => b :: (match b.parent with | some p => Builtin.ancestorsAux f p | none => [])

def Builtin.ancestors (b : Builtin) : List Builtin := Builtin.ancestorsAux 8 b

/-- `b` is `a` or one of its sub-types. -/
def Builtin.isA (b a : Builtin) : Bool := b.ancestors.contains a

/-- The identifier URL (Metadata §5.11.1). -/
def Builtin.iri : Builtin → String
  | .xml => nsRdf ++ "XMLLiteral"
  | .html => nsRdf ++ "HTML"
  | .json => nsCsvw ++ "JSON"
  | b => nsXsd ++ b.name

/-- Datatype from its identifier URL (used for `@id`/`base` given as URLs). -/
def Builtin.ofIri (s : String) : Option Builtin := Builtin.all.find? (·.iri = s)

/-- Categories used by Model §6.4 and Metadata §5.11.2. -/
def Builtin.isNumeric (b : Builtin) : Bool := b.isA .decimal || b.isA .double || b.isA .float
def Builtin.isDateTime (b : Builtin) : Bool :=
  [Builtin.date, .dateTime, .dateTimeStamp, .time, .gDay, .gMonth, .gMonthDay, .gYear, .gYearMonth].contains b
def Builtin.isDuration (b : Builtin) : Bool := b.isA .duration
def Builtin.isStringType (b : Builtin) : Bool := b.isA .string
def Builtin.isBinary (b : Builtin) : Bool := b = .base64Binary || b = .hexBinary

/-- The `{base type definition}` chain checks of the hierarchy. -/
theorem integer_isA_decimal : Builtin.isA .unsignedByte .decimal = true := by decide +kernel
theorem json_isA_string : Builtin.isA .json .string = true := by decide +kernel
theorem all_reach_anyAtomicType : Builtin.all.all (fun b => b.isA .anyAtomicType) = true := by decide +kernel
theorem builtin_count : Builtin.all.length = 44 := by decide +kernel

/-- csv2rdf §4.3 table "datatype / RDF datatype IRI": the IRI for a base, ignoring the
    language column (string ↦ xsd:string or rdf:langString, chosen in `Csv2Rdf`). -/
def csv2rdfIri (b : Builtin) : String := b.iri

/-- csv2json §4.5: the JSON primitive type of a base. -/
inductive JsonPrim where
  | string | number | boolean
  deriving DecidableEq, Repr

def csv2jsonPrim (b : Builtin) : JsonPrim :=
  if b = .boolean then .boolean
  else if b.isA .decimal || b = .double || b = .float then .number
  else .string

/-! ## Lexical spaces and canonical representations (delegated to XML Schema 1.1 Part 2)

`lexCanon b s` is `some c` when `s` is in the lexical space of `b`, with `c` the canonical
representation; `none` otherwise.  STATUS (completion pass, December 2026): exact for the
numeric types (with their ranges; float and double values are NOT rounded to binary
precision, see below), boolean, hexBinary, base64Binary (the grammar [27]-[38] of XML Schema
1.1 Part 2 §3.3.16, canonical form without spaces), the date/time types (field ranges, days
per month, `24:00:00` mapped to midnight of the next day, zero timezone written `Z`, trailing
fractional zeros dropped), the three duration types (the canonical mapping
`durationCanonicalMap` of §E.2 transcribed), Name, NCName, NMTOKEN and QName (the XML 1.0
Fifth Edition productions [4], [4a], [5], [7], which XML 1.1 shares), language (the pattern
`[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*` of §3.4.3); every type requires the XML `Char`
production [2] (XML 1.0; the choice between XML 1.0 and 1.1 is implementation-defined, §1.3).
anyURI, string, xml, html, json and anyAtomicType accept every string of `Char`s.
Remaining simplification: the value of a float or double literal with more significant
digits than the binary type holds is kept exact (IEEE 754 rounding is not modelled), so its
canonical form can differ from the XSD one. -/

/-- XML 1.0 (Fifth Edition) [2] `Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] |
    [#x10000-#x10FFFF]`; XSD 1.1 §3.2.1.2: the lexical space of anySimpleType is `Char*`. -/
def isXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n = 0x9 || n = 0xA || n = 0xD || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0x10FFFF)

def spanDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if isDigit c then let (a, b) := spanDigits cs; (c :: a, b) else ([], c :: cs)

/-- Optional sign. -/
def takeSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- XSD decimal lexical: `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)`. -/
def lexDecimal (l : List Char) : Option Dec :=
  let (neg, r) := takeSign l
  let (ip, r) := spanDigits r
  let (fp, r, dot) := match r with
    | '.' :: r' => let (f, r'') := spanDigits r'; (f, r'', true)
    | _ => ([], r, false)
  if !r.isEmpty || (ip.isEmpty && fp.isEmpty) || (ip.isEmpty && !dot) then none else
  let m : Int := digitsToNat (ip ++ fp)
  some ⟨if neg then -m else m, -(fp.length : Int)⟩

/-- XSD integer lexical: `[\-+]?[0-9]+`. -/
def lexInteger (l : List Char) : Option Int :=
  let (neg, r) := takeSign l
  if r.isEmpty || !allL isDigit r then none else
  let n : Int := digitsToNat r
  some (if neg then -n else n)

/-- Float/double values: finite decimals or the special values. -/
inductive FVal where
  | fin (d : Dec)
  | posInf | negInf | nan
  deriving DecidableEq, Repr

/-- XSD double/float lexical: decimal with optional exponent `[eE][+-]?[0-9]+`, or `INF`,
    `+INF`, `-INF`, `NaN` (XML Schema 1.1). -/
def lexDouble (l : List Char) : Option FVal :=
  if l = (chars "INF") || l = (chars "+INF") then some .posInf
  else if l = (chars "-INF") then some .negInf
  else if l = (chars "NaN") then some .nan
  else
    let parts := splitOnL ['E'] (l.map fun c => if c = 'e' then 'E' else c)
    match parts with
    | [m] => (lexDecimal m).map .fin
    | [m, e] => match lexDecimal m, lexInteger e with
      | some d, some x => some (.fin ⟨d.mant, d.exp + x⟩)
      | _, _ => none
    | _ => none

def FVal.canon : FVal → String
  | .fin d => d.canonDouble
  | .posInf => "INF" | .negInf => "-INF" | .nan => "NaN"

/-- Range of the integer types (XML Schema 1.1 Part 2 §3.4.13-3.4.25). -/
def intRange (b : Builtin) (i : Int) : Bool :=
  match b with
  | .long => -9223372036854775808 ≤ i && i ≤ 9223372036854775807
  | .int => -2147483648 ≤ i && i ≤ 2147483647
  | .short => -32768 ≤ i && i ≤ 32767
  | .byte => -128 ≤ i && i ≤ 127
  | .nonNegativeInteger => 0 ≤ i
  | .positiveInteger => 1 ≤ i
  | .unsignedLong => 0 ≤ i && i ≤ 18446744073709551615
  | .unsignedInt => 0 ≤ i && i ≤ 4294967295
  | .unsignedShort => 0 ≤ i && i ≤ 65535
  | .unsignedByte => 0 ≤ i && i ≤ 255
  | .nonPositiveInteger => i ≤ 0
  | .negativeInteger => i ≤ -1
  | _ => true

def isLeap (y : Int) : Bool := (y % 4 = 0 && y % 100 ≠ 0) || y % 400 = 0

def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 || m = 6 || m = 9 || m = 11 then 30 else 31

/-- Exactly `n` digits. -/
def takeN (n : Nat) (l : List Char) : Option (Nat × List Char) :=
  let d := l.take n
  if d.length = n && allL isDigit d then some (digitsToNat d, l.drop n) else none

/-- Year: `-?([1-9][0-9]{3,}|0[0-9]{3})`. -/
def lexYear (l : List Char) : Option (Int × List Char) :=
  let (neg, r) := match l with | '-' :: r => (true, r) | r => (false, r)
  let (ds, rest) := spanDigits r
  if ds.length < 4 || (ds.length > 4 && ds.headD '0' = '0') then none else
  let y : Int := digitsToNat ds
  some (if neg then -y else y, rest)

/-- Timezone: empty, `Z`, or `(+|-)hh:mm` with hh ≤ 14 (and mm = 00 when hh = 14).
    Returns the canonical text. -/
def lexTz (l : List Char) : Option (List Char) :=
  match l with
  | [] => some []
  | ['Z'] => some ['Z']
  | s :: rest =>
    if s ≠ '+' && s ≠ '-' then none else
    match takeN 2 rest with
    | some (h, ':' :: r) => match takeN 2 r with
      | some (m, []) => if h < 14 && m < 60 || h = 14 && m = 0 then
          (if h = 0 && m = 0 then some ['Z'] else some l) else none
      | _ => none
    | _ => none

/-- Date `yyyy-mm-dd` part; returns (year, month, day, rest). -/
def lexDatePart (l : List Char) : Option (Int × Nat × Nat × List Char) :=
  match lexYear l with
  | some (y, '-' :: r) => match takeN 2 r with
    | some (m, '-' :: r) => match takeN 2 r with
      | some (d, r) => if 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth y m then some (y, m, d, r) else none
      | none => none
    | _ => none
  | _ => none

/-- Strip trailing zeros of a fraction (and the dot if nothing remains). -/
def canonFrac (f : List Char) : List Char :=
  let t := (dropWhileZ f.reverse).reverse
  if t.isEmpty then [] else '.' :: t
where dropWhileZ : List Char → List Char
  | '0' :: r => dropWhileZ r
  | r => r

/-- Time `hh:mm:ss(.s+)?` or `endOfDayFrag ::= '24:00:00' ('.' '0'+)?`; returns (canonical
    text, rest, end-of-day flag).  XSD 1.1 §3.3.8.2 Note: "The lexical mapping maps '00:00:00'
    and '24:00:00' to the same value, namely midnight"; for dateTime, `newDateTime(..., 24, 0,
    0, tz)` is midnight of the next day (§E.3.5): the flag tells `lexDateTime` to advance the
    date. -/
def lexTimePart (l : List Char) : Option (List Char × List Char × Bool) :=
  match takeN 2 l with
  | some (h, ':' :: r) => match takeN 2 r with
    | some (mi, ':' :: r) => match takeN 2 r with
      | some (s, r) =>
        let (frac, rest) := match r with
          | '.' :: r' => let (f, r'') := spanDigits r'; (some f, r'')
          | _ => (none, r)
        let fracOk := match frac with | some f => !f.isEmpty | none => true
        let fracNonZero := match frac with | some f => f.any (· ≠ '0') | none => false
        let ok := fracOk && mi < 60 && s < 60 && (h < 24 || (h = 24 && mi = 0 && s = 0 && !fracNonZero))
        if !ok then none
        else if h = 24 then some (chars "00:00:00", rest, true)
        else some (padZero 2 (natToDigits h) ++ [':'] ++ padZero 2 (natToDigits mi) ++ [':'] ++
            padZero 2 (natToDigits s) ++ canonFrac (frac.getD []), rest, false)
      | none => none
    | _ => none
  | _ => none

def yearText (y : Int) : List Char :=
  (if y < 0 then ['-'] else []) ++ padZero 4 (natToDigits y.natAbs)

def dateText (y : Int) (m d : Nat) : List Char :=
  yearText y ++ ['-'] ++ padZero 2 (natToDigits m) ++ ['-'] ++ padZero 2 (natToDigits d)

def lexDate (l : List Char) : Option (List Char) :=
  match lexDatePart l with
  | some (y, m, d, r) => (lexTz r).map (dateText y m d ++ ·)
  | none => none

def lexTime (l : List Char) : Option (List Char) :=
  match lexTimePart l with
  | some (t, r, _) => (lexTz r).map (t ++ ·)
  | none => none

/-- The day after (y, m, d) (used for `24:00:00` in a dateTime). -/
def nextDay (y : Int) (m d : Nat) : Int × Nat × Nat :=
  if d < daysInMonth y m then (y, m, d + 1) else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)

def lexDateTime (requireTz : Bool) (l : List Char) : Option (List Char) :=
  match lexDatePart l with
  | some (y, m, d, 'T' :: r) => match lexTimePart r with
    | some (t, r', eod) => match lexTz r' with
      | some tz =>
        let (y, m, d) := if eod then nextDay y m d else (y, m, d)
        if requireTz && tz.isEmpty then none else some (dateText y m d ++ ['T'] ++ t ++ tz)
      | none => none
    | none => none
  | _ => none

def lexGYear (l : List Char) : Option (List Char) :=
  match lexYear l with
  | some (y, r) => (lexTz r).map (yearText y ++ ·)
  | none => none

def lexGYearMonth (l : List Char) : Option (List Char) :=
  match lexYear l with
  | some (y, '-' :: r) => match takeN 2 r with
    | some (m, r) => if 1 ≤ m && m ≤ 12 then (lexTz r).map (yearText y ++ ['-'] ++ padZero 2 (natToDigits m) ++ ·) else none
    | none => none
  | _ => none

def lexGMonth (l : List Char) : Option (List Char) :=
  match l with
  | '-' :: '-' :: r => match takeN 2 r with
    | some (m, r) => if 1 ≤ m && m ≤ 12 then (lexTz r).map ((chars "--") ++ padZero 2 (natToDigits m) ++ ·) else none
    | none => none
  | _ => none

def lexGDay (l : List Char) : Option (List Char) :=
  match l with
  | '-' :: '-' :: '-' :: r => match takeN 2 r with
    | some (d, r) => if 1 ≤ d && d ≤ 31 then (lexTz r).map ((chars "---") ++ padZero 2 (natToDigits d) ++ ·) else none
    | none => none
  | _ => none

def lexGMonthDay (l : List Char) : Option (List Char) :=
  match l with
  | '-' :: '-' :: r => match takeN 2 r with
    | some (m, '-' :: r) => match takeN 2 r with
      | some (d, r) => if 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth 2000 m then
          (lexTz r).map ((chars "--") ++ padZero 2 (natToDigits m) ++ ['-'] ++ padZero 2 (natToDigits d) ++ ·) else none
      | none => none
    | _ => none
  | _ => none

/-- Duration fields `nY nM nD T nH nM nS` (seconds may have a fraction); `ym`/`dt` say
    whether year-month / day-time fields are allowed. -/
def lexDurationFields (ym dt : Bool) (l : List Char) : Bool :=
  let l := match l with | '-' :: r => r | r => r
  match l with
  | 'P' :: r =>
    let step : List Char → List Char → Option (Bool × List Char) := fun des r =>
      -- read an optional `n<d>` for one of the designators `des`
      let (ds, r') := spanDigits r
      match r' with
      | c :: r'' => if !ds.isEmpty && des.contains c then some (true, r'') else some (false, r)
      | [] => some (false, r)
    let (y, r) := ((step ['Y'] r).getD (false, r))
    let (mo, r) := ((step ['M'] r).getD (false, r))
    let (d, r) := ((step ['D'] r).getD (false, r))
    let dateOk := (!y && !mo || ym) && (!d || dt)
    match r with
    | [] => dateOk && (y || mo || d)
    | 'T' :: r =>
      let (h, r) := ((step ['H'] r).getD (false, r))
      let (mi, r) := ((step ['M'] r).getD (false, r))
      let (ds, r') := spanDigits r
      let (sec, r) := match r' with
        | ['S'] => (!ds.isEmpty, [])
        | '.' :: r'' => let (fs, r3) := spanDigits r''
                        if r3 = ['S'] && !fs.isEmpty && !ds.isEmpty then (true, []) else (false, r)
        | _ => (false, r)
      dateOk && dt && r.isEmpty && (h || mi || sec)
    | _ => false
  | _ => false

/-- Sum of two decimals. -/
def Dec.plus (a b : Dec) : Dec :=
  let e := min a.exp b.exp
  ⟨a.mant * (pow10 (a.exp - e).toNat : Int) + b.mant * (pow10 (b.exp - e).toNat : Int), e⟩

/-- XSD 1.1 §3.3.6.1 "Duration values can be modelled as two-property tuples. Each value
    consists of an integer number of months and a decimal number of seconds."  The value of a
    duration literal already accepted by `lexDurationFields` (§E.2 `durationMap`: Y×12 + M
    months; D×86400 + H×3600 + M×60 + S seconds; a leading `-` negates both).  Fuel: the
    length of the literal. -/
def durFieldsAux : Nat → Bool → List Char → Int → Dec → Option (Int × Dec)
  | 0, _, _, _, _ => none
  | _ + 1, _, [], mo, s => some (mo, s)
  | f + 1, _, 'T' :: r, mo, s => durFieldsAux f true r mo s
  | f + 1, inT, l, mo, s =>
    let (ip, r) := spanDigits l
    let (fp, dot, r) : List Char × Bool × List Char := match r with
      | '.' :: r' => let (x, y) := spanDigits r'; (x, true, y)
      | _ => ([], false, r)
    let n : Int := digitsToNat ip
    match r with
    | c :: r' =>
      if ip.isEmpty then none
      else if !inT && !dot && c = 'Y' then durFieldsAux f inT r' (mo + 12 * n) s
      else if !inT && !dot && c = 'M' then durFieldsAux f inT r' (mo + n) s
      else if !inT && !dot && c = 'D' then durFieldsAux f inT r' mo (Dec.plus s ⟨86400 * n, 0⟩)
      else if inT && !dot && c = 'H' then durFieldsAux f inT r' mo (Dec.plus s ⟨3600 * n, 0⟩)
      else if inT && !dot && c = 'M' then durFieldsAux f inT r' mo (Dec.plus s ⟨60 * n, 0⟩)
      else if inT && c = 'S' then
        durFieldsAux f inT r' mo (Dec.plus s ⟨(digitsToNat (ip ++ fp) : Int), -(fp.length : Int)⟩)
      else none
    | [] => none

def durValue (l : List Char) : Option (Int × Dec) :=
  let (neg, r) := match l with | '-' :: r => (true, r) | r => (false, r)
  match r with
  | 'P' :: r => (durFieldsAux (r.length + 1) false r 0 ⟨0, 0⟩).map fun (m, s) =>
      if neg then (-m, ⟨-s.mant, s.exp⟩) else (m, s)
  | _ => none

/-- Integer part and canonical fraction (`.ddd` without trailing zeros, or empty) of the
    absolute value of a decimal. -/
def decIntFrac (d : Dec) : Nat × List Char :=
  let m := d.mant.natAbs
  if d.exp ≥ 0 then (m * pow10 d.exp.toNat, [])
  else
    let k := (-d.exp).toNat
    (m / pow10 k, canonFrac (padZero k (natToDigits (m % pow10 k))))

/-- XSD 1.1 §E.2 `duYearMonthCanonicalFragmentMap`: "yY mM" when neither is zero, "yY" when
    m is zero, "mM" when y is zero. -/
def duYearMonthFrag (am : Nat) : List Char :=
  let y := am / 12
  let mo := am % 12
  if y ≠ 0 && mo ≠ 0 then natToDigits y ++ ['Y'] ++ natToDigits mo ++ ['M']
  else if y ≠ 0 then natToDigits y ++ ['Y'] else natToDigits mo ++ ['M']

/-- XSD 1.1 `duDayTimeCanonicalFragmentMap` with `duDayCanonicalFragmentMap`,
    `duTimeCanonicalFragmentMap`, `duHourCanonicalFragmentMap`,
    `duMinuteCanonicalFragmentMap`, `duSecondCanonicalFragmentMap`: d = ss div 86400,
    h = (ss mod 86400) div 3600, m = (ss mod 3600) div 60, s = ss mod 60; "'T0S' when ss is
    zero". -/
def duDayTimeFrag (s : Dec) : List Char :=
  let (ss, frac) := decIntFrac s
  if ss = 0 && frac.isEmpty then chars "T0S" else
  let d := ss / 86400
  let h := (ss % 86400) / 3600
  let mi := (ss % 3600) / 60
  let sec := ss % 60
  let dayF := if d ≠ 0 then natToDigits d ++ ['D'] else []
  let secF := if sec = 0 && frac.isEmpty then [] else natToDigits sec ++ frac ++ ['S']
  let timeF := if h = 0 && mi = 0 && sec = 0 && frac.isEmpty then [] else
    ['T'] ++ (if h ≠ 0 then natToDigits h ++ ['H'] else []) ++
      (if mi ≠ 0 then natToDigits mi ++ ['M'] else []) ++ secF
  dayF ++ timeF

/-- XSD 1.1 `durationCanonicalMap`, `yearMonthDurationCanonicalMap` (`ym`),
    `dayTimeDurationCanonicalMap` (`dt`): "sgn be '-' if m or s is negative"; for duration
    "sgn & 'P' & duYearMonthCanonicalFragmentMap(|m|) & duDayTimeCanonicalFragmentMap(|s|)
    when neither m nor s is zero, ... (|m|) when m is not zero but s is, and ... (|s|) when m
    is zero". -/
def durCanon (b : Builtin) (m : Int) (s : Dec) : List Char :=
  let sgn : List Char := if m < 0 || s.mant < 0 then ['-'] else []
  let sZero := s.mant = 0
  if b = .yearMonthDuration then sgn ++ ['P'] ++ duYearMonthFrag m.natAbs
  else if b = .dayTimeDuration then sgn ++ ['P'] ++ duDayTimeFrag s
  else if m ≠ 0 && !sZero then sgn ++ ['P'] ++ duYearMonthFrag m.natAbs ++ duDayTimeFrag s
  else if m ≠ 0 then sgn ++ ['P'] ++ duYearMonthFrag m.natAbs
  else sgn ++ ['P'] ++ duDayTimeFrag s

def hexOk (l : List Char) : Bool := l.length % 2 = 0 && allL (fun c => (hexVal c).isSome) l

/-- XSD 1.1 §3.3.16 [34] `B64char ::= [A-Za-z0-9+/]`. -/
def isB64Char (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || isDigit c || c = '+' || c = '/'
/-- [36] `B16char ::= [AEIMQUYcgkosw048]`. -/
def isB16Char (c : Char) : Bool := (chars "AEIMQUYcgkosw048").contains c
/-- [38] `B04char ::= [AQgw]`. -/
def isB04Char (c : Char) : Bool := (chars "AQgw").contains c

/-- XSD 1.1 §3.3.16 [27]-[38]: `Base64Binary ::= (B64quad* B64final)?`, `B64quad ::= (B64 B64
    B64 B64)`, `B64final ::= B64finalquad | Padded16 | Padded8`, `B64finalquad ::= (B64 B64 B64
    B64char)`, `Padded16 ::= B64 B64 B16 '='`, `Padded8 ::= B64 B04 '=' #x20? '='`, `B64 ::=
    B64char #x20?`, `B16 ::= B16char #x20?`, `B04 ::= B04char #x20?`.  Equivalently: no
    leading or trailing space, no two spaces in a row, and, with the spaces removed, a multiple
    of four characters from the alphabet whose end is a plain quad, `B16char '='` or
    `B04char '=='`. -/
def base64Ok (l : List Char) : Bool :=
  let spacing := l.headD 'A' ≠ ' ' && l.getLastD 'A' ≠ ' ' && !containsL [' ', ' '] l
  let d := l.filter (· ≠ ' ')
  spacing && d.length % 4 = 0 &&
  (match d.reverse with
   | [] => true
   | '=' :: '=' :: b04 :: rest => isB04Char b04 && allL isB64Char rest
   | '=' :: b16 :: rest => isB16Char b16 && allL isB64Char rest
   | rest => allL isB64Char rest)

/-- XML 1.0 (Fifth Edition) [4] `NameStartChar ::= ":" | [A-Z] | "_" | [a-z] | [#xC0-#xD6] |
    [#xD8-#xF6] | [#xF8-#x2FF] | [#x370-#x37D] | [#x37F-#x1FFF] | [#x200C-#x200D] |
    [#x2070-#x218F] | [#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] |
    [#x10000-#xEFFFF]` (the same production as XML 1.1). -/
def isNameStart (c : Char) : Bool :=
  let n := c.toNat
  c = ':' || ('A' ≤ c && c ≤ 'Z') || c = '_' || ('a' ≤ c && c ≤ 'z') ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 (Fifth Edition) [4a] `NameChar ::= NameStartChar | "-" | "." | [0-9] | #xB7 |
    [#x0300-#x036F] | [#x203F-#x2040]`. -/
def isNameChar (c : Char) : Bool :=
  let n := c.toNat
  isNameStart c || c = '-' || c = '.' || isDigit c || n = 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

def nameOk (l : List Char) : Bool :=
  match l with | c :: cs => isNameStart c && allL isNameChar cs | [] => false

def ncnameOk (l : List Char) : Bool := nameOk l && !l.contains ':'

def tokenOk (l : List Char) : Bool :=
  !l.any (fun c => c = '\r' || c = '\n' || c = '\t') && trimL l = l && !containsL [' ', ' '] l

/-- XSD 1.1 §3.4.3 language: "the set of all strings that are valid language identifiers as
    defined [in BCP 47]", with the lexical space given by the pattern
    `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`.  `isLangTagSimple` (Core) checks exactly this pattern
    (ASCII letters and digits; `Char.isAlpha` is ASCII-only). -/
def languageOk (s : String) : Bool := isLangTagSimple s

/-- Lexical check and canonical form for a built-in datatype.  Every type requires XML
    `Char`s (anySimpleType, §3.2.1.2). -/
def lexCanon (b : Builtin) (s : String) : Option String :=
  let l := (chars s)
  if !allL isXmlChar l then none
  else if b.isA .integer then
    match lexInteger l with
    | some i => if intRange b i then some (intCanon i) else none
    | none => none
  else if b = .decimal then (lexDecimal l).map Dec.canonDecimal
  else if b = .double || b = .float then (lexDouble l).map FVal.canon
  else if b = .boolean then
    if s = "true" || s = "1" then some "true" else if s = "false" || s = "0" then some "false" else none
  else if b = .date then (lexDate l).map String.ofList
  else if b = .time then (lexTime l).map String.ofList
  else if b = .dateTime then (lexDateTime false l).map String.ofList
  else if b = .dateTimeStamp then (lexDateTime true l).map String.ofList
  else if b = .gYear then (lexGYear l).map String.ofList
  else if b = .gYearMonth then (lexGYearMonth l).map String.ofList
  else if b = .gMonth then (lexGMonth l).map String.ofList
  else if b = .gDay then (lexGDay l).map String.ofList
  else if b = .gMonthDay then (lexGMonthDay l).map String.ofList
  else if b = .duration || b = .yearMonthDuration || b = .dayTimeDuration then
    let ym := b ≠ .dayTimeDuration
    let dt := b ≠ .yearMonthDuration
    if lexDurationFields ym dt l then (durValue l).map (fun (m, sec) => String.ofList (durCanon b m sec)) else none
  else if b = .hexBinary then if hexOk l then some (String.ofList (l.map Char.toUpper)) else none
  else if b = .base64Binary then if base64Ok l then some (String.ofList (l.filter (· ≠ ' '))) else none
  else if b = .normalizedString then if l.any (fun c => c = '\r' || c = '\n' || c = '\t') then none else some s
  else if b = .token then if tokenOk l then some s else none
  else if b = .NMTOKEN then if !l.isEmpty && allL isNameChar l then some s else none
  else if b = .Name then if nameOk l then some s else none
  else if b = .NCName then if ncnameOk l then some s else none
  else if b = .QName then
    (match splitOnL [':'] l with
     | [x] => if ncnameOk x then some s else none
     | [p, x] => if ncnameOk p && ncnameOk x then some s else none
     | _ => none)
  else if b = .language then if languageOk s then some s else none
  else some s

example : lexCanon .integer "+007" = some "7" := by decide +kernel
example : lexCanon .byte "128" = none := by decide +kernel
example : lexCanon .decimal "1.50" = some "1.5" := by decide +kernel
example : lexCanon .decimal "1E3" = none := by decide +kernel
example : lexCanon .double "1E6" = some "1.0E6" := by decide +kernel
example : lexCanon .boolean "1" = some "true" := by decide +kernel
example : lexCanon .date "2010-10-18" = some "2010-10-18" := by decide +kernel
example : lexCanon .date "2010-02-29" = none := by decide +kernel
example : lexCanon .dateTime "2015-03-15T15:02:37.1430+00:00" = some "2015-03-15T15:02:37.143Z" := by decide +kernel
example : lexCanon .duration "P1Y1D" = some "P1Y1D" := by decide +kernel
example : lexCanon .duration "PT2H30M" = some "PT2H30M" := by decide +kernel
example : lexCanon .duration "P1YT" = none := by decide +kernel
example : lexCanon .yearMonthDuration "P1D" = none := by decide +kernel
example : lexCanon .dayTimeDuration "P1DT2H" = some "P1DT2H" := by decide +kernel
example : lexCanon .gYear "2015" = some "2015" := by decide +kernel

/-! ## Model §4.6.1 Length constraints -/

/-- "if the value is a string or one of its subtypes, its length is the number of characters
    (ie [UNICODE] code points) in the value. if the value is of a binary type, its length is
    the number of bytes in the binary value."  Applied to the canonical form. -/
def valueLength (b : Builtin) (lex : String) : Nat :=
  if b = .hexBinary then slen lex / 2
  else if b = .base64Binary then
    let l := (chars lex).filter (· ≠ ' ')
    let pad := (l.filter (· = '=')).length
    l.length / 4 * 3 - pad
  else slen lex

/-! ## Model §4.6.2 Value constraints: the order used ("as defined in [xmlschema11-2]")

Completion pass (December 2026): the order of XML Schema 1.1 Part 2 is transcribed: date/time
values by `timeOnTimeline` (§E.3.4) with the rule for a missing timezone offset (§D.2.1),
durations by the four reference dateTimes of §3.3.6.1. -/

/-- XSD 1.1 §D.2.1 "The Seven-property Model": year, month, day, hour, minute, second (a
    decimal), timezoneOffset (minutes); each may be absent. -/
structure DT7 where
  year : Option Int := none
  month : Option Nat := none
  day : Option Nat := none
  hour : Option Nat := none
  minute : Option Nat := none
  second : Option Dec := none
  tz : Option Int := none
  deriving DecidableEq, Repr

/-- `timezoneFrag` (or nothing) to the timezoneOffset in minutes. -/
def tzMinutes : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | s :: rest =>
    match takeN 2 rest with
    | some (h, ':' :: r) => match takeN 2 r with
      | some (m, []) =>
        let v : Int := ((h * 60 + m : Nat) : Int)
        if s = '-' then some (some (-v)) else if s = '+' then some (some v) else none
      | _ => none
    | _ => none

/-- `hourFrag ':' minuteFrag ':' secondFrag`: (hour, minute, second as a decimal, rest). -/
def timeFields (l : List Char) : Option (Nat × Nat × Dec × List Char) :=
  match takeN 2 l with
  | some (h, ':' :: r) => match takeN 2 r with
    | some (mi, ':' :: r) => match takeN 2 r with
      | some (s, '.' :: r') =>
        let (f, r'') := spanDigits r'
        some (h, mi, ⟨(digitsToNat (padZero 2 (natToDigits s) ++ f) : Int), -(f.length : Int)⟩, r'')
      | some (s, r) => some (h, mi, ⟨(s : Int), 0⟩, r)
      | none => none
    | _ => none
  | _ => none

/-- The seven-property value of a (canonical) literal of a date/time type. -/
def dtProps (b : Builtin) (l : List Char) : Option DT7 :=
  let withTz (v : DT7) (r : List Char) : Option DT7 := (tzMinutes r).map fun tz => { v with tz := tz }
  if b = .date then
    match lexDatePart l with
    | some (y, m, d, r) => withTz { year := some y, month := some m, day := some d } r
    | none => none
  else if b = .dateTime || b = .dateTimeStamp then
    match lexDatePart l with
    | some (y, m, d, 'T' :: r) => match timeFields r with
      | some (h, mi, s, r) =>
        withTz { year := some y, month := some m, day := some d, hour := some h, minute := some mi, second := some s } r
      | none => none
    | _ => none
  else if b = .time then
    match timeFields l with
    | some (h, mi, s, r) => withTz { hour := some h, minute := some mi, second := some s } r
    | none => none
  else if b = .gYear then
    match lexYear l with
    | some (y, r) => withTz { year := some y } r
    | none => none
  else if b = .gYearMonth then
    match lexYear l with
    | some (y, '-' :: r) => match takeN 2 r with
      | some (m, r) => withTz { year := some y, month := some m } r
      | none => none
    | _ => none
  else if b = .gMonth then
    match l with
    | '-' :: '-' :: r => match takeN 2 r with
      | some (m, r) => withTz { month := some m } r
      | none => none
    | _ => none
  else if b = .gDay then
    match l with
    | '-' :: '-' :: '-' :: r => match takeN 2 r with
      | some (d, r) => withTz { day := some d } r
      | none => none
    | _ => none
  else if b = .gMonthDay then
    match l with
    | '-' :: '-' :: r => match takeN 2 r with
      | some (m, '-' :: r) => match takeN 2 r with
        | some (d, r) => withTz { month := some m, day := some d } r
        | none => none
      | _ => none
    | _ => none
  else none

/-- `Sum[m < mo] daysInMonth(y, m)` for m = 1 … mo − 1. -/
def daysBefore (y : Int) (mo : Nat) : Nat :=
  ((List.range (mo - 1)).map (fun i => daysInMonth y (i + 1))).foldl (· + ·) 0

/-- XSD 1.1 §E.3.4 `timeOnTimeline`: "yr be 1971 when dt's year is absent, and dt's year − 1
    otherwise, mo be 12 or dt's month, similarly, da be daysInMonth(yr+1, mo) − 1 or (dt's
    day) − 1, similarly, hr be 0 or dt's hour, ..., se be 0 or dt's second.  1. Subtract
    timezoneOffset from mi when timezoneOffset is not absent.  2. Set ToTl to 31536000 × yr.
    3. Add 86400 × (yr div 400 − yr div 100 + yr div 4) ... Add 86400 × Sum[m < mo]
    daysInMonth(yr + 1, m) ... Add 86400 × da.  4. Add 3600 × hr + 60 × mi + se."  (`/` on
    `Int` is floor division for a positive divisor, as `div` in XSD.) -/
def timeOnTimeline (dt : DT7) : Dec :=
  let yr : Int := match dt.year with | some y => y - 1 | none => 1971
  let mo : Nat := dt.month.getD 12
  let da : Int := match dt.day with | some d => (d : Int) - 1 | none => (daysInMonth (yr + 1) mo : Int) - 1
  let hr : Int := (dt.hour.getD 0 : Nat)
  let mi : Int := (dt.minute.getD 0 : Nat) - dt.tz.getD 0
  let whole : Int := 31536000 * yr + 86400 * (yr / 400 - yr / 100 + yr / 4) +
    86400 * (daysBefore (yr + 1) mo : Int) + 86400 * da + 3600 * hr + 60 * mi
  Dec.plus ⟨whole, 0⟩ (dt.second.getD ⟨0, 0⟩)

/-- XSD 1.1 §D.2.1 (time on timeline): "Values from any one date/time datatype ... are ordered
    the same as their timeOnTimeline values, except that if one value's timezoneOffset is
    absent and the other's is not, and using maximum and minimum timezoneOffset values for the
    one whose timezoneOffset is actually absent changes the resulting (strict) inequality, the
    original two values are incomparable" (maximum and minimum: ±840 minutes). -/
def dtCmp (p q : DT7) : Option Ordering :=
  let c (a b : DT7) : Ordering := (timeOnTimeline a).cmp (timeOnTimeline b)
  match p.tz, q.tz with
  | none, some _ =>
    let a := c { p with tz := some 840 } q
    let b := c { p with tz := some (-840) } q
    if a = b then some a else none
  | some _, none =>
    let a := c p { q with tz := some 840 }
    let b := c p { q with tz := some (-840) }
    if a = b then some a else none
  | _, _ => some (c p q)

/-- XSD 1.1 §3.3.6.1: "the equality or order of two duration values is determined by adding
    each duration in the pair to each of the following four dateTime values:
    1696-09-01T00:00:00Z, 1697-02-01T00:00:00Z, 1903-03-01T00:00:00Z, 1903-07-01T00:00:00Z". -/
def durRefs : List (Int × Nat) := [(1696, 9), (1697, 2), (1903, 3), (1903, 7)]

/-- The time on timeline of `y-mo-01T00:00:00Z + (m months, s seconds)` (§E.3.3
    `dateTimePlusDuration`: months are added to year and month first, the day (1) stays
    valid, then the seconds are added). -/
def durPlusOnTimeline (y : Int) (mo : Nat) (m : Int) (s : Dec) : Dec :=
  let total : Int := y * 12 + ((mo : Int) - 1) + m
  let yN : Int := total / 12
  let moN : Nat := (total % 12).toNat + 1
  let start : DT7 := { year := some yN, month := some moN, day := some 1, hour := some 0,
                       minute := some 0, second := some ⟨0, 0⟩, tz := some 0 }
  Dec.plus (timeOnTimeline start) s

/-- "If all four resulting dateTime value pairs are ordered the same way (less than, equal, or
    greater than), then the original pair of duration values is ordered the same way;
    otherwise the original pair is incomparable." -/
def durCmp (m1 : Int) (s1 : Dec) (m2 : Int) (s2 : Dec) : Option Ordering :=
  let cs := durRefs.map fun (y, mo) => (durPlusOnTimeline y mo m1 s1).cmp (durPlusOnTimeline y mo m2 s2)
  match cs with
  | c :: rest => if rest.all (fun d => decide (d = c)) then some c else none
  | [] => none

/-- A key used to compare values of the ordered types.  (Completion pass: the constructor
    `fields`, which compared date/time fields ignoring timezones, is replaced by `dt`; `dur`
    now holds the XSD value (months, seconds) instead of a componentwise key.) -/
inductive OrdKey where
  | num (v : FVal)
  | dt (v : DT7)
  | dur (months : Int) (seconds : Dec)
  deriving DecidableEq, Repr

/-- Order key of a canonical value of base `b` (none for unordered types). -/
def ordKey (b : Builtin) (lex : String) : Option OrdKey :=
  let l := (chars lex)
  if b.isA .decimal then (lexDecimal l).map (fun d => .num (.fin d))
  else if b = .double || b = .float then (lexDouble l).map .num
  else if b.isDateTime then (dtProps b l).map .dt
  else if b.isDuration then (durValue l).map (fun (m, s) => .dur m s)
  else none

def cmpFVal : FVal → FVal → Option Ordering
  | .nan, _ => none
  | _, .nan => none
  | .negInf, .negInf => some .eq
  | .posInf, .posInf => some .eq
  | .negInf, _ => some .lt
  | _, .negInf => some .gt
  | .posInf, _ => some .gt
  | _, .posInf => some .lt
  | .fin a, .fin b => some (a.cmp b)

/-- Comparison of two keys; `none` when incomparable (NaN, mixed kinds, a date/time value
    without timezone against one with a timezone within 14 hours, durations ordered
    differently from different reference dateTimes). -/
def OrdKey.cmp : OrdKey → OrdKey → Option Ordering
  | .num a, .num b => cmpFVal a b
  | .dt a, .dt b => dtCmp a b
  | .dur m1 s1, .dur m2 s2 => durCmp m1 s1 m2 s2
  | _, _ => none

/-- Compare two literals of base `b` (lexical check, canonical form, order). -/
def cmpLex (b : Builtin) (x y : String) : Option Ordering :=
  ((lexCanon b x).bind (ordKey b)).bind fun a => ((lexCanon b y).bind (ordKey b)).bind fun c => a.cmp c

example : (ordKey .decimal "1.5").bind (fun a => (ordKey .decimal "10").bind (fun b => a.cmp b)) = some .lt := by decide +kernel
example : (ordKey .date "2010-06-02").bind (fun a => (ordKey .date "2010-10-18").bind (fun b => a.cmp b)) = some .lt := by decide +kernel

/-! Checks of the completion pass, with expected values from the XML Schema 1.1 Part 2 text. -/

/-- §3.3.8 Note: "'05:00:00-03:00' and '10:00:00+02:00', now denote equal though distinct
    values", "23:00:00−03:00 > 02:00:00Z". -/
theorem time_tz_order : cmpLex .time "05:00:00-03:00" "10:00:00+02:00" = some .eq ∧
    cmpLex .time "23:00:00-03:00" "02:00:00Z" = some .gt := by decide +kernel

/-- §D.2.1: a value without timezone is incomparable with a timezoned value less than 14 hours
    away, comparable beyond ("the interval of incomparability is only 28 hours wide"). -/
theorem dateTime_missing_tz : cmpLex .dateTime "2010-01-01T00:00:00" "2010-01-01T12:00:00Z" = none ∧
    cmpLex .dateTime "2010-01-01T00:00:00" "2010-01-02T15:00:00Z" = some .lt ∧
    cmpLex .dateTime "2010-01-01T00:00:00Z" "2010-01-01T00:00:00" = none := by decide +kernel

/-- §2.2.3 Note: "P1M is incomparable with P31D"; §3.3.6.1 Note: "1697-02-01T00:00:00Z + P1M <
    1697-02-01T00:00:00Z + P30D, but 1903-03-01T00:00:00Z + P1M > 1903-03-01T00:00:00Z + P30D, so
    that P1M <> P30D". -/
theorem duration_partial_order : cmpLex .duration "P1M" "P31D" = none ∧ cmpLex .duration "P1M" "P30D" = none ∧
    (durPlusOnTimeline 1697 2 1 ⟨0, 0⟩).cmp (durPlusOnTimeline 1697 2 0 ⟨30 * 86400, 0⟩) = .lt ∧
    (durPlusOnTimeline 1903 3 1 ⟨0, 0⟩).cmp (durPlusOnTimeline 1903 3 0 ⟨30 * 86400, 0⟩) = .gt := by decide +kernel

/-- Durations that are comparable: P1Y > P364D, P1D = PT24H, PT1H < PT61M. -/
example : cmpLex .duration "P1Y" "P364D" = some .gt ∧ cmpLex .duration "P1D" "PT24H" = some .eq ∧
    cmpLex .dayTimeDuration "PT1H" "PT61M" = some .lt := by decide +kernel

/-- `durationCanonicalMap` (§E.2) applied by hand: PT36H ↦ P1DT12H, P13M ↦ P1Y1M, P0D ↦ PT0S,
    -PT0.50S ↦ -PT0.5S, P1Y0M0DT0H ↦ P1Y; yearMonthDuration P0Y ↦ P0M. -/
example : lexCanon .duration "PT36H" = some "P1DT12H" ∧ lexCanon .duration "P13M" = some "P1Y1M" ∧
    lexCanon .duration "P0D" = some "PT0S" ∧ lexCanon .duration "-PT0.50S" = some "-PT0.5S" ∧
    lexCanon .duration "P1Y0M0DT0H" = some "P1Y" ∧ lexCanon .yearMonthDuration "P0Y" = some "P0M" ∧
    lexCanon .dayTimeDuration "PT90M" = some "PT1H30M" := by decide +kernel

/-- `endOfDayFrag`: 24:00:00 is midnight (of the next day for dateTime); §3.3.8.2 Note. -/
example : lexCanon .time "24:00:00" = some "00:00:00" ∧
    lexCanon .dateTime "2010-12-31T24:00:00Z" = some "2011-01-01T00:00:00Z" ∧
    lexCanon .dateTime "2012-02-28T24:00:00" = some "2012-02-29T00:00:00" ∧
    lexCanon .time "24:00:01" = none := by decide +kernel

/-- base64Binary grammar [27]-[38]: `YQ==` (Padded8), `YWI=` (Padded16), `YQ= =` (space between
    the pad characters), `YR==` (R is not a B04char), ` YQ==` (leading space) and `YQ=` (not a
    multiple of four). -/
example : lexCanon .base64Binary "YQ==" = some "YQ==" ∧ lexCanon .base64Binary "YWI=" = some "YWI=" ∧
    lexCanon .base64Binary "YQ= =" = some "YQ==" ∧ lexCanon .base64Binary "YR==" = none ∧
    lexCanon .base64Binary " YQ==" = none ∧ lexCanon .base64Binary "YQ=" = none := by decide +kernel

/-- XML Name productions: `é` (U+00E9) may start a Name, `×` (U+00D7) may not; `-a` is an
    NMTOKEN but not a Name; `a:b` is a Name and a QName, not an NCName. -/
example : lexCanon .Name "été" = some "été" ∧ lexCanon .Name "a×b" = none ∧ lexCanon .Name "-a" = none ∧
    lexCanon .NMTOKEN "-a" = some "-a" ∧ lexCanon .NCName "a:b" = none ∧ lexCanon .QName "a:b" = some "a:b" := by
  decide +kernel

/-- XML `Char`: U+0001 is not a character of any lexical space. -/
example : lexCanon .string "a\x01b" = none ∧ lexCanon .string "a\tb" = some "a\tb" := by decide +kernel


/-! ## Model §4.6 the datatype annotation -/

/-- Model §4.6 "The core annotations of a datatype": id, base, format, length, minimum
    length, maximum length, minimum, maximum, minimum exclusive, maximum exclusive (bounds
    kept as strings in the lexical space of the base), plus other annotations. -/
structure Datatype where
  id : Option String := none
  base : Builtin := .string
  format : Option Json := none
  length : Option Nat := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  minimum : Option String := none
  maximum : Option String := none
  minExclusive : Option String := none
  maxExclusive : Option String := none
  others : List (String × Json) := []
  deriving Inhabited

/-- The datatype annotation of a built-in type. -/
def Datatype.ofBuiltin (b : Builtin) : Datatype := { base := b }

/-- Model §4.6: "If the id of a datatype is that of a built-in datatype, the values of the
    other core annotations listed above MUST be consistent with the values defined in
    [xmlschema11-2] or above."  Checked for the base: the id's own type must be the base or a
    sub-type of it. -/
def Datatype.consistent (d : Datatype) : Bool :=
  match d.id.bind Builtin.ofIri with
  | some b => b.isA d.base
  | none => true

end Owl2Verify.SemWeb.Full.Csvw
