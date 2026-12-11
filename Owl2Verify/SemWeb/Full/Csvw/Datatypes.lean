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
representation; `none` otherwise.  STATUS: exact for the numeric types (with their ranges),
boolean, hexBinary, the date/time types (field ranges and days per month; the canonical
form only maps a zero timezone to `Z` and drops trailing fractional zeros, it does not
normalise `24:00:00`), and the three duration types (canonical = input); simplified (ASCII
approximation) for Name, NCName, NMTOKEN, QName, language and base64Binary; anyURI, string,
xml, html, json and anyAtomicType accept every string. -/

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

/-- Time `hh:mm:ss(.s+)?`; returns (canonical text, rest). -/
def lexTimePart (l : List Char) : Option (List Char × List Char) :=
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
        if ok then some (padZero 2 (natToDigits h) ++ [':'] ++ padZero 2 (natToDigits mi) ++ [':'] ++
            padZero 2 (natToDigits s) ++ canonFrac (frac.getD []), rest) else none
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
  | some (t, r) => (lexTz r).map (t ++ ·)
  | none => none

def lexDateTime (requireTz : Bool) (l : List Char) : Option (List Char) :=
  match lexDatePart l with
  | some (y, m, d, 'T' :: r) => match lexTimePart r with
    | some (t, r') => match lexTz r' with
      | some tz => if requireTz && tz.isEmpty then none else some (dateText y m d ++ ['T'] ++ t ++ tz)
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

def hexOk (l : List Char) : Bool := l.length % 2 = 0 && allL (fun c => (hexVal c).isSome) l

def base64Ok (l : List Char) : Bool :=
  let l := l.filter (· ≠ ' ')
  l.length % 4 = 0 && allL (fun c => c.isAlphanum && c.toNat < 128 || c = '+' || c = '/' || c = '=') l

def isNameStart (c : Char) : Bool := c.isAlpha || c = '_' || c = ':' || c.toNat ≥ 0xC0
def isNameChar (c : Char) : Bool := isNameStart c || isDigit c || c = '-' || c = '.' || c = '·'

def nameOk (l : List Char) : Bool :=
  match l with | c :: cs => isNameStart c && allL isNameChar cs | [] => false

def ncnameOk (l : List Char) : Bool := nameOk l && !l.contains ':'

def tokenOk (l : List Char) : Bool :=
  !l.any (fun c => c = '\r' || c = '\n' || c = '\t') && trimL l = l && !containsL [' ', ' '] l

/-- Lexical check and canonical form for a built-in datatype. -/
def lexCanon (b : Builtin) (s : String) : Option String :=
  let l := (chars s)
  if b.isA .integer then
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
  else if b = .duration then if lexDurationFields true true l then some s else none
  else if b = .yearMonthDuration then if lexDurationFields true false l then some s else none
  else if b = .dayTimeDuration then if lexDurationFields false true l then some s else none
  else if b = .hexBinary then if hexOk l then some (String.ofList (l.map Char.toUpper)) else none
  else if b = .base64Binary then if base64Ok l then some s else none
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
  else if b = .language then if isLangTagSimple s then some s else none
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

/-! ## Model §4.6.2 Value constraints: the order used ("as defined in [xmlschema11-2]") -/

/-- A key used to compare values of the ordered types. -/
inductive OrdKey where
  | num (v : FVal)
  /-- date/time values as the list of their numeric fields (year, month, day, hour, minute,
      second-digits, fraction scaled); SIMPLIFIED: timezones are ignored. -/
  | fields (xs : List Int)
  /-- durations as (months, seconds × 10^9); SIMPLIFIED: compared componentwise. -/
  | dur (months : Int) (nanos : Int)
  deriving DecidableEq, Repr

def numsOf (l : List Char) : List Int :=
  (splitOnL ['-'] (l.map fun c => if isDigit c then c else '-')).filterMap fun d =>
    if d.isEmpty then none else some (digitsToNat d : Int)

/-- Duration to (months, nanoseconds): fields `nY nM nD T nH nM n.nS`. -/
def durKey (l : List Char) : Int × Int :=
  let neg := l.headD ' ' = '-'
  let body := l.filter (· ≠ '-')
  let (datePart, timePart) := match splitOnL ['T'] body with
    | [d, t] => (d, t)
    | [d] => (d, [])
    | _ => ([], [])
  let field (part : List Char) (des : Char) : Int :=
    -- digits immediately before `des`
    match splitOnL [des] part with
    | before :: _ :: _ => (digitsToNat ((before.reverse.takeWhile isDigit).reverse) : Int)
    | _ => 0
  let secs : Int :=
    match splitOnL ['S'] timePart with
    | before :: _ :: _ =>
      let tail := (before.reverse.takeWhile (fun c => isDigit c || c = '.')).reverse
      match splitOnL ['.'] tail with
      | [i, f] => (digitsToNat i : Int) * 1000000000 + (digitsToNat ((f ++ List.replicate 9 '0').take 9) : Int)
      | [i] => (digitsToNat i : Int) * 1000000000
      | _ => 0
    | _ => 0
  let months := field datePart 'Y' * 12 + field (datePart.drop 1) 'M'
  let nanos := ((field datePart 'D' * 24 + field timePart 'H') * 60 + field timePart 'M') * 60 * 1000000000 + secs
  if neg then (-months, -nanos) else (months, nanos)

/-- Order key of a canonical value of base `b` (none for unordered types). -/
def ordKey (b : Builtin) (lex : String) : Option OrdKey :=
  let l := (chars lex)
  if b.isA .decimal then (lexDecimal l).map (fun d => .num (.fin d))
  else if b = .double || b = .float then (lexDouble l).map .num
  else if b.isDateTime then
    let core := match splitOnL ['Z'] l with | x :: _ => x | [] => l
    let neg := core.headD ' ' = '-'
    let ns := numsOf core
    some (.fields (if neg then ns.mapIdx (fun i x => if i = 0 then -x else x) else ns))
  else if b.isDuration then let (m, s) := durKey l; some (.dur m s)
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

def cmpFields : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpFields as bs

/-- Comparison of two keys; `none` when incomparable (NaN, mixed kinds, durations whose
    components disagree). -/
def OrdKey.cmp : OrdKey → OrdKey → Option Ordering
  | .num a, .num b => cmpFVal a b
  | .fields a, .fields b => some (cmpFields a b)
  | .dur m1 s1, .dur m2 s2 =>
    let c1 := compare m1 m2
    let c2 := compare s1 s2
    if c1 = c2 then some c1 else if c1 = .eq then some c2 else if c2 = .eq then some c1 else none
  | _, _ => none

example : (ordKey .decimal "1.5").bind (fun a => (ordKey .decimal "10").bind (fun b => a.cmp b)) = some .lt := by decide +kernel
example : (ordKey .date "2010-06-02").bind (fun a => (ordKey .date "2010-10-18").bind (fun b => a.cmp b)) = some .lt := by decide +kernel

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
