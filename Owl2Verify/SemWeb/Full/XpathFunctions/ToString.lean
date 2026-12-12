import Owl2Verify.SemWeb.Full.XpathFunctions.DateTime

/-!
# F&O 3.1 §19.1.1 casting to xs:string and xs:untypedAtomic

The string value TV of every primitive value, with the helper functions of §19.1.4
(eg:convertYearToString, eg:convertTo2CharString, eg:convertSecondsToString,
eg:convertTZtoString) transcribed as printed, and the XSD canonical representations they call.

Modelling note. For xs:float / xs:double outside [1e-6, 1e6) §19.1.1 allows several strings
("It is ·implementation-dependent· which of these representations is chosen"); `fpStringOK`
states the permitted set and `fpToString` picks one member (the exact value in scientific
notation).
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## Numerals -/

/-- Decimal digits of a natural number. -/
def natDigits (n : Nat) : Str := (toString n).toList

/-- XSD canonical representation of an xs:integer (§19.1.1 "There is no decimal point"). -/
def intToString (i : Int) : Str := (if i < 0 then ['-'] else []) ++ natDigits i.natAbs

/-- The number of fractional digits of a decimal number (fuel: log₂ of the denominator + 1). -/
def decimalScale (q : Rat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, k => k
    | f + 1, k => if (q * pow10 k).den = 1 then k else go f (k + 1)
  go (Nat.log2 q.den + 2) 0

/-- XSD canonical representation of an xs:decimal that is not an integer: optional '-', the
integer part without leading zeros (at least one digit), '.', the fraction without trailing
zeros. -/
def decimalToString (q : Rat) : Str :=
  if isIntR q then intToString q.num else
  let k := decimalScale q
  let n := (rabs q * pow10 k).num.natAbs
  let ds := natDigits n
  let ds := List.replicate (k + 1 - ds.length) '0' ++ ds
  let intPart := ds.take (ds.length - k)
  let frac := ds.drop (ds.length - k)
  let frac := (frac.reverse.dropWhile (· = '0')).reverse
  (if q < 0 then ['-'] else []) ++ intPart ++ ['.'] ++ frac

/-- §19.1.1 "If ST is xs:decimal, then: If SV is in the value space of xs:integer ... converted
to an xs:integer and the resulting xs:integer is converted to an xs:string ... Otherwise, the
canonical lexical representation of SV is returned". -/
def decimalCastToString (q : Rat) : Str := decimalToString q

/-- The exponent E with 1 ≤ |q| / 10^E < 10, for nonzero q (fuel bounded by digit counts). -/
def decExponent (q : Rat) : Int :=
  let a := rabs q
  let up : Nat := (natDigits (Rat.floor a).natAbs).length
  if a ≥ 1 then (up : Int) - 1
  else
    let rec go : Nat → Int → Int
      | 0, e => e
      | f + 1, e => if a * zpow10 (-e) ≥ 1 then e else go f (e - 1)
    go (Nat.log2 a.den + 4) (-1)

/-- §19.1.1, xs:float / xs:double "In other cases, the result consists of a mantissa, which has
the lexical form of an xs:decimal, followed by the letter "E", followed by an exponent which has
the lexical form of an xs:integer. Leading zeroes and "+" signs are prohibited in the exponent.
For the mantissa, there must be a decimal point, and there must be exactly one digit before the
decimal point, which must be non-zero. The "+" sign is prohibited. There must be at least one
digit after the decimal point. Apart from this mandatory digit, trailing zero digits are
prohibited." This choice writes the exact value. -/
def sciString (q : Rat) : Str :=
  let e := decExponent q
  let m := q / zpow10 e
  let ms := decimalToString m
  let ms := if ms.contains '.' then ms else ms ++ ['.', '0']
  ms ++ ['E'] ++ intToString e

/-- §19.1.1 for xs:float and xs:double: NaN → "NaN"; "If SV has an absolute value that is greater
than or equal to 0.000001 (one millionth) and less than 1000000 (one million), then the value is
converted to an xs:decimal and the resulting xs:decimal is converted to an xs:string"; "If SV has
the value positive or negative zero, TV is "0" or "-0" respectively. If SV is positive or
negative infinity, TV is the string "INF" or "-INF"". -/
def fpToString (x : FVal) : Str :=
  match x with
  | .nan => "NaN".toList
  | .posInf => "INF".toList
  | .negInf => "-INF".toList
  | .zero false => "0".toList
  | .zero true => "-0".toList
  | .finite q =>
    if rabs q ≥ 1/1000000 ∧ rabs q < 1000000 then decimalToString q else sciString q

/-- §19.1.1 the permitted strings for a finite float/double outside [1e-6, 1e6): the mantissa /
exponent shape, and "when converted to an xs:double or xs:float under the rules of 19.2 ...
produces a value that is equal to SV". -/
def fpStringOK (M : FloatModel) (t : FPType) (q : Rat) (s : Str) : Bool :=
  let mant := s.takeWhile (· ≠ 'E')
  let ex := s.drop (mant.length + 1)
  let intDigits := mant.takeWhile (· ≠ '.')
  let afterNeg := match intDigits with | '-' :: r => r | r => r
  let frac := mant.drop (intDigits.length + 1)
  s.contains 'E' && afterNeg.length == 1 && afterNeg.all (fun c => c.isDigit && c ≠ '0') &&
    mant.contains '.' && !frac.isEmpty && frac.all Char.isDigit &&
    (frac.length == 1 || frac.getLast? != some '0') &&
    !ex.isEmpty && ex.head? != some '+' &&
    (match ex with | '-' :: r => r.head? != some '0' && !r.isEmpty | r => r.head? != some '0' || r == ['0']) &&
    ex.all (fun c => c.isDigit || c == '-') &&
    (lexFloating M t s == some (.finite q))

/-- §19.1.1 Note: "the xs:float value whose exact decimal representation is 1.26743223E15 might
be represented by any of the strings "1.26743223E15", "1.26743222E15" or "1.26743224E15"": with
an exact model only the first round-trips; and the chosen string is permitted. -/
theorem fp_string_examples :
    fpToString (.finite 1267432230000000) = "1.26743223E15".toList ∧
    fpStringOK exactModel .float 1267432230000000 "1.26743223E15".toList = true ∧
    fpToString (.finite (1/2)) = "0.5".toList ∧ fpToString (.finite 1) = "1".toList ∧
    fpToString (.finite (1/10000000)) = "1.0E-7".toList ∧
    fpToString (.finite (-125/100000000)) = "-0.00000125".toList ∧
    fpToString (.finite (-125/1000000000)) = "-1.25E-7".toList ∧
    fpToString (.zero true) = "-0".toList ∧ fpToString .negInf = "-INF".toList := by
  decide +kernel

/-! ## Durations (XSD 1.1 canonical representations, §19.1.1) -/

/-- XSD 1.1 §3.4.26.2 yearMonthDuration canonical map: '-'? 'P' then nY and/or nM, "P0M" for
zero. -/
def yearMonthDurationToString (d : Duration) : Str :=
  let m := d.months.natAbs
  let y := m / 12
  let mo := m % 12
  let body := (if y ≠ 0 then natDigits y ++ ['Y'] else []) ++
    (if mo ≠ 0 ∨ y = 0 then natDigits mo ++ ['M'] else [])
  (if d.months < 0 then ['-'] else []) ++ ['P'] ++ body

/-- XSD 1.1 §3.4.27.2 dayTimeDuration canonical map: '-'? 'P' then nD and 'T' with nH, nM, nS,
"PT0S" for zero. -/
def dayTimeDurationToString (d : Duration) : Str :=
  let s := rabs d.seconds
  let days := Rat.floor (s / 86400)
  let r := s - days * 86400
  let h := Rat.floor (r / 3600)
  let r := r - h * 3600
  let mi := Rat.floor (r / 60)
  let se := r - mi * 60
  let dpart := if days ≠ 0 then intToString days ++ ['D'] else []
  let tpart := (if h ≠ 0 then intToString h ++ ['H'] else []) ++
    (if mi ≠ 0 then intToString mi ++ ['M'] else []) ++
    (if se ≠ 0 then decimalToString se ++ ['S'] else [])
  let body := if s = 0 then "T0S".toList
    else dpart ++ (if tpart.isEmpty then [] else ['T'] ++ tpart)
  (if d.seconds < 0 then ['-'] else []) ++ ['P'] ++ body

/-- §19.1.1 "If ST is xs:duration then let SYM be SV cast as xs:yearMonthDuration, and let SDT be
SV cast as xs:dayTimeDuration; ... If TYM is "P0M", then TV is TDT. Otherwise ... 1. If TDT is
"PT0S", then TV is TYM. 2. Otherwise, TV is the concatenation of all the characters in TYM and all
the characters except the first "P" and the optional negative sign in TDT." -/
def durationToString (d : Duration) : Str :=
  let tym := yearMonthDurationToString ⟨d.months, 0⟩
  let tdt := dayTimeDurationToString ⟨0, d.seconds⟩
  if tym = "P0M".toList then tdt
  else if tdt = "PT0S".toList then tym
  else tym ++ (match tdt with | '-' :: 'P' :: r => r | 'P' :: r => r | r => r)

/-- Duration string examples (§19.1.1, XSD canonical forms). -/
theorem duration_string_examples :
    durationToString (du "P1Y2M3DT4H5M6.5S") = "P1Y2M3DT4H5M6.5S".toList ∧
    durationToString (du "-P0Y0M10D") = "-P10D".toList ∧
    durationToString (du "PT0S") = "PT0S".toList ∧
    yearMonthDurationToString ⟨0, 0⟩ = "P0M".toList ∧
    durationToString (du "-P14M") = "-P1Y2M".toList ∧
    dayTimeDurationToString (du "PT36H") = "P1DT12H".toList := by
  decide +kernel

/-! ## Date/time (§19.1.1, the §19.1.4 helper functions) -/

/-- §19.1.4 eg:convertYearToString: sign, then the absolute value padded with zeros to four
digits. -/
def convertYearToString (year : Int) : Str :=
  let plusMinus := if year ≥ 0 then [] else ['-']
  let yearString := natDigits year.natAbs
  let len := yearString.length
  if len = 1 then plusMinus ++ "000".toList ++ yearString
  else if len = 2 then plusMinus ++ "00".toList ++ yearString
  else if len = 3 then plusMinus ++ "0".toList ++ yearString
  else plusMinus ++ yearString

/-- §19.1.4 eg:convertTo2CharString: "if (fn:string-length($string) = 1) then fn:concat("0",
$string) else $string". -/
def convertTo2CharString (value : Int) : Str :=
  let s := intToString value
  if s.length = 1 then ['0'] ++ s else s

/-- §19.1.4 eg:convertSecondsToString: the decimal string, with a leading "0" when the integer
part has one digit. -/
def convertSecondsToString (seconds : Rat) : Str :=
  let s := decimalCastToString seconds
  let intLength := (intToString (truncR seconds)).length
  if intLength = 1 then ['0'] ++ s else s

/-- §19.1.4 eg:convertTZtoString, as printed: "" for no timezone, "Z" for PT0S, otherwise
"let $tzh := fn:hours-from-duration($tz) let $tzm := fn:minutes-from-duration($tz) let
$plusMinus := if ($tzh >= 0) then "+" else "-"" followed by the two-character absolute hours and
minutes. -/
def convertTZtoString (tz : Option Duration) : Str :=
  match tz with
  | none => []
  | some t =>
    if t.seconds = 0 then ['Z'] else
    let tzh := hoursFromDuration t
    let tzm := minutesFromDuration t
    let plusMinus := if tzh ≥ 0 then '+' else '-'
    [plusMinus] ++ convertTo2CharString tzh.natAbs ++ [':'] ++ convertTo2CharString tzm.natAbs

/-- The timezone of a seven-property value as a dayTimeDuration. -/
def tzDur (v : DT7) : Option Duration := timezoneFrom v

/-- §19.1.1 "If ST is xs:dateTime, xs:date or xs:time, TV is the local value. The components of
TV are individually cast to xs:string using the functions described in [casting-to-datetimes]
and the results are concatenated together"; "In all other cases [gYearMonth, gYear, gMonthDay,
gDay, gMonth], TV is the [XML Schema] canonical representation" (written with the same helpers). -/
def dtToString (k : DTKind) (v : DT7) : Str :=
  let Y := convertYearToString (v.year.getD 0)
  let M := convertTo2CharString (v.month.getD 0)
  let D := convertTo2CharString (v.day.getD 0)
  let T := convertTo2CharString (v.hour.getD 0) ++ [':'] ++ convertTo2CharString (v.minute.getD 0) ++
    [':'] ++ convertSecondsToString (v.second.getD 0)
  let Z := convertTZtoString (tzDur v)
  match k with
  | .dateTime => Y ++ ['-'] ++ M ++ ['-'] ++ D ++ ['T'] ++ T ++ Z
  | .date => Y ++ ['-'] ++ M ++ ['-'] ++ D ++ Z
  | .time => T ++ Z
  | .gYearMonth => Y ++ ['-'] ++ M ++ Z
  | .gYear => Y ++ Z
  | .gMonthDay => ['-', '-'] ++ M ++ ['-'] ++ D ++ Z
  | .gDay => ['-', '-', '-'] ++ D ++ Z
  | .gMonth => ['-', '-'] ++ M ++ Z

/-- §19.1.1 "Note that the hours component of the resulting string will never be "24". Midnight is
always represented as "00:00:00"", and other samples. -/
theorem dt_string_examples :
    dtToString .dateTime (dT "1999-12-31T24:00:00") = "2000-01-01T00:00:00".toList ∧
    dtToString .time (tI "24:00:00") = "00:00:00".toList ∧
    dtToString .dateTime (dT "2002-04-02T12:00:00.50-01:30") = "2002-04-02T12:00:00.5-01:30".toList ∧
    dtToString .date (dA "-0002-06-01Z") = "-0002-06-01Z".toList ∧
    dtToString .time (tI "13:20:05.5+05:00") = "13:20:05.5+05:00".toList ∧
    dtToString .gMonthDay (pDT .gMonthDay "--02-29") = "--02-29".toList := by
  decide +kernel

/-- eg:convertTZtoString as printed renders the timezone −00:30 as "+00:30": hours-from-duration
of −PT30M is 0, so the sign test "$tzh >= 0" yields "+" (Observation in the coverage file). -/
theorem convertTZ_negative_half_hour :
    convertTZtoString (some ⟨0, -1800⟩) = "+00:30".toList ∧
    lexDT .time "10:00:00-00:30".toList ≠ none := by
  decide +kernel

/-! ## Binary (§19.1.1 via the XSD canonical representations) -/

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- XSD canonical hexBinary: two upper-case hex digits per octet. -/
def hexToString (os : List Nat) : Str := os.flatMap fun o => [hexDigit (o / 16), hexDigit (o % 16)]

/-- The Base64 alphabet (RFC 2045 / XSD base64Binary). -/
def b64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n) else if n < 52 then Char.ofNat (71 + n)
  else if n < 62 then Char.ofNat (n - 4) else if n = 62 then '+' else '/'

/-- XSD canonical base64Binary (no line breaks): 24-bit groups, '=' padding. -/
def base64ToString : List Nat → Str
  | [] => []
  | [a] => [b64Char (a / 4), b64Char ((a % 4) * 16), '=', '=']
  | [a, b] => [b64Char (a / 4), b64Char ((a % 4) * 16 + b / 16), b64Char ((b % 16) * 4), '=']
  | a :: b :: c :: r =>
    [b64Char (a / 4), b64Char ((a % 4) * 16 + b / 16), b64Char ((b % 16) * 4 + c / 64),
      b64Char (c % 64)] ++ base64ToString r

/-! ## §19.1.1 the cast -/

/-- §19.1.1 casting any primitive value to xs:string: string-derived types and xs:anyURI and
xs:untypedAtomic unchanged ("the type conversion is performed without escaping any characters"),
QName "prefix:local" or the local name, numerics, booleans, durations, date/time values as
above. -/
def castToString (a : AV) : Str :=
  match a.val with
  | .str s => s
  | .bool b => if b then "true".toList else "false".toList
  | .num q => if a.type.derivesFrom .integer then intToString q.num else decimalCastToString q
  | .fp x => fpToString x
  | .dur d =>
    if a.type.derivesFrom .yearMonthDuration then yearMonthDurationToString d
    else if a.type.derivesFrom .dayTimeDuration then dayTimeDurationToString d
    else durationToString d
  | .dt v =>
    let k : DTKind :=
      if a.type.derivesFrom .dateTime then .dateTime else if a.type == .date then .date
      else if a.type == .time then .time else if a.type == .gYearMonth then .gYearMonth
      else if a.type == .gYear then .gYear else if a.type == .gMonthDay then .gMonthDay
      else if a.type == .gDay then .gDay else .gMonth
    dtToString k v
  | .bin os => if a.type.derivesFrom .hexBinary then hexToString os else base64ToString os
  | .qname pfx _ l => match pfx with | some p => p ++ [':'] ++ l | none => l

/-- §19.1.1 "To cast as xs:untypedAtomic the value is cast as xs:string, as described above, and
the type annotation changed to xs:untypedAtomic." -/
def castToUntypedAtomic (a : AV) : AV := ⟨.untypedAtomic, .str (castToString a)⟩

/-- §19.1.1 samples: integers, decimals ("If SV is in the value space of xs:integer ... no
decimal point"), booleans, binary. -/
theorem cast_to_string_samples :
    castToString (AV.ofInt (-42)) = "-42".toList ∧
    castToString (AV.ofDec 10) = "10".toList ∧
    castToString (AV.ofDec (-1/8)) = "-0.125".toList ∧
    castToString (AV.ofDec (21/2)) = "10.5".toList ∧
    castToString (AV.ofBool true) = "true".toList ∧
    castToString ⟨.hexBinary, .bin [0, 255, 16]⟩ = "00FF10".toList ∧
    castToString ⟨.base64Binary, .bin [77, 97, 110]⟩ = "TWFu".toList ∧
    castToString ⟨.base64Binary, .bin [77]⟩ = "TQ==".toList := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
