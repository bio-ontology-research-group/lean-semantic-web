/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.DataTypes
  Schema.org core data types (the classes under `schema:DataType`), as lexical checks on the
  text of a literal.  Source: the term definitions in the Schema.org vocabulary file
  (`schemaorg-current-https.ttl`, V30.1, 2026-09-16) and the term pages saved with it.

  The vocabulary gives only one-line definitions.  Where a definition gives a concrete lexical
  form (Number usage guidelines, DateTime, Time, Distance/Energy/Mass, Duration) it is
  transcribed; where it delegates (URL, CSS selector, XPath, unit names) the check is a
  PARAMETER (`DTParams`).  Choices made where the text is silent are named in each doc comment
  and in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg
namespace DT

/-- An ASCII digit, Number usage guideline: "Use values from 0123456789 (Unicode 'DIGIT ZERO'
    (U+0030) to 'DIGIT NINE' (U+0039)) rather than superficially similar Unicode symbols." -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- One or more ASCII digits. -/
def digits : List Char → Bool
  | [] => false
  | c :: cs => isDigit c && cs.all isDigit

/-- Drop one leading sign character. (Choice: the vocabulary does not mention signs; a single
    leading `+` or `-` is accepted.) -/
def stripSign : List Char → List Char
  | '+' :: cs => cs
  | '-' :: cs => cs
  | cs => cs

/-- `schema:Integer` "Data type: Integer." Lexical form chosen: sign? digit+. -/
def isIntegerLex (cs : List Char) : Bool := digits (stripSign cs)

/-- Decimal body: `digit+ '.' digit*` or `'.' digit+`. Number usage guideline: "Use '.'
    (Unicode 'FULL STOP' (U+002E)) rather than ',' to indicate a decimal point. Avoid using
    these symbols as a readability separator." (so at most one '.', and no ','). -/
def isDecimalBody (cs : List Char) : Bool :=
  match cs.span (· != '.') with
  | (a, []) => digits a
  | (a, _ :: b) => (digits a && (b.isEmpty || digits b)) || (a.isEmpty && digits b)

/-- `schema:Number` "Data type: Number." with its two usage guidelines.  Choice: no exponent
    part (the text does not mention one). -/
def isNumberLex (cs : List Char) : Bool := isIntegerLex cs || isDecimalBody (stripSign cs)

/-- `schema:Float` "Data type: Floating number." `rdfs:subClassOf schema:Number`; the text gives
    no further lexical form, so the lexical space of Number is used. -/
def isFloatLex (cs : List Char) : Bool := isNumberLex cs

/-- `schema:Integer rdfs:subClassOf schema:Number`: every Integer literal is a Number literal. -/
theorem integer_is_number (cs : List Char) (h : isIntegerLex cs = true) :
    isNumberLex cs = true := by
  simp [isNumberLex, h]

/-- `schema:Float rdfs:subClassOf schema:Number`. -/
theorem float_is_number (cs : List Char) (h : isFloatLex cs = true) :
    isNumberLex cs = true := h

/-- Two ASCII digits as a number. -/
def two (a b : Char) : Option Nat :=
  if isDigit a && isDigit b then some ((a.toNat - 48) * 10 + (b.toNat - 48)) else none

/-- Four ASCII digits as a number. -/
def four (a b c d : Char) : Option Nat :=
  match two a b, two c d with
  | some x, some y => some (x * 100 + y)
  | _, _ => none

/-- Gregorian leap year. -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days in month `m` of year `y`. -/
def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- The date part `CCYY-MM-DD` (ISO 8601 extended calendar date) with month 01-12 and a day
    that exists in that month. -/
def isYMD : List Char → Bool
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    match four y1 y2 y3 y4, two m1 m2, two d1 d2 with
    | some y, some m, some d => 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysIn y m
    | _, _, _ => false
  | _ => false

/-- An example instance of the ISO 8601 date parameter (`DTParams.isISODate`), NOT the
    specification: only the extended calendar date `CCYY-MM-DD` (the form `schema:DateTime`
    uses); ISO 8601's reduced, ordinal, week and basic forms are not accepted. -/
def isDateLex (cs : List Char) : Bool := isYMD cs

/-- The time zone suffix `[Z|(+|-)hh:mm]` (empty allowed).  hh 00-23, mm 00-59 (choice: the
    pattern gives no range; XML Schema's limit of 14:00 is not applied). -/
def isTZ : List Char → Bool
  | [] => true
  | ['Z'] => true
  | [s, h1, h2, ':', m1, m2] =>
    (s == '+' || s == '-') &&
    (match two h1 h2, two m1 m2 with
     | some h, some m => h ≤ 23 && m ≤ 59
     | _, _ => false)
  | _ => false

/-- `hh:mm:ss` with hh 00-23, mm 00-59, ss 00-59 (choice: no leap second, no 24:00:00, no
    fractional seconds, since the pattern has none). -/
def isHMS : List Char → Bool
  | [h1, h2, ':', m1, m2, ':', s1, s2] =>
    match two h1 h2, two m1 m2, two s1 s2 with
    | some h, some m, some s => h ≤ 23 && m ≤ 59 && s ≤ 59
    | _, _, _ => false
  | _ => false

/-- `schema:Time` "A point in time recurring on multiple days in the form
    hh:mm:ss[Z|(+|-)hh:mm]". -/
def isTimeLex (cs : List Char) : Bool := isHMS (cs.take 8) && isTZ (cs.drop 8)

/-- `schema:DateTime` "A combination of date and time of day in the form
    [-]CCYY-MM-DDThh:mm:ss[Z|(+|-)hh:mm]". -/
def isDateTimeLex (cs : List Char) : Bool :=
  let body := match cs with
    | '-' :: r => r
    | r => r
  isYMD (body.take 10) && ((body.drop 10).head? == some 'T') && isTimeLex (body.drop 11)

/-- `schema:Boolean` "Boolean: True or False." with members `schema:True`, `schema:False`.
    Simplified: the vocabulary gives no lexical forms; accepted are the member names and their
    full IRIs in both the `https` and `http` forms (developers page: consumers "are encouraged
    to accept both representations"), and the JSON/XSD forms `true`, `false`. -/
def isBooleanLex (s : String) : Bool :=
  s ∈ ["True", "False", "true", "false",
       "https://schema.org/True", "https://schema.org/False",
       "http://schema.org/True", "http://schema.org/False"]

/-- `schema:Duration` "Quantity: Duration (use ISO 8601 duration format)."  The ISO 8601
    duration forms `PnW` and `P[nY][nM][nD][T[nH][nM][nS]]` with at least one component and,
    after `T`, at least one time component; only the seconds may carry a decimal fraction
    (choice: ISO 8601 also permits a fraction on the smallest given component). -/
def durationComponents : List Char → List Char → Bool → Bool → Nat → Bool
  -- remaining input, digits seen, afterT, seenAny, fuel
  | _, _, _, _, 0 => false
  | [], acc, _, seen, _ => acc.isEmpty && seen
  | c :: cs, acc, afterT, seen, n + 1 =>
    if isDigit c || c == '.' then durationComponents cs (acc ++ [c]) afterT seen n
    else if c == 'T' then
      acc.isEmpty && !afterT && !cs.isEmpty && durationComponents cs [] true seen n
    else
      let okNum := if c == 'S' && afterT then isDecimalBody acc else digits acc
      let okDes := if afterT then c == 'H' || c == 'M' || c == 'S'
                   else c == 'Y' || c == 'M' || c == 'D' || c == 'W'
      okNum && okDes && durationComponents cs [] afterT true n

/-- An example instance of the ISO 8601 duration parameter (`DTParams.isISODuration`), NOT the
    specification (see `durationComponents`); `PnW` must stand alone. -/
def isDurationLex : List Char → Bool
  | 'P' :: cs =>
    (if cs.contains 'W' then cs.getLast? == some 'W' && digits (cs.dropLast) else true) &&
    durationComponents cs [] false false (cs.length + 1)
  | _ => false

/-- The data types that have their own lexical check here.  `quantity` covers
    `schema:Quantity` and its sub-classes Distance, Energy and Mass (whose definitions all say
    "of the form '<Number> <... unit of measure>'"). -/
inductive DTKind where
  | boolean | text | url | number | integer | float | date | dateTime | time
  | cssSelector | xpath | pronounceableText | quantity | distance | duration | energy | mass
  deriving DecidableEq, Repr

/-- What the vocabulary delegates elsewhere. -/
structure DTParams where
  /-- `schema:URL` "Data type: URL." (URL syntax is defined by RFC 3986 / WHATWG URL). -/
  isURL : String → Bool
  /-- `schema:CssSelectorType` "Text representing a CSS selector." -/
  isCssSelector : String → Bool
  /-- `schema:XPathType` "Text representing an XPath (typically but not necessarily version 1.0)." -/
  isXPath : String → Bool
  /-- `schema:Date` "A date value in ISO 8601 date format." (the date forms of ISO 8601). -/
  isISODate : String → Bool
  /-- `schema:Duration` "use ISO 8601 duration format" (the duration forms of ISO 8601). -/
  isISODuration : String → Bool
  /-- The unit-of-measure names allowed for a quantity kind (not listed by the vocabulary). -/
  isUnit : DTKind → String → Bool

/-- `'<Number> <unit>'`: a Number, one space, a unit accepted by the parameter. -/
def isNumberUnit (P : DTParams) (k : DTKind) (cs : List Char) : Bool :=
  match cs.span (· != ' ') with
  | (n, ' ' :: u) => isNumberLex n && !u.isEmpty && P.isUnit k (String.ofList u)
  | _ => false

/-- Lexical conformance of a literal's text to a data type kind.  Sub-classes of Text accept
    any string as Text does, narrowed by their parameter (URL, CSS selector, XPath);
    `schema:PronounceableText` ("Data type: PronounceableText.") gives no lexical form, so any
    text is accepted. -/
def conforms (P : DTParams) : DTKind → String → Bool
  | .boolean, s => isBooleanLex s
  | .text, _ => true
  | .url, s => P.isURL s
  | .number, s => isNumberLex s.toList
  | .integer, s => isIntegerLex s.toList
  | .float, s => isFloatLex s.toList
  | .date, s => P.isISODate s
  | .dateTime, s => isDateTimeLex s.toList
  | .time, s => isTimeLex s.toList
  | .cssSelector, s => P.isCssSelector s
  | .xpath, s => P.isXPath s
  | .pronounceableText, _ => true
  | .quantity, s => isNumberUnit P .quantity s.toList || P.isISODuration s
  | .distance, s => isNumberUnit P .distance s.toList
  | .duration, s => P.isISODuration s
  | .energy, s => isNumberUnit P .energy s.toList
  | .mass, s => isNumberUnit P .mass s.toList

/-- The sub-class of relation among the data types, as stated in the vocabulary
    (`rdfs:subClassOf`): Integer, Float < Number; URL, CssSelectorType, XPathType,
    PronounceableText < Text; Distance, Duration, Energy, Mass < Quantity. -/
def DTKind.parent : DTKind → Option DTKind
  | .integer | .float => some .number
  | .url | .cssSelector | .xpath | .pronounceableText => some .text
  | .distance | .duration | .energy | .mass => some .quantity
  | _ => none

/-- Every literal of a sub-data-type also conforms to its parent (the lexical spaces nest as the
    sub-class axioms require).  Holds without any assumption on the parameters except for
    Quantity, where the sub-kind's unit must also be a Quantity unit. -/
theorem conforms_parent (P : DTParams) (k p : DTKind) (s : String)
    (hp : k.parent = some p) (hk : conforms P k s = true)
    (hunit : ∀ u, P.isUnit k u = true → P.isUnit .quantity u = true) :
    conforms P p s = true := by
  cases k <;> simp [DTKind.parent] at hp <;> subst hp <;> simp [conforms] at hk ⊢
  · exact integer_is_number _ hk
  · exact hk
  all_goals first
    | (simp [hk])
    | (left
       unfold isNumberUnit at hk ⊢
       split at hk
       · rename_i n u _
         simp only [Bool.and_eq_true] at hk ⊢
         exact ⟨⟨hk.1.1, hk.1.2⟩, hunit _ hk.2⟩
       · simp at hk)

/-- A concrete instantiation used ONLY by the checks of this module set (not part of the
    specification): a URL starts with `http://` or `https://`; CSS selectors and XPaths are
    non-empty; units are a short fixed list. -/
def exampleParams : DTParams where
  isURL s := s.startsWith "http://" || s.startsWith "https://"
  isCssSelector s := !s.isEmpty
  isISODate s := isDateLex s.toList
  isISODuration s := isDurationLex s.toList
  isXPath s := !s.isEmpty
  isUnit k u := match k with
    | .distance => u ∈ ["ft", "m", "km", "in"]
    | .mass => u ∈ ["kg", "g", "milligrams", "lb"]
    | .energy => u ∈ ["calories", "kJ"]
    | .quantity => u ∈ ["ft", "m", "km", "in", "kg", "g", "milligrams", "lb", "calories", "kJ"]
    | _ => false

/-! ### Checks against the vocabulary text -/

-- Number usage guidelines: ASCII digits, '.' as decimal point, no separator.
example : conforms exampleParams .number "87" = true := by decide
example : conforms exampleParams .number "1250.50" = true := by decide
example : conforms exampleParams .number "1,250" = false := by decide
example : conforms exampleParams .number "1.250.000" = false := by decide
example : conforms exampleParams .number "١٢" = false := by decide   -- Arabic-Indic digits
example : conforms exampleParams .integer "24" = true := by decide
example : conforms exampleParams .integer "2.5" = false := by decide
-- Date: ISO 8601 calendar date.
example : conforms exampleParams .date "2024-02-29" = true := by decide
example : conforms exampleParams .date "2023-02-29" = false := by decide
example : conforms exampleParams .date "2023-13-01" = false := by decide
-- DateTime: [-]CCYY-MM-DDThh:mm:ss[Z|(+|-)hh:mm]
example : conforms exampleParams .dateTime "2026-09-16T10:30:00Z" = true := by decide
example : conforms exampleParams .dateTime "2026-09-16T10:30:00+03:00" = true := by decide
example : conforms exampleParams .dateTime "-0044-03-15T12:00:00" = true := by decide
example : conforms exampleParams .dateTime "2026-09-16 10:30:00" = false := by decide
-- Time: hh:mm:ss[Z|(+|-)hh:mm]
example : conforms exampleParams .time "19:30:00" = true := by decide
example : conforms exampleParams .time "19:30:00-05:00" = true := by decide
example : conforms exampleParams .time "19:30" = false := by decide
-- Boolean: True or False.
example : conforms exampleParams .boolean "True" = true := by decide
example : conforms exampleParams .boolean "https://schema.org/False" = true := by decide
example : conforms exampleParams .boolean "yes" = false := by decide
-- Distance "E.g., '7 ft'", Mass "E.g., '7 kg'", Quantity "'3 kg' or '4 milligrams'".
example : conforms exampleParams .distance "7 ft" = true := by decide
example : conforms exampleParams .mass "7 kg" = true := by decide
example : conforms exampleParams .quantity "3 kg" = true := by decide
example : conforms exampleParams .quantity "4 milligrams" = true := by decide
example : conforms exampleParams .mass "kg 7" = false := by decide
-- Duration: ISO 8601 duration format.
example : conforms exampleParams .duration "PT30M" = true := by decide
example : conforms exampleParams .duration "P1DT2H" = true := by decide
example : conforms exampleParams .duration "P3W" = true := by decide
example : conforms exampleParams .duration "PT1.5S" = true := by decide
example : conforms exampleParams .duration "P" = false := by decide
example : conforms exampleParams .duration "PT" = false := by decide
example : conforms exampleParams .duration "30 minutes" = false := by decide
-- Text accepts anything.
example : conforms exampleParams .text "Mix ingredients" = true := by decide

end DT
end Owl2Verify.SemWeb.Full.SchemaOrg
