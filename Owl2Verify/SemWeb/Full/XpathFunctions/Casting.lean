import Owl2Verify.SemWeb.Full.XpathFunctions.RegexEngine
import Owl2Verify.SemWeb.Full.XpathFunctions.Sequences

/-!
# F&O 3.1 §19: casting

§19 intro (empty sequence, abstract targets), §19.1 the casting table as data and the rules for
casting between primitive types (§19.1.1–19.1.9), §19.2 casting from xs:string and
xs:untypedAtomic, §19.3 casting to derived, union and list types.

Modelling notes.
* "Primitive type" is the extended notion of §19 (`XsType.isCastPrimitive`, 23 types), and P(T)
  is `XsType.primitive`.
* A user-defined atomic type is an `AtomicTarget`: its nearest built-in ancestor, an optional
  pattern facet (a predicate on strings: matching a pattern is the regular-expression parameter),
  and its other facets as a predicate on values. The result annotation of a cast to a user type is
  the nearest built-in type (user type names are not modelled).
* The facets of the built-in derived types are checked; the XML `Name` / `NCName` / `NMTOKEN`
  character classes are the `NameStartChar` and `NameChar` productions of XML 1.0 (Fifth Edition),
  which XSD 1.1 allows for these types.
* Values are unbounded, so FOCA0001, FOCA0003, FODT0001, FODT0002 (overflow of an
  implementation's limits) do not arise; decimal precision is the parameter `DecimalModel`.
* xs:QName / xs:NOTATION from strings needs the static namespaces: a parameter `QNameEnv`; an
  unbound prefix is reported as FORG0001 (§18.2's FONS0004 is outside the scope).
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §19.1 the casting table -/

/-- §19.1 the column (and row) order of the table: "uA str flt dbl dec int dur yMD dTD dT tim dat
gYM gYr gMD gDay gMon bool b64 hxB aURI QN NOT". -/
def castTableOrder : List XsType :=
  [.untypedAtomic, .string, .float, .double, .decimal, .integer, .duration, .yearMonthDuration,
   .dayTimeDuration, .dateTime, .time, .date, .gYearMonth, .gYear, .gMonthDay, .gDay, .gMonth,
   .boolean, .base64Binary, .hexBinary, .anyURI, .QName, .NOTATION]

/-- §19.1 the casting table, one row per source type in the order above, transcribed as printed:
"Y indicates that a conversion ... is supported; N indicates that there are no supported
conversions ...; and M indicates that a conversion ... may succeed for some values in the value
space and fail for others." -/
def castTableRows : List String :=
  [ "YYMMMMMMMMMMMMMMMMMMMMM",   -- uA
    "YYMMMMMMMMMMMMMMMMMMMMM",   -- str
    "YYYYMMNNNNNNNNNNNYNNNNN",   -- flt
    "YYYYMMNNNNNNNNNNNYNNNNN",   -- dbl
    "YYYYYYNNNNNNNNNNNYNNNNN",   -- dec
    "YYYYYYNNNNNNNNNNNYNNNNN",   -- int
    "YYNNNNYYYNNNNNNNNNNNNNN",   -- dur
    "YYNNNNYYYNNNNNNNNNNNNNN",   -- yMD
    "YYNNNNYYYNNNNNNNNNNNNNN",   -- dTD
    "YYNNNNNNNYYYYYYYYNNNNNN",   -- dT
    "YYNNNNNNNNYNNNNNNNNNNNN",   -- tim
    "YYNNNNNNNYNYYYYYYNNNNNN",   -- dat
    "YYNNNNNNNNNNYNNNNNNNNNN",   -- gYM
    "YYNNNNNNNNNNNYNNNNNNNNN",   -- gYr
    "YYNNNNNNNNNNNNYNNNNNNNN",   -- gMD
    "YYNNNNNNNNNNNNNYNNNNNNN",   -- gDay
    "YYNNNNNNNNNNNNNNYNNNNNN",   -- gMon
    "YYYYYYNNNNNNNNNNNYNNNNN",   -- bool
    "YYNNNNNNNNNNNNNNNNYYNNN",   -- b64
    "YYNNNNNNNNNNNNNNNNYYNNN",   -- hxB
    "YYNNNNNNNNNNNNNNNNNNYNN",   -- aURI
    "YYNNNNNNNNNNNNNNNNNNNYM",   -- QN
    "YYNNNNNNNNNNNNNNNNNNNYM" ]  -- NOT

/-- The entry for a source and a target primitive type ('N' for types outside the table). -/
def castSupport (s t : XsType) : Char :=
  match castTableOrder.idxOf? s, castTableOrder.idxOf? t with
  | some i, some j => ((castTableRows[i]?).bind fun r => r.toList[j]?).getD 'N'
  | _, _ => 'N'

/-- The table is 23 × 23, its rows and columns are exactly the 23 primitive types of §19, every
primitive type casts to itself (Y), except xs:NOTATION ("casting to xs:NOTATION from any other
type including xs:NOTATION is not permitted"; M covers its subtypes), and from xs:string and
xs:untypedAtomic every cast is Y or M ("Casting is permitted from any ·primitive type· to the
·primitive types· xs:string and xs:untypedAtomic"). -/
theorem cast_table_shape :
    castTableRows.length = 23 ∧ castTableRows.all (·.length == 23) = true ∧
    castTableOrder.all XsType.isCastPrimitive = true ∧
    (castTableOrder.all fun t => castSupport t .string == 'Y' && castSupport t .untypedAtomic == 'Y')
      = true ∧
    (castTableOrder.all fun t => castSupport t t == (if t == .NOTATION then 'M' else 'Y')) = true ∧
    (castTableOrder.all fun t => castSupport .string t != 'N' && castSupport .untypedAtomic t != 'N')
      = true ∧
    castSupport .double .boolean = 'Y' ∧ castSupport .boolean .date = 'N' ∧
    castSupport .date .dateTime = 'Y' ∧ castSupport .time .date = 'N' ∧
    castSupport .QName .NOTATION = 'M' := by
  decide +kernel

/-! ## Facets of the built-in derived types -/

/-- XML 1.0 (Fifth Edition) `NameStartChar ::= ":" | [A-Z] | "_" | [a-z] | [#xC0-#xD6] | [#xD8-#xF6] |
[#xF8-#x2FF] | [#x370-#x37D] | [#x37F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] | [#x2C00-#x2FEF] |
[#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]`. -/
def nameStart (c : Char) : Bool :=
  let n := c.toNat
  c == ':' || c == '_' || (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 (Fifth Edition) `NameChar ::= NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] |
[#x203F-#x2040]`. -/
def nameChar (c : Char) : Bool :=
  let n := c.toNat
  nameStart c || c == '-' || c == '.' || (0x30 ≤ n && n ≤ 0x39) || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

theorem name_char_examples :
    nameStart 'a' = true ∧ nameStart '1' = false ∧ nameChar '1' = true ∧ nameChar '-' = true ∧
    nameStart '\u00D7' = false ∧ nameStart '\u00E9' = true ∧ nameChar '\u00B7' = true ∧
    nameStart '\u00B7' = false ∧ nameStart ' ' = false := by
  decide +kernel

/-- The XSD language pattern "[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*". -/
def isLanguage (s : Str) : Bool :=
  let parts := s.splitOn '-'
  match parts with
  | [] => false
  | p :: ps => decide (1 ≤ p.length ∧ p.length ≤ 8) && p.all Char.isAlpha &&
      ps.all fun q => decide (1 ≤ q.length ∧ q.length ≤ 8) && q.all Char.isAlphanum

/-- The facet of one built-in type (XSD 1.0 §3.3 / XSD 1.1 §3.4), checked on a value. -/
def ownFacet (t : XsType) (v : Val) : Bool :=
  match v with
  | .num q =>
    let i := q.num
    match t with
    | .integer => isIntR q
    | .nonPositiveInteger => i ≤ 0
    | .negativeInteger => i ≤ -1
    | .long => -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807
    | .int => -2147483648 ≤ i ∧ i ≤ 2147483647
    | .short => -32768 ≤ i ∧ i ≤ 32767
    | .byte => -128 ≤ i ∧ i ≤ 127
    | .nonNegativeInteger => 0 ≤ i
    | .unsignedLong => i ≤ 18446744073709551615
    | .unsignedInt => i ≤ 4294967295
    | .unsignedShort => i ≤ 65535
    | .unsignedByte => i ≤ 255
    | .positiveInteger => 1 ≤ i
    | _ => true
  | .str s =>
    let normalized := s.all fun c => c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\r'
    match t with
    | .normalizedString => normalized
    | .token => normalized && s == wsCollapse s
    | .language => isLanguage s
    | .NMTOKEN => !s.isEmpty && s.all nameChar
    | .Name => (match s with | c :: r => nameStart c && r.all nameChar | [] => false)
    | .NCName | .ID | .IDREF | .ENTITY =>
      (match s with | c :: r => nameStart c && r.all nameChar | [] => false) && !s.contains ':'
    | _ => true
  | .dt v => if t == .dateTimeStamp then v.tz.isSome else true
  | .dur d =>
    if t == .yearMonthDuration then d.seconds == 0
    else if t == .dayTimeDuration then d.months == 0 else true
  | _ => true

/-- A value conforms to a built-in type when it satisfies the facets of the type and of all its
ancestors. -/
def builtinOK (t : XsType) (v : Val) : Bool := t.ancestorsOrSelf.all (ownFacet · v)

/-- The whiteSpace facet: preserve for xs:string, replace for xs:normalizedString, collapse for
every other type (XSD 1.0 §4.3.6). -/
def wsNormalize (t : XsType) (s : Str) : Str :=
  if t == .string then s else if t == .normalizedString then wsReplace s else wsCollapse s

/-! ## Lexical mappings not yet defined: binary, QName -/

/-- A hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

/-- XSD hexBinary lexical mapping: pairs of hex digits. -/
def lexHex : Str → Option (List Nat)
  | [] => some []
  | a :: b :: r => (hexVal a).bind fun x => (hexVal b).bind fun y =>
      (lexHex r).map fun os => (16 * x + y) :: os
  | [_] => none

/-- A Base64 character. -/
def b64Val (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 65) else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 71)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat + 4) else if c = '+' then some 62
  else if c = '/' then some 63 else none

/-- XSD base64Binary lexical mapping (spaces removed): quadruples, with the final quadruple
padded by '=' (the padding bits must be zero, XSD 1.0 §3.2.16 B04 / B16). -/
def lexB64Core : Str → Option (List Nat)
  | [] => some []
  | [a, b, '=', '='] => (b64Val a).bind fun x => (b64Val b).bind fun y =>
      if y % 16 = 0 then some [x * 4 + y / 16] else none
  | [a, b, c, '='] => (b64Val a).bind fun x => (b64Val b).bind fun y => (b64Val c).bind fun z =>
      if z % 4 = 0 then some [x * 4 + y / 16, (y % 16) * 16 + z / 4] else none
  | a :: b :: c :: d :: r => (b64Val a).bind fun x => (b64Val b).bind fun y =>
      (b64Val c).bind fun z => (b64Val d).bind fun w =>
        (lexB64Core r).map fun os => [x * 4 + y / 16, (y % 16) * 16 + z / 4, (z % 4) * 64 + w] ++ os
  | _ => none

/-- base64Binary from the collapsed string ("single spaces" between groups are allowed). -/
def lexB64 (s : Str) : Option (List Nat) := lexB64Core (s.filter (· ≠ ' '))

/-- PARAMETER: the statically known namespaces, prefix (or `none` for the default element
namespace) to namespace URI (`some none` = no namespace). -/
abbrev QNameEnv := Option Str → Option (Option Str)

/-- No namespaces bound except the empty default. -/
def emptyNs : QNameEnv := fun p => if p.isNone then some none else none

/-- xs:QName lexical mapping: "NCName (':' NCName)?" resolved with the namespace parameter. -/
def lexQName (env : QNameEnv) (s : Str) : Option Val :=
  let ncname (x : Str) : Bool :=
    (match x with | c :: r => nameStart c && r.all nameChar | [] => false) && !x.contains ':'
  match s.splitOn ':' with
  | [l] => if ncname l then (env none).map fun ns => .qname none ns l else none
  | [p, l] => if ncname p ∧ ncname l then (env (some p)).map fun ns => .qname (some p) ns l else none
  | _ => none

/-- The parameters of casting. -/
structure CastParams where
  num : NumParams
  ns : QNameEnv

/-- The test instance. -/
def testCast : CastParams := ⟨testNum, emptyNs⟩

/-! ## §19.2 casting from xs:string and xs:untypedAtomic -/

/-- §19.2 "The supplied string is mapped to a typed value of the target type as defined in [XML
Schema Part 2]. Whitespace normalization is applied as indicated by the whiteSpace facet for the
datatype. The resulting whitespace-normalized string must be a valid lexical form for the
datatype"; "If the cast fails for any other reason, a dynamic error [err:FORG0001] is raised";
abstract targets are not permitted (XPST0080). The facets of `t` and its ancestors are checked
on the value. -/
def castFromString (C : CastParams) (t : XsType) (s : Str) : Res AV :=
  if t.isAbstract then .err .XPST0080 else
  let s := wsNormalize t s
  let v : Option Val :=
    match t.primitive with
    | .string | .untypedAtomic | .anyURI => some (.str s)
    | .boolean => (lexBoolean s).map .bool
    | .decimal => (lexDecimal s).map .num
    | .integer => (lexInteger s).map fun i => .num i
    | .float => (lexFloating C.num.fm .float s).map .fp
    | .double => (lexFloating C.num.fm .double s).map .fp
    | .duration => (lexDuration s).map .dur
    | .yearMonthDuration => (lexYearMonthDuration s).map .dur
    | .dayTimeDuration => (lexDayTimeDuration s).map .dur
    | .dateTime => (lexDT .dateTime s).map .dt
    | .date => (lexDT .date s).map .dt
    | .time => (lexDT .time s).map .dt
    | .gYearMonth => (lexDT .gYearMonth s).map .dt
    | .gYear => (lexDT .gYear s).map .dt
    | .gMonthDay => (lexDT .gMonthDay s).map .dt
    | .gDay => (lexDT .gDay s).map .dt
    | .gMonth => (lexDT .gMonth s).map .dt
    | .hexBinary => (lexHex s).map .bin
    | .base64Binary => (lexB64 s).map .bin
    | .QName | .NOTATION => lexQName C.ns s
    | _ => none
  match v with
  | some v => if builtinOK t v then .ok ⟨t, v⟩ else .err .FORG0001
  | none => .err .FORG0001

/-! ## §19.1.2 numeric conversions -/

/-- Number of factors 2 in a positive natural number (fuel = n). -/
def twoAdic : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n ≠ 0 ∧ n % 2 = 0 then 1 + twoAdic f (n / 2) else 0

/-- The form m × 2^e with m odd of a dyadic rational (`none` if the denominator is not a power of
two, which cannot happen for a value of xs:double). -/
def dyadic (q : Rat) : Option (Int × Int) :=
  if q = 0 then none
  else if isIntR q then
    let k := twoAdic q.num.natAbs q.num.natAbs
    some (q.num / (2 ^ k : Nat), k)
  else if stripFactor 2 q.den q.den = 1 then some (q.num, -(Nat.log2 q.den : Int))
  else none

/-- The least N with |m| / 2^N (truncating) at most 2^24 − 1, and the truncated mantissa. -/
def floatTruncate : Nat → Int → Nat → Int × Nat
  | 0, m, n => (m, n)
  | f + 1, m, n => if m.natAbs ≤ 2 ^ 24 - 1 then (m, n) else floatTruncate f (m.tdiv 2) (n + 1)

/-- §19.1.2.1 double to float: "SV can be expressed in the form m × 2^e ... if m ... is outside the
permitted range for the mantissa of an xs:float value (-2^24-1 to +2^24-1), then it is divided by
2^N where N is the lowest positive xs:integer that brings the result of the division within the
permitted range, and the exponent e is increased by N. This is integer division (in effect, the
binary value of the mantissa is truncated on the right) ... if E exceeds 104 ... INF or -INF ...
if E is less than -149 ... positive or negative zero ... otherwise, TV is the xs:float value M ×
2^E." The range is read as −(2^24−1) to 2^24−1. The result does not depend on which m × 2^e is
chosen (dividing m · 2^k by 2^(N+k) truncates the same bits). -/
def doubleToFloat (M : FloatModel) (x : FVal) : FVal :=
  match x with
  | .finite q =>
    match dyadic q with
    | none => M.roundFloat q
    | some (m, e) =>
      let (mm, n) := floatTruncate (m.natAbs.log2 + 1) m 0
      let E := e + n
      if E > 104 then (if mm < 0 then .negInf else .posInf)
      else if E < -149 then .zero (mm < 0)
      else .finite (mm * zpow2 E)
  | v => v

/-- The double nearest to 0.1 (3602879701896397 × 2^−55). -/
def double01 : Rat := 3602879701896397 / 36028797018963968

/-- §19.1.2.1 read literally truncates: the double nearest 0.1 becomes the float 13421772 × 2^−27
(0.0999999940…), not the nearest float 13421773 × 2^−27 (0.100000001…) that IEEE 754 conversion
gives (Observation in the coverage file). Large and tiny values overflow and underflow as
stated. -/
theorem double_to_float_examples :
    doubleToFloat exactModel (.finite double01) = .finite (13421772 / 134217728) ∧
    doubleToFloat exactModel (.finite (3/2)) = .finite (3/2) ∧
    doubleToFloat exactModel (.finite (2 ^ 200)) = .posInf ∧
    doubleToFloat exactModel (.finite (-1 / 2 ^ 160)) = .zero true ∧
    doubleToFloat exactModel .negInf = .negInf := by
  decide +kernel

/-! ## §19.1 casting between primitive types -/

/-- The date/time kind of a primitive date/time type. -/
def dtKindOfPrim (t : XsType) : Option DTKind := dtKindOf t

/-- §19.1.4 the value-level effect of casting between date/time types (components copied, as the
eg: string functions intend). -/
def castDT (src tgt : DTKind) (v : DT7) : Option DT7 :=
  let none3 (v : DT7) : DT7 := { v with hour := none, minute := none, second := none }
  if src = tgt then some v else
  match src, tgt with
  | .date, .dateTime => some (dateStart v)
  | .dateTime, .time => some { v with year := none, month := none, day := none }
  | .dateTime, .date => some (none3 v)
  | .dateTime, .gYearMonth | .date, .gYearMonth => some { none3 v with day := none }
  | .dateTime, .gYear | .date, .gYear => some { none3 v with month := none, day := none }
  | .dateTime, .gMonthDay | .date, .gMonthDay => some { none3 v with year := none }
  | .dateTime, .gDay | .date, .gDay => some { none3 v with year := none, month := none }
  | .dateTime, .gMonth | .date, .gMonth => some { none3 v with year := none, day := none }
  | _, _ => none

/-- §19.1 casting a value of primitive type `a.type.primitive` to the primitive type `tt`: XPST0080
for xs:NOTATION and xs:anyAtomicType, XPTY0004 where the table has N, §19.2 for string sources,
§19.1.1 to strings, §19.1.2 to numerics ("If ST is xs:decimal, or xs:integer, then TV is
xs:float( SV cast as xs:string)"; "If ST is xs:boolean, SV is converted to 1.0E0 if SV is true and
to 0.0E0 if SV is false"; to xs:decimal "numerically closest", FOCA0002 for NaN and infinities;
to xs:integer "SV with the fractional part discarded"), §19.1.3 durations, §19.1.4 dates and times,
§19.1.5 booleans ("0, +0, -0, 0.0, 0.0E0 or NaN, then TV is false"), §19.1.6 binary, §19.1.7
anyURI, §19.1.8 QName and NOTATION. -/
def castPrim (C : CastParams) (a : AV) (tt : XsType) : Res AV := do
  let st := a.type.primitive
  if tt == .NOTATION || tt == .anyAtomicType then .err .XPST0080 else
  if castSupport st tt == 'N' then .err .XPTY0004 else
  if st == .string || st == .untypedAtomic then
    match a.val with
    | .str s => castFromString C tt s
    | _ => .err .FORG0001
  else if tt == .string then pure ⟨.string, .str (castToString a)⟩
  else if tt == .untypedAtomic then pure (castToUntypedAtomic a)
  else
  let fm := C.num.fm
  let fromBool (b : Bool) : Val :=
    match tt with
    | .float | .double => .fp (if b then .finite 1 else .zero false)
    | _ => .num (if b then 1 else 0)
  let v : Res Val :=
    match tt, a.val with
    | _, .bool b =>
      if tt == .boolean then .ok (.bool b) else .ok (fromBool b)
    | .boolean, .num q => .ok (.bool (q ≠ 0))
    | .boolean, .fp x => .ok (.bool !(x.isNaN || x.isZero))
    | .float, .fp x => .ok (.fp (if st == .double then doubleToFloat fm x else x))
    | .double, .fp x => .ok (.fp x)
    | .float, .num _ =>
      .ok (.fp ((lexFloating fm .float (castToString a)).getD .nan))
    | .double, .num _ =>
      .ok (.fp ((lexFloating fm .double (castToString a)).getD .nan))
    | .decimal, .num q => .ok (.num q)
    | .integer, .num q => .ok (.num (truncR q))
    | .decimal, .fp x =>
      match x with
      | .finite q => .ok (.num (if isDecimalNumber q then q else C.num.dm.divRound q))
      | .zero _ => .ok (.num 0)
      | _ => .err .FOCA0002
    | .integer, .fp x =>
      match x with
      | .finite q => .ok (.num (truncR q))
      | .zero _ => .ok (.num 0)
      | _ => .err .FOCA0002
    | .duration, .dur d => .ok (.dur d)
    | .yearMonthDuration, .dur d => .ok (.dur ⟨d.months, 0⟩)
    | .dayTimeDuration, .dur d => .ok (.dur ⟨0, d.seconds⟩)
    | _, .dt v =>
      match dtKindOfPrim st, dtKindOfPrim tt with
      | some ks, some kt => match castDT ks kt v with
        | some w => .ok (.dt w)
        | none => .err .XPTY0004
      | _, _ => .err .XPTY0004
    | .hexBinary, .bin os => .ok (.bin os)
    | .base64Binary, .bin os => .ok (.bin os)
    | .anyURI, .str s => .ok (.str s)
    | .QName, .qname p n l => .ok (.qname p n l)
    | _, _ => .err .XPTY0004
  let v ← v
  pure ⟨tt, v⟩

/-! ## §19.3 casting to derived, union and list types -/

/-- An atomic cast target: a built-in type (`user = false`) or a user-defined type derived by
restriction from the built-in type `base`, with an optional pattern facet and other facets. -/
structure AtomicTarget where
  base : XsType
  user : Bool := false
  pattern : Option (Str → Bool) := none
  facets : Val → Bool := fun _ => true

/-- A built-in target type. -/
def bt (t : XsType) : AtomicTarget := { base := t }

/-- The source is a string-like value for §19.2 ("an instance of xs:string or xs:untypedAtomic,
including types derived from these by restriction"). -/
def isStringSource (a : AV) : Bool := a.type.derivesFrom .string || a.type == .untypedAtomic

/-- The cast-to-derived-type rules. §19.2: from strings, "When the target type is a derived type
that is restricted by a pattern facet, the lexical form is first checked against the pattern ...
Facets other than pattern are checked after the conversion". §19.3.1: "1. When ST is the same type
as TT: this case always succeeds, returning SV unchanged. 2. When itemType-subtype(ST, TT) is true:
... 19.3.2 ... 3. When P(ST) is the same type as P(TT): ... 19.3.3 ... 4. Otherwise ... 19.3.4".
§19.3.3: "If the value does not conform to the facets defined for the target type, then a dynamic
error is raised [err:FORG0001] ... the pattern is tested against the canonical lexical
representation of the value". §19.3.4: up to P(ST), across to P(TT) by §19.1, down by §19.3.3. -/
def castAs (C : CastParams) (a : AV) (T : AtomicTarget) : Res AV := do
  if T.base.isAbstract then .err .XPST0080 else
  if isStringSource a then
    match a.val with
    | .str s =>
      let s' := wsNormalize T.base s
      if (T.pattern.map (· s')).getD true = false then .err .FORG0001 else
      let r ← castFromString C T.base s
      if T.facets r.val then pure r else .err .FORG0001
    | _ => .err .FORG0001
  else if a.type == T.base ∧ ¬ T.user then pure a
  else if a.type.derivesFrom T.base ∧ ¬ T.user then pure { a with type := T.base }
  else
    let st := a.type.primitive
    let tp := T.base.primitive
    let up : AV := { a with type := st }
    let v ← if st == tp then pure up else castPrim C up tp
    let ok := builtinOK T.base v.val && T.facets v.val &&
      (T.pattern.map (· (castToString v))).getD true
    if ok then pure ⟨T.base, v.val⟩ else .err .FORG0001

/-- A union type: member types in declaration order, whether it is derived by facet-based
restriction from another union, and its own pattern and other facets. -/
structure UnionTarget where
  members : List AtomicTarget
  restricted : Bool := false
  pattern : Option (Str → Bool) := none
  facets : AV → Bool := fun _ => true

/-- The first member (in order) for which the cast succeeds. -/
def firstSuccess (C : CastParams) (a : AV) : List AtomicTarget → Option (AtomicTarget × AV)
  | [] => none
  | m :: ms => match castAs C a m with
    | .ok r => some (m, r)
    | .err _ => firstSuccess C a ms

/-- §19.3.5 casting to a union type: "1. A value of type xs:string or xs:untypedAtomic ... If the
union type has a pattern facet, the pattern is tested against the supplied value after whitespace
normalization, using the whiteSpace normalization rules of the member datatype against which
validation succeeds. 2. A value that is an instance of one of the atomic types in the transitive
membership of the union type, and of the union type itself ... never apply when the union is
derived by facet-based restriction ... 3. A value that is castable to one or more of the atomic
types ... cast to each atomic type in the transitive membership of the union type in turn ...
until one of these casts is successful; if none of them is successful, a dynamic error occurs
[err:FORG0001]. If the union type has constraining facets then the resulting value must satisfy
these facets ... the pattern is tested against the canonical representation of the result value";
"If more than one of these conditions applies, then the casting is done according to the rules for
the first condition that applies. If none of these conditions applies, the cast fails with a
dynamic error [err:FORG0001]." -/
def castUnion (C : CastParams) (a : AV) (U : UnionTarget) : Res AV :=
  let finish (r : AV) (lexical : Str) : Res AV :=
    if (U.pattern.map (· lexical)).getD true && U.facets r then .ok r else .err .FORG0001
  if isStringSource a then
    match firstSuccess C a U.members, a.val with
    | some (m, r), .str s => finish r (wsNormalize m.base s)
    | _, _ => .err .FORG0001
  else
    let inst := U.members.find? fun m => ¬ m.user ∧ a.type.derivesFrom m.base
    match U.restricted, inst with
    | false, some m => .ok { a with type := m.base }
    | _, _ =>
      match firstSuccess C a U.members with
      | some (_, r) => finish r (castToString r)
      | none => .err .FORG0001

/-- A list type: its item type, pattern, and the length facets on the number of items. -/
structure ListTarget where
  item : AtomicTarget
  pattern : Option (Str → Bool) := none
  lengthOK : Nat → Bool := fun _ => true

/-- §19.3.6 casting to a list type: "the supplied value must be of type xs:string or
xs:untypedAtomic ... If the list type has a pattern facet, the pattern must match the supplied
value after collapsing whitespace"; the items are the whitespace-separated tokens, each validated
against the item type; the length facets apply to the number of items. -/
def castList (C : CastParams) (a : AV) (L : ListTarget) : Res (List AV) :=
  if ¬ isStringSource a then .err .XPTY0004 else
  match a.val with
  | .str s =>
    let s := wsCollapse s
    if (L.pattern.map (· s)).getD true = false then .err .FORG0001 else
    let toks := if s.isEmpty then [] else s.splitOn ' '
    let rs := toks.map fun t => castAs C ⟨.string, .str t⟩ L.item
    if rs.any Res.isErr then .err .FORG0001
    else
      let vs := rs.filterMap Res.toOption
      if L.lengthOK vs.length then .ok vs else .err .FORG0001
  | _ => .err .FORG0001

/-- The item type of a list type: an atomic type or a union type. -/
inductive ListItem where
  | atomic (t : AtomicTarget)
  | union (u : UnionTarget)

/-- A list type whose item type is atomic or a union (§19.3.6 "or if the item type of L is a union
type, an instance of one of the atomic types in its transitive membership"). -/
structure ListTargetU where
  item : ListItem
  pattern : Option (Str → Bool) := none
  lengthOK : Nat → Bool := fun _ => true

/-- §19.3.6 for list types with an atomic or union item type: as `castList`, each token is cast
to the item type (for a union item type by `castUnion`).  Namespace-sensitive item types use the
static namespaces `C.ns`, as for xs:QName. -/
def castListU (C : CastParams) (a : AV) (L : ListTargetU) : Res (List AV) :=
  if ¬ isStringSource a then .err .XPTY0004 else
  match a.val with
  | .str s =>
    let s := wsCollapse s
    if (L.pattern.map (· s)).getD true = false then .err .FORG0001 else
    let toks := if s.isEmpty then [] else s.splitOn ' '
    let one (t : Str) : Res AV :=
      match L.item with
      | .atomic m => castAs C ⟨.string, .str t⟩ m
      | .union u => castUnion C ⟨.string, .str t⟩ u
    let rs := toks.map one
    if rs.any Res.isErr then .err .FORG0001
    else
      let vs := rs.filterMap Res.toOption
      if L.lengthOK vs.length then .ok vs else .err .FORG0001
  | _ => .err .FORG0001

/-- A list with an atomic item type is the special case. -/
theorem castListU_atomic (C : CastParams) (a : AV) (L : ListTarget) :
    castListU C a { item := .atomic L.item, pattern := L.pattern, lengthOK := L.lengthOK } = castList C a L := by
  simp [castListU, castList]

/-- §19 "If the type name allows the empty sequence and the expression to be cast is the empty
sequence, the empty sequence is returned. If the type name does not allow the empty sequence and
the expression to be cast is the empty sequence, a type error is raised [err:XPTY0004]". -/
def castOptional (C : CastParams) (a : Option AV) (T : AtomicTarget) (allowEmpty : Bool) :
    Res (Option AV) :=
  match a with
  | none => if allowEmpty then .ok none else .err .XPTY0004
  | some a => do let r ← castAs C a T; pure (some r)

end Owl2Verify.SemWeb.Full.XpathFunctions
