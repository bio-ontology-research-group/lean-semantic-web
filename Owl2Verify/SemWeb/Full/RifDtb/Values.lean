import Owl2Verify.SemWeb.Full.RifDtb.Q

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Values
  RIF Datatypes and Built-Ins 1.0 (Second Edition), W3C Recommendation 5 Feb 2013.
  Sections 2.1, 2.2.1, 2.3: constants, symbol spaces, datatypes (value spaces and
  lexical-to-value mappings), plus the value universe used by the built-ins of Section 4.

  Modelling notes.
  * Value spaces are modelled by one inductive type `Val`.  XSD relations between value spaces
    are built in: the value space of `xs:integer` is a subset of that of `xs:decimal`
    (both are `Val.dec`), the value space of `xs:string` is a subset of that of
    `rdf:PlainLiteral` (both contain `Val.str`), `xs:float` and `xs:double` are disjoint from
    each other and from the decimals (as in XSD).
  * Things the document delegates (floating-point rounding, BCP 47, XML well-formedness and
    canonical XML, the lexical space of absolute IRIs, Unicode case mapping, XPath regular
    expressions) are fields of the structure `Params`; nothing about them is assumed beyond
    the properties stated as proof fields.
  * Lexical spaces are those of XSD 1.1 *after* the whitespace facet has been applied.
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-- Character lists: the working representation of Unicode strings. -/
abbrev CS := List Char
def mkStr (l : CS) : String := String.ofList l

def isDigitC (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
def isAlphaC (c : Char) : Bool := (65 ≤ c.toNat && c.toNat ≤ 90) || (97 ≤ c.toNat && c.toNat ≤ 122)
def natOfDigits (l : CS) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 48)) 0
def allDigits (l : CS) : Bool := !l.isEmpty && l.all isDigitC
def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat && c.toNat ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c.toNat && c.toNat ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c.toNat && c.toNat ≤ 102 then some (c.toNat - 87)
  else none

/-! ### Floating point (Section 2.3: value spaces of xs:float and xs:double) -/

/-- Value of `xs:float` / `xs:double`: finite nonzero numbers (exact rationals), the two zeros,
    the two infinities and NaN. -/
inductive FVal where
  | nan
  | inf (neg : Bool)
  | zero (neg : Bool)
  | fin (r : Q)
  deriving DecidableEq, Repr

/-- PARAMETER: a floating-point format (the document delegates floating point to XSD/IEEE). -/
structure FloatFormat where
  /-- Rounding of an exact rational into the format (overflow to infinity, underflow to zero). -/
  round : Q → FVal
  /-- The finite nonzero values of the format. -/
  isFinite : Q → Bool
  /-- Representable values round to themselves. -/
  round_exact : ∀ r, isFinite r = true → round r = .fin r
  /-- Canonical lexical form; `none` where it would be implementation dependent (Sec. 4.4.1). -/
  canon : FVal → Option String

namespace FloatFormat

/-- floor of log2 of a positive rational. -/
def ilog2 (a : Q) : Int :=
  let e0 : Int := (Nat.log2 a.num.natAbs : Int) - (Nat.log2 a.den : Int)
  if Q.ble (Q.zpow 2 (e0 + 1)) a then e0 + 1
  else if Q.blt a (Q.zpow 2 e0) then e0 - 1 else e0

/-- IEEE 754 binary format with `p` significand bits and exponent range `[emin, emax]`
    (double: 53, -1022, 1023; float: 24, -126, 127), round to nearest even. -/
def ieeeRound (p : Nat) (emin emax : Int) (a : Q) : FVal :=
  if a.num == 0 then .zero false else
  let neg := a.num < 0
  let m := Q.abs a
  let e := ilog2 m
  let q := if e < emin then emin else e
  let ulp := Q.zpow 2 (q - ((p : Int) - 1))
  let n := Q.roundHalfEven (Q.div m ulp)
  let v := Q.mul (Q.ofInt n) ulp
  if Q.ble (Q.zpow 2 (emax + 1)) v then .inf neg
  else if n == 0 then .zero neg
  else .fin (if neg then Q.neg v else v)

/-- floor of log10 of a positive rational (fuel-bounded search below 1). -/
def ilog10 (m : Q) : Int :=
  if Q.ble 1 m then (Q.natDigits (Q.floor m).toNat : Int) - 1
  else
    let rec go : Nat → Nat → Int
      | 0, k => -(k : Int)
      | f + 1, k => if Q.ble 1 (Q.mul m (Q.powNat 10 k)) then -(k : Int) else go f (k + 1)
    go 400 1

/-- Shortest decimal digits `(d, e)` with `value = d * 10^e`, `d` having at most 17 digits, that
    round back to `r` (used for the canonical form of finite values). -/
def shortest (round : Q → FVal) (r : Q) : Option (Nat × Int) :=
  let m := Q.abs r
  let e10 := ilog10 m
  let rec go : Nat → Nat → Option (Nat × Int)
    | 0, _ => none
    | fuel + 1, k =>
      let ex : Int := e10 - (k : Int) + 1
      let d := (Q.roundHalfEven (Q.div m (Q.zpow 10 ex))).toNat
      let c := Q.mul (Q.ofNat' d) (Q.zpow 10 ex)
      if d != 0 && round (if r.num < 0 then Q.neg c else c) == .fin r then some (d, ex)
      else go fuel (k + 1)
  go 17 1

/-- XSD canonical float form `d.dddE<exp>` from digits `d` and exponent `ex` (value `d * 10^ex`). -/
def sciString (neg : Bool) (d : Nat) (ex : Int) : String :=
  let ds := Nat.toDigits 10 d
  let e : Int := ex + ((ds.length : Int) - 1)
  let frac := (ds.tail.reverse.dropWhile (· == '0')).reverse
  let mant := mkStr (ds.head! :: '.' :: (if frac.isEmpty then ['0'] else frac))
  (if neg then "-" else "") ++ mant ++ "E" ++ toString e

/-- Build a format from IEEE parameters; `canon` gives the XSD canonical form for the special
    values and a shortest-digits form for finite values whenever that form round-trips. -/
def ieee (p : Nat) (emin emax : Int) : FloatFormat :=
  { round := ieeeRound p emin emax
    isFinite := fun r => r.num != 0 && ieeeRound p emin emax r == .fin r
    round_exact := by
      intro r h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      exact h.2
    canon := fun
      | .nan => some "NaN"
      | .inf false => some "INF"
      | .inf true => some "-INF"
      | .zero false => some "0.0E0"
      | .zero true => some "-0.0E0"
      | .fin r => (shortest (ieeeRound p emin emax) r).map (fun de => sciString (r.num < 0) de.1 de.2) }

end FloatFormat

/-! ### Dates, times, durations (XSD 1.1 seven-property model, F&O 3.3.2) -/

/-- Proleptic Gregorian leap year (year 0 = 1 BCE as in XSD 1.1). -/
def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31
/-- Days since 1970-01-01 (Hinnant's `days_from_civil`). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era := Int.fdiv y' 400
  let yoe := y' - era * 400
  let mp : Int := ((m : Int) + 9) % 12
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468
/-- Inverse of `daysFromCivil`. -/
def civilFromDays (z0 : Int) : Int × Nat × Nat :=
  let z := z0 + 719468
  let era := Int.fdiv z 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m : Int := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m.toNat, d.toNat)

/-- `xs:dateTime` value: year, month, day, hour, minute, second, optional timezone offset in
    minutes (the timezone is an `xs:dayTimeDuration` in the spec; minutes suffice for the
    allowed range -14:00 .. 14:00). -/
structure DTV where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Q
  tz : Option Int
  deriving DecidableEq, Repr
/-- `xs:date` value. -/
structure DateV where
  year : Int
  month : Nat
  day : Nat
  tz : Option Int
  deriving DecidableEq, Repr
/-- `xs:time` value. -/
structure TimeV where
  hour : Nat
  minute : Nat
  second : Q
  tz : Option Int
  deriving DecidableEq, Repr
/-- `xs:duration` value: (months, seconds); `yearMonthDuration` has `secs = 0`,
    `dayTimeDuration` has `months = 0`. -/
structure Dur where
  months : Int
  secs : Q
  deriving DecidableEq, Repr

def tzOk : Option Int → Bool
  | none => true
  | some t => -840 ≤ t && t ≤ 840
def DTV.valid (d : DTV) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month &&
  d.hour < 24 && d.minute < 60 && Q.ble 0 d.second && Q.blt d.second 60 && tzOk d.tz
def DateV.valid (d : DateV) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month && tzOk d.tz
def TimeV.valid (d : TimeV) : Bool :=
  d.hour < 24 && d.minute < 60 && Q.ble 0 d.second && Q.blt d.second 60 && tzOk d.tz
def Dur.valid (d : Dur) : Bool :=
  (d.months ≥ 0 && Q.ble 0 d.secs) || (d.months ≤ 0 && Q.ble d.secs 0)

/-! ### Value universe -/

/-- Values of the value spaces of the datatypes of Section 2.3. -/
inductive Val where
  /-- element of the value space of `xs:string` (hence also of `rdf:PlainLiteral`) -/
  | str (s : String)
  /-- the pair `<s, l>` of `rdf:PlainLiteral`, `l` a non-empty lower-case language tag -/
  | pl (s lang : String)
  | bool (b : Bool)
  /-- `xs:decimal` and every datatype derived from it (`xs:integer`, ...) -/
  | dec (q : Q)
  | flt (f : FVal)
  | dbl (f : FVal)
  | dateTime (d : DTV)
  | date (d : DateV)
  | time (t : TimeV)
  | dur (d : Dur)
  | b64 (bytes : List Nat)
  | hex (bytes : List Nat)
  | anyURI (s : String)
  /-- `rdf:XMLLiteral`: the canonical XML string -/
  | xml (s : String)
  deriving DecidableEq, Repr

def Val.int (i : Int) : Val := .dec (Q.ofInt i)

/-- Elements of the domain of interpretation that built-ins see (Sec. 3.2, 4.11): datatype
    values, lists (`Dlist = Ilist(Dind*)`), general open lists (`Itail` with a non-list tail)
    and other individuals (denotations of `rif:iri` / `rif:local` constants, ...). -/
inductive Obj where
  | val (v : Val)
  | lst (items : List Obj)
  | openl (heads : List Obj) (tail : Obj)
  | ind (n : Nat)

mutual
def Obj.beq : Obj → Obj → Bool
  | .val a, .val b => a == b
  | .lst a, .lst b => Obj.beqL a b
  | .openl a s, .openl b t => Obj.beqL a b && Obj.beq s t
  | .ind a, .ind b => a == b
  | _, _ => false
def Obj.beqL : List Obj → List Obj → Bool
  | [], [] => true
  | a :: as, b :: bs => Obj.beq a b && Obj.beqL as bs
  | _, _ => false
end
instance : BEq Obj := ⟨Obj.beq⟩

/-- `Itail(a1 ... ak, t)`: if `t = Ilist(b..)` the result is `Ilist(a1 ... ak b ..)`
    (RIF-BLD Sec. 3.2), otherwise a general open list. -/
def Obj.itail (heads : List Obj) (t : Obj) : Obj :=
  match t with
  | .lst bs => .lst (heads ++ bs)
  | _ => .openl heads t

def Obj.int (i : Int) : Obj := .val (.int i)
def Obj.str (s : String) : Obj := .val (.str s)

/-! ### Datatypes (Section 2.3) -/

/-- The datatypes RIF dialects are expected to support (Sec. 2.3), in the order of the list. -/
inductive Dt where
  | anyURI | base64Binary | boolean | date | dateTime | dateTimeStamp | double | float
  | hexBinary | decimal | integer | long | int | short | byte
  | nonNegativeInteger | positiveInteger | unsignedLong | unsignedInt | unsignedShort
  | unsignedByte | nonPositiveInteger | negativeInteger
  | string | normalizedString | token | language | Name | NCName | NMTOKEN
  | time | dayTimeDuration | yearMonthDuration | plainLiteral | xmlLiteral
  deriving DecidableEq, Repr

namespace Dt

/-- All 35 datatypes of Sec. 2.3 (33 `xs:` datatypes, `rdf:PlainLiteral`, `rdf:XMLLiteral`). -/
def all : List Dt :=
  [anyURI, base64Binary, boolean, date, dateTime, dateTimeStamp, double, float, hexBinary,
   decimal, integer, long, int, short, byte, nonNegativeInteger, positiveInteger,
   unsignedLong, unsignedInt, unsignedShort, unsignedByte, nonPositiveInteger,
   negativeInteger, string, normalizedString, token, language, Name, NCName, NMTOKEN,
   time, dayTimeDuration, yearMonthDuration, plainLiteral, xmlLiteral]

def xsNs : String := "http://www.w3.org/2001/XMLSchema#"
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rifNs : String := "http://www.w3.org/2007/rif#"
def funcNs : String := "http://www.w3.org/2007/rif-builtin-function#"
def predNs : String := "http://www.w3.org/2007/rif-builtin-predicate#"

/-- Short name of a symbol space (Sec. 2.2.1).  For `rdf:PlainLiteral` the document says
    "short name: text". -/
def shortName : Dt → String
  | anyURI => "anyURI" | base64Binary => "base64Binary" | boolean => "boolean"
  | date => "date" | dateTime => "dateTime" | dateTimeStamp => "dateTimeStamp"
  | double => "double" | float => "float" | hexBinary => "hexBinary" | decimal => "decimal"
  | integer => "integer" | long => "long" | int => "int" | short => "short" | byte => "byte"
  | nonNegativeInteger => "nonNegativeInteger" | positiveInteger => "positiveInteger"
  | unsignedLong => "unsignedLong" | unsignedInt => "unsignedInt"
  | unsignedShort => "unsignedShort" | unsignedByte => "unsignedByte"
  | nonPositiveInteger => "nonPositiveInteger" | negativeInteger => "negativeInteger"
  | string => "string" | normalizedString => "normalizedString" | token => "token"
  | language => "language" | Name => "Name" | NCName => "NCName" | NMTOKEN => "NMTOKEN"
  | time => "time" | dayTimeDuration => "dayTimeDuration"
  | yearMonthDuration => "yearMonthDuration" | plainLiteral => "text" | xmlLiteral => "XMLLiteral"

/-- Name used by the guard predicates of Sec. 4.2 / 4.3 (`pred:is-literal-PlainLiteral`),
    which differs from the short name of Sec. 2.2.1 for `rdf:PlainLiteral`. -/
def guardName : Dt → String
  | plainLiteral => "PlainLiteral"
  | d => d.shortName

def isXs : Dt → Bool
  | plainLiteral => false
  | xmlLiteral => false
  | _ => true

/-- Identifier (IRI) of the symbol space, as listed in Sec. 2.2.1.  NOTE: the document lists
    `rdf:PlainLiteral (http://www.w3.org/1999/02/22-rdf-syntax-ns#text)`. -/
def iri : Dt → String
  | plainLiteral => rdfNs ++ "text"
  | xmlLiteral => rdfNs ++ "XMLLiteral"
  | d => xsNs ++ d.shortName

/-- Immediate parent in the derivation hierarchy shown by the sub-items of the list in
    Sec. 2.3 (and XSD): `integer ⊂ decimal`, `long ⊂ integer`, ... -/
def parent : Dt → Option Dt
  | dateTimeStamp => some dateTime
  | integer => some decimal
  | long => some integer | int => some long | short => some int | byte => some short
  | nonNegativeInteger => some integer | positiveInteger => some nonNegativeInteger
  | unsignedLong => some nonNegativeInteger | unsignedInt => some unsignedLong
  | unsignedShort => some unsignedInt | unsignedByte => some unsignedShort
  | nonPositiveInteger => some integer | negativeInteger => some nonPositiveInteger
  | normalizedString => some string | token => some normalizedString
  | language => some token | Name => some token | NCName => some Name | NMTOKEN => some token
  | _ => none

/-- Reflexive-transitive closure of `parent` (five levels suffice). -/
def derivesFrom (d e : Dt) : Bool :=
  d == e ||
  (match d.parent with
   | none => false
   | some p => p == e ||
     (match p.parent with
      | none => false
      | some p2 => p2 == e ||
        (match p2.parent with
         | none => false
         | some p3 => p3 == e ||
           (match p3.parent with
            | none => false
            | some p4 => p4 == e || (match p4.parent with | none => false | some p5 => p5 == e)))))

/-- Inclusive integer range of the integer-derived datatypes (`none`: unbounded side). -/
def intRange : Dt → Option (Option Int × Option Int)
  | integer => some (none, none)
  | long => some (some (-(2^63)), some (2^63 - 1))
  | int => some (some (-(2^31)), some (2^31 - 1))
  | short => some (some (-32768), some 32767)
  | byte => some (some (-128), some 127)
  | nonNegativeInteger => some (some 0, none)
  | positiveInteger => some (some 1, none)
  | unsignedLong => some (some 0, some (2^64 - 1))
  | unsignedInt => some (some 0, some (2^32 - 1))
  | unsignedShort => some (some 0, some 65535)
  | unsignedByte => some (some 0, some 255)
  | nonPositiveInteger => some (none, some 0)
  | negativeInteger => some (none, some (-1))
  | _ => none

end Dt

/-! ### Symbol spaces (Sec. 2.1, 2.2.1) -/

/-- A constant: lexical part and the identifier of its symbol space, `"lit"^^<space>`. -/
structure Const where
  lex : String
  space : String
  deriving DecidableEq, Repr

/-- A symbol space (Sec. 2.2.1): identifier, short name, lexical space (as a decision
    procedure). -/
structure SymbolSpace where
  id : String
  shortName : String
  lexical : String → Bool

/-- Regular expression check helpers for XML names (XML 1.1 / XML 1.0 5th ed. productions). -/
def nameStartChar (c : Char) : Bool :=
  let n := c.toNat
  n == 58 || (65 ≤ n && n ≤ 90) || n == 95 || (97 ≤ n && n ≤ 122) ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)
def nameChar (c : Char) : Bool :=
  let n := c.toNat
  nameStartChar c || n == 45 || n == 46 || (48 ≤ n && n ≤ 57) || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)
def isName (l : CS) : Bool :=
  match l with
  | [] => false
  | c :: r => nameStartChar c && r.all nameChar
def isNCName (l : CS) : Bool := isName l && !l.contains ':'
def isNMTOKEN (l : CS) : Bool := !l.isEmpty && l.all nameChar

/-- `xs:normalizedString`: no tab, line feed, carriage return. -/
def isNormalized (l : CS) : Bool := l.all (fun c => c.toNat != 9 && c.toNat != 10 && c.toNat != 13)
/-- `xs:token`: normalized, no leading/trailing space, no two consecutive spaces. -/
def isTokenCS (l : CS) : Bool :=
  isNormalized l && l.head? != some ' ' && l.getLast? != some ' ' &&
  (l.zip l.tail).all (fun p => !(p.1 == ' ' && p.2 == ' '))
/-- `xs:language`: `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`. -/
def isLanguageCS (l : CS) : Bool :=
  match (l.splitOn '-') with
  | [] => false
  | first :: rest =>
    !first.isEmpty && first.length ≤ 8 && first.all isAlphaC &&
    rest.all (fun p => !p.isEmpty && p.length ≤ 8 && p.all (fun c => isAlphaC c || isDigitC c))

end Owl2Verify.SemWeb.Full.RifDtb
