/-
  SPARQL 1.1 Query Language (W3C Recommendation, 21 March 2013), complete translation of
  sections 15, 16, 17 and 19.  Part 1: RDF terms, operand data types (17.1), the parameters the
  specification delegates elsewhere, and the value mappings used by the operators.

  Modelling notes.
  * RDF terms follow the RDF 1.0 abstract syntax used by this document: plain literals (with an
    optional language tag) and typed literals.  A "simple literal" is a plain literal without a
    language tag.
  * Everything the document delegates elsewhere (floating point, regular expressions, Unicode case
    mapping, hash functions, xsd:dateTime time-line arithmetic, IRI resolution, xsd:decimal division
    precision, fresh values) is a field of `Params`; the properties the document assumes of them are
    stated in `Params.Laws`.  Nothing is an axiom.
  * A "type error" is `none`.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-! ## RDF terms -/

/-- RDF literal: plain literal (optional language tag) or typed literal (datatype IRI). -/
inductive Literal where
  | plain (lex : String) (lang : Option String)
  | typed (lex : String) (dt : String)
  deriving DecidableEq, Repr

/-- 17.1 "RDF term denotes the types IRI, literal, and blank node". -/
inductive Term where
  | iri (s : String)
  | bnode (label : String)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- Convenience constructors. -/
def Term.simple (s : String) : Term := .lit (.plain s none)
def Term.typedLit (s dt : String) : Term := .lit (.typed s dt)

/-! ## 17.1 Datatype IRIs -/

def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def xsdInteger : String := "http://www.w3.org/2001/XMLSchema#integer"
def xsdDecimal : String := "http://www.w3.org/2001/XMLSchema#decimal"
def xsdFloat : String := "http://www.w3.org/2001/XMLSchema#float"
def xsdDouble : String := "http://www.w3.org/2001/XMLSchema#double"
def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"
def xsdBoolean : String := "http://www.w3.org/2001/XMLSchema#boolean"
def xsdDateTime : String := "http://www.w3.org/2001/XMLSchema#dateTime"
def xsdDayTimeDuration : String := "http://www.w3.org/2001/XMLSchema#dayTimeDuration"
def rdfLangString : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- Local name of an IRI in the XML Schema namespace. -/
def xsdLocal (s : String) : Option String :=
  if xsdNS.toList.isPrefixOf s.toList then some (String.ofList (s.toList.drop xsdNS.length)) else none

/-- 17.1: the types derived from xsd:integer that are valid arguments of numeric functions, with
their value-space bounds (lower, upper); `none` = unbounded. -/
def intBounds : String → Option (Option Int × Option Int)
  | "integer" => some (none, none)
  | "nonPositiveInteger" => some (none, some 0)
  | "negativeInteger" => some (none, some (-1))
  | "long" => some (some (-((2 : Int) ^ 63)), some ((2 : Int) ^ 63 - 1))
  | "int" => some (some (-((2 : Int) ^ 31)), some ((2 : Int) ^ 31 - 1))
  | "short" => some (some (-32768), some 32767)
  | "byte" => some (some (-128), some 127)
  | "nonNegativeInteger" => some (some 0, none)
  | "unsignedLong" => some (some 0, some ((2 : Int) ^ 64 - 1))
  | "unsignedInt" => some (some 0, some ((2 : Int) ^ 32 - 1))
  | "unsignedShort" => some (some 0, some 65535)
  | "unsignedByte" => some (some 0, some 255)
  | "positiveInteger" => some (some 1, none)
  | _ => none

/-- Is the datatype IRI xsd:integer or one of the derived integer types listed in 17.1? -/
def isIntegerDatatype (dt : String) : Bool :=
  match xsdLocal dt with
  | some n => (intBounds n).isSome
  | none => false

/-! ## Exact decimals (xsd:decimal values) -/

/-- An xsd:decimal value `mant / 10^scale`. -/
structure Dec where
  mant : Int
  scale : Nat
  deriving DecidableEq, Repr

namespace Dec
def pow10 (n : Nat) : Int := (10 : Int) ^ n
def ofInt (n : Int) : Dec := ⟨n, 0⟩
def zero : Dec := ⟨0, 0⟩
def add (a b : Dec) : Dec :=
  let s := max a.scale b.scale
  ⟨a.mant * pow10 (s - a.scale) + b.mant * pow10 (s - b.scale), s⟩
def neg (a : Dec) : Dec := ⟨-a.mant, a.scale⟩
def sub (a b : Dec) : Dec := add a (neg b)
def mul (a b : Dec) : Dec := ⟨a.mant * b.mant, a.scale + b.scale⟩
/-- Both mantissas at the common scale. -/
def aligned (a b : Dec) : Int × Int :=
  let s := max a.scale b.scale
  (a.mant * pow10 (s - a.scale), b.mant * pow10 (s - b.scale))
def eq (a b : Dec) : Bool := (aligned a b).1 == (aligned a b).2
def lt (a b : Dec) : Bool := decide ((aligned a b).1 < (aligned a b).2)
def isZero (a : Dec) : Bool := a.mant == 0
def abs (a : Dec) : Dec := ⟨(a.mant.natAbs : Int), a.scale⟩
/-- Largest integer not greater than the value. -/
def floorInt (a : Dec) : Int := Int.fdiv a.mant (pow10 a.scale)
def ceilInt (a : Dec) : Int := -(floorInt (neg a))
/-- fn:round: closest integer, ties towards positive infinity. -/
def roundInt (a : Dec) : Int := Int.fdiv (2 * a.mant + pow10 a.scale) (2 * pow10 a.scale)
/-- Integer part truncated toward zero. -/
def truncInt (a : Dec) : Int := if a.mant < 0 then ceilInt a else floorInt a

/-- Remove trailing fractional zeros (fuel = scale). -/
def norm : Nat → Dec → Dec
  | 0, d => d
  | n + 1, d => if d.scale > 0 && d.mant % 10 == 0 then norm n ⟨d.mant / 10, d.scale - 1⟩ else d

/-- Canonical lexical form: at least one fractional digit, no trailing zeros. -/
def lexical (d : Dec) : String :=
  let n := norm d.scale d
  let digits := toString n.mant.natAbs
  let padded := String.ofList (List.replicate (n.scale + 1 - digits.length) '0') ++ digits
  let ip := String.ofList (padded.toList.take (padded.length - n.scale))
  let fp := String.ofList (padded.toList.drop (padded.length - n.scale))
  (if n.mant < 0 then "-" else "") ++ ip ++ "." ++ (if n.scale == 0 then "0" else fp)
end Dec

/-! ## Lexical-to-value mappings (XML Schema, used by 17.1 and 17.5) -/

def digitVal (c : Char) : Nat := c.toNat - 48
def digitsToNat (cs : List Char) : Nat := cs.foldl (fun a c => a * 10 + digitVal c) 0
def allDigits (cs : List Char) : Bool := cs.all Char.isDigit

/-- Lexical space of xsd:integer: `[+-]?[0-9]+`. -/
def parseInteger (s : String) : Option Int :=
  let ok (r : List Char) : Bool := !r.isEmpty && allDigits r
  match s.toList with
  | '-' :: r => if ok r then some (-(digitsToNat r : Int)) else none
  | '+' :: r => if ok r then some (digitsToNat r : Int) else none
  | r => if ok r then some (digitsToNat r : Int) else none

/-- Lexical space of xsd:decimal. -/
def parseDecimal (s : String) : Option Dec :=
  let (neg, cs) := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let sg (n : Nat) : Int := if neg then -(n : Int) else (n : Int)
  let (ip, rest) := cs.span Char.isDigit
  match rest with
  | [] => if ip.isEmpty then none else some ⟨sg (digitsToNat ip), 0⟩
  | '.' :: fp =>
      if allDigits fp && !(ip.isEmpty && fp.isEmpty) then some ⟨sg (digitsToNat (ip ++ fp)), fp.length⟩
      else none
  | _ => none

/-- Lexical space of xsd:boolean. -/
def parseBoolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | "1" => some true
  | "0" => some false
  | _ => none

/-! ## xsd:dateTime values -/

/-- An xsd:dateTime value by its seven components (XML Schema 3.2.7.1); `tz` is the offset in
minutes, `none` if the timezone is absent. -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Dec
  tz : Option Int
  deriving DecidableEq, Repr

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- `±hh:mm`, `Z` or nothing. -/
def parseTz : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | sg :: h1 :: h2 :: ':' :: m1 :: m2 :: [] =>
      if (sg == '+' || sg == '-') && allDigits [h1, h2, m1, m2] then
        let h := digitsToNat [h1, h2]
        let m := digitsToNat [m1, m2]
        if m ≤ 59 && h * 60 + m ≤ 840 then
          some (some (if sg == '-' then -((h * 60 + m : Nat) : Int) else ((h * 60 + m : Nat) : Int)))
        else none
      else none
  | _ => none

/-- The day after a date. -/
def nextDay (y : Int) (m d : Nat) : Int × Nat × Nat :=
  if d < daysInMonth y m then (y, m, d + 1) else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)

/-- Lexical space of xsd:dateTime.  The end-of-day form `24:00:00` (all fractional digits zero) is
accepted and denotes 00:00:00 of the next day (XML Schema Part 2, 3.2.7.1; F&O examples
`1999-12-31T24:00:00` = `2000-01-01T00:00:00`). -/
def parseDateTime (s : String) : Option DateTime :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | _ => (false, cs)
  let (ys, r1) := cs.span Char.isDigit
  if ys.length < 4 then none else
  match r1 with
  | '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: 'T' :: h1 :: h2 :: ':' :: n1 :: n2 :: ':' :: s1 :: s2 :: r2 =>
    if !allDigits [m1, m2, d1, d2, h1, h2, n1, n2, s1, s2] then none else
    let y : Int := if neg then -(digitsToNat ys : Int) else (digitsToNat ys : Int)
    let mo := digitsToNat [m1, m2]
    let d := digitsToNat [d1, d2]
    let h := digitsToNat [h1, h2]
    let mi := digitsToNat [n1, n2]
    let se := digitsToNat [s1, s2]
    let (frac, r3) := match r2 with
      | '.' :: r => r.span Char.isDigit
      | _ => ([], r2)
    let fracOk := match r2 with
      | '.' :: _ => !frac.isEmpty
      | _ => true
    match parseTz r3 with
    | none => none
    | some tz =>
      let endOfDay := h == 24 && mi == 0 && se == 0 && frac.all (· == '0')
      if fracOk && 1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysInMonth y mo && (h ≤ 23 || endOfDay) && mi ≤ 59 && se ≤ 59 then
        let sec : Dec := ⟨((se * (10 ^ frac.length) + digitsToNat frac : Nat) : Int), frac.length⟩
        if endOfDay then
          let nd := nextDay y mo d
          some ⟨nd.1, nd.2.1, nd.2.2, 0, 0, sec, tz⟩
        else some ⟨y, mo, d, h, mi, sec, tz⟩
      else none
  | _ => none

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- Canonical-style lexical form of an xsd:dateTime. -/
def DateTime.lexical (d : DateTime) : String :=
  let n := Dec.norm d.second.scale d.second
  let ip := (Dec.floorInt n).toNat
  let fr := (n.mant - Dec.floorInt n * Dec.pow10 n.scale).toNat
  let fs := toString fr
  let secs := pad2 ip ++ (if n.scale == 0 then "" else "." ++ String.ofList (List.replicate (n.scale - fs.length) '0') ++ fs)
  let ys := toString d.year.natAbs
  let y := (if d.year < 0 then "-" else "") ++ String.ofList (List.replicate (4 - ys.length) '0') ++ ys
  let tzs := match d.tz with
    | none => ""
    | some 0 => "Z"
    | some t => (if t < 0 then "-" else "+") ++ pad2 (t.natAbs / 60) ++ ":" ++ pad2 (t.natAbs % 60)
  y ++ "-" ++ pad2 d.month ++ "-" ++ pad2 d.day ++ "T" ++ pad2 d.hour ++ ":" ++ pad2 d.minute ++ ":" ++ secs ++ tzs

/-! ## Parameters delegated to other specifications -/

/-- Arithmetic of one IEEE floating point type (xsd:float or xsd:double): delegated to XML Schema,
XPath Functions and Operators and IEEE 754. -/
structure FloatOps (α : Type) where
  ofString : String → Option α
  lex : α → String
  ofInt : Int → α
  ofDec : Dec → α
  toDec : α → Option Dec
  toInt : α → Option Int
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  abs : α → α
  floor : α → α
  ceil : α → α
  round : α → α
  eq : α → α → Bool
  lt : α → α → Bool
  isNaN : α → Bool
  isZero : α → Bool

/-- Everything the document delegates to other specifications or leaves to the implementation. -/
structure Params where
  Fl : Type
  Db : Type
  flt : FloatOps Fl
  dbl : FloatOps Db
  fltToDbl : Fl → Db
  dblToFlt : Db → Fl
  /-- op:numeric-divide on xsd:decimal (precision is implementation-defined in F&O). -/
  decDiv : Dec → Dec → Option Dec
  /-- fn:matches (XPath 7.6.1): text, pattern, flags; `none` = invalid pattern or flags. -/
  regexMatches : String → String → String → Option Bool
  /-- fn:replace: input, pattern, replacement, flags. -/
  regexReplace : String → String → String → String → Option String
  ucase : String → String
  lcase : String → String
  md5 : String → String
  sha1 : String → String
  sha256 : String → String
  sha384 : String → String
  sha512 : String → String
  /-- The xsd:dateTime order on the time line; `none` when indeterminate. -/
  dtCompare : DateTime → DateTime → Option Ordering
  /-- RFC 3986/3987 resolution against the base IRI of the query; `none` if not absolute. -/
  resolveIri : String → Option String
  /-- NOW(): fixed for one query execution. -/
  now : DateTime
  /-- RAND(): value for (solution, call site). -/
  randAt : Nat → Nat → Db
  /-- UUID()/STRUUID(): the scheme-specific part, for (solution, call site). -/
  uuidAt : Nat → Nat → String
  /-- BNODE(): label for (solution, call site). -/
  bnodeAt : Nat → Nat → String
  /-- BNODE(label): label for (solution, simple literal). -/
  bnodeLabelAt : Nat → String → String
  /-- Blank node labels of the dataset being queried. -/
  datasetBnode : String → Bool
  /-- 17.6: extension functions named by an IRI. -/
  extFun : String → List Term → Option Term
  /-- 17.3.1 and 17.6: extra results for argument combinations the document leaves as errors
  (function or operator name, arguments).  Consulted only where the document gives an error. -/
  extErr : String → List Term → Option Term

/-- The properties the document assumes of the parameters. -/
structure Params.Laws (P : Params) : Prop where
  /-- RAND(): "between 0 (inclusive) and 1.0e0 (exclusive)". -/
  rand_range : ∀ s k, P.dbl.lt (P.randAt s k) (P.dbl.ofInt 0) = false ∧
      P.dbl.lt (P.randAt s k) (P.dbl.ofInt 1) = true
  /-- UUID(): "Each call of UUID() returns a different UUID". -/
  uuid_inj : ∀ s k s' k', P.uuidAt s k = P.uuidAt s' k' → s = s' ∧ k = k'
  /-- "It must not be the 'nil' UUID (all zeroes)." -/
  uuid_not_nil : ∀ s k, P.uuidAt s k ≠ "00000000-0000-0000-0000-000000000000"
  /-- BNODE(): distinct from each other, from the labelled forms and from the dataset. -/
  bnode_inj : ∀ s k s' k', P.bnodeAt s k = P.bnodeAt s' k' → s = s' ∧ k = k'
  bnode_label_inj : ∀ s l s' l', P.bnodeLabelAt s l = P.bnodeLabelAt s' l' → s = s' ∧ l = l'
  bnode_disjoint : ∀ s k s' l, P.bnodeAt s k ≠ P.bnodeLabelAt s' l
  bnode_fresh : ∀ s k, P.datasetBnode (P.bnodeAt s k) = false
  bnode_label_fresh : ∀ s l, P.datasetBnode (P.bnodeLabelAt s l) = false
  /-- Exact decimal division is exact. -/
  decDiv_exact : ∀ a b c, Dec.isZero b = false → Dec.eq (Dec.mul c b) a = true →
      ∃ d, P.decDiv a b = some d ∧ Dec.eq d c = true
  decDiv_zero : ∀ a b, Dec.isZero b = true → P.decDiv a b = none
  /-- The time-line order is antisymmetric. -/
  dtCompare_swap : ∀ a b o, P.dtCompare a b = some o → P.dtCompare b a = some o.swap
  /-- IEEE: NaN is not equal to itself; other values are. -/
  flt_eq_refl : ∀ x, P.flt.isNaN x = false → P.flt.eq x x = true
  flt_nan_ne : ∀ x, P.flt.isNaN x = true → P.flt.eq x x = false
  dbl_eq_refl : ∀ x, P.dbl.isNaN x = false → P.dbl.eq x x = true
  dbl_nan_ne : ∀ x, P.dbl.isNaN x = true → P.dbl.eq x x = false

end Owl2Verify.SemWeb.Full.SparqlExpressions
