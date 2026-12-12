/-!
# Verifiable Credential Data Integrity 1.0: basic definitions

Local definitions only.  No other `SemWeb.Full` module is imported; the JSON value type, the
string utilities and the XML Schema `dateTime` parser below are copied (with small changes)
from `Owl2Verify/SemWeb/Full/VerifiableCredentials/Basic.lean`, as the coverage file says.

* JSON values (the "map" / Infra values of the algorithms), with get / set / delete.
* byte sequences as lists of natural numbers below 256, hexadecimal literals for checks.
* the XML Schema 1.1 Part 2 `dateTime` / `dateTimeStamp` lexical space (used by `created`,
  `expires`, and by the cryptosuite proof configuration algorithms).
* an approximation of the URL Standard's "valid URL string" (a parameter everywhere).
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- JSON values (RFC 8259), the "map" of the Infra Standard used by section 4 of the
specification.  Objects are association lists (order kept).  Numbers are integers only
(modelling note: no example of the three documents needs other numbers). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

namespace Json

/-- First value stored under key `k` of an object. -/
def get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

def has (j : Json) (k : String) : Bool := (j.get? k).isSome

def isObj : Json → Bool | .obj _ => true | _ => false
def isStr : Json → Bool | .str _ => true | _ => false
def isArr : Json → Bool | .arr _ => true | _ => false
def isNull : Json → Bool | .null => true | _ => false

def asStr? : Json → Option String | .str s => some s | _ => none
def asArr? : Json → Option (List Json) | .arr xs => some xs | _ => none
def asNat? : Json → Option Nat | .num n => if 0 ≤ n then some n.toNat else none | _ => none

def keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- The JSON-LD view of a value as a set: an array is its items, anything else a singleton. -/
def items : Json → List Json
  | .arr xs => xs
  | j => [j]

/-- Set the value of key `k`: replace the first entry with key `k`, or append one. -/
def set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs =>
    if kvs.any (fun p => p.1 == k) then
      .obj (kvs.map (fun p => if p.1 == k then (k, v) else p))
    else .obj (kvs ++ [(k, v)])
  | _ => j

/-- Remove key `k` ("a copy of ... with the proof value removed"). -/
def del (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (fun p => !(p.1 == k)))
  | _ => j

/-- Structural equality bounded by `fuel` (the derived `BEq` of a nested inductive type is not
reducible by `decide`; this one is).  Object members are compared in order. -/
def eqF : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num a, .num b => a == b
  | _ + 1, .str a, .str b => a == b
  | n + 1, .arr xs, .arr ys =>
    xs.length == ys.length && (xs.zip ys).all (fun p => eqF n p.1 p.2)
  | n + 1, .obj xs, .obj ys =>
    xs.length == ys.length && (xs.zip ys).all (fun p => p.1.1 == p.2.1 && eqF n p.1.2 p.2.2)
  | _, _, _ => false

/-- Equality of JSON values in which the order of object members does not matter (a JSON
object is an unordered collection of members, RFC 8259 section 4); bounded by `fuel`. -/
def eqU : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num a, .num b => a == b
  | _ + 1, .str a, .str b => a == b
  | n + 1, .arr xs, .arr ys =>
    xs.length == ys.length && (xs.zip ys).all (fun p => eqU n p.1 p.2)
  | n + 1, .obj xs, .obj ys =>
    xs.length == ys.length &&
      xs.all (fun p => ys.any (fun q => p.1 == q.1 && eqU n p.2 q.2))
  | _, _, _ => false

instance : BEq Json := ⟨eqF 64⟩

end Json

/-! ## Byte sequences -/

/-- A byte sequence: every element is below 256. -/
abbrev Bytes := List Nat

def Bytes.valid (b : Bytes) : Bool := b.all (fun x => Nat.blt x 256)

def hexVal (c : Char) : Nat :=
  if Nat.ble 48 c.toNat && Nat.ble c.toNat 57 then c.toNat - 48
  else if Nat.ble 97 c.toNat && Nat.ble c.toNat 102 then c.toNat - 87
  else if Nat.ble 65 c.toNat && Nat.ble c.toNat 70 then c.toNat - 55
  else 0

/-- Hexadecimal string to bytes (two digits per byte), for the test vectors. -/
def hexL : List Char → Bytes
  | a :: b :: r => (hexVal a * 16 + hexVal b) :: hexL r
  | _ => []

def hex (s : String) : Bytes := hexL s.toList

/-- Big-endian value of a byte sequence. -/
def Bytes.toNat (b : Bytes) : Nat := b.foldl (fun a x => a * 256 + x) 0

/-! ## String utilities (on `String.toList`, so that `decide` can evaluate them) -/

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

def isDig (c : Char) : Bool := Nat.ble 48 c.toNat && Nat.ble c.toNat 57
def isAlphaC (c : Char) : Bool :=
  (Nat.ble 65 c.toNat && Nat.ble c.toNat 90) || (Nat.ble 97 c.toNat && Nat.ble c.toNat 122)
def isAlnumC (c : Char) : Bool := isDig c || isAlphaC c

def digitVal (c : Char) : Nat := c.toNat - 48
def natOfDigits (l : List Char) : Nat := l.foldl (fun a c => a * 10 + digitVal c) 0

/-- Decimal digits of a natural number. -/
def natStr (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

/-- Split a character list at every occurrence of a separator. -/
def splitOnChar (sep : Char) (l : List Char) : List (List Char) :=
  (l.foldr (fun c (acc : List Char × List (List Char)) =>
      if c == sep then ([], acc.1 :: acc.2) else (c :: acc.1, acc.2)) ([], [])) |>
    fun r => r.1 :: r.2

/-- Remove a prefix, if present. -/
def dropPrefix? : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then dropPrefix? ps cs else none

/-! ## XML Schema 1.1 Part 2 `dateTime` and `dateTimeStamp` -/

/-- A parsed `xsd:dateTime` lexical value; `tz = none` means no timezone offset was written
(such a value is a `dateTime` but not a `dateTimeStamp`). -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  tz : Option Int
  deriving Repr

private def req (b : Bool) : Option Unit := if b then some () else none

private def take2 : List Char → Option (Nat × List Char)
  | a :: b :: r => if isDig a && isDig b then some (digitVal a * 10 + digitVal b, r) else none
  | _ => none

private def expectC (c : Char) : List Char → Option (List Char)
  | x :: r => if x == c then some r else none
  | [] => none

/-- Year: `-?([1-9][0-9]{3,}|0[0-9]{3})`. -/
private def parseYear (l : List Char) : Option (Int × List Char) :=
  let neg := match l with | '-' :: _ => true | _ => false
  let l := match l with | '-' :: r => r | _ => l
  let ds := l.takeWhile isDig
  let rest := l.dropWhile isDig
  let shape := match ds with
    | [] => false
    | '0' :: _ => ds.length == 4
    | _ => Nat.ble 4 ds.length
  if shape then
    let n : Int := Int.ofNat (natOfDigits ds)
    some (if neg then -n else n, rest)
  else none

/-- Timezone: `Z|(\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00)`; `some none` = absent. -/
private def parseTz : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | s :: r =>
    if s == '+' || s == '-' then do
      let (hh, r) ← take2 r
      let r ← expectC ':' r
      let (mm, r) ← take2 r
      req r.isEmpty
      req ((Nat.ble hh 13 && Nat.ble mm 59) || (hh == 14 && mm == 0))
      let m : Int := Int.ofNat (hh * 60 + mm)
      pure (some (if s == '-' then -m else m))
    else none

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- Parse the `dateTime` lexical space of XML Schema 1.1 Part 2 (section 3.3.7), with the
day-of-month constraint. -/
def parseDateTime (s : String) : Option DateTime := do
  let (y, l) ← parseYear s.toList
  let l ← expectC '-' l
  let (mo, l) ← take2 l
  req (Nat.ble 1 mo && Nat.ble mo 12)
  let l ← expectC '-' l
  let (d, l) ← take2 l
  req (Nat.ble 1 d && Nat.ble d (daysInMonth y mo))
  let l ← expectC 'T' l
  let (h, l) ← take2 l
  let l ← expectC ':' l
  let (mi, l) ← take2 l
  req (Nat.ble mi 59)
  let l ← expectC ':' l
  let (se, l) ← take2 l
  req (Nat.ble se 59)
  let (fzero, l) ← (match l with
    | '.' :: r =>
      let ds := r.takeWhile isDig
      if ds.isEmpty then none else some (ds.all (· == '0'), r.dropWhile isDig)
    | _ => some (true, l))
  req (Nat.ble h 23 || (h == 24 && mi == 0 && se == 0 && fzero))
  let tz ← parseTz l
  pure { year := y, month := mo, day := d, hour := h, minute := mi, second := se, tz := tz }

/-- "a valid [XMLSCHEMA11-2] datetime" (cryptosuite proof configuration algorithms). -/
def isXsdDateTime (s : String) : Bool := (parseDateTime s).isSome

/-- "an [XMLSCHEMA11-2] dateTimeStamp string" (section 2.1): a `dateTime` with an offset. -/
def isDateTimeStamp (s : String) : Bool :=
  match parseDateTime s with
  | some d => d.tz.isSome
  | none => false

/-! ## Approximation of delegated URL syntax (a parameter wherever it is used) -/

/-- Approximation of "an absolute URL" of the URL Standard: `scheme ":" rest`, scheme
`ALPHA *(ALPHA / DIGIT / "+" / "-" / ".")`, no control characters or spaces. -/
def approxIsUrl (s : String) : Bool :=
  match s.toList with
  | c :: r =>
    isAlphaC c &&
      (match r.dropWhile (fun x => isAlnumC x || x == '+' || x == '-' || x == '.') with
       | ':' :: rest => !rest.isEmpty && rest.all (fun x => Nat.blt 32 x.toNat)
       | _ => false)
  | [] => false

/-- Split a URL at its first `#`: primary resource and fragment (with the `#`, or empty). -/
def splitFragment (s : String) : String × String :=
  (String.ofList (s.toList.takeWhile (· != '#')), String.ofList (s.toList.dropWhile (· != '#')))

end Owl2Verify.SemWeb.Full.VcDataIntegrity
