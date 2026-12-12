import Owl2Verify.SemWeb.Full.DidCore.Syntax
/-!
# DID Core v1.0, Section 4: the data model

* `DateTime` and its XML Schema 1.1 lexical space (`parseDateTime`, XSD 1.1 Part 2 3.3.7):
  the table of Section 4 says a datetime is "capable of losslessly expressing all values
  expressible by a dateTime"; JSON production (6.2.1), DID parameters (3.2.1) and DID
  document metadata (7.1.3) use the form "normalized to UTC 00:00:00 and without sub-second
  decimal precision" (`normalizeUtc`, `printUtc`, `isNormalizedDateTime`).
* `Dbl` : a decimal stand-in for XSD `double` (simplified: IEEE 754 rounding, NaN, the
  infinities and negative zero are not modelled).
* `Value` : the nine abstract data types of the Section 4 table (map, list, set, datetime,
  string, integer, double, boolean, null), with the INFRA constraints "no key appearing
  twice" (map) and "does not contain the same item twice" (set) as `Value.wf`.
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## Date and time (XSD 1.1 Part 2, 3.3.7 dateTime) -/

/-- A `dateTime` value in its seven-property form (XSD 1.1 D.2.1): year, month, day, hour,
minute, second (whole part and fractional digits), and an optional timezone offset in
minutes.  `hour = 24` only arises from the lexical form `24:00:00` (end of day). -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  frac : List Nat
  tz : Option Int
  deriving DecidableEq, Repr

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- XSD 1.1 D.3.2 `daysInMonth`. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + digitVal c) 0

/-- Take exactly `n` digits. -/
def takeDigits (n : Nat) (s : List Char) : Option (Nat × List Char) :=
  let ds := s.take n
  if ds.length == n && ds.all isDIGIT then some (digitsVal ds, s.drop n) else none

def expectC (c : Char) : List Char → Option (List Char)
  | d :: r => if c = d then some r else none
  | [] => none

/-- XSD `yearFrag ::= '-'? (([1-9] digit digit digit+)) | ('0' digit digit digit))`. -/
def parseYear (s : List Char) : Option (Int × List Char) :=
  let (neg, r) := match s with | '-' :: r => (true, r) | r => (false, r)
  let ds := r.takeWhile isDIGIT
  if ds.length < 4 then none
  else if ds.length > 4 && ds.head? == some '0' then none
  else
    let v : Int := digitsVal ds
    some (if neg then -v else v, r.dropWhile isDIGIT)

/-- XSD `timezoneFrag ::= 'Z' | ('+' | '-') (('0' digit | '1' [0-3]) ':' minuteFrag | '14:00')`,
in minutes. -/
def parseTz : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | sgn :: r =>
    if sgn = '+' || sgn = '-' then
      match takeDigits 2 r with
      | none => none
      | some (h, r1) =>
        match expectC ':' r1 with
        | none => none
        | some r2 =>
          match takeDigits 2 r2 with
          | some (m, []) =>
            if (h ≤ 13 && m ≤ 59) || (h == 14 && m == 0) then
              let v : Int := (h * 60 + m : Nat)
              some (some (if sgn = '-' then -v else v))
            else none
          | _ => none
    else none

/-- XSD 1.1 3.3.7.2 `dateTimeLexicalRep` with its constraint "Day-of-month Values" (the day
is at most `daysInMonth`); `24:00:00` is allowed only with zero minutes, seconds and
fraction. -/
def parseDateTime (s : List Char) : Option DateTime := do
  let (y, r) ← parseYear s
  let r ← expectC '-' r
  let (mo, r) ← takeDigits 2 r
  let r ← expectC '-' r
  let (d, r) ← takeDigits 2 r
  let r ← expectC 'T' r
  let (h, r) ← takeDigits 2 r
  let r ← expectC ':' r
  let (mi, r) ← takeDigits 2 r
  let r ← expectC ':' r
  let (se, r) ← takeDigits 2 r
  let (fr, r) ← (match r with
    | '.' :: r' =>
      let ds := r'.takeWhile isDIGIT
      if ds.isEmpty then none else some (ds.map digitVal, r'.dropWhile isDIGIT)
    | _ => some ([], r) : Option (List Nat × List Char))
  let tz ← parseTz r
  if (1 ≤ mo && mo ≤ 12) && (1 ≤ d && d ≤ daysInMonth y mo) && (mi ≤ 59 && se ≤ 59) &&
      (h ≤ 23 || (h == 24 && mi == 0 && se == 0 && fr.all (· == 0))) then
    some { year := y, month := mo, day := d, hour := h, minute := mi, second := se,
           frac := fr, tz := tz }
  else none

/-! ## Day arithmetic (proleptic Gregorian calendar) -/

/-- Days since 1970-01-01 of a civil date (H. Hinnant's `days_from_civil`; `/` on `Int` is
Euclidean division, which is floor division for the positive divisors used here). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Inverse of `daysFromCivil` (`civil_from_days`). -/
def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m.toNat, d.toNat)

/-- Seconds since 1970-01-01T00:00:00Z, ignoring the fractional part.  Modelling note: a
value without timezone is read as UTC (Observation 8). -/
def DateTime.epochSeconds (t : DateTime) : Int :=
  daysFromCivil t.year t.month t.day * 86400 + (t.hour : Int) * 3600 + (t.minute : Int) * 60 +
    (t.second : Int) - (t.tz.getD 0) * 60

/-- "normalized to UTC 00:00:00 and without sub-second decimal precision" (3.2.1, 6.2.1,
7.1.3): shift to offset zero and drop the fractional seconds. -/
def normalizeUtc (t : DateTime) : DateTime :=
  let e := t.epochSeconds
  let days := e / 86400
  let secs := e - days * 86400
  let (y, m, d) := civilFromDays days
  { year := y, month := m, day := d, hour := (secs / 3600).toNat,
    minute := ((secs % 3600) / 60).toNat, second := (secs % 60).toNat, frac := [], tz := some 0 }

def pad2 (n : Nat) : List Char := if n < 10 then '0' :: (toString n).toList else (toString n).toList

def padYear (y : Int) : List Char :=
  let a := y.natAbs
  let ds := (toString a).toList
  let ds := List.replicate (4 - ds.length) '0' ++ ds
  if y < 0 then '-' :: ds else ds

/-- The lexical form `YYYY-MM-DDThh:mm:ssZ` (e.g. `2020-12-20T19:17:47Z`). -/
def printUtc (t : DateTime) : List Char :=
  let t := normalizeUtc t
  padYear t.year ++ ['-'] ++ pad2 t.month ++ ['-'] ++ pad2 t.day ++ ['T'] ++ pad2 t.hour ++
    [':'] ++ pad2 t.minute ++ [':'] ++ pad2 t.second ++ ['Z']

/-- A string is "an XML Datetime normalized to UTC 00:00:00 and without sub-second decimal
precision" iff it is a valid `dateTime` lexical form and equals its own normalised
printing (so: `Z` timezone, no fraction, no `24:00:00`). -/
def isNormalizedDateTime (s : String) : Bool :=
  match parseDateTime s.toList with
  | none => false
  | some t => printUtc t == s.toList

/-- Two datetimes denote the same instant (to the second). -/
def DateTime.sameInstant (a b : DateTime) : Bool := a.epochSeconds == b.epochSeconds

/-! ## Doubles (simplified) -/

/-- Section 4 `double`: here the decimal `mant / 10 ^ scale`. -/
structure Dbl where
  mant : Int
  scale : Nat
  deriving DecidableEq, Repr

/-! ## Values -/

/-- The abstract data types of the Section 4 table.  A map is an association list (INFRA
ordered map), a set is an item list (INFRA ordered set); the uniqueness constraints are
`Value.wf`. -/
inductive Value where
  | map : List (String × Value) → Value
  | list : List Value → Value
  | set : List Value → Value
  | datetime : DateTime → Value
  | string : String → Value
  | integer : Int → Value
  | double : Dbl → Value
  | boolean : Bool → Value
  | null : Value
  deriving Repr, Inhabited

mutual
/-- Structural equality of values (Boolean; maps and sets are compared as sequences, the
order is the INFRA order). -/
def Value.beq : Value → Value → Bool
  | .map a, .map b => Value.beqMap a b
  | .list a, .list b => Value.beqList a b
  | .set a, .set b => Value.beqList a b
  | .datetime a, .datetime b => a == b
  | .string a, .string b => a == b
  | .integer a, .integer b => a == b
  | .double a, .double b => a == b
  | .boolean a, .boolean b => a == b
  | .null, .null => true
  | _, _ => false
def Value.beqMap : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (k, v) :: a, (k', v') :: b => k == k' && Value.beq v v' && Value.beqMap a b
  | _, _ => false
def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | v :: a, v' :: b => Value.beq v v' && Value.beqList a b
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

/-- No two items of a list are equal. -/
def noDupBy {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: r => !(r.any (eq x)) && noDupBy eq r

mutual
/-- INFRA constraints of Section 4: "A finite ordered sequence of key/value pairs, with no
key appearing twice" (map); "does not contain the same item twice" (set). -/
def Value.wf : Value → Bool
  | .map kvs => noDupBy (· == ·) (kvs.map (·.1)) && Value.wfMap kvs
  | .list vs => Value.wfList vs
  | .set vs => noDupBy Value.beq vs && Value.wfList vs
  | _ => true
def Value.wfMap : List (String × Value) → Bool
  | [] => true
  | (_, v) :: r => Value.wf v && Value.wfMap r
def Value.wfList : List Value → Bool
  | [] => true
  | v :: r => Value.wf v && Value.wfList r
end

namespace Value

/-- Entry `k` of a map. -/
def get? : Value → String → Option Value
  | .map kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

def has (v : Value) (k : String) : Bool := (v.get? k).isSome

def keys : Value → List String
  | .map kvs => kvs.map (·.1)
  | _ => []

def entries : Value → List (String × Value)
  | .map kvs => kvs
  | _ => []

def asString? : Value → Option String
  | .string s => some s
  | _ => none

def isMap : Value → Bool | .map _ => true | _ => false
def isSet : Value → Bool | .set _ => true | _ => false
def isString : Value → Bool | .string _ => true | _ => false

/-- Items of a set or list. -/
def items : Value → List Value
  | .set vs => vs
  | .list vs => vs
  | _ => []

/-- Remove entry `k` from a map. -/
def erase : Value → String → Value
  | .map kvs, k => .map (kvs.filter (fun p => p.1 != k))
  | v, _ => v

/-- Set entry `k` of a map (replace or append). -/
def insert : Value → String → Value → Value
  | .map kvs, k, v =>
    if kvs.any (fun p => p.1 == k) then .map (kvs.map (fun p => if p.1 == k then (k, v) else p))
    else .map (kvs ++ [(k, v)])
  | w, _, _ => w

end Value

end Owl2Verify.SemWeb.Full.DidCore
