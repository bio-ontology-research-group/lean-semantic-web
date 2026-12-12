/-!
# Verifiable Credentials Data Model v2.0: basic definitions

Local definitions only (no imports of other `SemWeb.Full` modules): JSON values, a few
string utilities, the XML Schema 1.1 `dateTimeStamp` lexical space with its timeline order
(section 4.9 and 5.8), Subresource Integrity strings (`sriString`, section B.3.1), and
approximations of URL / media type / language tag syntax that the specification delegates to
other documents.  Everything delegated is a field of `Env` (see `Core`).
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- JSON values (RFC 8259).  Objects are association lists (order and duplicates kept).
Modelling note: numbers are integers only; no example of the document needs more. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, BEq, Inhabited

namespace Json

/-- First value stored under key `k` of an object. -/
def get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

def has (j : Json) (k : String) : Bool := (j.get? k).isSome

def isObj : Json → Bool | .obj _ => true | _ => false
def isStr : Json → Bool | .str _ => true | _ => false
def isArr : Json → Bool | .arr _ => true | _ => false

def asStr? : Json → Option String | .str s => some s | _ => none

def keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- The JSON-LD view of a value as a set: an array is its items, anything else is a singleton. -/
def items : Json → List Json
  | .arr xs => xs
  | j => [j]

/-- Replace (or append) the value of key `k`. -/
def set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs =>
    if kvs.any (fun p => p.1 == k) then
      .obj (kvs.map (fun p => if p.1 == k then (k, v) else p))
    else .obj (kvs ++ [(k, v)])
  | _ => j

/-- Remove key `k`. -/
def del (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (fun p => !(p.1 == k)))
  | _ => j

/-- All object keys at any depth, bounded by `fuel` (modelling note: fuel bounds nesting). -/
def keysDeep : Nat → Json → List String
  | 0, _ => []
  | n + 1, .obj kvs => kvs.flatMap (fun p => p.1 :: keysDeep n p.2)
  | n + 1, .arr xs => xs.flatMap (keysDeep n)
  | _, _ => []

/-- Structural equality of JSON values, bounded by `fuel` (the derived `BEq` of a nested
inductive type is not reducible by `decide`; this one is). -/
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

/-- Like `keysDeep`, but the values stored under the keys in `skip` are not entered. -/
def keysDeepSkip (skip : List String) : Nat → Json → List String
  | 0, _ => []
  | n + 1, .obj kvs =>
    kvs.flatMap (fun p => p.1 :: (if skip.contains p.1 then [] else keysDeepSkip skip n p.2))
  | n + 1, .arr xs => xs.flatMap (keysDeepSkip skip n)
  | _, _ => []

/-- Every string value at any depth, bounded by `fuel`. -/
def strsDeep : Nat → Json → List String
  | 0, _ => []
  | n + 1, .obj kvs => kvs.flatMap (fun p => strsDeep n p.2)
  | n + 1, .arr xs => xs.flatMap (strsDeep n)
  | _, .str s => [s]
  | _, _ => []

end Json

/-! ## String utilities (on `String.toList`, so that `decide` and `rfl` can evaluate them) -/

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

def hasChar (s : String) (c : Char) : Bool := s.toList.contains c

def isDig (c : Char) : Bool := Nat.ble 48 c.toNat && Nat.ble c.toNat 57
def isAlphaC (c : Char) : Bool :=
  (Nat.ble 65 c.toNat && Nat.ble c.toNat 90) || (Nat.ble 97 c.toNat && Nat.ble c.toNat 122)
def isAlnumC (c : Char) : Bool := isDig c || isAlphaC c

def digitVal (c : Char) : Nat := c.toNat - 48
def natOfDigits (l : List Char) : Nat := l.foldl (fun a c => a * 10 + digitVal c) 0

/-- Split a character list at a separator. -/
def splitOnChar (sep : Char) (l : List Char) : List (List Char) :=
  let rec go (fuel : Nat) (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse]
    | c :: r => if c == sep then cur.reverse :: (match fuel with | 0 => [r] | f + 1 => go f [] r) else go fuel (c :: cur) r
  go l.length [] l

def isSpaceC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Split a character list at every character satisfying `p`. -/
def splitWhere (p : Char → Bool) (l : List Char) : List (List Char) :=
  (l.foldr (fun c (acc : List Char × List (List Char)) =>
      if p c then ([], acc.1 :: acc.2) else (c :: acc.1, acc.2)) ([], [])) |> fun r => r.1 :: r.2

/-! ## XML Schema 1.1 Part 2 `dateTimeStamp` (sections 4.9, 5.8) -/

/-- A parsed `xsd:dateTime` lexical value.  `tz = none` means that no timezone offset was
written (such a value is a `dateTime` but not a `dateTimeStamp`). -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  /-- fractional seconds are `fracNum / fracDen`, `fracDen` a power of ten -/
  fracNum : Nat
  fracDen : Nat
  /-- offset from UTC in minutes -/
  tz : Option Int
  /-- the `24:00:00` form: the first moment of the next day -/
  endOfDay : Bool
  deriving Repr, BEq

private def req (b : Bool) : Option Unit := if b then some () else none

private def take2 : List Char → Option (Nat × List Char)
  | a :: b :: r => if isDig a && isDig b then some (digitVal a * 10 + digitVal b, r) else none
  | _ => none

private def expectC (c : Char) : List Char → Option (List Char)
  | x :: r => if x == c then some r else none
  | [] => none

/-- Year production of the regular expression of Example 32: `-?([1-9][0-9]{3,}|0[0-9]{3})`. -/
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

private def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- Timezone production: `Z|(\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00)`; `none` = no match. -/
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

/-- Parse the lexical space of Example 32 (the regular expression of XML Schema 1.1 Part 2),
plus the optional absence of a timezone. -/
def parseDateTime (s : String) : Option DateTime := do
  let (y, l) ← parseYear s.toList
  let l ← expectC '-' l
  let (mo, l) ← take2 l
  req (Nat.ble 1 mo && Nat.ble mo 12)
  let l ← expectC '-' l
  let (d, l) ← take2 l
  req (Nat.ble 1 d && Nat.ble d 31)
  let l ← expectC 'T' l
  let (h, l) ← take2 l
  let l ← expectC ':' l
  let (mi, l) ← take2 l
  req (Nat.ble mi 59)
  let l ← expectC ':' l
  let (se, l) ← take2 l
  req (Nat.ble se 59)
  let (fnum, fden, fzero, l) ← (match l with
    | '.' :: r =>
      let ds := r.takeWhile isDig
      if ds.isEmpty then none
      else some (natOfDigits ds, pow10 ds.length, ds.all (· == '0'), r.dropWhile isDig)
    | _ => some (0, 1, true, l))
  req (Nat.ble h 23 || (h == 24 && mi == 0 && se == 0 && fzero))
  let tz ← parseTz l
  pure { year := y, month := mo, day := d, hour := h, minute := mi, second := se,
         fracNum := fnum, fracDen := fden, tz := tz, endOfDay := h == 24 }

/-- Gregorian leap year. -/
def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- The regular expression of Example 32 accepts it (31 days in every month). -/
def matchesDateTimeStampRegex (s : String) : Bool :=
  match parseDateTime s with
  | some d => d.tz.isSome
  | none => false

/-- A `dateTimeStamp` of XML Schema 1.1 Part 2: regular expression plus a real calendar day
(the note of section 5.8 says that the regular expression alone admits non-existent days). -/
def isDateTimeStamp (s : String) : Bool :=
  match parseDateTime s with
  | some d => d.tz.isSome && Nat.ble d.day (daysInMonth d.year d.month)
  | none => false

/-- Days since 1970-01-01 of a proleptic Gregorian date (Hinnant's algorithm, floor division). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y'.fdiv 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then Int.ofNat m - 3 else Int.ofNat m + 9
  let doy : Int := (153 * mp + 2) / 5 + Int.ofNat d - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- A point on the timeline: `secs + num/den` seconds after 1970-01-01T00:00:00Z. -/
structure Instant where
  secs : Int
  num : Nat
  den : Nat
  deriving Repr, BEq

/-- Section 5.8: "Time values that are incorrectly serialized without an offset MUST be
interpreted as UTC."  An absent offset is read as `Z`. -/
def DateTime.toInstant (d : DateTime) : Instant :=
  let off : Int := d.tz.getD 0
  let hs : Int := if d.endOfDay then 24 else Int.ofNat d.hour
  { secs := daysFromCivil d.year d.month d.day * 86400 + hs * 3600
            + Int.ofNat d.minute * 60 + Int.ofNat d.second - off * 60
    num := d.fracNum, den := d.fracDen }

/-- `a` is the same as or earlier than `b` on the timeline. -/
def Instant.le (a b : Instant) : Bool :=
  decide ((a.secs * Int.ofNat a.den + Int.ofNat a.num) * Int.ofNat b.den
          ≤ (b.secs * Int.ofNat b.den + Int.ofNat b.num) * Int.ofNat a.den)

/-- Temporal comparison of two timestamp strings (section 4.9: "temporally the same or
earlier"); `none` when one of them is not a date-time. -/
def temporallyLe (a b : String) : Option Bool := do
  let x ← parseDateTime a
  let y ← parseDateTime b
  pure (x.toInstant.le y.toInstant)

/-! ## Subresource Integrity strings (section B.3.1, the `sriString` datatype) -/

private def b64Val (c : Char) : Option Nat :=
  if Nat.ble 65 c.toNat && Nat.ble c.toNat 90 then some (c.toNat - 65)
  else if Nat.ble 97 c.toNat && Nat.ble c.toNat 122 then some (c.toNat - 97 + 26)
  else if isDig c then some (c.toNat - 48 + 52)
  else if c == '+' || c == '-' then some (if c == '+' then 62 else 62)
  else if c == '/' || c == '_' then some 63
  else none

/-- `base64-value = 1*( ALPHA / DIGIT / "+" / "-" / "/" / "_" ) *2( "=" )` and its value as an
integer: the bits of the digits, without the bits that only complete the last byte. -/
def parseBase64Value (l : List Char) : Option Nat :=
  let body := l.takeWhile (fun c => c != '=')
  let pad := l.dropWhile (fun c => c != '=')
  if body.isEmpty || Nat.blt 2 pad.length || !(pad.all (· == '=')) then none
  else
    match body.mapM b64Val with
    | none => none
    | some vs =>
      let n := vs.foldl (fun a v => a * 64 + v) 0
      pure (n / 2 ^ ((6 * body.length) % 8))

/-- `hash-algo = "sha256" / "sha384" / "sha512"`. -/
def sriAlgs : List String := ["sha256", "sha384", "sha512"]

/-- One `hash-with-options = hash-expression *("?" option-expression)`; the value is the pair
`(alg, val)` of the value space. -/
def parseSriToken (t : List Char) : Option (String × Nat) :=
  let main := t.takeWhile (fun c => c != '?')
  let alg := main.takeWhile (fun c => c != '-')
  let rest := main.dropWhile (fun c => c != '-')
  match rest with
  | '-' :: b64 =>
    if sriAlgs.contains (String.ofList alg) then (parseBase64Value b64).map (fun v => (String.ofList alg, v))
    else none
  | _ => none

/-- Lexical-to-value mapping of `sriString`: a possibly empty list of `(alg, val)` pairs;
`none` when the string is outside the lexical space (`integrity-metadata` ABNF of SRI 3.5).
Modelling note: the ABNF is followed for the token shapes; option expressions are skipped. -/
def parseSriString (s : String) : Option (List (String × Nat)) :=
  let toks := (splitWhere isSpaceC s.toList).filter (fun t => !t.isEmpty)
  toks.mapM parseSriToken

/-! ## Approximations of delegated syntax (all replaceable through `Env`) -/

/-- Approximation of "an absolute URL" of the URL Standard: `scheme ":" rest`, scheme
`ALPHA *(ALPHA / DIGIT / "+" / "-" / ".")`, no control characters or spaces. -/
def approxIsUrl (s : String) : Bool :=
  match s.toList with
  | c :: r =>
    isAlphaC c &&
      (let sch := r.takeWhile (fun x => isAlnumC x || x == '+' || x == '-' || x == '.')
       match r.dropWhile (fun x => isAlnumC x || x == '+' || x == '-' || x == '.') with
       | ':' :: rest => !rest.isEmpty && rest.all (fun x => Nat.blt 32 x.toNat && x != ' ') && (sch.length ≥ 0)
       | _ => false)
  | [] => false

/-- RFC 2397 `data:` URL: `data:[<mediatype>][;base64],<data>` (syntactic approximation). -/
def approxIsDataUrl (s : String) : Bool :=
  startsWith s "data:" && hasChar s ','

/-- RFC 2045 `token`: 1*<any (US-ASCII) CHAR except SPACE, CTLs, or tspecials>. -/
def isTokenChar (c : Char) : Bool :=
  Nat.blt 32 c.toNat && Nat.blt c.toNat 127 && !("()<>@,;:\\\"/[]?=".toList.contains c)

/-- RFC 2396 `uric = reserved | unreserved | escaped` (one character; `%` is checked with the two
hexadecimal digits that follow it by `allUric`). -/
def isUricChar (c : Char) : Bool :=
  isAlnumC c || "-_.!~*'()".toList.contains c || ";/?:@&=+$,".toList.contains c

def isHexC (c : Char) : Bool :=
  isDig c || (Nat.ble 65 c.toNat && Nat.ble c.toNat 70) || (Nat.ble 97 c.toNat && Nat.ble c.toNat 102)

/-- `*urlchar` of RFC 2397 (= `*uric` of RFC 2396, with `escaped = "%" hex hex`). -/
def allUric : List Char → Bool
  | [] => true
  | '%' :: a :: b :: r => isHexC a && isHexC b && allUric r
  | '%' :: _ => false
  | c :: r => isUricChar c && allUric r

/-- RFC 2397, section 3:
`dataurl := "data:" [ mediatype ] [ ";base64" ] "," data`,
`mediatype := [ type "/" subtype ] *( ";" parameter )`, `parameter := attribute "=" value`,
`data := *urlchar`; `type`, `subtype`, `attribute`, `value` are RFC 2045 tokens.  Modelling
note: a `value` written as an RFC 822 quoted-string is not accepted. -/
def isDataUrlRfc2397 (s : String) : Bool :=
  let l := s.toList
  if !("data:".toList.isPrefixOf l) then false
  else
    let rest := l.drop 5
    let header := rest.takeWhile (· != ',')
    let after := rest.dropWhile (· != ',')
    match after with
    | ',' :: data =>
      let parts := splitOnChar ';' header
      let (mt, params) := match parts with
        | p :: ps => (p, ps)
        | [] => ([], [])
      let mtOk := mt.isEmpty || (match splitOnChar '/' mt with
        | [t, u] => !t.isEmpty && !u.isEmpty && t.all isTokenChar && u.all isTokenChar
        | _ => false)
      let params' := match params.getLast? with
        | some p => if p == "base64".toList then params.dropLast else params
        | none => params
      let paramOk := params'.all (fun p => match splitOnChar '=' p with
        | [a, v] => !a.isEmpty && !v.isEmpty && a.all isTokenChar && v.all isTokenChar
        | _ => false)
      mtOk && paramOk && allUric data
    | _ => false

/-- Approximation of "a valid media type": `type "/" subtype` with RFC 6838 restricted names;
parameters after `;` are not inspected. -/
def approxIsMediaType (s : String) : Bool :=
  let main := s.toList.takeWhile (fun c => c != ';')
  let isRName := fun (c : Char) => isAlnumC c || c == '!' || c == '#' || c == '$' || c == '&'
                   || c == '^' || c == '_' || c == '.' || c == '+' || c == '-'
  match splitOnChar '/' main with
  | [t, u] => !t.isEmpty && !u.isEmpty && t.all isRName && u.all isRName
  | _ => false

/-- Approximation of a well-formed BCP 47 language tag: hyphen-separated subtags of 1-8
alphanumerics, the first one alphabetic (2 to 8 letters, or the singleton `x` / `i`). -/
def approxWellFormedLangTag (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | first :: rest =>
    first.all isAlphaC && !first.isEmpty && Nat.ble first.length 8
      && rest.all (fun t => !t.isEmpty && Nat.ble t.length 8 && t.all isAlnumC)
  | [] => false

end Owl2Verify.SemWeb.Full.VerifiableCredentials
