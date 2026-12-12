/-!
# Controlled Identifiers v1.0: values and parameters

* `Value`: the JSON values a controlled identifier document is made of (A.1: the media type
  "application/cid" requires conformance to "the application/json media type").  A "set"
  of the document is a JSON array whose items are pairwise different (`isSetOf`).
* `parseDateTimeStamp`: the [XMLSCHEMA11-2] `dateTimeStamp` lexical space used by `expires`
  and `revoked` (adapted from the `DateTime` parser of the DID Core translation,
  `Owl2Verify.SemWeb.Full.DidCore.DataModel`, which is not imported).
* `Params`: everything the document delegates to other specifications (URL Standard,
  RFC 3986, RFC 7517 JWK validity, the JOSE registries, URL parsing and dereferencing).
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds

/-- JSON values.  Numbers are integers (no number of the document is fractional). -/
inductive Value where
  | null : Value
  | bool : Bool → Value
  | num : Int → Value
  | str : String → Value
  | arr : List Value → Value
  | obj : List (String × Value) → Value
  deriving Repr, Inhabited

mutual
/-- Structural equality of values (maps compared entry by entry, in order). -/
def Value.beq : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => Value.beqList a b
  | .obj a, .obj b => Value.beqObj a b
  | _, _ => false
def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | x :: a, y :: b => Value.beq x y && Value.beqList a b
  | _, _ => false
def Value.beqObj : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (k, x) :: a, (k', y) :: b => k == k' && Value.beq x y && Value.beqObj a b
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

/-- Comparison of results (used to state the checks as Boolean equalities). -/
def exceptBeq {ε : Type} [BEq ε] : Except ε Value → Except ε Value → Bool
  | .ok a, .ok b => a == b
  | .error e, .error f => e == f
  | _, _ => false

instance {ε : Type} [BEq ε] : BEq (Except ε Value) := ⟨exceptBeq⟩

namespace Value

/-- Entry `k` of a map (the first one). -/
def get? : Value → String → Option Value
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

def has (v : Value) (k : String) : Bool := (v.get? k).isSome

def keys : Value → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

def asStr? : Value → Option String
  | .str s => some s
  | _ => none

def isObj : Value → Bool | .obj _ => true | _ => false
def isStr : Value → Bool | .str _ => true | _ => false

/-- String entry `k`. -/
def getStr? (v : Value) (k : String) : Option String := (v.get? k).bind asStr?

/-- Set entry `k` of a map (replace, or append at the end). -/
def insert : Value → String → Value → Value
  | .obj kvs, k, x =>
    if kvs.any (fun p => p.1 == k) then .obj (kvs.map (fun p => if p.1 == k then (k, x) else p))
    else .obj (kvs ++ [(k, x)])
  | w, _, _ => w

end Value

/-- No two items of a list are equal. -/
def noDupBy {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: r => !(r.any (eq x)) && noDupBy eq r

/-- A map has no key twice (JSON objects of a conforming document are read as INFRA maps). -/
def Value.keysUnique (v : Value) : Bool := noDupBy (· == ·) v.keys

/-- "a set of ...": an array whose items are pairwise different and each satisfy `p`. -/
def isSetOf (p : Value → Bool) : Value → Bool
  | .arr xs => noDupBy Value.beq xs && xs.all p
  | _ => false

/-- "a set of one or more ...". -/
def isNonEmptySetOf (p : Value → Bool) (v : Value) : Bool :=
  isSetOf p v && match v with | .arr (_ :: _) => true | _ => false

/-! ## XML Schema 1.1 `dateTimeStamp` (Part 2, 3.4.28) -/

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat
def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + digitVal c) 0

/-- Exactly `n` digits. -/
def takeDigits (n : Nat) (s : List Char) : Option (Nat × List Char) :=
  let ds := s.take n
  if ds.length == n && ds.all isDigitC then some (digitsVal ds, s.drop n) else none

def expectC (c : Char) : List Char → Option (List Char)
  | d :: r => if c = d then some r else none
  | [] => none

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- XSD 1.1 D.3.2 `daysInMonth`. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- XSD `yearFrag ::= '-'? (([1-9] digit digit digit+)) | ('0' digit digit digit))`. -/
def parseYear (s : List Char) : Option (Int × List Char) :=
  let (neg, r) := match s with | '-' :: r => (true, r) | r => (false, r)
  let ds := r.takeWhile isDigitC
  if ds.length < 4 then none
  else if ds.length > 4 && ds.head? == some '0' then none
  else
    let v : Int := digitsVal ds
    some (if neg then -v else v, r.dropWhile isDigitC)

/-- XSD `timezoneFrag`, required for `dateTimeStamp` ("explicitTimezone required"); value in
minutes. -/
def parseTzRequired : List Char → Option Int
  | ['Z'] => some 0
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
              some (if sgn = '-' then -v else v)
            else none
          | _ => none
    else none
  | [] => none

/-- A `dateTimeStamp` value: date, time, fraction digits, timezone offset in minutes. -/
structure DateTimeStamp where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  frac : List Nat
  tz : Int
  deriving DecidableEq, Repr

/-- XSD 1.1 `dateTimeStamp` lexical space: a `dateTime` lexical form
(`yearFrag '-' monthFrag '-' dayFrag 'T' (hourFrag ':' minuteFrag ':' secondFrag | endOfDayFrag)
timezoneFrag`) with a required timezone, and the day-of-month constraint. -/
def parseDateTimeStamp (s : List Char) : Option DateTimeStamp := do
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
      let ds := r'.takeWhile isDigitC
      if ds.isEmpty then none else some (ds.map digitVal, r'.dropWhile isDigitC)
    | _ => some ([], r) : Option (List Nat × List Char))
  let tz ← parseTzRequired r
  if (1 ≤ mo && mo ≤ 12) && (1 ≤ d && d ≤ daysInMonth y mo) && (mi ≤ 59 && se ≤ 59) &&
      (h ≤ 23 || (h == 24 && mi == 0 && se == 0 && fr.all (· == 0))) then
    some { year := y, month := mo, day := d, hour := h, minute := mi, second := se,
           frac := fr, tz := tz }
  else none

def isDateTimeStamp (s : String) : Bool := (parseDateTimeStamp s.toList).isSome

theorem dateTimeStamp_examples :
    isDateTimeStamp "2025-12-01T00:00:00Z" = true ∧
    isDateTimeStamp "2024-12-10T15:28:32Z" = true ∧
    isDateTimeStamp "2024-12-10T15:28:32" = false ∧
    isDateTimeStamp "2023-02-29T00:00:00Z" = false := by decide

/-- Days since 1970-01-01 (proleptic Gregorian; H. Hinnant's `days_from_civil`). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The instant of a `dateTimeStamp` in whole seconds since the epoch (UTC); the fraction
is dropped (enough for the comparisons "at or after the time of expiration" on the examples). -/
def DateTimeStamp.epochSeconds (t : DateTimeStamp) : Int :=
  daysFromCivil t.year t.month t.day * 86400 + (t.hour * 3600 + t.minute * 60 + t.second : Nat)
    - t.tz * 60

/-! ## Parameters: what the document delegates -/

/-- The dereferencing options of 3.3 ("a set of dereferencing options (options)") are opaque
to this document. -/
abbrev DerefOptions := List (String × String)

/-- What the document delegates elsewhere.
* `isUrl`: "conforms to the rules in the URL Standard" / "[URL] syntax" (a valid URL string,
  absolute or relative);
* `isAbsoluteUrl`: "a valid URL" in 3.3 step 1;
* `isUri`: "a URI conforming to [RFC3986]" (`alsoKnownAs`);
* `splitFragment`: "parsing vmIdentifier according to the rules of the URL scheme and
  extracting the primary resource identifier (without the fragment identifier)" and "the
  secondary resource identifier (the fragment identifier)";
* `resolve base ref`: "the absolute URL value" of a possibly relative URL (URL Standard
  parsing against a base);
* `isJwk`: "a map representing a JSON Web Key that conforms to [RFC7517]";
* `privateJwkMembers`: "members of the private information class, such as d" and properties
  "marked as "Private" or "Secret" in any registry contained in the JOSE Registries";
* `vmTypes`: the verification method types known to the processor (this document defines
  `JsonWebKey` and `Multikey`; others come from other specifications) with, for each, its
  verification material properties;
* `otherBases`, `multikeyExtPublic`, `multikeyExtSecret`: extension Multibase headers and
  Multikey rows from other specifications;
* `isPublic`: whether the document is "public or may be revealed to parties other than the
  legitimate holders of the secret key" (`secretKeyJwk`). -/
structure Params where
  isUrl : String → Bool
  isAbsoluteUrl : String → Bool
  isUri : String → Bool
  splitFragment : String → String × Option String
  resolve : String → String → String
  isJwk : Value → Bool
  privateJwkMembers : List String
  vmTypes : List (String × List String)
  otherBases : Char → Option (Nat × List Char)
  isPublic : Bool

/-! ## Default parameters (approximations) -/

/-- Does `pre` start `s`? -/
def startsWithL (pre s : List Char) : Bool := pre.isPrefixOf s

/-- Approximation of an absolute URL: a scheme (`ALPHA *( ALPHA / DIGIT / "+" / "-" / ".")`)
followed by `:` and at least one further character, without spaces. -/
def defaultIsAbsoluteUrl (s : String) : Bool :=
  let cs := s.toList
  let scheme := cs.takeWhile (fun c => c != ':')
  let rest := cs.drop (scheme.length + 1)
  (match scheme with
   | c :: r => c.isAlpha && r.all (fun d => d.isAlphanum || d = '+' || d = '-' || d = '.')
   | [] => false) &&
  cs.length > scheme.length + 1 && !rest.isEmpty && !(cs.any (fun c => c = ' '))

/-- Approximation of a valid URL string: absolute, or a relative reference starting with
`#`, `/`, `?` or `.`, without spaces. -/
def defaultIsUrl (s : String) : Bool :=
  defaultIsAbsoluteUrl s ||
  (match s.toList with
   | c :: _ => (c = '#' || c = '/' || c = '?' || c = '.') && !(s.toList.any (· = ' '))
   | [] => false)

/-- Split at the first `#`: the part before it and the fragment (without the `#`), as
RFC 3986 defines "fragment". -/
def defaultSplitFragment (s : String) : String × Option String :=
  let cs := s.toList
  let pre := cs.takeWhile (fun c => c != '#')
  if pre.length == cs.length then (s, none)
  else (String.ofList pre, some (String.ofList (cs.drop (pre.length + 1))))

/-- Approximation of URL parsing against a base, enough for the document's examples: an
absolute reference is kept; a fragment-only reference `#f` replaces the base's fragment. -/
def defaultResolve (base ref : String) : String :=
  if defaultIsAbsoluteUrl ref then ref
  else match ref.toList with
    | '#' :: _ => (defaultSplitFragment base).1 ++ ref
    | _ => ref

/-- Approximation of RFC 7517 validity: a map with a string `kty` member (RFC 7517 4.1
"The "kty" member MUST be present"); for `kty` `EC` the curve member `crv` must be present
(JWA 6.2.1.1, cited in 2.2.3 as "the REQUIRED crv property"). -/
def defaultIsJwk (v : Value) : Bool :=
  v.isObj && v.keysUnique &&
  (match v.getStr? "kty" with
   | some "EC" => v.has "crv"
   | some _ => true
   | none => false)

/-- The verification method types this document defines and their material properties
(2.2.2: `publicKeyMultibase`, `secretKeyMultibase`; 2.2.3: `publicKeyJwk`, `secretKeyJwk`). -/
def cidVmTypes : List (String × List String) :=
  [("Multikey", ["publicKeyMultibase", "secretKeyMultibase"]),
   ("JsonWebKey", ["publicKeyJwk", "secretKeyJwk"])]

/-- Default parameters.  The private JWK members default to the one the document names,
`d`; the JOSE registries are delegated. -/
def defaultParams : Params where
  isUrl := defaultIsUrl
  isAbsoluteUrl := defaultIsAbsoluteUrl
  isUri := defaultIsAbsoluteUrl
  splitFragment := defaultSplitFragment
  resolve := defaultResolve
  isJwk := defaultIsJwk
  privateJwkMembers := ["d"]
  vmTypes := cidVmTypes
  otherBases := fun _ => none
  isPublic := true

theorem default_url_examples :
    defaultIsUrl "https://controller.example" = true ∧
    defaultIsUrl "#key-20240828" = true ∧
    defaultIsUrl "not a url" = false ∧
    defaultSplitFragment "https://controller.example/123#key-456" =
      ("https://controller.example/123", some "key-456") ∧
    defaultResolve "https://controller.example/101" "#key-20240828" =
      "https://controller.example/101#key-20240828" := by decide

end Owl2Verify.SemWeb.Full.ControlledIds
