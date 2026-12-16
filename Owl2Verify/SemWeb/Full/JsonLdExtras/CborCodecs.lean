import Owl2Verify.SemWeb.Full.JsonLdExtras.CborData
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.CborCodecs

  CBOR-LD 1.0 (W3C Working Draft 1 December 2026), part 2: §7.5.3-§7.5.6 the typed-value
  codecs, with the encodings they rely on implemented here (base58btc, base64 / base64url,
  RFC 4122 UUID text, the ECMAScript Date Time String Format and `toISOString`):

  * §7.5.3 URL codec: §7.5.3.1 URL Prefix Table, Encode URL, Create URL Decoder / Decode URL,
    HTTP URL, UUID URN, Data URL, Base58 DID URL sub-codecs;
  * §7.5.4 XSD Date, §7.5.5 XSD DateTime, §7.5.6 Multibase.

  PARAMETERS: "Attempt to parse valueToEncode as a URL" (WHATWG URL parsing, `isUrl`) and the
  local time zone ECMAScript uses for date-times without an offset (`TzOffset`).  Decoders
  are given as functions returning `none` when "Create ... Decoder" returns nothing, so that
  create and decode are one step.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor

open Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## Base encodings -/

/-- The base58btc alphabet (Bitcoin). -/
def b58Alphabet : List Char := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- Index of a character in an alphabet. -/
def idxOf (alpha : List Char) (c : Char) : Option Nat :=
  let i := alpha.idxOf c
  if i < alpha.length then some i else none

/-- Minimal big-endian bytes of a natural number (empty for 0); fuel = the number itself. -/
def natBytes (n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | f + 1, n, acc => if n = 0 then acc else go f (n / 256) ((n % 256) :: acc)
  go (n + 1) n []

/-- Digits of `n` in base `b` (most significant first, empty for 0). -/
def natDigitsB (b n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | f + 1, n, acc => if n = 0 then acc else go f (n / b) ((n % b) :: acc)
  go (n + 1) n []

/-- base58btc decoding: leading `1`s are zero bytes. -/
def b58decode (s : String) : Option (List Nat) :=
  let cs := s.toList
  let zeros := (cs.takeWhile (· = '1')).length
  let rest := cs.drop zeros
  match rest.foldl (fun acc c => match acc, idxOf b58Alphabet c with
      | some a, some d => some (a * 58 + d)
      | _, _ => none) (some 0) with
  | some v => some (List.replicate zeros 0 ++ natBytes v)
  | none => none

/-- base58btc encoding. -/
def b58encode (bs : List Nat) : String :=
  let zeros := (bs.takeWhile (· = 0)).length
  let v := beVal bs
  String.ofList (List.replicate zeros '1' ++ (natDigitsB 58 v).map (fun d => b58Alphabet.getD d '?'))

/-- The base64 alphabets (RFC 4648 §4 and §5). -/
def b64Std : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
def b64Url : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- Group a list into chunks of `n` (fuel = length). -/
def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  let rec go : Nat → List α → List (List α)
    | 0, _ => []
    | f + 1, l => if l = [] then [] else l.take n :: go f (l.drop n)
  if n = 0 then [l] else go l.length l

/-- base64 encoding with or without `=` padding. -/
def b64encode (alpha : List Char) (pad : Bool) (bs : List Nat) : String :=
  String.ofList ((chunks 3 bs).flatMap (fun c =>
    let v := beVal (c ++ List.replicate (3 - c.length) 0)
    let ds := [v / 262144 % 64, v / 4096 % 64, v / 64 % 64, v % 64]
    let keep := c.length + 1
    (ds.take keep).map (fun d => alpha.getD d '?') ++
      (if pad then List.replicate (4 - keep) '=' else [])))

/-- base64 decoding (strict: padding only at the end, as required by `pad`, and zero spare
bits are not checked; the Data URL codec re-encodes to check the round trip). -/
def b64decode (alpha : List Char) (pad : Bool) (s : String) : Option (List Nat) :=
  let cs := s.toList
  let body := if pad then cs.reverse.dropWhile (· = '=') |>.reverse else cs
  let npad := cs.length - body.length
  if pad ∧ (cs.length % 4 ≠ 0 ∨ npad > 2) then none
  else if body.length % 4 = 1 then none
  else
    match body.foldr (fun c acc => match idxOf alpha c, acc with
        | some d, some ds => some (d :: ds)
        | _, _ => none) (some []) with
    | none => none
    | some ds => some ((chunks 4 ds).flatMap (fun c =>
        let v := c.foldl (fun a d => a * 64 + d) 0 * 64 ^ (4 - c.length)
        (beBytes 3 v).take (c.length - 1)))

/-! ## UUID text (RFC 4122) -/

/-- Hex digit value (lower or upper case). -/
def hexV (c : Char) : Option Nat := YamlLd.hexVal? c

/-- RFC 4122 §3 `8-4-4-4-12` hex text to 16 bytes. -/
def parseUuid (s : String) : Option (List Nat) :=
  let cs := s.toList
  if cs.length ≠ 36 then none else
  if !(cs[8]? = some '-' ∧ cs[13]? = some '-' ∧ cs[18]? = some '-' ∧ cs[23]? = some '-') then none else
  let hex := cs.filter (· ≠ '-')
  if hex.length ≠ 32 then none else
  match hex.foldr (fun c acc => match hexV c, acc with
      | some d, some ds => some (d :: ds)
      | _, _ => none) (some []) with
  | none => none
  | some ds => some ((chunks 2 ds).map (fun p => p.getD 0 0 * 16 + p.getD 1 0))

/-- Lower-case hex of a byte. -/
def hexByte (b : Nat) : List Char :=
  let h := "0123456789abcdef".toList
  [h.getD (b / 16) '0', h.getD (b % 16) '0']

/-- RFC 4122 "lowercase, hyphen-delimited form" of 16 bytes. -/
def formatUuid (bs : List Nat) : String :=
  let hx := bs.flatMap hexByte
  String.ofList (hx.take 8 ++ ['-'] ++ (hx.drop 8).take 4 ++ ['-'] ++ (hx.drop 12).take 4 ++
    ['-'] ++ (hx.drop 16).take 4 ++ ['-'] ++ hx.drop 20)

/-! ## §7.5.3 URL codec -/

/-- §7.5.3.1 "Implementations that use the URL codec MUST use the table below." -/
def urlPrefixTable : List (String × Nat) :=
  [("http://", 1), ("https://", 2), ("urn:uuid:", 3), ("data:", 4),
   ("did:v1:nym:", 1024), ("did:key:", 1025)]

/-- The URL Prefix Reverse Table. -/
def urlPrefixReverse (i : Nat) : Option String :=
  (urlPrefixTable.find? (fun p => p.2 = i)).map (·.1)

/-- Is the string lower case (equal to its lower-case form)? -/
def isLowerS (s : String) : Bool := s.toList.all (fun c => !isUpperC c)

/-- 7.5.3.5.1 Encode HTTP URL. -/
def encodeHttp (v : String) : Option IR :=
  let pre := if hasPrefix "https://" v then some "https://"
             else if hasPrefix "http://" v then some "http://" else none
  match pre with
  | none => none
  | some p => (urlPrefixTable.lookup p).map (fun i => .arr [IR.int i, .str (dropS p.length v)])

/-- 7.5.3.6.1 Encode UUID URN: binary when the rest is lower case (an invalid UUID is then an
error: "an error is thrown and encoding fails"), text otherwise. -/
def encodeUuid (v : String) : Except CErr (Option IR) :=
  if !hasPrefix "urn:uuid:" v then .ok none else
  let rest := dropS 9 v
  if isLowerS rest then
    match parseUuid rest with
    | some bs => .ok (some (.arr [IR.int 3, .bytes bs]))
    | none => .error .invalidUuid
  else .ok (some (.arr [IR.int 3, .str rest]))

/-- Split at the LAST occurrence of `;base64,` (the greedy `.*` of
`^data:(?<mediatype>.*);base64,(?<data>.*)$`). -/
def splitLastBase64 (cs : List Char) : Option (List Char × List Char) :=
  let pat := ";base64,".toList
  let rec go : Nat → List Char → List Char → Option (List Char × List Char) → Option (List Char × List Char)
    | 0, _, _, best => best
    | f + 1, pre, rest, best =>
      let best' := if pat.isPrefixOf rest then some (pre, rest.drop pat.length) else best
      match rest with
      | [] => best'
      | c :: r => go f (pre ++ [c]) r best'
  go (cs.length + 1) [] cs none

/-- 7.5.3.7.1 Encode Data URL. -/
def encodeDataUrl (v : String) : Option IR :=
  if !hasPrefix "data:" v then none else
  let body := (v.toList).drop 5
  let b64 : Option (String × List Nat) :=
    match splitLastBase64 body with
    | some (mt, dat) =>
      match b64decode b64Std true (String.ofList dat) with
      | some bytes => if b64encode b64Std true bytes = String.ofList dat
                      then some (String.ofList mt, bytes) else none
      | none => none
    | none => none
  match b64 with
  | some (mt, bytes) => some (.arr [IR.int 4, .str mt, .bytes bytes])
  | none => some (.arr [IR.int 4, .str (String.ofList body)])

/-- 7.5.3.8.2 Multibase Base58 to CBOR Token. -/
def b58Token (str : String) : IR :=
  if hasPrefix "z" str then
    match b58decode (dropS 1 str) with
    | some bs => .bytes bs
    | none => .str str
  else .str str

/-- 7.5.3.8.1 Encode Base58 DID URL. -/
def encodeDid (v : String) : Option IR :=
  match urlPrefixTable.find? (fun p => hasPrefix "did:" p.1 && hasPrefix p.1 v) with
  | none => none
  | some (pre, pid) =>
    let suffix := (v.toList).drop pre.length
    match splitFirst '#' suffix with
    | (auth, none) => some (.arr [IR.int pid, b58Token (String.ofList auth)])
    | (auth, some frag) =>
      some (.arr [IR.int pid, b58Token (String.ofList auth), b58Token (String.ofList frag)])

/-- 7.5.3.2 Encode URL.  `none` = "Return" with nothing (no compression). -/
def encodeUrl (isUrl : String → Bool) (termToId : List (String × Nat)) (v : IR) :
    Except CErr (Option IR) :=
  match v with
  | .str s =>
    match termToId.lookup s with
    | some i => .ok (some (IR.int i))
    | none =>
      if !isUrl s then .ok none else
      match urlPrefixTable.find? (fun p => hasPrefix p.1 s && !hasChar ':' (dropS p.1.length s)) with
      | none => .ok none
      | some (pre, _) =>
        if pre = "https://" ∨ pre = "http://" then .ok (encodeHttp s)
        else if pre = "urn:uuid:" then encodeUuid s
        else if pre = "data:" then .ok (encodeDataUrl s)
        else if pre = "did:v1:nym:" ∨ pre = "did:key:" then .ok (encodeDid s)
        else .ok none
  | _ => .error .ERR_UNSUPPORTED_JSON_TYPE

/-- 7.5.3.5.2-3 HTTP URL decoder. -/
def decodeHttp (pre : String) : List IR → Option String
  | [_, .str rest] => some (pre ++ rest)
  | _ => none

/-- 7.5.3.6.2-3 UUID URN decoder. -/
def decodeUuid : List IR → Option String
  | [_, .str u] => some ("urn:uuid:" ++ u)
  | [_, .bytes bs] => some ("urn:uuid:" ++ formatUuid bs)
  | _ => none

/-- 7.5.3.7.2-3 Data URL decoder. -/
def decodeDataUrl : List IR → Option String
  | [_, .str mt, .bytes bs] => some ("data:" ++ mt ++ ";base64," ++ b64encode b64Std true bs)
  | [_, .str rest] => some ("data:" ++ rest)
  | _ => none

/-- A DID component back to text. -/
def didComp : IR → Option String
  | .bytes bs => some ("z" ++ b58encode bs)
  | .str s => some s
  | _ => none

/-- 7.5.3.8.3-4 Base58 DID URL decoder ("exactly two or three elements"; components other
than byte or text strings make the decoder fail: choice). -/
def decodeDid (pre : String) : List IR → Option String
  | [_, a] => (didComp a).map (pre ++ ·)
  | [_, a, f] => match didComp a, f with
    | some a', .bytes bs => some (pre ++ a' ++ "#z" ++ b58encode bs)
    | some a', .str fs => some (pre ++ a' ++ "#" ++ fs)
    | _, _ => none
  | _ => none

/-- 7.5.3.3 Create URL Decoder + 7.5.3.4 Decode URL.  `.ok none`: no decoder (a string passes
through, step 1; anything else, step 4).  An array whose prefix id is unknown or whose shape
the sub-decoder rejects is `ERR_UNKNOWN_COMPRESSED_VALUE` (step 2.7); an integer is looked up
in `idToTerm` (step 3; an unknown id is also `ERR_UNKNOWN_COMPRESSED_VALUE`, choice). -/
def decodeUrl (idToTerm : List (Nat × String)) (v : IR) : Except CErr (Option IR) :=
  match v with
  | .str _ => .ok none
  | .arr xs =>
    let pre := match xs.head? with
      | some (.num n) => match n.toInt? with
        | some i => if i ≥ 0 then urlPrefixReverse i.toNat else none
        | none => none
      | _ => none
    let r : Option String := match pre with
      | some p =>
        if p = "http://" ∨ p = "https://" then decodeHttp p xs
        else if p = "urn:uuid:" then decodeUuid xs
        else if p = "data:" then decodeDataUrl xs
        else if p = "did:v1:nym:" ∨ p = "did:key:" then decodeDid p xs
        else none
      | none => none
    match r with
    | some s => .ok (some (.str s))
    | none => .error .ERR_UNKNOWN_COMPRESSED_VALUE
  | .num n => match n.toInt? with
    | some i => match idToTerm.lookup i.toNat with
      | some t => if i ≥ 0 then .ok (some (.str t)) else .error .ERR_UNKNOWN_COMPRESSED_VALUE
      | none => .error .ERR_UNKNOWN_COMPRESSED_VALUE
    | none => .ok none
  | _ => .ok none

/-! ## Dates: the ECMAScript Date Time String Format -/

/-- Days from 1970-01-01 to a proleptic Gregorian civil date (H. Hinnant's algorithm). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := (if y' ≥ 0 then y' else y' - 399) / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Civil date of a day count (inverse of `daysFromCivil`). -/
def civilFromDays (z0 : Int) : Int × Nat × Nat :=
  let z := z0 + 719468
  let era : Int := (if z ≥ 0 then z else z - 146096) / 146097
  let doe : Int := z - era * 146097
  let yoe : Int := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := yoe + era * 400
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Int := (5 * doy + 2) / 153
  let d : Int := doy - (153 * mp + 2) / 5 + 1
  let m : Int := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m.toNat, d.toNat)

/-- Leap year. -/
def leap (y : Int) : Bool := (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0

/-- Days in a month. -/
def daysIn (y : Int) (m : Nat) : Nat :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Exactly `n` decimal digits. -/
def digitsN (n : Nat) (cs : List Char) : Option (Nat × List Char) :=
  let d := cs.take n
  if d.length = n ∧ d.all isDigitC then some (readNatL d, cs.drop n) else none

/-- Expect one character. -/
def expectC (c : Char) : List Char → Option (List Char)
  | x :: r => if x = c then some r else none
  | [] => none

/-- PARAMETER of the ECMAScript date parser: the local time zone offset (minutes east of UTC)
used for date-time forms without an offset. -/
abbrev TzOffset := Int

/-- ECMAScript §21.4.1.32 Date Time String Format (`Date.parse` on that format; other formats
are implementation-defined and rejected here): `YYYY[-MM[-DD]]` (UTC) or with
`THH:mm[:ss[.sss]]` and an optional `Z` / `±HH:mm` (local time when absent); also the
expanded years `±YYYYYY`.  Result: milliseconds since the epoch, or `none` ("not a valid
number"). -/
def parseEcmaDate (tz : TzOffset) (s : String) : Option Int := do
  let cs := s.toList
  let (y, r) ← match cs with
    | '+' :: r => (digitsN 6 r).map (fun p => ((p.1 : Int), p.2))
    | '-' :: r => match digitsN 6 r with
      | some (v, r') => if v = 0 then none else some (-(v : Int), r')
      | none => none
    | _ => (digitsN 4 cs).map (fun p => ((p.1 : Int), p.2))
  let (mo, r) ← match r with
    | '-' :: r' => digitsN 2 r'
    | _ => some (1, r)
  let (d, r) ← match r with
    | '-' :: r' => if r.length ≥ 3 then digitsN 2 r' else none
    | _ => some (1, r)
  if mo < 1 ∨ mo > 12 ∨ d < 1 ∨ d > daysIn y mo then none else
  let day := daysFromCivil y mo d
  match r with
  | [] => some (day * 86400000)
  | 'T' :: r =>
    let (h, r) ← digitsN 2 r
    let r ← expectC ':' r
    let (mi, r) ← digitsN 2 r
    let (sec, r) ← match r with
      | ':' :: r' => digitsN 2 r'
      | _ => some (0, r)
    let (ms, r) ← match r with
      | '.' :: r' => digitsN 3 r'
      | _ => some (0, r)
    if h > 23 ∨ mi > 59 ∨ sec > 59 then none else
    let loc : Int := day * 86400000 + ((h * 60 + mi) * 60 + sec) * 1000 + ms
    match r with
    | [] => some (loc - tz * 60000)
    | ['Z'] => some loc
    | sgn :: r' =>
      if sgn ≠ '+' ∧ sgn ≠ '-' then none else
      let (oh, r') ← digitsN 2 r'
      let r' ← expectC ':' r'
      let (om, r') ← digitsN 2 r'
      if r' ≠ [] ∨ oh > 23 ∨ om > 59 then none else
      let off : Int := (oh * 60 + om) * 60000
      some (if sgn = '+' then loc - off else loc + off)
  | _ => none

/-- Zero-padded decimal. -/
def pad (n : Nat) (k : Nat) : List Char :=
  let ds := showNatL k
  List.replicate (n - ds.length) '0' ++ ds

/-- ECMAScript `Date.prototype.toISOString`: `YYYY-MM-DDTHH:mm:ss.sssZ` (expanded `±YYYYYY`
outside years 0-9999). -/
def toISOString (ms : Int) : String :=
  let day := ms / 86400000   -- `/` on `Int` is Euclidean division: the floor for a positive divisor
  let rem := (ms - day * 86400000).toNat
  let (y, m, d) := civilFromDays day
  let yearS : List Char :=
    if 0 ≤ y ∧ y ≤ 9999 then pad 4 y.toNat
    else (if y < 0 then '-' else '+') :: pad 6 y.natAbs
  String.ofList (yearS ++ ['-'] ++ pad 2 m ++ ['-'] ++ pad 2 d ++ ['T'] ++
    pad 2 (rem / 3600000) ++ [':'] ++ pad 2 (rem / 60000 % 60) ++ [':'] ++
    pad 2 (rem / 1000 % 60) ++ ['.'] ++ pad 3 (rem % 1000) ++ ['Z'])

/-- The part before the first `T`. -/
def beforeT (s : String) : String := String.ofList (splitFirst 'T' s.toList).1

/-- Replace a trailing `.000Z` by `Z`. -/
def dropMs (s : String) : String :=
  let cs := s.toList
  if ".000Z".toList.isSuffixOf cs then String.ofList (cs.take (cs.length - 5) ++ ['Z']) else s

/-! ## §7.5.4 XSD Date codec -/

/-- 7.5.4.1 Encode XSD Date.  `none` = return with nothing.  `parse` is the delegated
ECMAScript `Date.parse` (milliseconds since the epoch); its behaviour outside the Date Time
String Format is implementation-defined in ECMA-262, so it is an explicit argument. -/
def encodeXsdDateWith (parse : String → Option Int) (v : IR) : Option IR :=
  match v with
  | .str s =>
    if hasChar 'T' s then none else
    match parse s with
    | none => none
    | some parsed =>
      let secs := parsed / 1000
      let expected := beforeT (toISOString (secs * 1000))
      if s ≠ expected then some (.str s) else some (IR.int secs)
  | _ => none

/-- 7.5.4.1 with the ECMAScript standard format and the time-zone offset `tz` for strings
without an offset. -/
def encodeXsdDate (tz : TzOffset) (v : IR) : Option IR := encodeXsdDateWith (parseEcmaDate tz) v

/-- 7.5.4.2 Create XSD Date Decoder + 7.5.4.3 Decode XSD Date. -/
def decodeXsdDate (v : IR) : Option IR :=
  match v.toInt? with
  | some i => some (.str (beforeT (toISOString (i * 1000))))
  | none => none

/-! ## §7.5.5 XSD DateTime codec -/

/-- 7.5.5.1 Encode XSD DateTime; `parse` is the delegated ECMAScript `Date.parse`. -/
def encodeXsdDateTimeWith (parse : String → Option Int) (v : IR) : Option IR :=
  match v with
  | .str s =>
    if !hasChar 'T' s then none else
    match parse s with
    | none => none
    | some parsed =>
      let secs := parsed / 1000
      if !hasChar '.' s then
        let expected := dropMs (toISOString (secs * 1000))
        if s ≠ expected then some (.str s) else some (IR.int secs)
      else
        let after := (splitFirst '.' s.toList).2.getD []
        let msDigits := after.takeWhile isDigitC
        let ms : Int := readNatL msDigits
        let expected := toISOString (secs * 1000 + ms)
        if s ≠ expected then some (.str s) else some (.arr [IR.int secs, IR.int ms])
  | _ => none

/-- 7.5.5.1 with the ECMAScript standard format and offset `tz`. -/
def encodeXsdDateTime (tz : TzOffset) (v : IR) : Option IR :=
  encodeXsdDateTimeWith (parseEcmaDate tz) v

/-- 7.5.5.2 Create XSD DateTime Decoder + 7.5.5.3 Decode XSD DateTime, literally: for the
two-element array the algorithm "Return[s] instantMs", a number (Observation 10). -/
def decodeXsdDateTime (v : IR) : Option IR :=
  match v with
  | .arr [a, b] => match a.toInt?, b.toInt? with
    | some x, some y => some (IR.int (x * 1000 + y))
    | _, _ => none
  | _ => match v.toInt? with
    | some i => some (.str (dropMs (toISOString (i * 1000))))
    | none => none

/-- The evident intent of 7.5.5.3 step 2: the ISO string of `instantMs`. -/
def decodeXsdDateTimeIntended (v : IR) : Option IR :=
  match v with
  | .arr [a, b] => match a.toInt?, b.toInt? with
    | some x, some y => some (.str (toISOString (x * 1000 + y)))
    | _, _ => none
  | _ => decodeXsdDateTime v

/-! ## §7.5.6 Multibase codec -/

/-- 7.5.6.1 Encode Multibase (a payload that does not decode gives no compression: choice). -/
def encodeMultibase (v : IR) : Option IR :=
  match v with
  | .str s =>
    match s.toList with
    | 'z' :: r => (b58decode (String.ofList r)).map (fun bs => .bytes (0x7a :: bs))
    | 'u' :: r => (b64decode b64Url false (String.ofList r)).map (fun bs => .bytes (0x75 :: bs))
    | 'M' :: r => (b64decode b64Std true (String.ofList r)).map (fun bs => .bytes (0x4d :: bs))
    | _ => none
  | _ => none

/-- 7.5.6.2 Create Multibase Decoder + 7.5.6.3 Decode Multibase. -/
def decodeMultibase (v : IR) : Option IR :=
  match v with
  | .bytes (0x7a :: r) => some (.str ("z" ++ b58encode r))
  | .bytes (0x75 :: r) => some (.str ("u" ++ b64encode b64Url false r))
  | .bytes (0x4d :: r) => some (.str ("M" ++ b64encode b64Std true r))
  | _ => none

end Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor
