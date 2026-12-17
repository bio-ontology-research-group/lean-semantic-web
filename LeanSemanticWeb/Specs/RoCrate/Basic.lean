/-!
  LeanSemanticWeb.Specs.RoCrate.Basic

  RO-Crate Metadata Specification 1.2 (researchobject.org community, published 2025-06-04,
  https://w3id.org/ro/crate/1.2): shared helpers and the JSON layer.

  * Text is represented as `List Char` (`Str`) throughout: the Lean 4.36 `String` is a byte
    array, which the kernel reduces slowly, while character lists reduce quickly under
    `decide +kernel`. Literals are written with `cs! "..."` (a macro that expands a string
    literal into a list of `Char.ofNat` literals at elaboration time; the idea is copied from
    the SSSOM module's `chars!`, see the coverage file).
  * `Json`: the JSON data model of RFC 7159 / RFC 8259 ("Terminology": "JSON ... as defined by
    RFC 7159"), and a parser `parseJson` for its grammar (objects, arrays, strings with all
    escapes including surrogate pairs, numbers kept as their lexical form, literals). The
    specification's JSON examples are parsed from their verbatim text by this parser in
    `Examples*.lean`.

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.RoCrate

/-- Text as a list of Unicode scalar values. -/
abbrev Str := List Char

/-- `cs! "..."`: a string literal written as a list of characters. -/
syntax (name := csLit) "cs! " str : term
macro_rules
  | `(cs! $s:str) => do
    let elems ← s.getString.toList.mapM fun c =>
      `(Char.ofNat $(Lean.Syntax.mkNumLit (toString c.toNat)))
    `(([$(elems.toArray),*] : List Char))

example : (cs! "a\tb") = ['a', '\t', 'b'] := by decide

/-! ## Character-list helpers (structurally recursive, so that the kernel evaluates them) -/

/-- `pre` is a prefix of `l`. -/
def isPrefixL : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- Drop a prefix if present. -/
def dropPrefixL : Str → Str → Option Str
  | [], l => some l
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then dropPrefixL as bs else none

/-- `suf` is a suffix of `l`. -/
def isSuffixL (suf l : Str) : Bool := isPrefixL suf.reverse l.reverse

/-- `needle` occurs in `hay` (SPARQL `contains`). -/
def containsL (needle : Str) : Str → Bool
  | [] => needle.isEmpty
  | c :: cs => isPrefixL needle (c :: cs) || containsL needle cs

/-- Split at every occurrence of `sep`. -/
def splitOn (sep : Char) : Str → List Str
  | [] => [[]]
  | c :: cs =>
    match splitOn sep cs with
    | [] => [[c]]
    | w :: ws => if c = sep then [] :: w :: ws else (c :: w) :: ws

/-- Join with a separator character. -/
def joinWith (sep : Char) : List Str → Str
  | [] => []
  | [w] => w
  | w :: ws => w ++ sep :: joinWith sep ws

/-- Split at the first occurrence of `c`. -/
def splitFirst (c : Char) : Str → Option (Str × Str)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else match splitFirst c xs with
      | none => none
      | some (a, b) => some (x :: a, b)

/-- Index of the first character satisfying `p`, if any. -/
def findIdx? (p : Char → Bool) : Str → Option Nat
  | [] => none
  | c :: cs => if p c then some 0 else (findIdx? p cs).map (· + 1)

/-- ASCII letter. -/
def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
/-- ASCII digit. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- Hexadecimal digit. -/
def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55 else 0
/-- Upper-case ASCII letter ("Type names start with uppercase letters"). -/
def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
/-- Lower-case ASCII letter ("property names start with lowercase letters"). -/
def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- Hexadecimal digit for a value below 16 (upper case, as RFC 3986 recommends). -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Membership in a list of strings (Boolean). -/
def memL (x : Str) : List Str → Bool
  | [] => false
  | y :: ys => x == y || memL x ys

/-- Association-list lookup. -/
def lookupL {α : Type} (k : Str) : List (Str × α) → Option α
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupL k rest

/-- All values for a key in an association list. -/
def lookupAll {α : Type} (k : Str) : List (Str × α) → List α
  | [] => []
  | (k', v) :: rest => if k == k' then v :: lookupAll k rest else lookupAll k rest

/-- No duplicates (Boolean). -/
def nodupL : List Str → Bool
  | [] => true
  | x :: xs => !memL x xs && nodupL xs

/-- Remove duplicates, keeping first occurrences. -/
def dedupL : List Str → List Str
  | [] => []
  | x :: xs => let r := dedupL xs; if memL x r then x :: r.filter (· != x) else x :: r

/-! ## UTF-8 (needed for percent-decoding of IRIs, section "Encoding file paths in @ids") -/

/-- Encode one character as UTF-8 bytes. -/
def utf8Bytes (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- Decode UTF-8 bytes; `none` on an ill-formed sequence. -/
def utf8Decode : List Nat → Option Str
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (utf8Decode rest).map (Char.ofNat b :: ·)
    else if 0xC2 ≤ b && b < 0xE0 then
      match rest with
      | c1 :: r => if 0x80 ≤ c1 && c1 < 0xC0 then
          (utf8Decode r).map (Char.ofNat ((b - 0xC0) * 64 + (c1 - 0x80)) :: ·) else none
      | _ => none
    else if 0xE0 ≤ b && b < 0xF0 then
      match rest with
      | c1 :: c2 :: r =>
        if 0x80 ≤ c1 && c1 < 0xC0 && 0x80 ≤ c2 && c2 < 0xC0 then
          let v := (b - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)
          if v < 0x800 || (0xD800 ≤ v && v < 0xE000) then none
          else (utf8Decode r).map (Char.ofNat v :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b && b < 0xF5 then
      match rest with
      | c1 :: c2 :: c3 :: r =>
        if 0x80 ≤ c1 && c1 < 0xC0 && 0x80 ≤ c2 && c2 < 0xC0 && 0x80 ≤ c3 && c3 < 0xC0 then
          let v := (b - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)
          if v < 0x10000 || v > 0x10FFFF then none
          else (utf8Decode r).map (Char.ofNat v :: ·)
        else none
      | _ => none
    else none

/-! ## JSON (RFC 7159, cited in "Terminology") -/

/-- A JSON value. Numbers keep their lexical form; object members keep their order and
duplicates (RFC 8259 leaves duplicate names to the application). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (lex : Str)
  | str (s : Str)
  | arr (xs : List Json)
  | obj (kvs : List (Str × Json))
  deriving Repr, Inhabited

/-- JSON insignificant whitespace. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Skip whitespace. -/
def skipWs : Str → Str
  | c :: cs => if isWs c then skipWs cs else c :: cs
  | [] => []

/-- Value of four hexadecimal digits, if they are hexadecimal. -/
def hexQuad (a b c d : Char) : Option Nat :=
  if isHex a && isHex b && isHex c && isHex d then
    some (hexVal a * 4096 + hexVal b * 256 + hexVal c * 16 + hexVal d)
  else none

/-- The body of a JSON string after the opening quote: characters up to the closing quote,
with escapes (RFC 8259 section 7, including UTF-16 surrogate pairs). `acc` is reversed. -/
def pString : Str → Str → Option (Str × Str)
  | [], _ => none
  | '"' :: r, acc => some (acc.reverse, r)
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: r, acc =>
    match hexQuad a b c d, hexQuad e f g h with
    | some v, some w =>
      if 0xD800 ≤ v && v < 0xDC00 then
        if 0xDC00 ≤ w && w < 0xE000 then
          pString r (Char.ofNat (0x10000 + (v - 0xD800) * 1024 + (w - 0xDC00)) :: acc)
        else none
      else if 0xDC00 ≤ v && v < 0xE000 then none
      else if 0xD800 ≤ w && w < 0xE000 then none
      else pString r (Char.ofNat w :: Char.ofNat v :: acc)
    | _, _ => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r, acc =>
    match hexQuad a b c d with
    | some v => if 0xD800 ≤ v && v < 0xE000 then none else pString r (Char.ofNat v :: acc)
    | none => none
  | '\\' :: e :: r, acc =>
    match e with
    | '"' => pString r ('"' :: acc)
    | '\\' => pString r ('\\' :: acc)
    | '/' => pString r ('/' :: acc)
    | 'b' => pString r (Char.ofNat 8 :: acc)
    | 'f' => pString r (Char.ofNat 12 :: acc)
    | 'n' => pString r ('\n' :: acc)
    | 'r' => pString r ('\r' :: acc)
    | 't' => pString r ('\t' :: acc)
    | _ => none
  | c :: r, acc => if c.toNat < 0x20 then none else pString r (c :: acc)

/-- Digits (one or more), returned with the rest. -/
def pDigits : Str → Str × Str
  | c :: r => if isDigit c then let (d, r') := pDigits r; (c :: d, r') else ([], c :: r)
  | [] => ([], [])

/-- A JSON number `-? int frac? exp?`, kept as text. -/
def pNumber (s : Str) : Option (Str × Str) :=
  let (sign, s1) := match s with | '-' :: r => (['-'], r) | r => ([], r)
  let intPart : Option (Str × Str) := match s1 with
    | '0' :: r => some (['0'], r)
    | c :: r => if isDigit c then let (d, r') := pDigits r; some (c :: d, r') else none
    | [] => none
  match intPart with
  | none => none
  | some (ip, s2) =>
    let frac : Option (Str × Str) := match s2 with
      | '.' :: r => let (d, r') := pDigits r; if d.isEmpty then none else some ('.' :: d, r')
      | r => some ([], r)
    match frac with
    | none => none
    | some (fp, s3) =>
      let ex : Option (Str × Str) := match s3 with
        | e :: r =>
          if e == 'e' || e == 'E' then
            let (sg, r1) := match r with
              | '+' :: q => (['+'], q) | '-' :: q => (['-'], q) | q => ([], q)
            let (d, r2) := pDigits r1
            if d.isEmpty then none else some (e :: sg ++ d, r2)
          else some ([], e :: r)
        | [] => some ([], [])
      ex.map fun (xp, s4) => (sign ++ ip ++ fp ++ xp, s4)

mutual
/-- A JSON value (fuel-bounded recursive descent; see `parseJson` for the fuel). -/
def pValue : Nat → Str → Option (Json × Str)
  | 0, _ => none
  | n + 1, s =>
    match skipWs s with
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj [], r')
      | r' => pMembers n r' []
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr [], r')
      | r' => pElems n r' []
    | '"' :: r => (pString r []).map fun (x, r') => (.str x, r')
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | r => (pNumber r).map fun (x, r') => (.num x, r')
/-- Array elements after `[` (at least one); `acc` reversed. -/
def pElems : Nat → Str → List Json → Option (Json × Str)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match pValue n s with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' => pElems n r' (v :: acc)
      | ']' :: r' => some (.arr (v :: acc).reverse, r')
      | _ => none
/-- Object members after `{` (at least one); `acc` reversed. -/
def pMembers : Nat → Str → List (Str × Json) → Option (Json × Str)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match skipWs s with
    | '"' :: r =>
      match pString r [] with
      | none => none
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match pValue n r2 with
          | none => none
          | some (v, r3) =>
            match skipWs r3 with
            | ',' :: r4 => pMembers n r4 ((k, v) :: acc)
            | '}' :: r4 => some (.obj ((k, v) :: acc).reverse, r4)
            | _ => none
        | _ => none
    | _ => none
end

/-- Parse a complete JSON text. Fuel: every recursive call is preceded by consuming at least
one character within at most two calls, so `2 * length + 2` suffices (modelling note). -/
def parseJson (s : Str) : Option Json :=
  match pValue (2 * s.length + 2) s with
  | some (v, r) => if skipWs r = [] then some v else none
  | none => none

/-! ## Accessors -/

namespace Json

/-- Members of an object (empty for other values). -/
def members : Json → List (Str × Json)
  | obj kvs => kvs
  | _ => []

/-- Elements of an array; a non-array value is treated as a one-element array (JSON-LD reads a
single value and a one-element array alike). -/
def asList : Json → List Json
  | arr xs => xs
  | j => [j]

/-- The string, if a string. -/
def getStr? : Json → Option Str
  | str s => some s
  | _ => none

/-- Is a string. -/
def isStr : Json → Bool
  | str _ => true
  | _ => false

/-- Is an array. -/
def isArr : Json → Bool
  | arr _ => true
  | _ => false

/-- Is an object. -/
def isObj : Json → Bool
  | obj _ => true
  | _ => false

/-- Member lookup (first occurrence). -/
def get? (j : Json) (k : Str) : Option Json := lookupL k j.members

/-- `{"@id": x}` with `@id` as the only key: an entity reference ("Properties referencing
entities must use a JSON object with @id as the only key"). -/
def refId? : Json → Option Str
  | obj [(k, str v)] => if k == cs! "@id" then some v else none
  | _ => none

/-- Number of elements if an array. -/
def arrLen? : Json → Option Nat
  | arr xs => some xs.length
  | _ => none

end Json

/-! ## Boolean equality -/

mutual
/-- Structural equality of JSON values. -/
def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => Json.beqList xs ys
  | .obj xs, .obj ys => Json.beqMembers xs ys
  | _, _ => false
/-- Equality of element lists. -/
def Json.beqList : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => Json.beq x y && Json.beqList xs ys
  | _, _ => false
/-- Equality of member lists (order-sensitive). -/
def Json.beqMembers : List (Str × Json) → List (Str × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => k == l && Json.beq x y && Json.beqMembers xs ys
  | _, _ => false
end

instance : BEq Json := ⟨Json.beq⟩

/-! ## Checks of the parser -/

example : (parseJson (cs! "{\"a\": [1, -2.5e3, true, null, \"x\\u00e9\\n\"]}") ==
    some (.obj [(cs! "a", .arr [.num (cs! "1"), .num (cs! "-2.5e3"), .bool true, .null,
      .str ['x', 'é', '\n']])])) = true := by decide +kernel

/-- Surrogate pairs (RFC 8259 section 7). -/
example : (parseJson (cs! "\"\\ud83d\\ude00\"") == some (.str ['😀'])) = true := by decide +kernel

/-- A trailing comma is not JSON. -/
example : (parseJson (cs! "{\"a\": 1,}")).isNone = true := by decide +kernel
example : (parseJson (cs! "[1, 2,]")).isNone = true := by decide +kernel
/-- Leading zeros and bare words are not JSON. -/
example : (parseJson (cs! "01")).isNone = true := by decide +kernel
example : (parseJson (cs! "...")).isNone = true := by decide +kernel

end LeanSemanticWeb.Specs.RoCrate
