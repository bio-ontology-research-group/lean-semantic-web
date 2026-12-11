/-
JSON-LD 1.1 API, Part 5b: JSON text. The algorithms delegate three operations on JSON text:
* §8.2 step 8 / §8.6: "convert value to the canonical lexical form using the result of
  transforming the internal representation of value to JSON"; the Issue under §8.2 step 8 names
  "The JSON Canonicalization Scheme (JCS) [RFC8785]" and the test suite runs the JSON literal
  tests with the option `useJCS`. RFC 8785 (saved as `complete/src/rfc8785.txt`) is transcribed
  here as `jcsCanonicalJson` (§3.2.1 whitespace, §3.2.2.1 literals, §3.2.2.2 strings, §3.2.2.3
  numbers via ECMA-262 NumberToString in `Numbers.lean`, §3.2.3 sorting by UTF-16 code units,
  §3.2.4 UTF-8 as `utf8Encode`).
* §8.5 step 2.5: "If the lexical value of value is not valid JSON according to the JSON Grammar
  [RFC8259]": the RFC 8259 grammar (§2–§7, saved as `complete/src/rfc8259.txt`) is transcribed
  as the parser `parseJsonText`.
* §9.1 compact()/expand()/flatten() last step: "transforming ... from the internal
  representation to a JSON serialization", and §8.6 "forward slashes MUST NOT be
  backslash-escaped": `serializeJson` (JSON.stringify-style, keys in map order).
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Numbers

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## RFC 8785 JSON Canonicalization Scheme -/

/-- Lower-case hexadecimal digit. -/
def hexLower (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Four lower-case hexadecimal digits. -/
def hex4 (n : Nat) : List Char :=
  [hexLower (n / 4096 % 16), hexLower (n / 256 % 16), hexLower (n / 16 % 16), hexLower (n % 16)]

/-- RFC 8785 §3.2.2.2 Serialization of Strings, one code point:
"If the Unicode value falls within the traditional ASCII control character range (U+0000
through U+001F), it MUST be serialized using lowercase hexadecimal Unicode notation (\uhhhh)
unless it is in the set of predefined JSON control characters U+0008, U+0009, U+000A, U+000C,
or U+000D, which MUST be serialized as \b, \t, \n, \f, and \r, respectively. If the Unicode
value is outside of the ASCII control character range, it MUST be serialized "as is" unless it
is equivalent to U+005C (\) or U+0022 ("), which MUST be serialized as \\ and \",
respectively." (Lone surrogates, which the RFC requires to be rejected, cannot occur: a Lean
`Char` is a Unicode scalar value.) -/
def jcsEscapeChar (c : Char) : List Char :=
  let n := c.toNat
  if n < 32 then
    if n == 8 then ['\\', 'b'] else if n == 9 then ['\\', 't']
    else if n == 10 then ['\\', 'n'] else if n == 12 then ['\\', 'f']
    else if n == 13 then ['\\', 'r'] else '\\' :: 'u' :: hex4 n
  else if c == '\\' then ['\\', '\\']
  else if c == '"' then ['\\', '"']
  else [c]

/-- RFC 8785 §3.2.2.2: "Finally, the resulting sequence of Unicode code points MUST be enclosed
in double quotes (")." -/
def jcsString (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap jcsEscapeChar ++ ['"']))

/-- The UTF-16 code units of a code point (Unicode: a code point above U+FFFF is the surrogate
pair `D800 + (v >> 10)`, `DC00 + (v & 3FF)` with `v = c - 0x10000`). -/
def utf16Units (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x10000 then [n]
  else let v := n - 0x10000; [0xD800 + v / 0x400, 0xDC00 + v % 0x400]

/-- RFC 8785 §3.2.3: "Property name strings to be sorted are formatted as arrays of UTF-16
code units." -/
def utf16 (s : String) : List Nat := s.toList.flatMap utf16Units

/-- RFC 8785 §3.2.3: "If they have different values at one or more index positions, let k be
the smallest such index; then, the string whose value at position k has the smaller value ...
lexicographically precedes the other string. If there is no index position at which they
differ, then the shorter string lexicographically precedes the longer string." -/
def utf16Lt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else utf16Lt as bs

/-- Insertion for `jcsSortMembers`. -/
def jcsInsert (x : String × JValue) : List (String × JValue) → List (String × JValue)
  | [] => [x]
  | y :: ys => if utf16Lt (utf16 x.1) (utf16 y.1) then x :: y :: ys else y :: jcsInsert x ys

/-- RFC 8785 §3.2.3 sorting of the members of one object by UTF-16 code units. -/
def jcsSortMembers (m : JMap) : JMap := m.foldr jcsInsert []

/-- The keys of a map are pairwise distinct (RFC 8785 §3.1, I-JSON: "JSON objects MUST NOT
exhibit duplicate property names"). -/
def distinctKeys : List String → Bool
  | [] => true
  | k :: ks => !ks.contains k && distinctKeys ks

/-- Join with commas. -/
def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "," ++ joinComma xs

/-- RFC 8785 §3.2 Generation of Canonical JSON Data (fuel = nesting depth):
§3.2.1 "Whitespace between JSON tokens MUST NOT be emitted";
§3.2.2.1 "the literals "null", "true", and "false" MUST be serialized as null, true, and false";
§3.2.2.2 strings (`jcsString`);
§3.2.2.3 "Such data MUST be serialized according to Section 7.1.12.1 of [ECMA-262], including
the "Note 2" enhancement" (`numberToString` of the binary64 value), and "occurrences of NaN or
Infinity MUST cause a compliant JCS implementation to terminate with an appropriate error";
§3.2.3 "JSON object properties MUST be sorted recursively ... array element order MUST NOT be
changed";
§3.1 (I-JSON) duplicate property names are an error. -/
def jcsSerializeF : Nat → JValue → Except String String
  | 0, _ => .error "JCS: nesting too deep"
  | _ + 1, .null => .ok "null"
  | _ + 1, .bool b => .ok (if b then "true" else "false")
  | _ + 1, .num n =>
    match n.toFloat64 with
    | .finite neg sig exp => .ok (numberToString (.finite neg sig exp))
    | _ => .error "JCS: number is not a finite IEEE 754 double"
  | _ + 1, .str s => .ok (jcsString s)
  | f + 1, .arr xs => do
    let items ← xs.mapM (jcsSerializeF f)
    return "[" ++ joinComma items ++ "]"
  | f + 1, .obj m => do
    if !distinctKeys (mkeys m) then throw "JCS: duplicate property names"
    let members ← (jcsSortMembers m).mapM (fun p => do
      return jcsString p.1 ++ ":" ++ (← jcsSerializeF f p.2))
    return "{" ++ joinComma members ++ "}"

/-- RFC 8785 canonical JSON of an internal-representation value. -/
def jcsCanonicalJson (v : JValue) : Except String String := jcsSerializeF (v.depth + 1) v

/-- RFC 8785 §3.2.4 UTF-8 Generation: "the result of the preceding step MUST be encoded in
UTF-8" (one code point: 1 byte below U+0080, 2 below U+0800, 3 below U+10000, otherwise 4). -/
def utf8Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- UTF-8 bytes of a string. -/
def utf8Encode (s : String) : List Nat := s.toList.flatMap utf8Char

/-! ## RFC 8259 JSON grammar: a parser -/

/-- RFC 8259 §2 `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def isJsonWsC (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Skip `ws`. -/
def skipWs (cs : List Char) : List Char := cs.dropWhile isJsonWsC

/-- Hexadecimal digit value (`HEXDIG`, upper or lower case). -/
def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- `4HEXDIG`. -/
def hex4Val : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r =>
    match hexDigitVal a, hexDigitVal b, hexDigitVal c, hexDigitVal d with
    | some a, some b, some c, some d => some (((a * 16 + b) * 16 + c) * 16 + d, r)
    | _, _, _, _ => none
  | _ => none

/-- RFC 8259 §7 `string` body after the opening quotation mark (fuel = remaining length):
`char = unescaped / escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 / %x75
4HEXDIG )`, `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`. A character outside the Basic
Multilingual Plane may be "represented as a 12-character sequence, encoding the UTF-16
surrogate pair"; a surrogate escape that is not part of such a pair is rejected (it is not a
Unicode character, §8.2). -/
def parseStringBody : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, c :: r, acc =>
    if c == '"' then some (String.ofList acc.reverse, r)
    else if c == '\\' then
      match r with
      | '"' :: r => parseStringBody fuel r ('"' :: acc)
      | '\\' :: r => parseStringBody fuel r ('\\' :: acc)
      | '/' :: r => parseStringBody fuel r ('/' :: acc)
      | 'b' :: r => parseStringBody fuel r (Char.ofNat 8 :: acc)
      | 'f' :: r => parseStringBody fuel r (Char.ofNat 12 :: acc)
      | 'n' :: r => parseStringBody fuel r ('\n' :: acc)
      | 'r' :: r => parseStringBody fuel r ('\r' :: acc)
      | 't' :: r => parseStringBody fuel r ('\t' :: acc)
      | 'u' :: r =>
        match hex4Val r with
        | none => none
        | some (u, r) =>
          if 0xD800 ≤ u && u ≤ 0xDBFF then
            match r with
            | '\\' :: 'u' :: r' =>
              match hex4Val r' with
              | some (l, r'') =>
                if 0xDC00 ≤ l && l ≤ 0xDFFF then
                  parseStringBody fuel r''
                    (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)) :: acc)
                else none
              | none => none
            | _ => none
          else if 0xDC00 ≤ u && u ≤ 0xDFFF then none
          else parseStringBody fuel r (Char.ofNat u :: acc)
      | _ => none
    else if c.toNat < 0x20 then none
    else parseStringBody fuel r (c :: acc)

/-- RFC 8259 §6 `number = [ minus ] int [ frac ] [ exp ]`, `int = zero / ( digit1-9 *DIGIT )`,
`frac = decimal-point 1*DIGIT`, `exp = e [ minus / plus ] 1*DIGIT`; the value is the exact
decimal. -/
def parseNumberTok (cs : List Char) : Option (JNum × List Char) :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let intOk : Option (List Char × List Char) := match cs with
    | '0' :: r => some (['0'], r)
    | c :: r => if '1' ≤ c && c ≤ '9' then
        some (c :: r.takeWhile isDigitC, r.dropWhile isDigitC) else none
    | [] => none
  match intOk with
  | none => none
  | some (intDs, cs) =>
    let fracR : Option (List Char × List Char) := match cs with
      | '.' :: r => let ds := r.takeWhile isDigitC
          if ds.isEmpty then none else some (ds, r.dropWhile isDigitC)
      | r => some ([], r)
    match fracR with
    | none => none
    | some (fracDs, cs) =>
      let expR : Option (Int × List Char) := match cs with
        | e :: r =>
          if e == 'e' || e == 'E' then
            let (sgn, r) : Int × List Char := match r with
              | '-' :: r => (-1, r)
              | '+' :: r => (1, r)
              | r => (1, r)
            let ds := r.takeWhile isDigitC
            if ds.isEmpty then none else some (sgn * digitsToNat ds, r.dropWhile isDigitC)
          else some (0, e :: r)
        | [] => some (0, [])
      match expR with
      | none => none
      | some (ex, cs) =>
        let mag : Int := digitsToNat (intDs ++ fracDs)
        some (⟨if neg then -mag else mag, ex - fracDs.length⟩, cs)

mutual
/-- RFC 8259 §3 `value = false / null / true / object / array / number / string`, after
leading `ws` (fuel bounds the nesting). -/
def parseValueTok : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | f + 1, cs =>
    match skipWs cs with
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | '"' :: r => (parseStringBody (r.length + 1) r []).map (fun p => (.str p.1, p.2))
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr [], r')
      | _ => (parseElements f r []).map (fun p => (.arr p.1, p.2))
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj [], r')
      | _ => (parseMembers f r []).map (fun p => (.obj p.1, p.2))
    | r => (parseNumberTok r).map (fun p => (.num p.1, p.2))
/-- RFC 8259 §5 `array = begin-array [ value *( value-separator value ) ] end-array`, after
`[`. -/
def parseElements : Nat → List Char → List JValue → Option (List JValue × List Char)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match parseValueTok f cs with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' => parseElements f r' (acc ++ [v])
      | ']' :: r' => some (acc ++ [v], r')
      | _ => none
/-- RFC 8259 §4 `object = begin-object [ member *( value-separator member ) ] end-object`,
`member = string name-separator value`, after `{`. "When the names within an object are not
unique ... Many implementations report the last name/value pair only": a repeated name
replaces the earlier value (in its position), which keeps the keys of the map unique. -/
def parseMembers : Nat → List Char → JMap → Option (JMap × List Char)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match skipWs cs with
    | '"' :: r =>
      match parseStringBody (r.length + 1) r [] with
      | none => none
      | some (k, r) =>
        match skipWs r with
        | ':' :: r =>
          match parseValueTok f r with
          | none => none
          | some (v, r) =>
            match skipWs r with
            | ',' :: r' => parseMembers f r' (mset acc k v)
            | '}' :: r' => some (mset acc k v, r')
            | _ => none
        | _ => none
    | _ => none
end

/-- RFC 8259 §2 `JSON-text = ws value ws`: the whole input must be one value. -/
def parseJsonText (s : String) : Option JValue :=
  match parseValueTok (2 * s.length + 2) s.toList with
  | some (v, r) => if (skipWs r).isEmpty then some v else none
  | none => none

/-! ## A JSON serialization (§9.1, §8.6) -/

/-- JSON string serialization in the style of ECMAScript JSON.stringify (the same escaping as
JCS). In particular "/" is written as is: §8.6 "forward slashes MUST NOT be
backslash-escaped". -/
def jsonString (s : String) : String := jcsString s

/-- §9.1 "transforming ... from the internal representation to a JSON serialization": map
entries in map order, no whitespace, numbers by NumberToString of their binary64 value (a
non-finite number is written `null`, as JSON.stringify does). -/
def serializeJsonF : Nat → JValue → String
  | 0, _ => "null"
  | _ + 1, .null => "null"
  | _ + 1, .bool b => if b then "true" else "false"
  | _ + 1, .num n =>
    match n.toFloat64 with
    | .finite neg sig exp => numberToString (.finite neg sig exp)
    | _ => "null"
  | _ + 1, .str s => jsonString s
  | f + 1, .arr xs => "[" ++ joinComma (xs.map (serializeJsonF f)) ++ "]"
  | f + 1, .obj m =>
    "{" ++ joinComma (m.map (fun p => jsonString p.1 ++ ":" ++ serializeJsonF f p.2)) ++ "}"

/-- A JSON serialization of an internal-representation value. -/
def serializeJson (v : JValue) : String := serializeJsonF (v.depth + 1) v

/-- §8.6: "There is no need to backslash-escape forward slashes in JSON-LD. To aid
interoperability between JSON-LD processors, forward slashes MUST NOT be backslash-escaped."
The serialisers of this module write "/" as itself. -/
theorem forward_slash_not_escaped : jcsEscapeChar '/' = ['/'] := by decide

end Owl2Verify.SemWeb.Full.JsonLdRdf
