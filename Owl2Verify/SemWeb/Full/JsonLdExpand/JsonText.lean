import Owl2Verify.SemWeb.Full.JsonLdExpand.Json

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.JsonText

  Part 7 of the JSON-LD 1.1 translation: JSON text.

  * Syntax §9: "A JSON-LD document MUST be valid JSON text as described in [RFC8259]".  The
    grammar of RFC 8259 §2-§7 is transcribed production by production as a recogniser and
    parser `parseJsonText : String → Option JValue` from JSON text to the JSON-LD internal
    representation (API §1.4).  `isJsonText` is the decidable check "is valid JSON text".
  * API §9.1 `expand()` step 4 ("If document from remote document is a string, transform into
    the internal representation") uses this parser; step 9 ("transforming expanded output from
    the internal representation to a JSON serialization") uses `serializeJson`.

  Modelling notes.
  * Numbers are kept exactly (`JNum`, mantissa and decimal exponent), as in Part 1.
  * RFC 8259 §8.2: a `\u` escape of a lone surrogate code point gives a string that is not a
    sequence of Unicode scalar values ("the behavior of software that receives JSON texts
    containing such values is unpredictable").  Lean characters are Unicode scalar values, so
    such a text is rejected by this parser.  A surrogate pair is combined into one character
    (RFC 8259 §7).
  * RFC 8259 §4 "The names within an object SHOULD be unique": the parser keeps every member,
    in order; the JSON-LD MUST of uniqueness is `JObj.uniqueKeys`.
  * The input is the sequence of Unicode characters of the text (RFC 8259 §8.1 encoding is
    below this level).
  * Recursion uses fuel; `parseJsonText` supplies the length of the text plus 2, which bounds
    the depth of every call chain because each nested call consumes at least one character.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## RFC 8259 §2 lexical productions -/

/-- RFC 8259 §2 `ws = *( %x20 / %x09 / %x0A / %x0D )` (one character). -/
def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- RFC 8259 §2 `ws`: skip insignificant whitespace. -/
def skipWs : List Char → List Char
  | c :: cs => if isJsonWs c then skipWs cs else c :: cs
  | [] => []

/-- RFC 5234 `HEXDIG` value. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- `4HEXDIG` (RFC 8259 §7 `%x75 4HEXDIG`). -/
def hex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest =>
    match hexVal a, hexVal b, hexVal c, hexVal d with
    | some w, some x, some y, some z => some (((w * 16 + x) * 16 + y) * 16 + z, rest)
    | _, _, _, _ => none
  | _ => none

/-- RFC 8259 §7 `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`. -/
def isUnescaped (c : Char) : Bool :=
  (c.val ≥ 0x20 && c.val ≤ 0x21) || (c.val ≥ 0x23 && c.val ≤ 0x5B) || c.val ≥ 0x5D

/-- A code point that is a Unicode scalar value, as a character. -/
def charOfNat? (n : Nat) : Option Char :=
  if n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000) then some (Char.ofNat n) else none

/-- RFC 8259 §7 `string = quotation-mark *char quotation-mark`, after the opening quotation
mark: the characters of the string and the rest of the input.  `char = unescaped / escape (
%x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 / %x75 4HEXDIG )`. -/
def parseStringBody : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, c :: cs, acc =>
    -- quotation-mark = %x22
    if c == '"' then some (acc.reverse, cs)
    -- escape = %x5C
    else if c == '\\' then
      match cs with
      | '"' :: r => parseStringBody n r ('"' :: acc)
      | '\\' :: r => parseStringBody n r ('\\' :: acc)
      | '/' :: r => parseStringBody n r ('/' :: acc)
      | 'b' :: r => parseStringBody n r ('\x08' :: acc)
      | 'f' :: r => parseStringBody n r ('\x0c' :: acc)
      | 'n' :: r => parseStringBody n r ('\n' :: acc)
      | 'r' :: r => parseStringBody n r ('\r' :: acc)
      | 't' :: r => parseStringBody n r ('\t' :: acc)
      | 'u' :: r =>
        match hex4 r with
        | some (hi, r') =>
          if 0xD800 ≤ hi && hi ≤ 0xDBFF then
            -- RFC 8259 §7: "the character is represented as a 12-character sequence, encoding
            -- the UTF-16 surrogate pair"
            match r' with
            | '\\' :: 'u' :: r'' =>
              match hex4 r'' with
              | some (lo, r3) =>
                if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                  match charOfNat? (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) with
                  | some ch => parseStringBody n r3 (ch :: acc)
                  | none => none
                else none
              | none => none
            | _ => none
          else
            match charOfNat? hi with
            | some ch => parseStringBody n r' (ch :: acc)
            | none => none
        | none => none
      | _ => none
    else if isUnescaped c then parseStringBody n cs (c :: acc)
    else none

/-- RFC 8259 §2 `DIGIT` sequence: `*DIGIT` (possibly empty). -/
def spanDigits : List Char → List Char × List Char
  | c :: cs => if isDigitChar c then let (a, b) := spanDigits cs; (c :: a, b) else ([], c :: cs)
  | [] => ([], [])

/-- Value of a digit string. -/
def digitsVal (ds : List Char) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0

/-- RFC 8259 §6 `number = [ minus ] int [ frac ] [ exp ]`, with `int = zero / ( digit1-9
*DIGIT )`, `frac = decimal-point 1*DIGIT`, `exp = e [ minus / plus ] 1*DIGIT`.  The value is
kept exactly as `mantissa × 10^exponent`. -/
def parseNumber (cs : List Char) : Option (JNum × List Char) :=
  -- [ minus ]
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  -- int = zero / ( digit1-9 *DIGIT )
  let intPart : Option (List Char × List Char) := match cs with
    | '0' :: r => some (['0'], r)
    | c :: r => if '1' ≤ c && c ≤ '9' then let (a, b) := spanDigits r; some (c :: a, b) else none
    | [] => none
  match intPart with
  | none => none
  | some (intDs, cs) =>
    -- [ frac ], frac = decimal-point 1*DIGIT
    let fracPart : Option (List Char × List Char) := match cs with
      | '.' :: r =>
        let (f, b) := spanDigits r
        if f.isEmpty then none else some (f, b)
      | r => some ([], r)
    match fracPart with
    | none => none
    | some (fracDs, cs) =>
      -- [ exp ], exp = e [ minus / plus ] 1*DIGIT, e = %x65 / %x45
      let expPart : Option (Int × List Char) := match cs with
        | e :: r =>
          if e == 'e' || e == 'E' then
            let (eneg, r) := match r with
              | '-' :: r' => (true, r')
              | '+' :: r' => (false, r')
              | r' => (false, r')
            let (ed, b) := spanDigits r
            if ed.isEmpty then none
            else some ((if eneg then -(digitsVal ed : Int) else (digitsVal ed : Int)), b)
          else some (0, e :: r)
        | [] => some (0, [])
      match expPart with
      | none => none
      | some (ex, cs) =>
        let mag : Int := (digitsVal (intDs ++ fracDs) : Int)
        some (⟨if neg then -mag else mag, ex - (fracDs.length : Int)⟩, cs)

mutual

/-- RFC 8259 §3 `value = false / null / true / object / array / number / string` (after
leading whitespace has been skipped). -/
def parseValue : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match cs with
    -- false = %x66.61.6c.73.65
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    -- null = %x6e.75.6c.6c
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    -- true = %x74.72.75.65
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    -- begin-object = ws %x7B ws
    | '{' :: r =>
      match skipWs r with
      -- end-object = ws %x7D ws
      | '}' :: r' => some (.obj [], r')
      | r' =>
        match parseMembers n r' [] with
        | some (kvs, r'') => some (.obj kvs, r'')
        | none => none
    -- begin-array = ws %x5B ws
    | '[' :: r =>
      match skipWs r with
      -- end-array = ws %x5D ws
      | ']' :: r' => some (.arr [], r')
      | r' =>
        match parseElements n r' [] with
        | some (xs, r'') => some (.arr xs, r'')
        | none => none
    -- string = quotation-mark *char quotation-mark
    | '"' :: r =>
      match parseStringBody (r.length + 1) r [] with
      | some (s, r') => some (.str (String.ofList s), r')
      | none => none
    | _ =>
      match parseNumber cs with
      | some (x, r) => some (.num x, r)
      | none => none

/-- RFC 8259 §4 `[ member *( value-separator member ) ] end-object`, `member = string
name-separator value`, `name-separator = ws %x3A ws`, `value-separator = ws %x2C ws`.  The
accumulator holds the members read so far, in reverse. -/
def parseMembers : Nat → List Char → List (String × JValue) →
    Option (List (String × JValue) × List Char)
  | 0, _, _ => none
  | n + 1, cs, acc =>
    match cs with
    | '"' :: r =>
      match parseStringBody (r.length + 1) r [] with
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match parseValue n (skipWs r2) with
          | some (v, r3) =>
            match skipWs r3 with
            | ',' :: r4 => parseMembers n (skipWs r4) ((String.ofList k, v) :: acc)
            | '}' :: r4 => some (((String.ofList k, v) :: acc).reverse, r4)
            | _ => none
          | none => none
        | _ => none
      | none => none
    | _ => none

/-- RFC 8259 §5 `[ value *( value-separator value ) ] end-array`. -/
def parseElements : Nat → List Char → List JValue → Option (List JValue × List Char)
  | 0, _, _ => none
  | n + 1, cs, acc =>
    match parseValue n cs with
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' => parseElements n (skipWs r') (v :: acc)
      | ']' :: r' => some ((v :: acc).reverse, r')
      | _ => none
    | none => none

end

/-- RFC 8259 §2 `JSON-text = ws value ws`: the internal representation of a JSON text, or
`none` if the text is not valid JSON text. -/
def parseJsonText (s : String) : Option JValue :=
  let cs := s.toList
  match parseValue (cs.length + 2) (skipWs cs) with
  | some (v, rest) => if (skipWs rest).isEmpty then some v else none
  | none => none

/-- Syntax §9: "A JSON-LD document MUST be valid JSON text as described in [RFC8259]". -/
def isJsonText (s : String) : Bool := (parseJsonText s).isSome

/-! ## Serialisation (API §9.1 `expand()` step 9) -/

/-- Hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- RFC 8259 §7: escape a string ("All Unicode characters may be placed within the quotation
marks, except for the characters that MUST be escaped: quotation mark, reverse solidus, and
the control characters (U+0000 through U+001F)"). -/
def escapeChars : List Char → List Char
  | [] => []
  | c :: cs =>
    (if c == '"' then ['\\', '"']
     else if c == '\\' then ['\\', '\\']
     else if c.val < 0x20 then
       ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
     else [c]) ++ escapeChars cs

/-- Decimal digits of a natural number. -/
def natDigits (n : Nat) : List Char := (toString n).toList

/-- A number as RFC 8259 §6 `number`: `mantissa × 10^exponent` written without exponent
part (exact). -/
def serializeNum (x : JNum) : List Char :=
  let sign : List Char := if x.mantissa < 0 then ['-'] else []
  let m := x.mantissa.natAbs
  if x.exponent ≥ 0 then
    if m == 0 then ['0'] else sign ++ natDigits m ++ List.replicate x.exponent.toNat '0'
  else
    let k := (-x.exponent).toNat
    let ds := natDigits m
    let ds := List.replicate (k + 1 - min (k + 1) ds.length) '0' ++ ds
    let intPart := ds.take (ds.length - k)
    let fracPart := ds.drop (ds.length - k)
    sign ++ intPart ++ ['.'] ++ fracPart

mutual
/-- The JSON text of a value (no insignificant whitespace). -/
def serializeValue : JValue → List Char
  | .null => "null".toList
  | .bool true => "true".toList
  | .bool false => "false".toList
  | .num x => serializeNum x
  | .str s => '"' :: escapeChars s.toList ++ ['"']
  | .arr xs => '[' :: serializeElems xs ++ [']']
  | .obj kvs => '{' :: serializeMembers kvs ++ ['}']
/-- Array elements separated by commas. -/
def serializeElems : List JValue → List Char
  | [] => []
  | [x] => serializeValue x
  | x :: xs => serializeValue x ++ [','] ++ serializeElems xs
/-- Object members separated by commas. -/
def serializeMembers : List (String × JValue) → List Char
  | [] => []
  | [(k, v)] => '"' :: escapeChars k.toList ++ ['"', ':'] ++ serializeValue v
  | (k, v) :: kvs =>
    '"' :: escapeChars k.toList ++ ['"', ':'] ++ serializeValue v ++ [','] ++ serializeMembers kvs
end

/-- API §9.1 `expand()` step 9: "transforming expanded output from the internal representation
to a JSON serialization". -/
def serializeJson (v : JValue) : String := String.ofList (serializeValue v)

/-! ## Checks -/

theorem parse_literals :
    (parseJsonText "  true " == some (.bool true)) = true ∧
    (parseJsonText "null" == some .null) = true ∧
    (parseJsonText "[1, -2.50e1, 0]" ==
      some (.arr [.num ⟨1, 0⟩, .num ⟨-250, -1⟩, .num ⟨0, 0⟩])) = true ∧
    (parseJsonText "{\"a\" : \"x\\n\\u00e9\\ud83d\\ude00\"}" ==
      some (.obj [("a", .str "x\né😀")])) = true := by decide +kernel

/-- RFC 8259 rejections: leading zero, trailing comma, bare word, unterminated string, a
control character inside a string, a lone surrogate escape, trailing garbage. -/
theorem parse_rejects :
    isJsonText "01" = false ∧ isJsonText "[1,]" = false ∧ isJsonText "foo" = false ∧
    isJsonText "\"abc" = false ∧ isJsonText "\"a\nb\"" = false ∧
    isJsonText "\"\\ud800\"" = false ∧ isJsonText "{} x" = false ∧
    isJsonText "1." = false ∧ isJsonText "-" = false := by decide +kernel

theorem serialize_examples :
    serializeJson (.arr [.num ⟨-250, -1⟩, .num ⟨5, -3⟩, .str "a\"b", .obj [("k", .null)]]) =
      "[-25.0,0.005,\"a\\\"b\",{\"k\":null}]" := by decide +kernel

/-- Round trip on an example. -/
theorem roundtrip_example :
    (parseJsonText (serializeJson (.obj [("@id", .str "http://x/"), ("n", .num ⟨-12, -2⟩),
      ("l", .arr [.bool true, .null, .str "é\t"])])) ==
      some (.obj [("@id", .str "http://x/"), ("n", .num ⟨-12, -2⟩),
      ("l", .arr [.bool true, .null, .str "é\t"])])) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand
