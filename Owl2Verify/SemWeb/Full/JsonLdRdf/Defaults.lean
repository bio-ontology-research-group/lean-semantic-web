/-
JSON-LD 1.1 API, Part 7: instances of the delegated parameters used to run the validation
checks.
* `testRdfParams` uses the transcribed RFC 8785 canonicalisation (`jcsCanonicalJson`), the
  RFC 8259 parser (`parseJsonText`) and the IEEE 754 number formatting
  (`ieeeNumberFormatting`), and quick rough well-formedness checks (`simpleIriCheck`,
  `simpleBNodeCheck`, `simpleLangCheck`) so that the kernel checks stay fast; the transcribed
  RFC 3987 / Turtle / BCP 47 recognisers are used by `specRdfParams` (Api.lean), which a
  sample of the checks also runs with.
* The earlier stand-ins `simpleCanonicalJson` (sorted keys, plain decimals) and
  `simpleParseJson` (permissive about number syntax) are kept for reference; they are not
  translations of RFC 8785 / RFC 8259.
* `tableContext`: a stand-in for the Context Processing algorithm (another module's part) that
  maps given local contexts to hand-built active contexts.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Api

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-- ASCII letter. -/
def isAlphaC (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Rough IRI check: a scheme (letter followed by letters, digits, `+`, `-`, `.`), a colon,
and no space, `<`, `>`, `"`, `{`, `}`, `|`, `\`, `^`, `` ` `` characters. -/
def simpleIriCheck (s : String) : Bool :=
  let cs := s.toList
  let scheme := cs.takeWhile (· ≠ ':')
  let bad : List Char := [' ', '<', '>', '"', '{', '}', '|', '\\', '^', '`']
  cs.contains ':' && !scheme.isEmpty && isAlphaC (scheme.headD ' ') &&
    scheme.all (fun c => isAlphaC c || isDigitC c || c == '+' || c == '-' || c == '.') &&
    cs.all (fun c => !bad.contains c)

/-- Rough blank node label check: `_:` followed by at least one character, no space. -/
def simpleBNodeCheck (s : String) : Bool :=
  isBlankNodeId s && s.length > 2 && !s.toList.contains ' '

/-- Rough language tag check: non-empty, letters, digits and `-`, starting with a letter. -/
def simpleLangCheck (s : String) : Bool :=
  !s.isEmpty && isAlphaC (s.toList.headD ' ') &&
    s.toList.all (fun c => isAlphaC c || isDigitC c || c == '-')

/-- Hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- JSON string escaping of one character. -/
def escapeJsonChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat == 8 then ['\\', 'b']
  else if c.toNat == 12 then ['\\', 'f']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- A JSON string literal. -/
def jsonStringLit (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap escapeJsonChar ++ ['"']))

/-- Plain decimal rendering of a number (test instance). -/
def simpleJsonNumber (n : JNum) : String :=
  if !n.hasNonZeroFraction && !n.absGe1e21 then intToStr n.toInt
  else if n.exponent < 0 then
    let k := n.exponent.natAbs
    let m := n.mantissa.natAbs
    let ip := m / pow10 k
    let fp := natToDigits (m % pow10 k)
    let fp := List.replicate (k - fp.length) '0' ++ fp
    let fp := (fp.reverse.dropWhile (· == '0')).reverse
    (if n.mantissa < 0 then "-" else "") ++ natToStr ip ++ "." ++ String.ofList fp
  else canonicalDoubleDecimal n

/-- Join strings with a separator. -/
def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

/-- Canonical-JSON test instance (fuel = depth). -/
def simpleCanonicalJsonF : Nat → JValue → String
  | 0, _ => ""
  | _ + 1, .null => "null"
  | _ + 1, .bool b => if b then "true" else "false"
  | _ + 1, .num n => simpleJsonNumber n
  | _ + 1, .str s => jsonStringLit s
  | f + 1, .arr xs => "[" ++ joinWith "," (xs.map (simpleCanonicalJsonF f)) ++ "]"
  | f + 1, .obj m =>
    "{" ++ joinWith "," ((sortByKey m).map (fun p =>
      jsonStringLit p.1 ++ ":" ++ simpleCanonicalJsonF f p.2)) ++ "}"

/-- Canonical-JSON test instance. -/
def simpleCanonicalJson (v : JValue) : String := simpleCanonicalJsonF (v.depth + 1) v

/-! ### A small JSON parser (test instance) -/

/-- JSON whitespace. -/
def isJsonWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if isDigitC c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Parse the body of a JSON string (after the opening quote). -/
def parseJsonStringBody : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: r, acc => some (String.ofList acc.reverse, r)
  | '\\' :: c :: r, acc =>
    match c with
    | '"' => parseJsonStringBody r ('"' :: acc)
    | '\\' => parseJsonStringBody r ('\\' :: acc)
    | '/' => parseJsonStringBody r ('/' :: acc)
    | 'n' => parseJsonStringBody r ('\n' :: acc)
    | 't' => parseJsonStringBody r ('\t' :: acc)
    | 'r' => parseJsonStringBody r ('\r' :: acc)
    | 'b' => parseJsonStringBody r (Char.ofNat 8 :: acc)
    | 'f' => parseJsonStringBody r (Char.ofNat 12 :: acc)
    | 'u' =>
      match r with
      | a :: b :: c :: d :: r' =>
        match hexVal a, hexVal b, hexVal c, hexVal d with
        | some a, some b, some c, some d =>
          parseJsonStringBody r' (Char.ofNat (((a * 16 + b) * 16 + c) * 16 + d) :: acc)
        | _, _, _, _ => none
      | _ => none
    | _ => none
  | c :: r, acc => if c.toNat < 32 then none else parseJsonStringBody r (c :: acc)

/-- Characters that may occur in a JSON number. -/
def isNumChar (c : Char) : Bool :=
  isDigitC c || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

mutual
/-- Parse one JSON value (fuel). -/
def parseJsonValueF : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | f + 1, cs =>
    match cs.dropWhile isJsonWs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | '"' :: r => (parseJsonStringBody r []).map (fun p => (.str p.1, p.2))
    | '[' :: r =>
      match r.dropWhile isJsonWs with
      | ']' :: r' => some (.arr [], r')
      | _ => (parseJsonArrayF f r []).map (fun p => (.arr p.1, p.2))
    | '{' :: r =>
      match r.dropWhile isJsonWs with
      | '}' :: r' => some (.obj [], r')
      | _ => (parseJsonObjectF f r []).map (fun p => (.obj p.1, p.2))
    | r =>
      let numCs := r.takeWhile isNumChar
      if numCs.isEmpty then none else
      (parseDecimalLexical true (String.ofList numCs)).map (fun n =>
        (.num n, r.dropWhile isNumChar))
/-- Parse array items after `[` (fuel). -/
def parseJsonArrayF : Nat → List Char → List JValue → Option (List JValue × List Char)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match parseJsonValueF f cs with
    | none => none
    | some (v, r) =>
      match r.dropWhile isJsonWs with
      | ',' :: r' => parseJsonArrayF f r' (acc ++ [v])
      | ']' :: r' => some (acc ++ [v], r')
      | _ => none
/-- Parse object members after `{` (fuel). -/
def parseJsonObjectF : Nat → List Char → JMap → Option (JMap × List Char)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match cs.dropWhile isJsonWs with
    | '"' :: r =>
      match parseJsonStringBody r [] with
      | none => none
      | some (k, r) =>
        match r.dropWhile isJsonWs with
        | ':' :: r =>
          match parseJsonValueF f r with
          | none => none
          | some (v, r) =>
            match r.dropWhile isJsonWs with
            | ',' :: r' => parseJsonObjectF f r' (acc ++ [(k, v)])
            | '}' :: r' => some (acc ++ [(k, v)], r')
            | _ => none
        | _ => none
    | _ => none
end

/-- JSON parser test instance: the whole input must be one JSON value. -/
def simpleParseJson (s : String) : Option JValue :=
  match parseJsonValueF (2 * s.length + 2) s.toList with
  | some (v, r) => if (r.dropWhile isJsonWs).isEmpty then some v else none
  | none => none

/-- RDF parameters used by the checks. -/
def testRdfParams : RdfParams where
  isWellFormedIri := simpleIriCheck
  isWellFormedBNode := simpleBNodeCheck
  isWellFormedLang := simpleLangCheck
  canonicalJson := jcsCanonicalJson
  parseJson := parseJsonText
  numFmt := ieeeNumberFormatting

/-- Stand-in for the Context Processing algorithm: a table from local contexts (compared by
equivalence) to active contexts; any other local context leaves the active context unchanged. -/
def tableContext (table : List (JValue × ActiveContext)) : ActiveContext → JValue →
    Option String → Bool → Bool → Except JsonLdError ActiveContext :=
  fun ac lc _ _ _ =>
    match table.find? (fun p => jEquiv p.1 lc) with
    | some (_, c) => .ok c
    | none => .ok ac

/-- Compaction parameters with a context table and no relative-IRI rewriting. -/
def testCompactParams (table : List (JValue × ActiveContext)) : CompactParams where
  processContext := tableContext table
  makeRelative := fun _ s => s

/-- Expansion stand-in for inputs that are already in expanded form. -/
def alreadyExpanded : JValue → Except JsonLdError JValue := fun v => .ok v

end Owl2Verify.SemWeb.Full.JsonLdRdf
