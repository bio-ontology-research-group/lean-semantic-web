import Owl2Verify.SemWeb.Full.SparqlResults.JsonExamples

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.JsonText

  JSON text syntax, transcribed from RFC 4627 section 2 (the reference of JSON section 6:
  "identical to those of the "application/json" as specified in [JSON-RFC]"), as an executable
  parser `jsonParse : String → Option Json`.

  Productions: `JSON-text = object / array`; the six structural characters with `ws` around
  them; `value = false / null / true / object / array / number / string`; `object`, `member`,
  `array`; `number` (checked by `isJsonNumber` of `Json.lean`); `string` with `char =
  unescaped / escape (...)` and `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`.

  Modelling notes:
  * The parser runs on a fuel argument; `jsonParse` gives it twice the input length plus two,
    which is enough because every call either consumes a character or is one of at most two
    calls made before the next character is consumed.
  * `\uXXXX` escapes are decoded to characters; a UTF-16 surrogate pair (2.5: "the character is
    represented as a twelve-character sequence, encoding the UTF-16 surrogate pair") is combined
    into one character.  A lone surrogate escape is rejected: Lean's `Char` cannot hold it (the
    RFC's grammar admits it).
  * The printing direction stays the parameter `JsonCodec` of `Json.lean` (its law
    `parse_print` is not proved for this parser).
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def isJsonWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def skipWs (cs : List Char) : List Char := cs.dropWhile isJsonWs

def jsonHexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- `4HEXDIG`. -/
def hex4 (a b c d : Char) : Option Nat :=
  match jsonHexVal a, jsonHexVal b, jsonHexVal c, jsonHexVal d with
  | some w, some x, some y, some z => some (((w * 16 + x) * 16 + y) * 16 + z)
  | _, _, _, _ => none

def consStr (c : Char) : Option (List Char × List Char) → Option (List Char × List Char)
  | none => none
  | some (s, r) => some (c :: s, r)

/-- The body of a `string` after the opening quotation mark: the decoded characters and the
rest after the closing quotation mark. -/
def parseStrBody : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some ([], r)
  | '\\' :: '"' :: r => consStr '"' (parseStrBody r)
  | '\\' :: '\\' :: r => consStr '\\' (parseStrBody r)
  | '\\' :: '/' :: r => consStr '/' (parseStrBody r)
  | '\\' :: 'b' :: r => consStr (Char.ofNat 8) (parseStrBody r)
  | '\\' :: 'f' :: r => consStr (Char.ofNat 12) (parseStrBody r)
  | '\\' :: 'n' :: r => consStr '\n' (parseStrBody r)
  | '\\' :: 'r' :: r => consStr '\r' (parseStrBody r)
  | '\\' :: 't' :: r => consStr '\t' (parseStrBody r)
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match hex4 a b c d with
    | none => none
    | some n =>
      if 0xD800 ≤ n ∧ n ≤ 0xDBFF then
        match r with
        | '\\' :: 'u' :: e :: f :: g :: h :: r2 =>
          match hex4 e f g h with
          | some m =>
            if 0xDC00 ≤ m ∧ m ≤ 0xDFFF then
              consStr (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)))
                (parseStrBody r2)
            else none
          | none => none
        | _ => none
      else if n.isValidChar then consStr (Char.ofNat n) (parseStrBody r) else none
  | '\\' :: _ => none
  | c :: r => if c.toNat < 0x20 then none else consStr c (parseStrBody r)

/-- Characters that can occur in a `number`. -/
def numChar (c : Char) : Bool :=
  c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

mutual
/-- `value`, with the surrounding `ws`; returns the rest after the trailing `ws`. -/
def pValue : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '{' :: r => pObject n (skipWs r)
    | '[' :: r => pArray n (skipWs r)
    | '"' :: r =>
      match parseStrBody r with
      | some (s, r') => some (.str (String.ofList s), skipWs r')
      | none => none
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, skipWs r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, skipWs r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, skipWs r)
    | r =>
      let lex := String.ofList (r.takeWhile numChar)
      if h : isJsonNumber lex = true then some (.num lex h, skipWs (r.dropWhile numChar))
      else none

/-- `object` after `begin-object`. -/
def pObject : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | _ + 1, '}' :: r => some (.obj [], skipWs r)
  | n + 1, cs => pMembers n cs []

/-- `member *( value-separator member ) end-object`; `acc` holds the members read (reversed). -/
def pMembers : Nat → List Char → List (String × Json) → Option (Json × List Char)
  | 0, _, _ => none
  | n + 1, '"' :: r, acc =>
    match parseStrBody r with
    | none => none
    | some (k, r1) =>
      match skipWs r1 with
      | ':' :: r2 =>
        match pValue n r2 with
        | none => none
        | some (v, r3) =>
          match r3 with
          | ',' :: r4 => pMembers n (skipWs r4) ((String.ofList k, v) :: acc)
          | '}' :: r4 => some (.obj ((String.ofList k, v) :: acc).reverse, skipWs r4)
          | _ => none
      | _ => none
  | _, _, _ => none

/-- `array` after `begin-array`. -/
def pArray : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | _ + 1, ']' :: r => some (.arr [], skipWs r)
  | n + 1, cs => pElems n cs []

/-- `value *( value-separator value ) end-array`. -/
def pElems : Nat → List Char → List Json → Option (Json × List Char)
  | 0, _, _ => none
  | n + 1, cs, acc =>
    match pValue n cs with
    | none => none
    | some (v, r) =>
      match r with
      | ',' :: r' => pElems n (skipWs r') (v :: acc)
      | ']' :: r' => some (.arr (v :: acc).reverse, skipWs r')
      | _ => none
end

/-- RFC 4627 2: "A JSON text is a serialized object or array.  JSON-text = object / array". -/
def jsonParseC (cs : List Char) : Option Json :=
  match pValue (2 * cs.length + 2) cs with
  | some (j@(.obj _), []) => some j
  | some (j@(.arr _), []) => some j
  | _ => none

def jsonParse (s : String) : Option Json := jsonParseC s.toList

/-- Read a SPARQL JSON results document from text. -/
def readSrjC (cs : List Char) : Option SrDoc := (jsonParseC cs).bind fromJson
def readSrj (s : String) : Option SrDoc := readSrjC s.toList

/-! ## Checks: the document's examples, as printed text, and RFC 4627 corner cases -/

set_option maxRecDepth 100000

/-- A text given as its lines (each ended by LF).  (The examples are stored line by line:
the kernel decodes a long `String` literal in time quadratic in its length.) -/
def linesText (ls : List String) : List Char := ls.flatMap (fun l => l.toList ++ ['\n'])

/-- Section 2, the SELECT example, line by line as printed. -/
def ex2SelectText : List Char := linesText [
    "{",
    "  \"head\": { \"vars\": [ \"book\" , \"title\" ]",
    "  } ,",
    "  \"results\": { ",
    "    \"bindings\": [",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book6\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Half-Blood Prince\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book7\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Deathly Hallows\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book5\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Order of the Phoenix\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book4\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Goblet of Fire\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book2\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Chamber of Secrets\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book3\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Prisoner Of Azkaban\" }",
    "      } ,",
    "      {",
    "        \"book\": { \"type\": \"uri\" , \"value\": \"http://example.org/book/book1\" } ,",
    "        \"title\": { \"type\": \"literal\" , \"value\": \"Harry Potter and the Philosopher's Stone\" }",
    "      }",
    "    ]",
    "  }",
    "}"]

/-- Section 2, the ASK example as printed. -/
def ex2AskText : List Char := linesText [
    "{ ",
    "  \"head\" : { } ,",
    "  \"boolean\" : true",
    "}"]

/-- Section 5, the example as printed (one line is indented with tabs in the document). -/
def ex5Text : List Char := linesText [
    "{",
    "   \"head\": {",
    "       \"link\": [",
    "           \"http://www.w3.org/TR/rdf-sparql-XMLres/example.rq\"",
    "           ],",
    "       \"vars\": [",
    "           \"x\",",
    "           \"hpage\",",
    "           \"name\",",
    "           \"mbox\",",
    "           \"age\",",
    "           \"blurb\",",
    "           \"friend\"",
    "           ]",
    "       },",
    "   \"results\": {",
    "       \"bindings\": [",
    "               {",
    "                   \"x\" : { \"type\": \"bnode\", \"value\": \"r1\" },",
    "                   \"hpage\" : { \"type\": \"uri\", \"value\": \"http://work.example.org/alice/\" },",
    "                   \"name\" : {  \"type\": \"literal\", \"value\": \"Alice\" } ,",
    "\t\t   \"mbox\" : {  \"type\": \"literal\", \"value\": \"\" } ,",
    "                   \"blurb\" : {",
    "                     \"datatype\": \"http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral\",",
    "                     \"type\": \"literal\",",
    "                     \"value\": \"<p xmlns=\\\"http://www.w3.org/1999/xhtml\\\">My name is <b>alice</b></p>\"",
    "                   },",
    "                   \"friend\" : { \"type\": \"bnode\", \"value\": \"r2\" }",
    "               },",
    "               {",
    "                   \"x\" : { \"type\": \"bnode\", \"value\": \"r2\" },",
    "                   \"hpage\" : { \"type\": \"uri\", \"value\": \"http://work.example.org/bob/\" },",
    "                   \"name\" : { \"type\": \"literal\", \"value\": \"Bob\", \"xml:lang\": \"en\" },",
    "                   \"mbox\" : { \"type\": \"uri\", \"value\": \"mailto:bob@work.example.org\" },",
    "                   \"friend\" : { \"type\": \"bnode\", \"value\": \"r1\" }",
    "               }",
    "           ]",
    "       }",
    "}"]

/-- W3C test suite, `sparql11/json-res/jsonres01.srj`, as in the file. -/
def jsonres01Text : List Char := linesText [
    "{",
    "  \"head\": {",
    "    \"vars\": [ \"s\" , \"p\" , \"o\" ]",
    "  } ,",
    "  \"results\": {",
    "    \"bindings\": [",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s1\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p1\" } ,",
    "        \"o\": { \"type\": \"uri\" , \"value\": \"http://example.org/s2\" }",
    "      } ,",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s2\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p2\" } ,",
    "        \"o\": { \"type\": \"literal\" , \"value\": \"foo\" }",
    "      } ,",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s3\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p2\" } ,",
    "        \"o\": { \"type\": \"literal\" , \"value\": \"bar\" }",
    "      } ,",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s4\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p4\" } ,",
    "        \"o\": { \"datatype\": \"http://www.w3.org/2001/XMLSchema#integer\" , \"type\": \"literal\" , \"value\": \"4\" }",
    "      } ,",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s5\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p5\" } ,",
    "        \"o\": { \"datatype\": \"http://www.w3.org/2001/XMLSchema#decimal\" , \"type\": \"literal\" , \"value\": \"5\" }",
    "      } ,",
    "      {",
    "        \"s\": { \"type\": \"uri\" , \"value\": \"http://example.org/s6\" } ,",
    "        \"p\": { \"type\": \"uri\" , \"value\": \"http://example.org/p6\" } ,",
    "        \"o\": { \"type\": \"bnode\" , \"value\": \"b0\" }",
    "      }",
    "    ]",
    "  }",
    "}"]

/-- W3C test suite, `sparql11/json-res/jsonres03.srj`. -/
def jsonres03Text : List Char := linesText [
    "{ ",
    "  \"head\" : { } ,",
    "  \"boolean\" : true",
    "}"]

theorem ex2SelectText_reads : readSrjC ex2SelectText = some ex2SelectDoc := by decide +kernel
theorem ex2AskText_reads : readSrjC ex2AskText = some ⟨⟨[], []⟩, .boolean true⟩ := by decide +kernel
theorem ex5Text_reads : readSrjC ex5Text = some ex5Doc := by decide +kernel
theorem jsonres01Text_reads : readSrjC jsonres01Text = some jsonres01Doc := by decide +kernel
theorem jsonres03Text_reads : readSrjC jsonres03Text = some ⟨⟨[], []⟩, .boolean true⟩ := by decide +kernel

/-- 2.5: escapes, including a surrogate pair for U+1D11E. -/
theorem str_escapes :
    (jsonParse "[\"a\\\"b\\\\c\\/d\\u00e9\\uD834\\uDD1E\\n\"]").map
      (fun j => match j with | .arr [.str s] => s | _ => "") = some ("a\"b\\c/d\u00e9" ++ String.singleton (Char.ofNat 0x1D11E) ++ "\n") := by
  decide +kernel
/-- A lone surrogate escape cannot be represented as a Lean `Char`; it is rejected. -/
theorem lone_surrogate_rejected : (jsonParse "[\"\\uD834\"]").isNone = true := by decide +kernel
/-- A raw control character inside a string is not `unescaped`. -/
theorem raw_control_rejected : (jsonParse "[\"a\tb\"]").isNone = true := by decide +kernel
/-- 2.4: "Leading zeros are not allowed." -/
theorem leading_zero_rejected : (jsonParse "[01]").isNone = true := by decide +kernel
theorem number_ok : (jsonParse "[-0.5e+10]").isSome = true := by decide +kernel
/-- 2: "A JSON text is a serialized object or array": a bare value is not a JSON text. -/
theorem scalar_text_rejected : (jsonParse "true").isNone = true := by decide +kernel
theorem trailing_comma_rejected : (jsonParse "[1,]").isNone = true := by decide +kernel
/-- 2.1: "The literal names MUST be lowercase." -/
theorem uppercase_true_rejected : (jsonParse "[True]").isNone = true := by decide +kernel
/-- Section 3.1's snippet `"head" { ... }` (missing colon, Observation 10) is not JSON. -/
theorem missing_colon_rejected :
    (jsonParse "{\"head\" { \"vars\" : [ ] }, \"results\": {\"bindings\": []}}").isNone = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlResults
