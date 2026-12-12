import Owl2Verify.SemWeb.Full.TurtleFamily.NQuads
import Owl2Verify.SemWeb.Full.TurtleFamily.TriG

/-!
# Content encoding, other media types and media type registrations (all four documents)

The four documents say: "The content encoding of N-Triples is always UTF-8" (N-Triples §6;
N-Quads §3.1, Turtle §5.1, TriG §3.1 alike), "A Turtle document is a Unicode character string
encoded in UTF-8.  Unicode characters only in the range U+0000 to U+10FFFF inclusive are allowed"
(Turtle §6, TriG §4; N-Triples §7 and N-Quads §4 "Unicode code points only in the range U+0 to
U+10FFFF inclusive are allowed").  The parsers of the other files work on code points; this file
adds the step from octets to code points, transcribed from RFC 3629 (UTF-8, November 2003, saved
under `semweb-audit-scratch/full/turtle-family/complete/src/rfc3629.txt`):
* §3 the encoding table and its encoding/decoding procedure (surrogates prohibited);
* §4 the ABNF of valid UTF-8 octet sequences (`UTF8-octets`), which the decoder follows rule by
  rule, so that it rejects overlong forms and surrogates as §3 requires ("Implementations of the
  decoding algorithm above MUST protect against decoding invalid sequences").

It also covers N-Triples §6.1 ("N-Triples may also be provided as text/plain.  When used in this
way N-Triples MUST use the escaped form of any character outside US-ASCII"), N-Quads §3.1.1
(text/x-nquads "with an encoding using 7-bit US-ASCII"), the Turtle charset rules (§5.1 and
Appendix B), and the media type registration forms of the four documents as data.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily

/-! ## RFC 3629: UTF-8 -/

namespace Utf8

/-- `UTF8-tail = %x80-BF`. -/
def isTail (b : Nat) : Bool := decide (0x80 ≤ b) && decide (b ≤ 0xBF)

/-- The range allowed for the second octet after a lead octet of a 3- or 4-octet sequence
(§4: `%xE0 %xA0-BF`, `%xED %x80-9F`, `%xF0 %x90-BF`, `%xF4 %x80-8F`, otherwise `UTF8-tail`). -/
def secondOk (lead b : Nat) : Bool :=
  if lead = 0xE0 then decide (0xA0 ≤ b) && decide (b ≤ 0xBF)
  else if lead = 0xED then decide (0x80 ≤ b) && decide (b ≤ 0x9F)
  else if lead = 0xF0 then decide (0x90 ≤ b) && decide (b ≤ 0xBF)
  else if lead = 0xF4 then decide (0x80 ≤ b) && decide (b ≤ 0x8F)
  else isTail b

/-- Decoder following the ABNF of §4 rule by rule:
`UTF8-1 = %x00-7F`; `UTF8-2 = %xC2-DF UTF8-tail`;
`UTF8-3 = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) / %xED %x80-9F UTF8-tail /
%xEE-EF 2( UTF8-tail )`; `UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
%xF4 %x80-8F 2( UTF8-tail )`.  The character number is assembled from the `x` bits of the §3
table.  `none` for an octet sequence that is not `UTF8-octets`. -/
def decode : List Nat → Option Text
  | [] => some []
  | b :: r =>
      if b ≤ 0x7F then (decode r).map (b :: ·)
      else match r with
        | [] => none
        | c :: r2 =>
          if 0xC2 ≤ b ∧ b ≤ 0xDF then
            if isTail c then (decode r2).map (((b - 0xC0) * 64 + (c - 0x80)) :: ·) else none
          else match r2 with
            | [] => none
            | d :: r3 =>
              if 0xE0 ≤ b ∧ b ≤ 0xEF then
                if secondOk b c && isTail d then
                  (decode r3).map (((b - 0xE0) * 4096 + (c - 0x80) * 64 + (d - 0x80)) :: ·)
                else none
              else match r3 with
                | [] => none
                | e :: r4 =>
                  if 0xF0 ≤ b ∧ b ≤ 0xF4 then
                    if secondOk b c && isTail d && isTail e then
                      (decode r4).map (((b - 0xF0) * 262144 + (c - 0x80) * 4096 + (d - 0x80) * 64
                        + (e - 0x80)) :: ·)
                    else none
                  else none

/-- §4: "An octet sequence is valid UTF-8 only if it matches the following syntax". -/
def valid (bs : List Nat) : Bool := (decode bs).isSome

/-- A Unicode scalar value: U+0000..U+10FFFF without the surrogates U+D800..U+DFFF ("The
definition of UTF-8 prohibits encoding character numbers between U+D800 and U+DFFF"). -/
def isScalar (c : Nat) : Bool := decide (c ≤ 0x10FFFF) && !(decide (0xD800 ≤ c) && decide (c ≤ 0xDFFF))

/-- §3 encoding of one character number, by the table
`0000 0000-0000 007F | 0xxxxxxx`, `0000 0080-0000 07FF | 110xxxxx 10xxxxxx`,
`0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx`,
`0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx`. -/
def encodeChar (c : Nat) : List Nat :=
  if c ≤ 0x7F then [c]
  else if c ≤ 0x7FF then [0xC0 + c / 64, 0x80 + c % 64]
  else if c ≤ 0xFFFF then [0xE0 + c / 4096, 0x80 + (c / 64) % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + (c / 4096) % 64, 0x80 + (c / 64) % 64, 0x80 + c % 64]

/-- Encode a text; `none` if it contains a code point that is not a scalar value. -/
def encode (t : Text) : Option (List Nat) :=
  if t.all isScalar then some (t.flatMap encodeChar) else none

end Utf8

/-! ## The Unicode range constraint and decoding of documents -/

/-- "Unicode characters only in the range U+0000 to U+10FFFF inclusive are allowed." -/
def inUnicodeRange (t : Text) : Bool := t.all fun c => decide (c ≤ 0x10FFFF)

/-- A conforming document given as octets: UTF-8 (RFC 3629) decoding, then the code point
grammar.  By the §3 table decoding yields only scalar values (U+0000..U+10FFFF without
surrogates); this is checked at the table's boundaries (`roundtrip_boundaries`), not proved. -/
def NTriples.parseBytes (P : Params) (mergeEol : Bool) (bs : List Nat) : Except Err (List Triple) :=
  match Utf8.decode bs with
  | none => .error (.lexical [])
  | some t => NTriples.parse P mergeEol t

def NQuads.parseBytes (P : Params) (mergeEol : Bool) (bs : List Nat) : Except Err (List Quad) :=
  match Utf8.decode bs with
  | none => .error (.lexical [])
  | some t => NQuads.parseQuads P mergeEol t

def Turtle.parseBytes (P : Params) (bs : List Nat) : Except Err (List Triple) :=
  match Utf8.decode bs with
  | none => .error (.lexical [])
  | some t => Turtle.parse P t

def TriG.parseBytes (P : Params) (bs : List Nat) : Except Err (List Quad) :=
  match Utf8.decode bs with
  | none => .error (.lexical [])
  | some t => TriG.parseQuads P t

/-- Document conformance including the range sentence of the grammar sections (the code point
recognisers alone skip comments without looking at the code points in them). -/
def Turtle.conformsUnicode (doc : Text) : Bool := inUnicodeRange doc && Turtle.conforms doc
def TriG.conformsUnicode (doc : Text) : Bool := inUnicodeRange doc && TriG.conforms doc
def NTriples.conformsUnicode (mergeEol : Bool) (doc : Text) : Bool :=
  inUnicodeRange doc && NTriples.conforms mergeEol doc
def NQuads.conformsUnicode (mergeEol : Bool) (doc : Text) : Bool :=
  inUnicodeRange doc && NQuads.conforms mergeEol doc

/-! ## US-ASCII forms (N-Triples §6.1 text/plain, N-Quads §3.1.1 text/x-nquads) -/

/-- Only US-ASCII characters (7 bits). -/
def asciiOnly (t : Text) : Bool := t.all fun c => decide (c < 0x80)

/-- An upper-case hexadecimal digit. -/
def hexDigitUpper (d : Nat) : Nat := if d < 10 then 0x30 + d else 0x41 + (d - 10)

/-- `k` upper-case hexadecimal digits of `v`, most significant first. -/
def hexN : Nat → Nat → Text
  | 0, _ => []
  | k + 1, v => hexN k (v / 16) ++ [hexDigitUpper (v % 16)]

/-- "the escaped form of any character outside US-ASCII": `\uXXXX` up to U+FFFF, `\UXXXXXXXX`
beyond ("\uXXXX (U+0 to U+FFFF) or \UXXXXXXXX syntax (for U+10000 onwards)", Appendix B). -/
def escapeNonAscii (t : Text) : Text :=
  t.flatMap fun c =>
    if c < 0x80 then [c]
    else if c ≤ 0xFFFF then 0x5C :: 0x75 :: hexN 4 c
    else 0x5C :: 0x55 :: hexN 8 c

/-- N-Triples §6.1: an N-Triples document provided as text/plain ("MUST use the escaped form of
any character outside US-ASCII"). -/
def NTriples.conformsTextPlain (doc : Text) : Bool := asciiOnly doc && NTriples.conforms true doc

/-- N-Quads §3.1.1: the original proposal's text/x-nquads "with an encoding using 7-bit
US-ASCII". -/
def NQuads.conformsXNQuads (doc : Text) : Bool := asciiOnly doc && NQuads.conforms true doc

/-! ## Turtle charset parameter (§5.1 and Appendix B) -/

/-- ASCII lower-casing of a parameter value (MIME parameter values for charset are
case-insensitive). -/
def lowerAscii (t : Text) : Text := t.map fun c => if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

/-- The value of a charset parameter names UTF-8. -/
def isUtf8Charset (v : Text) : Bool := lowerAscii v == cps! "utf-8"

/-- §5.1: "Charset parameters on the mime type are required until such time as the text/ media
type tree permits UTF-8 to be sent without a charset parameter" (and the encoding is always
UTF-8). -/
def Turtle.charsetOk51 (charset : Option Text) (_doc : Text) : Bool :=
  match charset with
  | some v => isUtf8Charset v
  | none => false

/-- Appendix B: "charset — this parameter is required when transferring non-ASCII data. If
present, the value of charset is always UTF-8." -/
def Turtle.charsetOkB (charset : Option Text) (doc : Text) : Bool :=
  match charset with
  | some v => isUtf8Charset v
  | none => asciiOnly doc

/-! ## Media type registrations (N-Triples App. B, N-Quads App. B, Turtle App. B, TriG App. B) -/

/-- The fields of a media type registration form that have formal content. -/
structure MediaTypeReg where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  optionalParameters : List String
  /-- "The encoding is always UTF-8" -/
  encoding : String
  /-- "Magic number(s)": strings that may occur "near the beginning" (vague; data only) -/
  magicNumbers : List String
  /-- the strings are matched case-insensitively -/
  magicCaseInsensitive : List String
  fileExtensions : List String
  macFileType : String
  /-- the language IRI of the Conformance section -/
  languageIri : String
  deriving Repr, DecidableEq

def NTriples.registration : MediaTypeReg :=
  { typeName := "application", subtypeName := "n-triples", requiredParameters := [],
    optionalParameters := [], encoding := "UTF-8", magicNumbers := [], magicCaseInsensitive := [],
    fileExtensions := [".nt"], macFileType := "TEXT", languageIri := NTriples.languageIri }

def NQuads.registration : MediaTypeReg :=
  { typeName := "application", subtypeName := "n-quads", requiredParameters := [],
    optionalParameters := [], encoding := "UTF-8", magicNumbers := [], magicCaseInsensitive := [],
    fileExtensions := [".nq"], macFileType := "TEXT", languageIri := NQuads.languageIri }

/-- Turtle: "Optional parameters: charset"; "Magic number(s): Turtle documents may have the
strings '@prefix' or '@base' (case sensitive) or the strings 'PREFIX' or 'BASE' (case
insensitive) near the beginning of the document." -/
def Turtle.registration : MediaTypeReg :=
  { typeName := "text", subtypeName := "turtle", requiredParameters := [],
    optionalParameters := ["charset"], encoding := "UTF-8",
    magicNumbers := ["@prefix", "@base"], magicCaseInsensitive := ["PREFIX", "BASE"],
    fileExtensions := [".ttl"], macFileType := "TEXT", languageIri := Turtle.languageIri }

/-- TriG: "Magic number(s): TriG documents may have the strings 'prefix' or 'base' (case
independent) near the beginning of the document." -/
def TriG.registration : MediaTypeReg :=
  { typeName := "application", subtypeName := "trig", requiredParameters := [],
    optionalParameters := [], encoding := "UTF-8",
    magicNumbers := [], magicCaseInsensitive := ["prefix", "base"],
    fileExtensions := [".trig"], macFileType := "TEXT", languageIri := TriG.languageIri }

/-- The media type string of a registration. -/
def MediaTypeReg.mediaType (r : MediaTypeReg) : String := r.typeName ++ "/" ++ r.subtypeName

/-! ## Validation -/

section Validation

/-- RFC 3629 §7, all four examples, decoded and encoded. -/
theorem rfc3629_examples :
    Utf8.decode [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] = some [0x41, 0x2262, 0x391, 0x2E] ∧
    Utf8.decode [0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4] = some [0xD55C, 0xAD6D, 0xC5B4] ∧
    Utf8.decode [0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0xE8, 0xAA, 0x9E] = some [0x65E5, 0x672C, 0x8A9E] ∧
    Utf8.decode [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] = some [0xFEFF, 0x233B4] ∧
    Utf8.encode [0x41, 0x2262, 0x391, 0x2E] = some [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] ∧
    Utf8.encode [0xD55C, 0xAD6D, 0xC5B4] = some [0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4] ∧
    Utf8.encode [0x65E5, 0x672C, 0x8A9E] = some [0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0xE8, 0xAA, 0x9E] ∧
    Utf8.encode [0xFEFF, 0x233B4] = some [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] := by
  decide +kernel

/-- RFC 3629 §3: "a naive implementation may decode the overlong UTF-8 sequence C0 80 into the
character U+0000, or the surrogate pair ED A1 8C ED BE B4 into U+233B4": both are rejected;
truncated sequences and stray continuation octets too. -/
theorem rfc3629_invalid :
    Utf8.decode [0xC0, 0x80] = none ∧
    Utf8.decode [0xED, 0xA1, 0x8C, 0xED, 0xBE, 0xB4] = none ∧
    Utf8.decode [0xE0, 0x80, 0x80] = none ∧
    Utf8.decode [0xF4, 0x90, 0x80, 0x80] = none ∧
    Utf8.decode [0xF5, 0x80, 0x80, 0x80] = none ∧
    Utf8.decode [0xE2, 0x89] = none ∧
    Utf8.decode [0x80] = none ∧
    Utf8.encode [0xD800] = none ∧ Utf8.encode [0x110000] = none := by
  decide +kernel

/-- Encoding then decoding gives back the character, at every boundary of the §3 table and of
the surrogate gap. -/
theorem roundtrip_boundaries :
    ([0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFD, 0xFFFF, 0x10000, 0x10FFFF].all fun c =>
      Utf8.decode (Utf8.encodeChar c) == some [c]) = true := by
  decide +kernel

/-- N-Triples Example 3 line 4 as octets: the UTF-8 form of "Série" etc. decodes and parses. -/
theorem bytes_parse :
    (NTriples.parseBytes testParams true
      [0x3C, 0x68, 0x3A, 0x73, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x70, 0x3E, 0x20, 0x22, 0x53, 0xC3, 0xA9,
       0x22, 0x20, 0x2E]).toOption =
      some [⟨iri! "h:s", iri! "h:p", str! "Sé"⟩] ∧
    (NTriples.parseBytes testParams true
      [0x3C, 0x68, 0x3A, 0x73, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x70, 0x3E, 0x20, 0x22, 0x53, 0xC0, 0xA9,
       0x22, 0x20, 0x2E]).toOption = none := by
  decide +kernel

/-- The range sentence: a code point above U+10FFFF in a comment is skipped by the token-level
recogniser but excluded by `conformsUnicode`. -/
theorem range_in_comment :
    Turtle.conforms ([0x23, 0x110000] : Text) = true ∧
    Turtle.conformsUnicode ([0x23, 0x110000] : Text) = false := by decide +kernel

/-- N-Triples §6.1: escaping non-ASCII characters keeps a document with non-ASCII IRIs and
literals in the language and keeps its triples; the result is a text/plain N-Triples document. -/
theorem text_plain_escaping :
    let d := cps! "<http://a/é> <http://a/p> \"Sé😀\" . # é\n"
    NTriples.conformsTextPlain d = false ∧
    NTriples.conformsTextPlain (escapeNonAscii d) = true ∧
    (NTriples.parse testParams true (escapeNonAscii d)).toOption = (NTriples.parse testParams true d).toOption := by
  decide +kernel

/-- Observation NT-2: a non-ASCII character in a blank node label has no escaped form
(`BLANK_NODE_LABEL` admits no `UCHAR`), so an N-Triples document with such a label cannot be
provided as text/plain as §6.1 requires: escaping it leaves the language. -/
theorem text_plain_blank_label_impossible :
    let d := cps! "_:é <http://a/p> <http://a/o> ."
    NTriples.conforms true d = true ∧
    NTriples.conforms true (escapeNonAscii d) = false ∧
    NTriples.conformsTextPlain (escapeNonAscii d) = false := by
  decide +kernel

/-- Observation TTL-10: Turtle §5.1 requires a charset parameter, Appendix B only for non-ASCII
data; an ASCII document sent without charset is fine by B and not by 5.1. -/
theorem charset_rules_differ :
    Turtle.charsetOkB none (cps! "<http://a/s> <http://a/p> <http://a/o> .") = true ∧
    Turtle.charsetOk51 none (cps! "<http://a/s> <http://a/p> <http://a/o> .") = false ∧
    Turtle.charsetOkB none (cps! "<http://a/s> <http://a/p> \"é\" .") = false ∧
    Turtle.charsetOkB (some (cps! "UTF-8")) (cps! "<http://a/s> <http://a/p> \"é\" .") = true ∧
    Turtle.charsetOkB (some (cps! "iso-8859-1")) (cps! "<http://a/s> <http://a/p> <http://a/o> .") = false := by
  decide +kernel

/-- Observation TTL-11, "character" reading: none of the documents mentions a byte order mark.
If the initial U+FEFF is passed to the grammar as a character (RFC 3629 §6: "U+FEFF in the first
position of a stream MAY be interpreted as a zero-width non-breaking space"), it is not white
space in any of the four grammars, and a document starting with a BOM is not in the language.
This is one of two readings the text admits (review XRDF-19); the other is
`bom_signature_reading`. -/
theorem bom_not_whitespace :
    (Turtle.parseBytes testParams [0xEF, 0xBB, 0xBF, 0x3C, 0x68, 0x3A, 0x73, 0x3E, 0x20, 0x3C, 0x68,
      0x3A, 0x70, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x6F, 0x3E, 0x20, 0x2E]).toOption = none ∧
    (Turtle.parseBytes testParams [0x3C, 0x68, 0x3A, 0x73, 0x3E, 0x20, 0x3C, 0x68,
      0x3A, 0x70, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x6F, 0x3E, 0x20, 0x2E]).toOption =
      some [spo! "h:s" "h:p" "h:o"] ∧
    NTriples.conforms true [0xFEFF, 0x3C, 0x68, 0x3A, 0x73, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x70,
      0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x6F, 0x3E, 0x20, 0x2E] = false := by
  decide +kernel

/-- RFC 3629 §6, "signature" reading: "When interpreted as a signature, the Unicode standard
suggests than an initial U+FEFF character may be stripped before processing the text."  In UTF-8
the signature "will always appear as the octet sequence EF BB BF".  None of the four documents
forbids the signature (RFC 3629 §6: "A protocol SHOULD forbid use of U+FEFF as a signature for
those textual protocol elements that the protocol mandates to be always UTF-8"), so a decoder may
strip it before the grammar applies. -/
def Utf8.stripSignature : List Nat → List Nat
  | 0xEF :: 0xBB :: 0xBF :: rest => rest
  | bs => bs

/-- Observation TTL-11, "signature" reading (review XRDF-19): with the initial EF BB BF stripped
as a signature, the same BOM-prefixed bytes that `bom_not_whitespace` rejects give the triple, in
Turtle and in N-Triples.  Both readings follow the text, and they disagree on the same bytes. -/
theorem bom_signature_reading :
    (Turtle.parseBytes testParams (Utf8.stripSignature [0xEF, 0xBB, 0xBF, 0x3C, 0x68, 0x3A, 0x73,
      0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x70, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x6F, 0x3E, 0x20,
      0x2E])).toOption = some [spo! "h:s" "h:p" "h:o"] ∧
    (NTriples.parseBytes testParams true (Utf8.stripSignature [0xEF, 0xBB, 0xBF, 0x3C, 0x68, 0x3A,
      0x73, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x70, 0x3E, 0x20, 0x3C, 0x68, 0x3A, 0x6F, 0x3E, 0x20,
      0x2E])).toOption = some [spo! "h:s" "h:p" "h:o"] := by
  decide +kernel

/-- The registrations agree with the media type constants of the parts. -/
theorem registrations_media_types :
    NTriples.registration.mediaType = NTriples.mediaType ∧
    NQuads.registration.mediaType = NQuads.mediaType ∧
    Turtle.registration.mediaType = Turtle.mediaType ∧
    TriG.registration.mediaType = TriG.mediaType := by decide

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily
