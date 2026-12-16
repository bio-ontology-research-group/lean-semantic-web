import Owl2Verify.SemWeb.Full.N3.Base

/-!
# Notation3 Language report: "Embedding N3 in HTML documents" and the media type registration

The appendix on HTML: N3 in a `script` element whose `type` is `text/n3`, the five character
references that may escape the content, and the escape of `]]>` inside CDATA sections of XHTML.
The appendix on the media type: type, subtype, the `charset` parameter, file extension and
Macintosh file type code.  The security considerations of the registration state requirements
only on applications' care in rendering and interpreting data; they are not translated.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-! ## Embedding in HTML -/

/-- "HTML script element ... N3 can be easily embedded in script with the type attribute set to
text/n3." -/
def n3ScriptType : String := "text/n3"

/-- A data block: the `type` attribute of the `script` element says its content is N3. -/
def IsN3DataBlock (typeAttr : String) : Bool := typeAttr == n3ScriptType

/-- The five character references of the list "Such content may be escaped as indicated below",
with the code point the document gives for each (the apostrophe as printed: U+0027). -/
def htmlEntity : String → Option Nat
  | "amp" => some 0x26
  | "lt" => some 0x3C
  | "gt" => some 0x3E
  | "quot" => some 0x22
  | "apos" => some 0x27
  | _ => none

/-- Decoding of the five references (`&name;`) in a block. -/
def htmlUnescape : Text → Text
  | 0x26 :: 0x61 :: 0x6D :: 0x70 :: 0x3B :: r => 0x26 :: htmlUnescape r
  | 0x26 :: 0x6C :: 0x74 :: 0x3B :: r => 0x3C :: htmlUnescape r
  | 0x26 :: 0x67 :: 0x74 :: 0x3B :: r => 0x3E :: htmlUnescape r
  | 0x26 :: 0x71 :: 0x75 :: 0x6F :: 0x74 :: 0x3B :: r => 0x22 :: htmlUnescape r
  | 0x26 :: 0x61 :: 0x70 :: 0x6F :: 0x73 :: 0x3B :: r => 0x27 :: htmlUnescape r
  | c :: r => c :: htmlUnescape r
  | [] => []

/-- "If the character sequence ]]> occurs in the document it must be escaped using strings
escapes (]T>)": the escape sequence exactly as printed. -/
def cdataEscapeAsPrinted : Text := cps! "\\u005d\\u0054\\u003e"

/-- The escape with the code point of the second `]` (U+005D) in place of U+0054. -/
def cdataEscapeCorrected : Text := cps! "\\u005d\\u005d\\u003e"

/-- Replacement of every occurrence of `]]>` by the given escape. -/
def cdataEscapeWith (esc : Text) : Text → Text
  | 0x5D :: 0x5D :: 0x3E :: r => esc ++ cdataEscapeWith esc r
  | c :: r => c :: cdataEscapeWith esc r
  | [] => []

/-- Whether `]]>` occurs in a text. -/
def hasCdataEnd : Text → Bool
  | 0x5D :: 0x5D :: 0x3E :: _ => true
  | _ :: r => hasCdataEnd r
  | [] => false

/-- The five references decode to the code points of the list. -/
theorem html_entities_values :
    (["amp", "lt", "gt", "quot", "apos"].map htmlEntity) =
      [some 0x26, some 0x3C, some 0x3E, some 0x22, some 0x27] := by decide +kernel

theorem html_unescape_example :
    htmlUnescape (cps! "&lt;a&gt; &amp; &quot;x&quot;&apos;") = cps! "<a> & \"x\"'" := by
  decide +kernel

/-- The escaped block has no `]]>`, so the CDATA section is not closed early. -/
theorem cdata_escape_removes_end :
    hasCdataEnd (cdataEscapeWith cdataEscapeAsPrinted (cps! "a ]]> b")) = false := by
  decide +kernel

/-- The printed escape sequence, decoded with the string escapes of the grammar (UCHAR), is
`]T>` and not `]]>`: U+0054 is `T`, while the second `]` is U+005D (Observation 19). -/
theorem cdata_printed_escape_decodes_to_T :
    unescapeString cdataEscapeAsPrinted = cps! "]T>" ∧
    unescapeString cdataEscapeAsPrinted ≠ cps! "]]>" := by decide +kernel

/-- With U+005D in the second position the escape decodes to `]]>`. -/
theorem cdata_corrected_escape_decodes :
    unescapeString cdataEscapeCorrected = cps! "]]>" := by decide +kernel

/-- The apostrophe row of the list prints the character U+02BC (modifier letter apostrophe)
next to the code point U+0027 (Observation 19). -/
theorem apostrophe_glyph_differs : 'ʼ'.toNat = 0x2BC ∧ 'ʼ'.toNat ≠ 0x27 := by decide +kernel

/-! ## The media type registration -/

/-- The registration data of the Language report's last appendix. -/
structure MediaTypeRegistration where
  typeName : String
  subtype : String
  /-- "charset — this parameter is required when transferring non-ASCII data. If present, the
  value of charset is always UTF-8." -/
  charset : String
  fileExtension : String
  macFileType : String
  intendedUsage : String
  restrictions : String
  changeController : String

def n3Registration : MediaTypeRegistration :=
  { typeName := "text", subtype := "n3", charset := "UTF-8", fileExtension := ".n3",
    macFileType := "TEXT", intendedUsage := "Common", restrictions := "None",
    changeController := "W3C" }

/-- The media type `text/n3`. -/
def MediaTypeRegistration.name (m : MediaTypeRegistration) : String := m.typeName ++ "/" ++ m.subtype

/-- "If present, the value of charset is always UTF-8" (compared case-insensitively, as media
type parameter values for `charset` are). -/
def charsetValid (value : String) : Bool := value.toLower == "utf-8"

/-- "required when transferring non-ASCII data": a transfer is well-formed when its payload is
ASCII or its `charset` parameter is present and valid. -/
def transferWellFormed (payloadAscii : Bool) (charset : Option String) : Bool :=
  match charset with
  | some v => charsetValid v
  | none => payloadAscii

theorem registration_name : n3Registration.name = "text/n3" := by decide +kernel

theorem charset_checks :
    charsetValid "UTF-8" = true ∧ charsetValid "utf-8" = true ∧ charsetValid "ISO-8859-1" = false ∧
    transferWellFormed false none = false ∧ transferWellFormed false (some "UTF-8") = true ∧
    transferWellFormed true none = true := by decide +kernel

end Owl2Verify.SemWeb.Full.N3
