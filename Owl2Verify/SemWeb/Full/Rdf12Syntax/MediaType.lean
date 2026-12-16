import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval
import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples

/-!
# Media types and content encoding of the RDF 1.2 concrete syntaxes

N-Triples 4.1 / C, N-Quads 4.1 / C, Turtle 5.1 / D, TriG 3.1 / C: the media type registrations
(`application/n-triples`, `application/n-quads`, `text/turtle`, `application/trig`), their optional
parameters `version` (values per RDF 1.2 Concepts 2.1 Version Labels "or later specifications")
and `profile` ("a non-empty list of space-separated URIs"), and the content encoding "always
UTF-8 [RFC3629]".  UTF-8 is translated from RFC 3629 section 4 (the well-formed byte sequences);
the URI test and the version labels of later specifications are arguments.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.MediaType

/-- RFC 3629 section 4, `UTF8-char`: decoding of a well-formed byte sequence to code points
(no overlong forms, no surrogates, nothing above U+10FFFF); `none` on any ill-formed sequence. -/
def utf8Decode : List Nat → Option Text
  | [] => some []
  | b0 :: r =>
    if b0 < 0x80 then (utf8Decode r).map (b0 :: ·)
    else if 0xC2 ≤ b0 ∧ b0 ≤ 0xDF then
      match r with
      | b1 :: r' =>
        if 0x80 ≤ b1 ∧ b1 ≤ 0xBF then
          (utf8Decode r').map ((((b0 - 0xC0) * 64 + (b1 - 0x80))) :: ·)
        else none
      | _ => none
    else if 0xE0 ≤ b0 ∧ b0 ≤ 0xEF then
      match r with
      | b1 :: b2 :: r' =>
        let lo1 := if b0 = 0xE0 then 0xA0 else 0x80
        let hi1 := if b0 = 0xED then 0x9F else 0xBF
        if lo1 ≤ b1 ∧ b1 ≤ hi1 ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
          (utf8Decode r').map ((((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80))) :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b0 ∧ b0 ≤ 0xF4 then
      match r with
      | b1 :: b2 :: b3 :: r' =>
        let lo1 := if b0 = 0xF0 then 0x90 else 0x80
        let hi1 := if b0 = 0xF4 then 0x8F else 0xBF
        if lo1 ≤ b1 ∧ b1 ≤ hi1 ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF then
          (utf8Decode r').map
            ((((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80))) :: ·)
        else none
      | _ => none
    else none

/-- UTF-8 encoding of a Unicode scalar value (RFC 3629 section 3). -/
def utf8EncodeChar (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

def utf8Encode (t : Text) : List Nat := t.flatMap utf8EncodeChar

/-- Examples of RFC 3629: U+0041, U+00E9, U+20AC, U+1F600 round-trip; an overlong form, a
surrogate, a value above U+10FFFF and a truncated sequence are rejected. -/
theorem utf8_examples :
    utf8Decode (utf8Encode [0x41, 0xE9, 0x20AC, 0x1F600]) = some [0x41, 0xE9, 0x20AC, 0x1F600] ∧
    utf8Encode [0x20AC] = [0xE2, 0x82, 0xAC] ∧
    utf8Decode [0xC0, 0x80] = none ∧ utf8Decode [0xED, 0xA0, 0x80] = none ∧
    utf8Decode [0xF4, 0x90, 0x80, 0x80] = none ∧ utf8Decode [0xE2, 0x82] = none := by
  decide +kernel

/-- A media type with its parameters (name, value). -/
structure MT where
  type : String
  subtype : String
  params : List (String × Text)

/-- The `version` parameter, if present. -/
def MT.version (m : MT) : Option Text := (m.params.find? (·.1 == "version")).map (·.2)
def MT.profile (m : MT) : Option Text := (m.params.find? (·.1 == "profile")).map (·.2)

/-- RDF 1.2 Concepts 2.1 Version Labels: "1.2", "1.2-basic", "1.1" "or later specifications"
(`later`, an argument). -/
def versionLabel (later : Text → Bool) (v : Text) : Bool :=
  v == cps! "1.2" || v == cps! "1.2-basic" || v == cps! "1.1" || later v

/-- "The value of a profile parameter is a non-empty list of space-separated URIs." -/
def profileOk (isUri : Text → Bool) (v : Text) : Bool :=
  let items := (v.splitOn 0x20)
  !items.isEmpty && items.all (fun u => !u.isEmpty && isUri u)

/-- The registration forms (N-Triples C, N-Quads C, Turtle D, TriG C): the given type and
subtype, no required parameters, optional parameters only `version` and `profile`. -/
def registered (typ sub : String) (later isUri : Text → Bool) (m : MT) : Bool :=
  m.type == typ && m.subtype == sub &&
  m.params.all (fun p =>
    (p.1 == "version" && versionLabel later p.2) || (p.1 == "profile" && profileOk isUri p.2))

/-- N-Triples 4.1, 4.1.1: read a document delivered as bytes under a media type.  The content is
UTF-8; the `version` parameter gives the default `curVersion`; under `text/plain` "N-Triples MUST
use the escaped form of any character outside US-ASCII". -/
def readNTriples (P : Params) (later isUri : Text → Bool) (m : MT) (bytes : List Nat) :
    Option (List Triple) := do
  let d ← utf8Decode bytes
  if registered "application" "n-triples" later isUri m then
    (NTriples.parse { P with mediaVersion := m.version } d).toOption
  else if m.type == "text" && m.subtype == "plain" then
    if NTriples.textPlainOk d then (NTriples.parse P d).toOption else none
  else none

def readNQuads (P : Params) (later isUri : Text → Bool) (m : MT) (bytes : List Nat) :
    Option (List Quad) := do
  let d ← utf8Decode bytes
  if registered "application" "n-quads" later isUri m then
    (NTriples.parseQuads { P with mediaVersion := m.version } d).toOption
  else none

def readTurtle (P : Params) (later isUri : Text → Bool) (m : MT) (bytes : List Nat) :
    Option (List Triple) := do
  let d ← utf8Decode bytes
  if registered "text" "turtle" later isUri m then
    (TurtleEval.parseTurtle { P with mediaVersion := m.version } d).toOption
  else none

def readTrig (P : Params) (later isUri : Text → Bool) (m : MT) (bytes : List Nat) :
    Option (List Quad) := do
  let d ← utf8Decode bytes
  if registered "application" "trig" later isUri m then
    (TurtleEval.parseTrig { P with mediaVersion := m.version } d).toOption
  else none

/-- Registration checks: the version and profile parameters, and a wrong subtype or parameter. -/
theorem registered_examples :
    registered "text" "turtle" (fun _ => false) (fun _ => true)
      ⟨"text", "turtle", [("version", cps! "1.2"), ("profile", cps! "a b")]⟩ = true ∧
    registered "text" "turtle" (fun _ => false) (fun _ => true)
      ⟨"text", "turtle", [("version", cps! "9.9")]⟩ = false ∧
    registered "text" "turtle" (fun _ => false) (fun _ => true)
      ⟨"text", "turtle", [("profile", [])]⟩ = false ∧
    registered "text" "turtle" (fun _ => false) (fun _ => true)
      ⟨"text", "turtle", [("charset", cps! "utf-8")]⟩ = false ∧
    registered "application" "trig" (fun _ => false) (fun _ => true)
      ⟨"text", "turtle", []⟩ = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.MediaType
