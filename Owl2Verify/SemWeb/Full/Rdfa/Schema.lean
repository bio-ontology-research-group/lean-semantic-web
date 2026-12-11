/-
RDFa Core 1.1, Appendix A.1 and A.2: the informative XML Schema and DTD definitions of the CURIE
datatypes, translated.

A.1 defines each datatype by an `xs:pattern` (an XML Schema regular expression), a `minLength`
facet, a base type, a list or a union. To translate it literally, this file contains a reader for
the XML Schema regular expression syntax that A.1 uses (branches, groups, `? * +`, `.`, character
classes with ranges, negation, subtraction `[a-[b]]`, and the escapes `\i`, `\c`, `\s`, `\S`,
`\d`, `\n`, `\r`, `\t` and the single-character escapes). The reader turns a pattern into the
recognisers of `Rfc3987.lean`; the patterns are then pasted from the schema as written. The
Unicode category escapes `\p{..}` and counted quantifiers `{n,m}` are not needed by A.1 and not
supported.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Rfc3987
import Owl2Verify.SemWeb.Full.Rdfa.Context

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## XML Schema regular expressions -/

/-- Membership test of a single-character escape (`\i` and `\c` use the host's name classes). -/
def escClass (h : Host) (e : Char) : Option (Char → Bool) :=
  match e with
  | 'i' => some h.nameStartChar
  | 'I' => some (fun c => !h.nameStartChar c)
  | 'c' => some h.nameChar
  | 'C' => some (fun c => !h.nameChar c)
  | 's' => some isWS
  | 'S' => some (fun c => !isWS c)
  | 'd' => some (fun c => inRange c 0x30 0x39)
  | 'D' => some (fun c => !inRange c 0x30 0x39)
  | 'n' => some (· == '\n')
  | 'r' => some (· == '\r')
  | 't' => some (· == '\t')
  | _ => if "\\|.-^?*+{}()[]".toList.contains e then some (· == e) else none

/-- Items of a character class, up to `]` or the start of a subtraction `-[`. Returns the
membership of the positive group and the rest. -/
def parseClassItems (h : Host) : Nat → List Char → Option ((Char → Bool) × List Char)
  | 0, _ => none
  | n + 1, l =>
    match l with
    | ']' :: _ => some ((fun _ => false), l)
    | '-' :: '[' :: _ => some ((fun _ => false), l)
    | '\\' :: e :: r =>
      match escClass h e with
      | some f =>
        match parseClassItems h n r with
        | some (g, rest) => some ((fun c => f c || g c), rest)
        | none => none
      | none => none
    | a :: '-' :: b :: r =>
      if b != ']' && b != '[' && !(a == '\\') then
        match parseClassItems h n r with
        | some (g, rest) => some ((fun c => (inRange c a.toNat b.toNat) || g c), rest)
        | none => none
      else
        match parseClassItems h n ('-' :: b :: r) with
        | some (g, rest) => some ((fun c => c == a || g c), rest)
        | none => none
    | a :: r =>
      match parseClassItems h n r with
      | some (g, rest) => some ((fun c => c == a || g c), rest)
      | none => none
    | [] => none

/-- A character class after the opening `[`: `^`? items (`-` `[` class `]`)? `]`. -/
def parseClass (h : Host) : Nat → List Char → Option ((Char → Bool) × List Char)
  | 0, _ => none
  | n + 1, l =>
    let (neg, l1) := match l with | '^' :: r => (true, r) | r => (false, r)
    match parseClassItems h (l1.length + 1) l1 with
    | none => none
    | some (pos, l2) =>
      let pos' := fun c => if neg then !pos c else pos c
      match l2 with
      | ']' :: r => some (pos', r)
      | '-' :: '[' :: r =>
        match parseClass h n r with
        | some (sub, ']' :: r2) => some ((fun c => pos' c && !sub c), r2)
        | _ => none
      | _ => none

mutual
/-- `regExp ::= branch ( '|' branch )*`. -/
def parseAlt (h : Host) : Nat → List Char → Option (Rec × List Char)
  | 0, _ => none
  | n + 1, l =>
    match parseBranch h n l with
    | none => none
    | some (a, '|' :: r) =>
      match parseAlt h n r with
      | some (b, rest) => some (rAlt a b, rest)
      | none => none
    | some res => some res

/-- `branch ::= piece*`, up to `)`, `|` or the end. -/
def parseBranch (h : Host) : Nat → List Char → Option (Rec × List Char)
  | 0, _ => none
  | n + 1, l =>
    match l with
    | [] => some (rEps, [])
    | ')' :: _ => some (rEps, l)
    | '|' :: _ => some (rEps, l)
    | _ =>
      match parsePiece h n l with
      | none => none
      | some (p, r) =>
        match parseBranch h n r with
        | some (q, rest) => some (rSeq p q, rest)
        | none => none

/-- `piece ::= atom ( '?' | '*' | '+' )?`. -/
def parsePiece (h : Host) : Nat → List Char → Option (Rec × List Char)
  | 0, _ => none
  | n + 1, l =>
    match parseAtom h n l with
    | none => none
    | some (a, '?' :: r) => some (rOpt a, r)
    | some (a, '*' :: r) => some (rMany a, r)
    | some (a, '+' :: r) => some (rMany1 a, r)
    | some res => some res

/-- `atom ::= '(' regExp ')' | '[' class ']' | '.' | '\' escape | char`. -/
def parseAtom (h : Host) : Nat → List Char → Option (Rec × List Char)
  | 0, _ => none
  | n + 1, l =>
    match l with
    | '(' :: r =>
      match parseAlt h n r with
      | some (a, ')' :: rest) => some (a, rest)
      | _ => none
    | '[' :: r =>
      match parseClass h (r.length + 1) r with
      | some (f, rest) => some (rChr f, rest)
      | none => none
    | '.' :: r => some (rChr (fun c => c != '\n' && c != '\r'), r)
    | '\\' :: e :: r =>
      match escClass h e with
      | some f => some (rChr f, r)
      | none => none
    | c :: r => some (rChr (· == c), r)
    | [] => none
end

/-- Read an XML Schema pattern into a recogniser. -/
def parseXsdPattern (h : Host) (pat : Str) : Option Rec :=
  match parseAlt h (pat.length * 2 + 4) pat with
  | some (r, []) => some r
  | _ => none

/-- An `xs:pattern` facet: the whole string must match. A pattern that cannot be read rejects. -/
def xsPattern (h : Host) (pat : Str) (s : Str) : Bool :=
  match parseXsdPattern h pat with
  | some r => rAll r s
  | none => false

/-! ## Appendix A.1: the schema, type by type

The pattern strings are copied from Example 133 (the `xs:pattern` values), with the XML attribute
escaping removed. -/

def patCURIE : Str := cs% "(([\\i-[:]][\\c-[:]]*)?:)?(/[^\\s/][^\\s]*|[^\\s/][^\\s]*|[^\\s]?)"
def patSafeCURIE : Str := cs% "\\[(([\\i-[:]][\\c-[:]]*)?:)?(/[^\\s/][^\\s]*|[^\\s/][^\\s]*|[^\\s]?)\\]"
def patTERM : Str := cs% "[\\i-[:]][/\\c-[:]]*"
def patAbsIRI : Str := cs% "[\\i-[:]][\\c-[:]]+:.+"

/-- `xs:list`: a white space separated list of items of the item type (the empty list is a valid
value of a list type unless `minLength` forbids it). -/
def xsList (item : Str → Bool) (s : Str) : Bool := (wsTokens s).all item

/-- `xh11d:CURIE`: pattern, `minLength 1`. -/
def xsCURIE (h : Host) (s : Str) : Bool := xsPattern h patCURIE s && 1 ≤ s.length
/-- `xh11d:CURIEs`. -/
def xsCURIEs (h : Host) : Str → Bool := xsList (xsCURIE h)
/-- `xh11d:SafeCURIE`: pattern, `minLength 3`. -/
def xsSafeCURIE (h : Host) (s : Str) : Bool := xsPattern h patSafeCURIE s && 3 ≤ s.length
/-- `xh11d:SafeCURIEs`. -/
def xsSafeCURIEs (h : Host) : Str → Bool := xsList (xsSafeCURIE h)
/-- `xh11d:TERM`: base `xs:Name`, pattern. -/
def xsTERM (h : Host) (s : Str) : Bool := h.isXmlName s && xsPattern h patTERM s
/-- `xs:anyURI` (a parameter: the lexical space of `anyURI` is defined by an RFC; default: an IRI
reference of RFC 3987). -/
def xsAnyURI (s : Str) : Bool := rfcIsIRIReference s
/-- `xh11d:CURIEorIRI`: union of `CURIE` and `xsd:anyURI`. -/
def xsCURIEorIRI (h : Host) (s : Str) : Bool := xsCURIE h s || xsAnyURI s
def xsCURIEorIRIs (h : Host) : Str → Bool := xsList (xsCURIEorIRI h)
/-- `xh11d:SafeCURIEorCURIEorIRI`: union of `SafeCURIE`, `CURIE` and `xsd:anyURI`. -/
def xsSafeCURIEorCURIEorIRI (h : Host) (s : Str) : Bool := xsSafeCURIE h s || xsCURIE h s || xsAnyURI s
def xsSafeCURIEorCURIEorIRIs (h : Host) : Str → Bool := xsList (xsSafeCURIEorCURIEorIRI h)
/-- `xh11d:AbsIRI`: base `xs:string`, pattern. -/
def xsAbsIRI (h : Host) (s : Str) : Bool := xsPattern h patAbsIRI s
/-- `xh11d:TERMorCURIEorAbsIRI`: union of `TERM`, `CURIE` and `AbsIRI`. -/
def xsTERMorCURIEorAbsIRI (h : Host) (s : Str) : Bool := xsTERM h s || xsCURIE h s || xsAbsIRI h s
/-- `xh11d:TERMorCURIEorAbsIRIs` as intended: a list of `TERMorCURIEorAbsIRI`. As printed, the
schema gives `itemType="xh11d:SafeCURIEorCURIEorAbsIRI"`, a type the schema does not define (see
Observations); with that reference unresolved the type has no valid instance in a schema
processor, which `xsTERMorCURIEorAbsIRIsAsPrinted` records. -/
def xsTERMorCURIEorAbsIRIs (h : Host) : Str → Bool := xsList (xsTERMorCURIEorAbsIRI h)
def xsTERMorCURIEorAbsIRIsAsPrinted : Option (Str → Bool) := none

/-! ## Appendix A.2: the DTD -/

/-- Example 134: every datatype entity is `"CDATA"`: the DTD accepts any character data, so no
value is rejected. -/
def dtdAccepts (_ : Str) : Bool := true

/-! ## Checks -/

/-- The recogniser agrees with the hand-coded lexical tests of Appendix A (`isCURIE`) on a sample of
non-empty strings, and the schema patterns accept and reject what the text says. The schema
differs from the text in two places (Observations 29 and 30): `minLength 1` rejects the empty
string, which the hand-coded `isCURIE` of the grammar accepts; and `TERM` is derived from `xs:Name`,
which has no `/`, so the pattern's `/` can never occur in a valid value. -/
def sampleStrings : List Str :=
  [cs% "", cs% "a", cs% "foaf:name", cs% ":x", cs% "x:", cs% ":", cs% "_:b1", cs% "http://x",
   cs% "http://example.org/a#b", cs% "a b", cs% "foaf:na me", cs% "/p", cs% "//p", cs% "9a:x", cs% "a/b",
   cs% "a:b:c", cs% "mailto:me@x.org", cs% "dbr:Albert_Einstein", cs% "ex:/a/b?c#d", cs% "ex://x"]

def agreeCURIE (h : Host) : Bool :=
  sampleStrings.all (fun s => s.isEmpty || xsCURIE h s == isCURIE h s)

def chk_schema_a1 (h : Host) : Bool :=
  -- CURIE
  xsCURIE h (cs% "dbr:Albert_Einstein") && xsCURIE h (cs% ":x") && xsCURIE h (cs% "x") && xsCURIE h (cs% "a:") &&
  !xsCURIE h (cs% "") && !xsCURIE h (cs% "a b") && xsCURIE h (cs% "_:b1") &&
  -- SafeCURIE needs brackets and minLength 3
  xsSafeCURIE h (cs% "[dbr:x]") && xsSafeCURIE h (cs% "[x]") && !xsSafeCURIE h (cs% "dbr:x") && !xsSafeCURIE h (cs% "[]") &&
  -- TERM: Name without colon, `/` allowed after the first character
  xsTERM h (cs% "license") && !xsTERM h (cs% "a/b") && xsPattern h patTERM (cs% "a/b") && !xsCURIE h (cs% "") && isCURIE h (cs% "") && !xsTERM h (cs% "a:b") && !xsTERM h (cs% "/a") && !xsTERM h (cs% "1a") &&
  -- AbsIRI
  xsAbsIRI h (cs% "http://example.org/x#y") && xsAbsIRI h (cs% "urn:isbn:0140449132") && !xsAbsIRI h (cs% "x") &&
  !xsAbsIRI h (cs% ":x") &&
  -- lists
  xsCURIEs h (cs% "a:b  c:d") && xsCURIEs h (cs% "") &&
  xsTERMorCURIEorAbsIRIs h (cs% "license foaf:name http://x/y") &&
  -- the printed schema has no usable TERMorCURIEorAbsIRIs, the DTD accepts anything
  xsTERMorCURIEorAbsIRIsAsPrinted.isNone && dtdAccepts (cs% "any text at all <>")

end Owl2Verify.SemWeb.Full.Rdfa
