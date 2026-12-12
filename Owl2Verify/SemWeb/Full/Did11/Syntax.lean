/-!
# DID v1.1, Section 3: the DID and DID URL syntax

Decentralized Identifiers (DIDs) v1.1, W3C Candidate Recommendation Snapshot, 5 March 2026,
Section 3 ("Identifier").  The ABNF of 3.1 and 3.2, with the RFC 3986 rules it imports
(`pct-encoded`, `unreserved`, `sub-delims`, `pchar`, `segment`, `path-abempty`, `query`,
`fragment`) and the RFC 5234 core rules (`ALPHA`, `DIGIT`, `HEXDIG`), is stated twice:

* literally, as `Prop`-valued grammar relations on character lists (`Star` is ABNF `*rule`,
  `Plus` is `1*rule`, an alternative is a disjunction, a concatenation an `++`);
* as executable recognisers (`isDidL`, `isDidUrlL`, ...).

The two are proved to agree in `Did11/SyntaxProofs.lean`.  This file is written from the
DID 1.1 text alone; it does not import the DID 1.0 module.
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-! ## RFC 5234 core rules and RFC 3986 character classes -/

/-- RFC 5234 `ALPHA = %x41-5A / %x61-7A`. -/
def isALPHA (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- RFC 5234 `DIGIT = %x30-39`. -/
def isDIGIT (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- RFC 5234 `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`; ABNF quoted strings are
case-insensitive (RFC 5234 2.3), so `a`..`f` match as well. -/
def isHEXDIG (c : Char) : Bool := isDIGIT c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

/-- 3.1 `method-char = %x61-7A / DIGIT`. -/
def isMethodChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || isDIGIT c

/-- 3.1 `idchar = ALPHA / DIGIT / "." / "-" / "_" / pct-encoded`: the one-character
alternatives. -/
def idPlain (c : Char) : Bool := isALPHA c || isDIGIT c || c == '.' || c == '-' || c == '_'

/-- RFC 3986 2.3 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Char) : Bool :=
  isALPHA c || isDIGIT c || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3986 2.2 `sub-delims`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
  c == '+' || c == ',' || c == ';' || c == '='

/-- RFC 3986 3.3 `pchar = unreserved / pct-encoded / sub-delims / ":" / "@"`: the
one-character alternatives. -/
def pcharPlain (c : Char) : Bool := isUnreserved c || isSubDelim c || c == ':' || c == '@'

/-- One-character alternatives of `pchar / "/" / "?"` (RFC 3986 3.4 `query`, 3.5
`fragment`). -/
def qfPlain (c : Char) : Bool := pcharPlain c || c == '/' || c == '?'

/-- One-character alternatives of `pchar / "/"` (characters of a `path-abempty`). -/
def pathPlain (c : Char) : Bool := pcharPlain c || c == '/'

/-- One-character alternatives of `idchar / ":"` (characters of a `method-specific-id`). -/
def msidPlain (c : Char) : Bool := idPlain c || c == ':'

/-! ## ABNF operators as relations (RFC 5234 3.2, 3.6) -/

/-- ABNF `*rule`. -/
inductive Star (P : List Char → Prop) : List Char → Prop
  | nil : Star P []
  | cons {a b : List Char} : P a → Star P b → Star P (a ++ b)

/-- ABNF `1*rule`. -/
def Plus (P : List Char → Prop) (l : List Char) : Prop :=
  ∃ a b, P a ∧ Star P b ∧ l = a ++ b

/-- A one-character alternative `p`, or RFC 3986 2.1 `pct-encoded = "%" HEXDIG HEXDIG`. -/
inductive Tok (p : Char → Bool) : List Char → Prop
  | ch {c : Char} : p c = true → Tok p [c]
  | pct {h1 h2 : Char} : isHEXDIG h1 = true → isHEXDIG h2 = true → Tok p ['%', h1, h2]

/-! ## 3.1 DID Syntax, literally -/

/-- 3.1 `method-name = 1*method-char`. -/
def MethodName (l : List Char) : Prop := Plus (fun s => ∃ c, s = [c] ∧ isMethodChar c = true) l

/-- 3.1 `idchar = ALPHA / DIGIT / "." / "-" / "_" / pct-encoded`. -/
def Idchar (s : List Char) : Prop := Tok idPlain s

/-- The repeated group `*idchar ":"` of `method-specific-id`. -/
def MsidSeg (s : List Char) : Prop := ∃ x, Star Idchar x ∧ s = x ++ [':']

/-- 3.1 `method-specific-id = *( *idchar ":" ) 1*idchar`. -/
def Msid (l : List Char) : Prop := ∃ a b, l = a ++ b ∧ Star MsidSeg a ∧ Plus Idchar b

/-- 3.1 `did = "did:" method-name ":" method-specific-id`.  "All DIDs MUST conform to the DID
Syntax ABNF Rules." -/
def Did (l : List Char) : Prop :=
  ∃ m i, l = ['d', 'i', 'd', ':'] ++ m ++ ':' :: i ∧ MethodName m ∧ Msid i

/-! ## 3.2 DID URL Syntax, literally -/

/-- RFC 3986 3.3 `pchar`. -/
def Pchar (s : List Char) : Prop := Tok pcharPlain s

/-- RFC 3986 3.3 `segment = *pchar`. -/
def Segment (s : List Char) : Prop := Star Pchar s

/-- RFC 3986 3.3 `path-abempty = *( "/" segment )`. -/
def PathAbempty (l : List Char) : Prop := Star (fun s => ∃ x, Segment x ∧ s = '/' :: x) l

/-- The alternatives `pchar / "/" / "?"` of RFC 3986 3.4 and 3.5. -/
def QF (s : List Char) : Prop := Pchar s ∨ s = ['/'] ∨ s = ['?']

/-- RFC 3986 3.4 `query = *( pchar / "/" / "?" )`. -/
def Query (l : List Char) : Prop := Star QF l

/-- RFC 3986 3.5 `fragment = *( pchar / "/" / "?" )`. -/
def Fragment (l : List Char) : Prop := Star QF l

/-- 3.2 `did-url = did path-abempty [ "?" query ] [ "#" fragment ]`.  "All DID URLs MUST
conform to the DID URL Syntax ABNF Rules." -/
def DidUrl (l : List Char) : Prop :=
  ∃ d p q f, l = d ++ p ++ q ++ f ∧ Did d ∧ PathAbempty p ∧
    (q = [] ∨ ∃ q', q = '?' :: q' ∧ Query q') ∧ (f = [] ∨ ∃ f', f = '#' :: f' ∧ Fragment f')

/-! ## Executable recognisers -/

/-- Recogniser of `*( p / pct-encoded )` (correct when `p '%' = false`). -/
def starTok (p : Char → Bool) : List Char → Bool
  | [] => true
  | c :: r =>
    if c = '%' then
      match r with
      | h1 :: h2 :: r' => isHEXDIG h1 && isHEXDIG h2 && starTok p r'
      | _ => false
    else p c && starTok p r

/-- The last character exists and is not a colon. -/
def lastNotColon (l : List Char) : Bool :=
  match l.getLast? with
  | some c => c != ':'
  | none => false

/-- Recogniser of `method-specific-id`: a nonempty run of `idchar` and `:` not ending in `:`. -/
def msidB (l : List Char) : Bool := starTok msidPlain l && lastNotColon l

/-- Recogniser of `method-name`. -/
def methodNameB (l : List Char) : Bool := !l.isEmpty && l.all isMethodChar

/-- Split before the first character satisfying `q` (equal to `List.span (!q ·)`). -/
def splitFirst (q : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r => if q c then ([], c :: r) else
      let (a, b) := splitFirst q r
      (c :: a, b)

/-- Recogniser of `did`. -/
def isDidL : List Char → Bool
  | 'd' :: 'i' :: 'd' :: ':' :: rest =>
    match splitFirst (· == ':') rest with
    | (m, ':' :: i) => methodNameB m && msidB i
    | _ => false
  | _ => false

/-- Recogniser of `path-abempty`: empty, or starting with `/` over `pchar / "/"`. -/
def pathAbemptyB : List Char → Bool
  | [] => true
  | c :: r => c == '/' && starTok pathPlain (c :: r)

/-- Recogniser of `query` / `fragment`. -/
def qfB (l : List Char) : Bool := starTok qfPlain l

/-- The delimiters that end the DID part of a DID URL. -/
def isPathStart (c : Char) : Bool := c == '/' || c == '?' || c == '#'

/-- The delimiters that end the path. -/
def isQueryStart (c : Char) : Bool := c == '?' || c == '#'

/-- Recogniser of the optional `[ "#" fragment ]`. -/
def fragPartB : List Char → Bool
  | [] => true
  | c :: f => c == '#' && qfB f

/-- Recogniser of `[ "?" query ] [ "#" fragment ]`. -/
def qfPartB : List Char → Bool
  | [] => true
  | c :: r =>
    if c = '?' then
      let (q, r3) := splitFirst (· == '#') r
      qfB q && fragPartB r3
    else c == '#' && qfB r

/-- Recogniser of `did-url`. -/
def isDidUrlL (l : List Char) : Bool :=
  let (d, r1) := splitFirst isPathStart l
  let (p, r2) := splitFirst isQueryStart r1
  isDidL d && pathAbemptyB p && qfPartB r2

/-- String forms. -/
def isDid (s : String) : Bool := isDidL s.toList
def isDidUrl (s : String) : Bool := isDidUrlL s.toList

/-! ## Components (Section 2 terminology: DID path, DID query, DID fragment) -/

/-- The parts of a DID URL: method name, method-specific id, DID path (with its leading
`/`, possibly empty), DID query and DID fragment (without the delimiter). -/
structure DidUrlParts where
  methodName : List Char
  msid : List Char
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- Split a DID URL into its components (`none` if it is not a DID URL). -/
def didUrlParts? (s : String) : Option DidUrlParts :=
  let l := s.toList
  if isDidUrlL l then
    let (d, r1) := splitFirst isPathStart l
    let (p, r2) := splitFirst isQueryStart r1
    let (m, i) := splitFirst (· == ':') (d.drop 4)
    let (q, f) : Option (List Char) × Option (List Char) :=
      match r2 with
      | '?' :: r =>
        let (q, r3) := splitFirst (· == '#') r
        (some q, match r3 with | _ :: f => some f | [] => none)
      | _ :: f => (none, some f)
      | [] => (none, none)
    some { methodName := m, msid := i.drop 1, path := p, query := q, fragment := f }
  else none

/-- The DID contained in a DID URL (the part before the path). -/
def didOf (s : String) : String := String.ofList (splitFirst isPathStart s.toList).1

/-- 3.2 note: "the semicolon (;) character can be used according to the rules of the DID URL
syntax" but "developers ought to refrain from using it" (reserved for future use). -/
def usesSemicolon (s : String) : Bool := s.toList.contains ';'

end Owl2Verify.SemWeb.Full.Did11
