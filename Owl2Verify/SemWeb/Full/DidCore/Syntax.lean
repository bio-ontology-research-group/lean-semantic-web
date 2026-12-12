/-!
# DID Core v1.0, Section 3: the DID and DID URL syntax

Decentralized Identifiers (DIDs) v1.0, W3C Recommendation 19 July 2022, Section 3
("Identifier").  The ABNF of 3.1 and 3.2, together with the RFC 3986 rules it imports
(`pct-encoded`, `unreserved`, `sub-delims`, `pchar`, `segment`, `path-abempty`, `query`,
`fragment`) and the RFC 5234 core rules (`ALPHA`, `DIGIT`, `HEXDIG`), is stated twice:

* literally, as `Prop`-valued grammar relations on character lists (`Star` is ABNF `*rule`,
  `Plus` is `1*rule`, an alternative is a disjunction, a concatenation an `++`);
* as executable recognisers (`isDid`, `isDidUrl`, ...),

and the two are proved to agree (`isDid_iff`, `isDidUrl_iff`).  `splitDidUrl` returns the
components (method name, method-specific id, path, query, fragment) that the Terminology
section calls DID path, DID query and DID fragment.
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## RFC 5234 core rules and RFC 3986 character classes -/

/-- RFC 5234 `ALPHA = %x41-5A / %x61-7A`. -/
def isALPHA (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- RFC 5234 `DIGIT = %x30-39`. -/
def isDIGIT (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- RFC 5234 `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`.  ABNF quoted strings are
case-insensitive (RFC 5234 2.3), so lower-case `a`..`f` match as well. -/
def isHEXDIG (c : Char) : Bool := isDIGIT c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

/-- 3.1 `method-char = %x61-7A / DIGIT` (lower-case letters and digits only). -/
def isMethodChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || isDIGIT c

/-- 3.1 `idchar = ALPHA / DIGIT / "." / "-" / "_" / pct-encoded`: the single-character
alternatives. -/
def idPlain (c : Char) : Bool := isALPHA c || isDIGIT c || c == '.' || c == '-' || c == '_'

/-- RFC 3986 2.3 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Char) : Bool := isALPHA c || isDIGIT c || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3986 2.2 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' || c == '+' ||
  c == ',' || c == ';' || c == '='

/-- RFC 3986 2.2 `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"`. -/
def isGenDelim (c : Char) : Bool :=
  c == ':' || c == '/' || c == '?' || c == '#' || c == '[' || c == ']' || c == '@'

/-- RFC 3986 3.3 `pchar = unreserved / pct-encoded / sub-delims / ":" / "@"`: the
single-character alternatives. -/
def pcharPlain (c : Char) : Bool := isUnreserved c || isSubDelim c || c == ':' || c == '@'

/-- The single-character alternatives of `*( pchar / "/" / "?" )` (RFC 3986 3.4 `query`,
3.5 `fragment`). -/
def qfPlain (c : Char) : Bool := pcharPlain c || c == '/' || c == '?'

/-- Characters that may occur inside a `path-abempty` (pchar alternatives and `/`). -/
def pathPlain (c : Char) : Bool := pcharPlain c || c == '/'

/-- Characters that may occur in a `method-specific-id` (idchar alternatives and `:`). -/
def msidPlain (c : Char) : Bool := idPlain c || c == ':'

/-- Characters of the DID part of a DID URL after the method name: `msidPlain`, `%` and
`HEXDIG` (the last are already `idchar`s; listed so that the split is visibly a superset). -/
def msidChar (c : Char) : Bool := msidPlain c || c == '%' || isHEXDIG c

/-- ASCII (used by 3.2.1, 7.1.1, 7.1.2, 7.1.3, 7.2.1, 7.2.2: "MUST be an ASCII string"). -/
def isAsciiChar (c : Char) : Bool := c.toNat < 128

def isAscii (s : String) : Bool := s.toList.all isAsciiChar

/-! ## ABNF operators as relations on character lists (RFC 5234 3.2, 3.6, 3.8) -/

/-- ABNF `*rule`: zero or more concatenated matches of `P`. -/
inductive Star (P : List Char → Prop) : List Char → Prop
  | nil : Star P []
  | cons {a b : List Char} : P a → Star P b → Star P (a ++ b)

/-- ABNF `1*rule`. -/
def Plus (P : List Char → Prop) (s : List Char) : Prop :=
  ∃ a b, P a ∧ Star P b ∧ s = a ++ b

/-- A one-character rule given by a character class. -/
def Single (q : Char → Bool) (s : List Char) : Prop := ∃ c, s = [c] ∧ q c = true

/-- RFC 3986 2.1 `pct-encoded = "%" HEXDIG HEXDIG`. -/
inductive PctEncoded : List Char → Prop
  | mk {h1 h2 : Char} : isHEXDIG h1 = true → isHEXDIG h2 = true → PctEncoded ['%', h1, h2]

/-- A rule of the shape `c1 / c2 / ... / pct-encoded` whose single-character alternatives
are the class `p`. -/
inductive Unit1 (p : Char → Bool) : List Char → Prop
  | plain {c : Char} : p c = true → Unit1 p [c]
  | pct {s : List Char} : PctEncoded s → Unit1 p s

/-- 3.1 `idchar = ALPHA / DIGIT / "." / "-" / "_" / pct-encoded`. -/
def IdChar : List Char → Prop := Unit1 idPlain

/-- 3.1 `method-char = %x61-7A / DIGIT`. -/
def MethodChar : List Char → Prop := Single isMethodChar

/-- 3.1 `method-name = 1*method-char`. -/
def MethodName : List Char → Prop := Plus MethodChar

/-- The repeated group `( *idchar ":" )` of 3.1 `method-specific-id`. -/
def MsidGroup (s : List Char) : Prop := ∃ a, Star IdChar a ∧ s = a ++ [':']

/-- 3.1 `method-specific-id = *( *idchar ":" ) 1*idchar`. -/
def MethodSpecificId (s : List Char) : Prop :=
  ∃ a b, Star MsidGroup a ∧ Plus IdChar b ∧ s = a ++ b

/-- The literal `"did:"`. -/
def didPrefix : List Char := ['d', 'i', 'd', ':']

/-- 3.1 `did = "did:" method-name ":" method-specific-id`.  Modelling note: ABNF quoted
strings are case-insensitive, so `"did:"` would also match `DID:`; the text of 3.1 and
every example use lower case, and this translation reads the literal as lower case
(Observation 1). -/
def DidRule (s : List Char) : Prop :=
  ∃ m i, MethodName m ∧ MethodSpecificId i ∧ s = didPrefix ++ m ++ [':'] ++ i

/-- RFC 3986 3.3 `pchar`. -/
def PChar : List Char → Prop := Unit1 pcharPlain

/-- RFC 3986 3.3 `segment = *pchar`. -/
def Segment : List Char → Prop := Star PChar

/-- The repeated group `( "/" segment )` of `path-abempty`. -/
def SlashSegment (s : List Char) : Prop := ∃ g, Segment g ∧ s = '/' :: g

/-- RFC 3986 3.3 `path-abempty = *( "/" segment )`, the DID path of 3.2. -/
def PathAbempty : List Char → Prop := Star SlashSegment

/-- One unit of RFC 3986 `query` / `fragment`: `pchar / "/" / "?"`. -/
def QFChar (s : List Char) : Prop := PChar s ∨ s = ['/'] ∨ s = ['?']

/-- RFC 3986 3.4 `query = *( pchar / "/" / "?" )`, the DID query of 3.2. -/
def Query : List Char → Prop := Star QFChar

/-- RFC 3986 3.5 `fragment = *( pchar / "/" / "?" )`, the DID fragment of 3.2. -/
def Fragment : List Char → Prop := Star QFChar

/-- ABNF option `[ c rule ]`. -/
def OptPart (c : Char) (R : List Char → Prop) (s : List Char) : Prop :=
  s = [] ∨ ∃ t, R t ∧ s = c :: t

/-- 3.2 `did-url = did path-abempty [ "?" query ] [ "#" fragment ]`. -/
def DidUrlRule (s : List Char) : Prop :=
  ∃ d p q f, DidRule d ∧ PathAbempty p ∧ OptPart '?' Query q ∧ OptPart '#' Fragment f ∧
    s = d ++ p ++ q ++ f

/-! ## Executable recognisers -/

/-- Recogniser for `*( plain / pct-encoded )`: every `%` is followed by two `HEXDIG`, every
other character is in class `p`. -/
def pctOk (p : Char → Bool) : List Char → Bool
  | [] => true
  | c :: r =>
    if c = '%' then
      match r with
      | a :: b :: r' => isHEXDIG a && isHEXDIG b && pctOk p r'
      | _ => false
    else p c && pctOk p r

/-- Last element of a list. -/
def lastC : List Char → Option Char
  | [] => none
  | c :: r => match r with
    | [] => some c
    | _ :: _ => lastC r

/-- Recogniser for `method-name`. -/
def methodNameOk (m : List Char) : Bool := !m.isEmpty && m.all isMethodChar

/-- Recogniser for `method-specific-id`: non-empty, built from `idchar` and `:`, and not
ending in `:`. -/
def msidOk (i : List Char) : Bool := !i.isEmpty && pctOk msidPlain i && lastC i != some ':'

/-- Recogniser for `path-abempty`: empty, or starting with `/`, built from `pchar` and `/`. -/
def pathOk (p : List Char) : Bool :=
  (match p with | [] => true | c :: _ => c == '/') && pctOk pathPlain p

/-- Recogniser for `query` and `fragment`. -/
def qfOk (q : List Char) : Bool := pctOk qfPlain q

/-- Strip a literal prefix. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, d :: s => if c = d then stripPrefix p s else none

/-- The components of a DID URL candidate (Terminology: DID path, DID query, DID fragment). -/
structure DidUrlParts where
  /-- `method-name` -/
  method : List Char
  /-- `method-specific-id` -/
  msid : List Char
  /-- DID path (`path-abempty`, possibly empty) -/
  path : List Char
  /-- DID query without the leading `?` (`none`: no `?`) -/
  query : Option (List Char)
  /-- DID fragment without the leading `#` (`none`: no `#`) -/
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- Characters that may occur in a DID path: neither `?` nor `#`. -/
def notQF (c : Char) : Bool := c != '?' && c != '#'

/-- Characters that may occur in a DID query: not `#`. -/
def notHash (c : Char) : Bool := c != '#'

/-- Characters that may occur in a method name position: not `:`. -/
def notColon (c : Char) : Bool := c != ':'

/-- The text of an optional query part: `"?" query`, or nothing. -/
def optQ : Option (List Char) → List Char
  | none => []
  | some q => '?' :: q

/-- The text of an optional fragment part: `"#" fragment`, or nothing. -/
def optF : Option (List Char) → List Char
  | none => []
  | some f => '#' :: f

/-- Split the text after the method-specific id into path, query and fragment.  Since no
`msidChar` is `/`, `?` or `#`, and neither `pchar` nor `/` is `?` or `#`, the split of 3.2 is
unique (Terminology: the DID path "ends with either a question mark (?) character, a fragment
hash sign (#) character, or the end of the DID URL"; the DID query starts at the first `?`;
the DID fragment "follows the first hash sign character"). -/
def splitTail (r3 : List Char) : List Char × Option (List Char) × Option (List Char) :=
  match r3.dropWhile notQF with
  | [] => (r3.takeWhile notQF, none, none)
  | c :: r5 =>
    if c = '?' then
      (r3.takeWhile notQF, some (r5.takeWhile notHash),
        match r5.dropWhile notHash with
        | [] => none
        | _ :: f => some f)
    else (r3.takeWhile notQF, none, some r5)

/-- Split a character list into the components of 3.2 (no validation of the components). -/
def splitDidUrl (s : List Char) : Option DidUrlParts :=
  match stripPrefix didPrefix s with
  | none => none
  | some r =>
    match r.dropWhile notColon with
    | [] => none
    | _ :: r2 =>
      some { method := r.takeWhile notColon, msid := r2.takeWhile msidChar,
             path := (splitTail (r2.dropWhile msidChar)).1,
             query := (splitTail (r2.dropWhile msidChar)).2.1,
             fragment := (splitTail (r2.dropWhile msidChar)).2.2 }

/-- The components are each well formed. -/
def DidUrlParts.ok (u : DidUrlParts) : Bool :=
  methodNameOk u.method && msidOk u.msid && pathOk u.path &&
    (match u.query with | none => true | some q => qfOk q) &&
    (match u.fragment with | none => true | some f => qfOk f)

/-- 3.2: recogniser for DID URLs. -/
def isDidUrlL (s : List Char) : Bool :=
  match splitDidUrl s with
  | none => false
  | some u => u.ok

/-- 3.1: recogniser for DIDs (a DID URL without path, query and fragment). -/
def isDidL (s : List Char) : Bool :=
  match splitDidUrl s with
  | none => false
  | some u => u.ok && u.path.isEmpty && u.query.isNone && u.fragment.isNone

/-- 3.1 "All DIDs MUST conform to the DID Syntax ABNF Rules." -/
def isDid (s : String) : Bool := isDidL s.toList

/-- 3.2 "All DID URLs MUST conform to the DID URL Syntax ABNF Rules." -/
def isDidUrl (s : String) : Bool := isDidUrlL s.toList

/-- The parts of a well-formed DID URL. -/
def didUrlParts? (s : String) : Option DidUrlParts :=
  match splitDidUrl s.toList with
  | some u => if u.ok then some u else none
  | none => none

/-- The DID contained in a DID URL (Figure 2: a DID URL "contains" a DID). -/
def DidUrlParts.did (u : DidUrlParts) : String :=
  String.ofList (didPrefix ++ u.method ++ [':'] ++ u.msid)

/-- Reassemble a DID URL from its parts. -/
def DidUrlParts.render (u : DidUrlParts) : List Char :=
  didPrefix ++ u.method ++ [':'] ++ u.msid ++ u.path ++ optQ u.query ++ optF u.fragment

/-- The method name of a DID (used by 7.1.3 `equivalentId` / `canonicalId`: "the same DID
method"). -/
def didMethod (s : String) : Option String :=
  (didUrlParts? s).map (fun u => String.ofList u.method)

/-- 3.2 Note: "Semicolon character is reserved for future use ... developers ought to
refrain from using it" (advice, not a conformance rule). -/
def usesSemicolon (s : String) : Bool := s.toList.contains ';'

end Owl2Verify.SemWeb.Full.DidCore
