/-!
# Web Annotation Data Model and Vocabulary: base definitions

Part of the complete Lean translation of the W3C Recommendations
"Web Annotation Data Model" (https://www.w3.org/TR/annotation-model/) and
"Web Annotation Vocabulary" (https://www.w3.org/TR/annotation-vocab/), both of 23 February 2017.

This file holds the JSON value type (the serialization of the model is JSON-LD, Model 1.2), the
issue type returned by every validity check, the parameters that the documents delegate to
other specifications, and the lexical checks the model states itself (UTC `xsd:dateTime`,
`xsd:nonNegativeInteger`).

Modelling notes: JSON numbers are integers only (the model never uses another number);
JSON objects are association lists, so a repeated key is representable and is counted as a
repeated value (the cardinality clauses of the model are about counts).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- JSON values (Model 1.2: the examples are serialized as JSON-LD). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))

/-- Is `p` a prefix of `s`? (On character lists, so that the kernel can evaluate it.) -/
def hasPrefix (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- Index each element, starting at `i`. -/
def enumFrom' {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: enumFrom' (i + 1) xs

/-- One level of array flattening: a value that may be given singly or as an array. -/
def flat : Json → List Json
  | .arr xs => xs
  | j => [j]

/-- All values of key `k` of an object, arrays flattened one level, duplicates kept. -/
def Json.vals : Json → String → List Json
  | .obj kvs, k => (kvs.filter (fun p => p.1 == k)).foldr (fun p acc => flat p.2 ++ acc) []
  | _, _ => []

/-- Keys of an object. -/
def Json.keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- Does the object have the key? -/
def Json.hasKey (j : Json) (k : String) : Bool := (j.keys).contains k

/-- The string values of a key. -/
def Json.strs (j : Json) (k : String) : List String :=
  (j.vals k).filterMap (fun v => match v with | .str s => some s | _ => none)

/-- The value of the key when it is a single value that is not an array (used for `@context`). -/
def Json.raw : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-- Severity of a violated clause: the RFC 2119 level of the clause it breaks. -/
inductive Sev where
  | must    -- MUST / MUST NOT / REQUIRED
  | should  -- SHOULD / SHOULD NOT / RECOMMENDED
  deriving DecidableEq, Repr

/-- A violated clause: severity, section of the model or vocabulary, the role of the resource,
and a short code naming the clause. -/
structure Issue where
  sev : Sev
  sec : String
  who : String
  what : String
  deriving DecidableEq, Repr

/-- The MUST-level issues of a list. -/
def mustOf (is : List Issue) : List Issue := is.filter (fun i => i.sev == .must)
/-- The SHOULD-level issues of a list. -/
def shouldOf (is : List Issue) : List Issue := is.filter (fun i => i.sev == .should)

/-- Things the documents delegate to other specifications: IRI syntax (RFC 3987), media types
(RFC 6838), language tags (BCP 47) and well-formed SVG XML. They are arguments, not axioms; the
checks `Params.toy` is only a stand-in used by the examples. -/
structure Params where
  /-- RFC 3987 IRI. -/
  isIri : String → Bool
  /-- RFC 6838 media type (Model 3.2.1 `format`, SHOULD). -/
  isMediaType : String → Bool
  /-- BCP 47 language tag (Model 3.2.1 `language`, `processingLanguage`, SHOULD). -/
  isBcp47 : String → Bool
  /-- "well-formed SVG XML" (Model 4.2.7 `value`, MUST). -/
  wellFormedSvg : String → Bool

/-- A crude stand-in instance of the parameters, enough for the examples of the documents; it makes no
claim about the real grammars. -/
def Params.toy : Params where
  isIri := fun s => let cs := s.toList; !cs.isEmpty && cs.contains ':' && !cs.contains ' '
  isMediaType := fun s =>
    let cs := s.toList
    (cs.filter (· == '/')).length == 1 && cs.head? != some '/' && cs.getLast? != some '/'
      && !cs.contains ' '
  isBcp47 := fun s => let cs := s.toList; !cs.isEmpty && cs.all (fun c => c.isAlphanum || c == '-')
  wellFormedSvg := fun s => let cs := s.toList; cs.head? == some '<' && cs.getLast? == some '>'

/-! ### Lexical checks stated by the model -/

/-- Read a maximal run of decimal digits: its value, its length and the rest. -/
def takeDigits : List Char → Nat × Nat × List Char
  | [] => (0, 0, [])
  | c :: cs =>
    if c.isDigit then
      let r := takeDigits cs
      -- value of c followed by the digits of r: recompute positionally
      (((c.toNat - '0'.toNat) * 10 ^ r.2.1 + r.1), r.2.1 + 1, r.2.2)
    else (0, 0, c :: cs)

/-- Read exactly `n` digits. -/
def takeN (n : Nat) (cs : List Char) : Option (Nat × List Char) :=
  match takeDigits cs with
  | (v, k, rest) => if k == n then some (v, rest) else none

/-- Leap year of the proleptic Gregorian calendar. -/
def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Number of days of month `m` in year `y`. -/
def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- Model 3.3.1: "The datetime MUST be a xsd:dateTime with the UTC timezone expressed as "Z"".
Lexical form `YYYY-MM-DDThh:mm:ss(.s+)?Z` (year of at least four digits, optional leading
minus sign, `24:00:00` accepted for midnight as in XSD 1.1). -/
def isUtcDateTime (s : String) : Bool :=
  let cs0 := s.toList
  let cs := match cs0 with | '-' :: r => r | r => r
  match takeDigits cs with
  | (y, ny, '-' :: r1) =>
    if ny < 4 then false else
    match takeN 2 r1 with
    | some (mo, '-' :: r2) =>
      match takeN 2 r2 with
      | some (d, 'T' :: r3) =>
        match takeN 2 r3 with
        | some (h, ':' :: r4) =>
          match takeN 2 r4 with
          | some (mi, ':' :: r5) =>
            match takeN 2 r5 with
            | some (se, r6) =>
              let (fracOk, rest) : Bool × List Char := match r6 with
                | '.' :: r7 => let f := takeDigits r7; (decide (f.2.1 > 0), f.2.2)
                | r7 => (true, r7)
              let hasFrac := match r6 with | '.' :: _ => true | _ => false
              fracOk && rest == ['Z'] && 1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysIn y mo
                && mi ≤ 59 && se ≤ 59 && (h ≤ 23 || (h == 24 && mi == 0 && se == 0 && !hasFrac))
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- Lexical form of `xsd:nonNegativeInteger`: an optional `+` and one or more digits. -/
def isNonNegInteger (s : String) : Bool :=
  let cs := match s.toList with | '+' :: r => r | r => r
  !cs.isEmpty && cs.all Char.isDigit

/-- Lexical form of `xsd:integer`. -/
def isInteger (s : String) : Bool :=
  let cs := match s.toList with | '-' :: r => r | '+' :: r => r | r => r
  !cs.isEmpty && cs.all Char.isDigit

end Owl2Verify.SemWeb.Full.WebAnnotation
