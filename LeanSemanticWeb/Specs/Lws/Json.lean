/-!
  LeanSemanticWeb.Specs.Lws.Json

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026) and its three
  authentication suites: the shared base of the translation.

  * A local JSON value model (`Json`), with the accessors the document's data models need
    ("the X property is REQUIRED", "its value MUST be a string or a set of strings").
  * The syntax of URIs is delegated by the document to RFC 3986: it is a parameter
    (`UriSyntax`); a small stand-in used only by the examples is `toyUri`.
  * RFC 3339 date-time (9.2.2 `published`): a character-level check of the `date-time`
    production of RFC 3339 Section 5.6 (`isRfc3339`); calendar day-of-month limits are not
    checked (simplified, see the coverage file).

  Modelling notes.
  * JSON numbers are integers: every number the document uses (sizes, `totalItems`, `iat`,
    `exp`) is an integer.
  * A JSON object is a list of key/value pairs; when a key is repeated the first pair is used
    (RFC 8259 leaves duplicate names open; the document never repeats a key).
  * "A set of strings" is a JSON array of strings (JSON-LD reading); order and repetition are
    not observed by any check.
  * No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.Lws

/-- A JSON value (RFC 8259), numbers restricted to integers. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

/-! ## String helpers (on character lists, so that the kernel can evaluate them) -/

/-- Is `p` a prefix of `s`? -/
def hasPrefix (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- Is `p` a suffix of `s`? -/
def hasSuffix (p s : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse

/-- Character-list equality of strings (kernel-friendly `==`). -/
def strEq (a b : String) : Bool := a.toList == b.toList

/-- Membership of a string in a list, by `strEq`. -/
def strIn (a : String) : List String → Bool
  | [] => false
  | b :: bs => strEq a b || strIn a bs

/-! ## Structural equality of JSON values -/

mutual
/-- Structural equality of JSON values (object member order is significant here; used only to
compare values the reference server itself produced). -/
def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => strEq a b
  | .arr xs, .arr ys => Json.beqList xs ys
  | .obj xs, .obj ys => Json.beqObj xs ys
  | _, _ => false
/-- Pointwise equality of two lists of values. -/
def Json.beqList : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => Json.beq x y && Json.beqList xs ys
  | _, _ => false
/-- Pointwise equality of two lists of members. -/
def Json.beqObj : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => strEq k l && Json.beq x y && Json.beqObj xs ys
  | _, _ => false
end

/-! ## Accessors -/

/-- The value of member `k` of an object (first occurrence), if any. -/
def Json.get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => strEq p.1 k)).map (·.2)
  | _, _ => none

/-- Does the object have member `k`? -/
def Json.has (j : Json) (k : String) : Bool := (j.get? k).isSome

/-- Is the value a JSON object? -/
def Json.isObj : Json → Bool
  | .obj _ => true
  | _ => false

/-- The string, if the value is a string. -/
def Json.asStr? : Json → Option String
  | .str s => some s
  | _ => none

/-- The integer, if the value is a number. -/
def Json.asInt? : Json → Option Int
  | .num n => some n
  | _ => none

/-- The array elements, if the value is an array. -/
def Json.asArr? : Json → Option (List Json)
  | .arr xs => some xs
  | _ => none

/-- Is the value a string? -/
def Json.isStr (j : Json) : Bool := j.asStr?.isSome

/-- Is the value an array all of whose elements are strings ("a set of strings")? -/
def Json.isStrSet : Json → Bool
  | .arr xs => xs.all Json.isStr
  | _ => false

/-- "a string or a set of strings" (5.1.1 `type` of capabilities and services). -/
def Json.isStrOrStrSet (j : Json) : Bool := j.isStr || j.isStrSet

/-- The strings of a value that is a string or a set of strings (others are ignored). -/
def Json.strs : Json → List String
  | .str s => [s]
  | .arr xs => xs.filterMap Json.asStr?
  | _ => []

/-- "a string that equals `t` or a set of strings that contains an item equal to `t`"
(5.1.1 `type`; case-sensitive comparison). -/
def Json.typeIs (j : Json) (t : String) : Bool :=
  match j with
  | .str s => strEq s t
  | .arr xs => xs.any (fun x => match x with | .str s => strEq s t | _ => false)
  | _ => false

/-- The value of member `k` read as a string, if it is one. -/
def Json.getStr? (j : Json) (k : String) : Option String := (j.get? k).bind Json.asStr?

/-- The elements of member `k` when it is an array (empty otherwise). -/
def Json.getArr (j : Json) (k : String) : List Json :=
  match j.get? k with
  | some (.arr xs) => xs
  | _ => []

/-- Replace (or add, at the end) member `k` of an object. -/
def Json.set : Json → String → Json → Json
  | .obj kvs, k, v =>
    if kvs.any (fun p => strEq p.1 k) then
      .obj (kvs.map (fun p => if strEq p.1 k then (p.1, v) else p))
    else .obj (kvs ++ [(k, v)])
  | j, _, _ => j

/-! ## URIs (RFC 3986): a parameter -/

/-- The URI syntax of RFC 3986, which the document uses but does not define ("its value MUST be
a URI").  `isUri` recognises absolute URIs; `isUriRef` recognises URI references (relative
references included), as used by the compacted JSON-LD examples of 7.1.4 (`"id":
"/alice/notes/"`).  `resolve base ref` is reference resolution (RFC 3986 Section 5). -/
structure UriSyntax where
  isUri : String → Bool
  isUriRef : String → Bool
  resolve : String → String → String

/-- A crude stand-in for RFC 3986, used only by the examples: absolute URIs are those starting
with `https://`, `http://`, `urn:` or `did:`; references are absolute URIs or start with `/`;
a reference starting with `/` is resolved against the origin `https://storage.example` (the
host of every example), and a reference without `/` or scheme is resolved by appending it to
the base. -/
def toyUri : UriSyntax where
  isUri s := hasPrefix "https://" s || hasPrefix "http://" s || hasPrefix "urn:" s ||
    hasPrefix "did:" s
  isUriRef s := hasPrefix "https://" s || hasPrefix "http://" s || hasPrefix "urn:" s ||
    hasPrefix "did:" s || hasPrefix "/" s
  resolve base r :=
    if hasPrefix "https://" r || hasPrefix "http://" r || hasPrefix "urn:" r then r
    else if hasPrefix "/" r then "https://storage.example" ++ r
    else base ++ r

/-! ## RFC 3339 date-time (Section 5.6), used by 9.2.2 `published` -/

/-- Is the character an ASCII digit? -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The value of a two-digit field. -/
def twoDigits (a b : Char) : Nat := (a.toNat - 48) * 10 + (b.toNat - 48)

/-- `time-secfrac = "." 1*DIGIT` followed by `time-offset = "Z" / time-numoffset`,
`time-numoffset = ("+" / "-") time-hour ":" time-minute`. -/
def rfc3339Tail : List Char → Bool
  | ['Z'] => true
  | ['z'] => true
  | [s, h1, h2, ':', m1, m2] =>
    (s == '+' || s == '-') && isDigitC h1 && isDigitC h2 && isDigitC m1 && isDigitC m2 &&
      twoDigits h1 h2 ≤ 23 && twoDigits m1 m2 ≤ 59
  | _ => false

/-- The fraction part: `"." 1*DIGIT` then the offset. -/
def rfc3339Frac : List Char → Bool
  | '.' :: d :: rest =>
    isDigitC d && (let r := rest.dropWhile isDigitC; rfc3339Tail r)
  | cs => rfc3339Tail cs

/-- RFC 3339 `date-time = full-date "T" full-time` with `full-date = date-fullyear "-"
date-month "-" date-mday` and `partial-time = time-hour ":" time-minute ":" time-second
[time-secfrac]`; field ranges month 01-12, mday 01-31, hour 00-23, minute 00-59, second 00-60.
("T" and "Z" may be lower case, RFC 3339 Section 5.6 NOTE.)  The month-dependent limit on
`date-mday` (Section 5.7) is not checked. -/
def isRfc3339 (s : String) : Bool :=
  match s.toList with
  | y1 :: y2 :: y3 :: y4 :: '-' :: mo1 :: mo2 :: '-' :: d1 :: d2 :: t ::
      h1 :: h2 :: ':' :: mi1 :: mi2 :: ':' :: s1 :: s2 :: rest =>
    [y1, y2, y3, y4, mo1, mo2, d1, d2, h1, h2, mi1, mi2, s1, s2].all isDigitC &&
      (t == 'T' || t == 't') &&
      1 ≤ twoDigits mo1 mo2 && twoDigits mo1 mo2 ≤ 12 &&
      1 ≤ twoDigits d1 d2 && twoDigits d1 d2 ≤ 31 &&
      twoDigits h1 h2 ≤ 23 && twoDigits mi1 mi2 ≤ 59 && twoDigits s1 s2 ≤ 60 &&
      rfc3339Frac rest
  | _ => false

theorem rfc3339_ex5 : isRfc3339 "2026-03-26T10:30:00Z" = true := by decide
theorem rfc3339_offset : isRfc3339 "2026-03-26T10:30:00.25+05:30" = true := by decide
theorem rfc3339_bad_month : isRfc3339 "2026-13-26T10:30:00Z" = false := by decide
theorem rfc3339_no_offset : isRfc3339 "2026-03-26T10:30:00" = false := by decide

end LeanSemanticWeb.Specs.Lws
