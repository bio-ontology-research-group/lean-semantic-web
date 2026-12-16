import Owl2Verify.SemWeb.Full.Sparql12.Expr

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Functions

  SPARQL 1.2 Query section 17.4, the built-in functions that the text restates and that
  `Expr` leaves out: IRI/URI, BNODE, UUID, STRUUID (17.4.2.13, 17.4.2.14, 17.4.2.18, 17.4.2.19),
  langMATCHES, REGEX, REPLACE, ENCODE_FOR_URI, UCASE/LCASE with Unicode case mapping as an
  argument (17.4.3.3, 17.4.3.4, 17.4.3.11-14), the numeric functions (17.4.4), the date and time
  functions (17.4.5) and the hash functions (17.4.7).

  What the text takes from other standards is an argument (`FnOps`): IRI resolution (RFC 3986,
  RFC 3987), the XPath functions fn:matches, fn:replace, fn:abs, fn:round, fn:ceiling, fn:floor,
  the dateTime component functions, Unicode case mapping, the hash algorithms.  Errors are `none`.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## Parameters delegated to other standards -/

inductive NumFn | abs | round | ceil | floor
  deriving DecidableEq, Repr

inductive DtField | year | month | day | hours | minutes | seconds | timezone
  deriving DecidableEq, Repr

inductive HashAlg | md5 | sha1 | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

/-- Everything delegated to RFC 3986/3987, XPath and XQuery Functions and Operators 3.1, XSD,
Unicode and the hash standards. -/
structure FnOps where
  /-- RFC 3986 / RFC 3987 resolution against the base IRI of the query; `none` if the result is
  not an absolute IRI ("must result in an absolute IRI"). -/
  resolve : String → Option String
  /-- fn:matches text pattern flags; `none` = error (invalid pattern or flags). -/
  matches_ : String → String → String → Option Bool
  /-- fn:replace input pattern replacement flags. -/
  replace_ : String → String → String → String → Option String
  /-- fn:upper-case, fn:lower-case (Unicode case mapping). -/
  upper : String → String
  lower : String → String
  /-- fn:abs, fn:round, fn:ceiling, fn:floor on the literal of a numeric term. -/
  numFn : NumFn → Literal → Option Literal
  /-- the value of an xsd:double literal lies in [0, 1). -/
  inUnitInterval : Literal → Bool
  /-- fn:year-from-dateTime etc. and fn:timezone-from-dateTime on a valid xsd:dateTime
  literal; the result as a literal. -/
  dtFn : DtField → Literal → Option Literal
  /-- the dateTime literal has a timezone -/
  hasTimezone : Literal → Bool
  /-- the hash of the UTF-8 encoding of the string, as hex digits. -/
  hash : HashAlg → String → String

/-! ## 17.4.2.13 IRI, 17.4.2.14 BNODE, 17.4.2.18 UUID, 17.4.2.19 STRUUID -/

/-- 17.4.2.13 IRI / URI: "constructs an IRI by resolving the string argument ... against the
base IRI of the query and must result in an absolute IRI"; "If the function is passed an IRI,
it returns the IRI unchanged"; any other term, including language-tagged strings, is an error.
("An implementation MAY normalize the IRI" restricts nothing.) -/
def fIri (R : FnOps) : Term → Option Term
  | .iri i => some (.iri i)
  | t => match strKind t with
    | some .plain => (R.resolve (lexOf t)).map fun s => .iri ⟨s⟩
    | _ => none

/-- A call of BNODE: the solution mapping it occurs in, the optional `xsd:string` argument, the
blank node returned. -/
structure BnodeCall where
  sol : Nat
  arg : Option String
  res : String
  deriving DecidableEq, Repr, Inhabited

/-- 17.4.2.14 BNODE: the results are "distinct from all blank nodes in the dataset being
queried" and from those of all calls for other solution mappings; with no argument "every call
results in a distinct blank node"; with an `xsd:string` argument "every call results in
distinct blank nodes for different xsd:string literals, and the same blank node for calls with
the same xsd:string literal within expressions for one solution mapping".  Two calls (by
position) return the same blank node iff they are the same call, or both have the same
argument and are for the same solution mapping. -/
def BnodeCallsOk (dataBnodes : List String) (calls : List BnodeCall) : Prop :=
  (∀ c ∈ calls, c.res ∉ dataBnodes) ∧
  ∀ i, i < calls.length → ∀ j, j < calls.length →
    (calls[i]!.res = calls[j]!.res ↔
      (i = j ∨ (calls[i]!.arg.isSome ∧ calls[i]!.arg = calls[j]!.arg ∧
        calls[i]!.sol = calls[j]!.sol)))

/-- 17.4.2.18 UUID: "Returns a fresh IRI from the UUID URN Namespace. Each call of UUID()
returns a different UUID. It must not be the "nil" UUID (all zeroes)." The text of a UUID is
the 8-4-4-4-12 hexadecimal form of RFC 9562 (RFC 4122). -/
def isHexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def isUuidText (s : String) : Bool :=
  let cs := s.toList
  cs.length == 36 && (List.range 36).all fun i =>
    if i == 8 || i == 13 || i == 18 || i == 23 then cs[i]! == '-' else isHexDigit cs[i]!

def nilUuid : String := "00000000-0000-0000-0000-000000000000"

def uuidPrefix : String := "urn:uuid:"

/-- 17.4.2.18 the sequence of results of the calls of UUID() in one query execution. -/
def UuidCallsOk (results : List Term) : Prop :=
  (∀ t ∈ results, ∃ s, t = .iri ⟨uuidPrefix ++ s⟩ ∧ isUuidText s = true ∧ s ≠ nilUuid) ∧
  results.Nodup

/-- 17.4.2.19 STRUUID: "a literal with datatype xsd:string, the result of generating a UUID,
converting to a literal with datatype xsd:string and removing the initial urn:uuid:". -/
def fStrUuid (uuid : Term) : Option Term :=
  match uuid with
  | .iri ⟨v⟩ => if uuidPrefix.toList.isPrefixOf v.toList
      then some (.lit (.str (String.ofList (v.toList.drop uuidPrefix.length)))) else none
  | _ => none

/-! ## 17.4.3 Functions on strings: langMATCHES, REGEX, REPLACE, ENCODE_FOR_URI -/

/-- RFC 4647 §3.3.1 basic filtering: a basic language range matches a language tag if it is
"*", or equals the tag, or is a prefix of the tag followed by "-"; all comparisons ASCII
case-insensitive. -/
def basicFilter (tag range : String) : Bool :=
  let t := lowerList tag
  let r := lowerList range
  if r == ['*'] then !t.isEmpty
  else t == r || (isPrefixL r t && (t.drop r.length).head? == some '-')

/-- 17.4.3.11 langMATCHES (xsd:string language-tag, xsd:string language-range): "If language-tag,
language-range, or both are empty ... the function returns false"; "A language-range of "*"
matches any non-empty language-tag string". -/
def fLangMatches (a b : Term) : Option Term := do
  let ka ← strKind a
  let kb ← strKind b
  if ka != .plain || kb != .plain then none
  else if (lexOf a).isEmpty || (lexOf b).isEmpty then pure falseLit
  else pure (boolTerm (basicFilter (lexOf a) (lexOf b)))

/-- 17.4.3.12 REGEX (string literal text, xsd:string pattern [, xsd:string flags]): "Invokes the
XPath fn:matches function". -/
def fRegex (R : FnOps) (text pattern : Term) (flags : Option Term := none) : Option Term := do
  let _ ← strKind text
  if strKind pattern != some .plain then none else
  let fl ← match flags with
    | none => pure ""
    | some f => if strKind f == some .plain then pure (lexOf f) else none
  let b ← R.matches_ (lexOf text) (lexOf pattern) fl
  pure (boolTerm b)

/-- 17.4.3.13 REPLACE (string literal arg, xsd:string pattern, xsd:string replacement [, flags]):
fn:replace on the lexical forms.  The text says the result is a "string literal" without saying
which kind (Observation 31); here: the kind of the first argument. -/
def fReplace (R : FnOps) (arg pattern repl : Term) (flags : Option Term := none) : Option Term := do
  let k ← strKind arg
  if strKind pattern != some .plain || strKind repl != some .plain then none else
  let fl ← match flags with
    | none => pure ""
    | some f => if strKind f == some .plain then pure (lexOf f) else none
  let s ← R.replace_ (lexOf arg) (lexOf pattern) (lexOf repl) fl
  pure (k.mk s)

/-- UTF-8 encoding of a code point as bytes. -/
def utf8Bytes (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

def hexUpper (n : Nat) : Char := "0123456789ABCDEF".toList.getD n '0'

/-- fn:encode-for-uri: every byte of the UTF-8 encoding except the unreserved characters
(ASCII letters, digits, `-`, `_`, `.`, `~`) is percent-encoded with upper-case hex digits
(XPath F&O 3.1 §6.5.1, RFC 3986 §2.3). -/
def encodeForUri (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
       c == '-' || c == '_' || c == '.' || c == '~' then [c]
    else (utf8Bytes c).flatMap fun b => ['%', hexUpper (b / 16), hexUpper (b % 16)])

/-- 17.4.3.14 ENCODE_FOR_URI(string literal): an `xsd:string` literal. -/
def fEncodeForUri (t : Term) : Option Term := do
  let _ ← strKind t
  pure (.lit (.str (encodeForUri (lexOf t))))

/-- 17.4.3.3 / 17.4.3.4 UCASE and LCASE with the case mapping `up` (Unicode, XPath
fn:upper-case / fn:lower-case) as an argument; `fUcase` is the instance for ASCII. -/
def fCaseWith (f : String → String) (t : Term) : Option Term := do
  let k ← strKind t
  pure (k.mk (f (lexOf t)))

def asciiUpper (s : String) : String := String.ofList (s.toList.map Char.toUpper)
def asciiLower (s : String) : String := String.ofList (s.toList.map Char.toLower)

theorem fUcase_eq (t : Term) : fUcase t = fCaseWith asciiUpper t := by
  cases t <;> rfl

/-! ## 17.4.4 Functions on numerics, 17.4.7 hash functions -/

/-- 17.4.4.1-4 ABS, ROUND, CEIL, FLOOR: "An error is raised if arg is not a numeric value";
for XDM datatypes the same as fn:abs, fn:round, fn:ceiling, fn:floor (`R.numFn`). -/
def fNumeric (X : XsdOps) (R : FnOps) (f : NumFn) : Term → Option Term
  | .lit l => if X.isNumeric l then (R.numFn f l).map Term.lit else none
  | _ => none

/-- 17.4.4.5 RAND: "a pseudo-random number between 0 (inclusive) and 1.0e0 (exclusive)" of
datatype xsd:double, as a predicate on a result. -/
def RandOk (R : FnOps) (t : Term) : Prop :=
  ∃ l, t = .lit l ∧ l.dt = xsdDouble ∧ R.inUnitInterval l = true

/-- 17.4.5.1 NOW: "All calls to this function in any one query execution must return the same
value"; an xsd:dateTime literal. -/
def NowOk (X : XsdOps) (results : List Term) : Prop :=
  (∀ t ∈ results, ∃ l, t = .lit l ∧ l.dt = xsdDateTime ∧ X.validLex l = true) ∧
  ∀ a ∈ results, ∀ b ∈ results, a = b

/-- 17.4.7 MD5, SHA1, SHA256, SHA384, SHA512 (xsd:string arg): the checksum of the lexical form
as an xsd:string literal of hex digits. -/
def fHash (R : FnOps) (alg : HashAlg) (t : Term) : Option Term :=
  match strKind t with
  | some .plain => some (.lit (.str (R.hash alg (lexOf t))))
  | _ => none

/-- 17.4.7 "Hex digits SHOULD be in lower case": a condition on the hash argument. -/
def HashLowerHex (R : FnOps) : Prop :=
  ∀ alg s, ∀ c ∈ (R.hash alg s).toList, ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')

/-! ## 17.4.5 Functions on dates and times -/

/-- 17.4.5.2-8 YEAR, MONTH, DAY, HOURS, MINUTES, SECONDS, TIMEZONE on a valid xsd:dateTime
literal, as the corresponding XPath function (`R.dtFn`).  TIMEZONE "raises an error if there is
no timezone". -/
def fDt (X : XsdOps) (R : FnOps) (f : DtField) : Term → Option Term
  | .lit l =>
    if l.dt == xsdDateTime && X.validLex l then
      if f == .timezone && !R.hasTimezone l then none
      else (R.dtFn f l).map Term.lit
    else none
  | _ => none

/-- The timezone part of the lexical form of an xsd:dateTime: `Z`, `+hh:mm`, `-hh:mm` or
empty. -/
def tzOfLex (s : String) : String :=
  let cs := s.toList
  if cs.getLast? == some 'Z' then "Z"
  else if cs.length ≥ 6 then
    let tail := cs.drop (cs.length - 6)
    match tail with
    | [sg, _, _, ':', _, _] => if sg == '+' || sg == '-' then String.ofList tail else ""
    | _ => ""
  else ""

/-- 17.4.5.9 TZ: "the timezone part of arg as a literal with datatype xsd:string.  Returns the
empty string if there is no timezone". -/
def fTz (X : XsdOps) : Term → Option Term
  | .lit l => if l.dt == xsdDateTime && X.validLex l then some (.lit (.str (tzOfLex l.lex))) else none
  | _ => none

/-! ## Checks against the examples of the text -/

/-- The toy instance used in the checks: resolution is the identity on absolute IRIs, regular
expressions are plain substring tests, the hash is the length. -/
def toyOps : FnOps where
  resolve := fun s => if "http://".toList.isPrefixOf s.toList then some s else none
  matches_ := fun t p _ => some (splitFirst p.toList t.toList).isSome
  replace_ := fun s p r _ => match splitFirst p.toList s.toList with
    | some (b, a) => some (String.ofList b ++ r ++ String.ofList a)
    | none => some s
  upper := asciiUpper
  lower := asciiLower
  numFn := fun _ l => some l
  inUnitInterval := fun _ => true
  dtFn := fun _ l => some l
  hasTimezone := fun l => tzOfLex l.lex != ""
  hash := fun _ s => toString s.length

/-- IRI("http://example/") = <http://example/>; IRI(<http://example/>) unchanged; a relative
string that does not resolve to an absolute IRI is an error; a language-tagged string is an
error. -/
theorem iri_examples :
    fIri toyOps (.lit (.str "http://example/")) = some (.iri ⟨"http://example/"⟩) ∧
    fIri toyOps (.iri ⟨"http://example/"⟩) = some (.iri ⟨"http://example/"⟩) ∧
    fIri toyOps (.lit (.str "rel")) = none ∧
    fIri toyOps (.lit (.langStr "http://e/" "en")) = none ∧
    fIri toyOps (.bnode "b") = none := by decide +kernel

/-- BNODE: three calls for solution mappings 0 and 1: `BNODE()` twice (distinct), `BNODE("a")`
twice for one solution (same), and `BNODE("a")` for the other solution (different). -/
theorem bnode_example :
    BnodeCallsOk ["d"] [⟨0, none, "x1"⟩, ⟨0, none, "x2"⟩, ⟨0, some "a", "x3"⟩,
      ⟨0, some "a", "x3"⟩, ⟨1, some "a", "x4"⟩] ∧
    ¬ BnodeCallsOk ["d"] [⟨0, none, "x1"⟩, ⟨0, none, "x1"⟩] ∧
    ¬ BnodeCallsOk ["d"] [⟨0, none, "d"⟩] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · decide
  · decide
  · intro ⟨_, h⟩; have := (h 0 (by decide) 1 (by decide)).1 rfl; simp at this
  · intro ⟨h, _⟩
    exact h ⟨0, none, "d"⟩ (by simp) (by simp)

/-- UUID / STRUUID (the examples of the text). -/
theorem uuid_examples :
    UuidCallsOk [.iri ⟨"urn:uuid:b9302fb5-642e-4d3b-af19-29a8f6d894c9"⟩] ∧
    ¬ UuidCallsOk [.iri ⟨"urn:uuid:" ++ nilUuid⟩] ∧
    fStrUuid (.iri ⟨"urn:uuid:73cd4307-8a99-4691-a608-b5bda64fb6c1"⟩)
      = some (.lit (.str "73cd4307-8a99-4691-a608-b5bda64fb6c1")) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht; simp at ht; subst ht
    exact ⟨"b9302fb5-642e-4d3b-af19-29a8f6d894c9", rfl, by decide +kernel, by decide +kernel⟩
  · simp
  · intro ⟨h, _⟩
    obtain ⟨s, hs, _, hn⟩ := h (.iri ⟨"urn:uuid:" ++ nilUuid⟩) (by simp)
    simp [uuidPrefix] at hs; subst hs; exact hn rfl
  · decide +kernel

/-- langMATCHES: the "FR" query of the text matches "fr" and "fr-BE" but not "en"; "*" matches
any non-empty tag and not the empty tag; empty arguments give false. -/
theorem langmatches_examples :
    fLangMatches (.lit (.str "fr")) (.lit (.str "FR")) = some trueLit ∧
    fLangMatches (.lit (.str "fr-BE")) (.lit (.str "FR")) = some trueLit ∧
    fLangMatches (.lit (.str "en")) (.lit (.str "FR")) = some falseLit ∧
    fLangMatches (.lit (.str "frx")) (.lit (.str "fr")) = some falseLit ∧
    fLangMatches (.lit (.str "en")) (.lit (.str "*")) = some trueLit ∧
    fLangMatches (.lit (.str "")) (.lit (.str "*")) = some falseLit ∧
    fLangMatches (.lit (.str "en")) (.lit (.str "")) = some falseLit ∧
    fLangMatches (.lit (.langStr "en" "en")) (.lit (.str "*")) = none := by decide +kernel

/-- ENCODE_FOR_URI: the four examples of the text, plus a non-ASCII character. -/
theorem encode_for_uri_examples :
    fEncodeForUri (.lit (.str "Los Angeles")) = some (.lit (.str "Los%20Angeles")) ∧
    fEncodeForUri (.lit (.langStr "Los Angeles" "en")) = some (.lit (.str "Los%20Angeles")) ∧
    fEncodeForUri (.lit (.langStr "\x00" "en")) = some (.lit (.str "%00")) ∧
    encodeForUri "é" = "%C3%A9" ∧ encodeForUri "a-b_c.d~" = "a-b_c.d~" := by decide +kernel

/-- REGEX and REPLACE through the argument; wrong argument kinds are errors; REPLACE keeps the
kind of its first argument. -/
theorem regex_replace_examples :
    fRegex toyOps (.lit (.str "Alice")) (.lit (.str "lic")) = some trueLit ∧
    fRegex toyOps (.lit (.str "Bob")) (.lit (.str "lic")) = some falseLit ∧
    fRegex toyOps (.iri ⟨"x"⟩) (.lit (.str "lic")) = none ∧
    fReplace toyOps (.lit (.str "abcd")) (.lit (.str "b")) (.lit (.str "Z")) = some (.lit (.str "aZcd")) ∧
    fReplace toyOps (.lit (.langStr "abcd" "en")) (.lit (.str "b")) (.lit (.str "Z"))
      = some (.lit (.langStr "aZcd" "en")) := by decide +kernel

/-- UCASE with an explicit case mapping. -/
theorem case_parameter :
    fCaseWith (fun s => s ++ "!") (.lit (.langStr "foo" "en")) = some (.lit (.langStr "foo!" "en")) := by
  decide +kernel

/-- TZ examples of the text. -/
def vX : XsdOps := {
  supported := fun _ => true, validLex := fun _ => true, numZeroOrNaN := fun _ => false,
  isNaN := fun _ => false, numEq := fun _ _ => none, numLt := fun _ _ => none,
  dtEq := fun _ _ => none, dtLt := fun _ _ => none, valueEq := fun _ _ => none }

theorem tz_examples :
    fTz vX (.lit (.typed "2011-01-10T14:45:13.815-05:00" xsdDateTime)) = some (.lit (.str "-05:00")) ∧
    fTz vX (.lit (.typed "2011-01-10T14:45:13.815Z" xsdDateTime)) = some (.lit (.str "Z")) ∧
    fTz vX (.lit (.typed "2011-01-10T14:45:13.815" xsdDateTime)) = some (.lit (.str "")) ∧
    fDt vX toyOps .timezone (.lit (.typed "2011-01-10T14:45:13.815" xsdDateTime)) = none ∧
    (fDt vX toyOps .year (.lit (.typed "2011-01-10T14:45:13.815Z" xsdDateTime))).isSome = true ∧
    fDt vX toyOps .year (.lit (.str "x")) = none := by decide +kernel

/-- Hash functions: a string argument is hashed, anything else is an error. -/
theorem hash_examples :
    fHash toyOps .sha256 (.lit (.str "abc")) = some (.lit (.str "3")) ∧
    fHash toyOps .md5 (.lit (.langStr "abc" "en")) = none ∧
    fNumeric vX toyOps .abs (.iri ⟨"x"⟩) = none := by decide +kernel

end Owl2Verify.SemWeb.Full.Sparql12
