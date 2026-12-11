import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax
import Owl2Verify.SemWeb.Full.RdfConcepts.Abnf

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.Datatypes

  RDF 1.1 Concepts, section 3.3 (literal value, literal term equality) and section 5
  (Datatypes, 5.1 XSD types, 5.2 rdf:HTML, 5.3 rdf:XMLLiteral, 5.4 Datatype IRIs).

  Modelling decisions
  * A datatype is a structure (lexical space, value space, lexical-to-value mapping as a
    relation, the stated conditions as fields).  The value space of a datatype is a type
    `Val` with a predicate `valSpace`; equality of values is a field `veq` (the document
    needs it for rdf:HTML / rdf:XMLLiteral, where value equality is `isEqualNode`).
  * XSD datatypes with a fully specified, core-Lean-expressible lexical space are defined
    concretely: xsd:string, normalizedString, token, boolean, the thirteen integer types,
    hexBinary, and (completion pass) decimal, base64Binary, anyURI, language, NMTOKEN, Name,
    NCName.  The other fourteen RDF-compatible XSD types (float, double, the date/time types,
    the recurring and partial dates and the durations) come from `XsdParams`.
  * rdf:HTML and rdf:XMLLiteral are built from `DomParams` (DOM4, HTML5 parsing, XML
    well-formedness and exclusive canonicalization are other specifications).
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts

/-! ## 5 Datatypes -/

/-- Section 5: "A datatype consists of a lexical space, a value space and a lexical-to-value
    mapping".  "The lexical space of a datatype is a set of Unicode strings.  The
    lexical-to-value mapping of a datatype is a set of pairs whose first element belongs to
    the lexical space, and the second element belongs to the value space of the datatype.
    Each member of the lexical space is paired with exactly one value, and is a lexical
    representation of that value."  `veq` is the equality of the value space. -/
structure Datatype where
  Val : Type
  valSpace : Val → Prop
  veq : Val → Val → Prop
  veq_equiv : Equivalence veq
  lexSpace : String → Prop
  /-- the lexical-to-value mapping, as the set of pairs -/
  l2v : String → Val → Prop
  l2v_lex : ∀ s v, l2v s v → lexSpace s
  l2v_val : ∀ s v, l2v s v → valSpace v
  /-- "Each member of the lexical space is paired with ..." -/
  l2v_total : ∀ s, lexSpace s → ∃ v, l2v s v
  /-- "... exactly one value" -/
  l2v_unique : ∀ s v w, l2v s v → l2v s w → v = w

/-- Section 5: "The mapping can be seen as a function from the lexical space to the value
    space." -/
noncomputable def Datatype.value (d : Datatype) (s : String) (h : d.lexSpace s) : d.Val :=
  Classical.choose (d.l2v_total s h)

theorem Datatype.value_spec (d : Datatype) (s : String) (h : d.lexSpace s) :
    d.l2v s (d.value s h) := Classical.choose_spec (d.l2v_total s h)

theorem Datatype.value_eq (d : Datatype) {s : String} {v : d.Val} (h : d.l2v s v) :
    d.value s (d.l2v_lex s v h) = v :=
  d.l2v_unique s _ _ (d.value_spec s _) h

/-- Section 5.4: "If D is a set of IRIs which are used to refer to datatypes, then the
    elements of D are called recognized datatype IRIs.  Recognized IRIs have fixed
    referents."  A partial map from IRIs to datatypes; its domain is the set D. -/
abbrev RecognizedMap := String → Option Datatype

/-- Section 5.4: membership in the set of recognized datatype IRIs. -/
def RecognizedMap.recognizes (R : RecognizedMap) (iri : String) : Prop := R iri ≠ none

/-- The value of a literal: section 3.3 "If the literal is a language-tagged string, then the
    literal value is a pair consisting of its lexical form and its language tag"; otherwise a
    value of the recognized datatype. -/
inductive LitVal where
  | langPair (lex tag : String)
  | typed (d : Datatype) (v : d.Val)

/-- Section 3.3, the three cases defining "the literal value associated with a literal":
    * language-tagged: the pair (lexical form, language tag), "The value space of language
      tags is always in lower case" (so the tag is lower-cased in the value: modelling
      choice, see Observations);
    * recognized datatype IRI with the lexical form in the lexical space: "the result of
      applying the lexical-to-value mapping of d to the lexical form". -/
inductive LiteralValue (R : RecognizedMap) : Literal → LitVal → Prop
  | lang {l : Literal} {t : String} :
      l.lang = some t → LiteralValue R l (.langPair l.lex (lowerAscii t))
  | typed {l : Literal} {d : Datatype} {v : d.Val} :
      l.lang = none → R l.dt = some d → d.l2v l.lex v → LiteralValue R l (.typed d v)

/-- Section 3.3: "Otherwise, the literal is ill-typed and no literal value can be associated
    with the literal": recognized datatype IRI but the lexical form is not in the lexical
    space. -/
def IllTyped (R : RecognizedMap) (l : Literal) : Prop :=
  l.lang = none ∧ ∃ d, R l.dt = some d ∧ ¬ d.lexSpace l.lex

/-- Section 3.3: "If the literal's datatype IRI is not in the set of recognized datatype IRIs,
    then the literal value is not defined by this specification." -/
def ValueUndefined (R : RecognizedMap) (l : Literal) : Prop :=
  l.lang = none ∧ R l.dt = none

/-- Section 3.3: the literal value is unique (a function of the literal). -/
theorem literalValue_unique {R : RecognizedMap} {l : Literal} {v w : LitVal}
    (h1 : LiteralValue R l v) (h2 : LiteralValue R l w) : v = w := by
  cases h1 with
  | lang h => cases h2 with
    | lang h' => rw [h] at h'; cases h'; rfl
    | typed h' _ _ => rw [h] at h'; cases h'
  | typed h hd hv => cases h2 with
    | lang h' => rw [h] at h'; cases h'
    | typed h' hd' hv' =>
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      have := Datatype.l2v_unique _ _ _ _ hv hv'
      subst this; rfl

/-- Section 3.3: a literal with a value is neither ill-typed nor of an unrecognized datatype
    (the three cases are exclusive). -/
theorem literal_cases_exclusive {R : RecognizedMap} {l : Literal} {v : LitVal}
    (h : LiteralValue R l v) : ¬ IllTyped R l ∧ ¬ ValueUndefined R l := by
  cases h with
  | lang h =>
    exact ⟨(fun ⟨h1, _⟩ => by rw [h] at h1; cases h1), (fun ⟨h1, _⟩ => by rw [h] at h1; cases h1)⟩
  | typed h hd hv =>
    refine ⟨fun ⟨_, d', hd', hn⟩ => ?_, fun ⟨_, hn⟩ => by rw [hd] at hn; cases hn⟩
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    exact hn (Datatype.l2v_lex _ _ _ hv)

/-- Section 3.3: every literal falls under at least one of: has a literal value; ill-typed;
    datatype not recognized. -/
theorem literal_cases_exhaustive (R : RecognizedMap) (l : Literal) :
    (∃ v, LiteralValue R l v) ∨ IllTyped R l ∨ ValueUndefined R l := by
  cases hl : l.lang with
  | some t => exact Or.inl ⟨_, LiteralValue.lang hl⟩
  | none =>
    cases hd : R l.dt with
    | none => exact Or.inr (Or.inr ⟨hl, hd⟩)
    | some d =>
      by_cases hx : d.lexSpace l.lex
      · obtain ⟨v, hv⟩ := d.l2v_total l.lex hx
        exact Or.inl ⟨_, LiteralValue.typed hl hd hv⟩
      · exact Or.inr (Or.inl ⟨hl, d, hd, hx⟩)

/-- Section 3.3 "Literal term equality: Two literals are term-equal (the same RDF literal) if
    and only if the two lexical forms, the two datatype IRIs, and the two language tags (if
    any) compare equal, character by character." -/
def Literal.TermEq (l l' : Literal) : Prop :=
  l.lex = l'.lex ∧ l.dt = l'.dt ∧ l.lang = l'.lang

theorem Literal.termEq_iff (l l' : Literal) : l.TermEq l' ↔ l = l' := by
  cases l; cases l'; simp [Literal.TermEq]

/-- Section 3.3: "two literals can have the same value without being the same RDF term": the
    two literals have the same literal value (up to the value space's equality). -/
def SameValue (R : RecognizedMap) (l l' : Literal) : Prop :=
  (∃ t t', l.lang = some t ∧ l'.lang = some t' ∧ l.lex = l'.lex ∧ lowerAscii t = lowerAscii t') ∨
  ∃ d v v', LiteralValue R l (.typed d v) ∧ LiteralValue R l' (.typed d v') ∧ d.veq v v'

/-- Section 5, note on rdf:langString: "The value space associated with this datatype IRI is
    the set of all pairs of strings and language tags."  No `Datatype` is built for it,
    because "the definition of datatypes does not accommodate language tags in the lexical
    space". -/
def langStringValueSpace : LitVal → Prop
  | .langPair _ _ => True
  | _ => False

/-- Section 3.3 and section 5: the value of a language-tagged string is in the value space of
    rdf:langString. -/
theorem langValue_in_space {R : RecognizedMap} {l : Literal} {v : LitVal}
    (h : LiteralValue R l v) (hl : l.lang ≠ none) : langStringValueSpace v := by
  cases h with
  | lang _ => trivial
  | typed h => exact absurd h hl

/-- The equality equivalence (value equality of every datatype whose values are compared
    structurally). -/
theorem eqEquiv (α : Type) : Equivalence (@Eq α) :=
  ⟨Eq.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-! ## 5.1 The XML Schema built-in datatypes -/

/-- Section 5.1: the RDF-compatible XSD types (the table "A list of the RDF-compatible XSD
    types"). -/
inductive XsdType where
  | string | boolean | decimal | integer | double | float
  | date | time | dateTime | dateTimeStamp
  | gYear | gMonth | gDay | gYearMonth | gMonthDay
  | duration | yearMonthDuration | dayTimeDuration
  | byte | short | int | long
  | unsignedByte | unsignedShort | unsignedInt | unsignedLong
  | positiveInteger | nonNegativeInteger | negativeInteger | nonPositiveInteger
  | hexBinary | base64Binary
  | anyURI | language | normalizedString | token | NMTOKEN | Name | NCName
  deriving DecidableEq

/-- The local name `xxx` of `xsd:xxx`. -/
def XsdType.name : XsdType → String
  | .string => "string" | .boolean => "boolean" | .decimal => "decimal" | .integer => "integer"
  | .double => "double" | .float => "float" | .date => "date" | .time => "time"
  | .dateTime => "dateTime" | .dateTimeStamp => "dateTimeStamp" | .gYear => "gYear"
  | .gMonth => "gMonth" | .gDay => "gDay" | .gYearMonth => "gYearMonth"
  | .gMonthDay => "gMonthDay" | .duration => "duration"
  | .yearMonthDuration => "yearMonthDuration" | .dayTimeDuration => "dayTimeDuration"
  | .byte => "byte" | .short => "short" | .int => "int" | .long => "long"
  | .unsignedByte => "unsignedByte" | .unsignedShort => "unsignedShort"
  | .unsignedInt => "unsignedInt" | .unsignedLong => "unsignedLong"
  | .positiveInteger => "positiveInteger" | .nonNegativeInteger => "nonNegativeInteger"
  | .negativeInteger => "negativeInteger" | .nonPositiveInteger => "nonPositiveInteger"
  | .hexBinary => "hexBinary" | .base64Binary => "base64Binary" | .anyURI => "anyURI"
  | .language => "language" | .normalizedString => "normalizedString" | .token => "token"
  | .NMTOKEN => "NMTOKEN" | .Name => "Name" | .NCName => "NCName"

/-- Section 5.1: "IRIs of the form http://www.w3.org/2001/XMLSchema#xxx, where xxx is the name
    of a datatype, denote the built-in datatypes". -/
def XsdType.iri (t : XsdType) : String := xsdNs ++ t.name

/-- All 39 RDF-compatible XSD types, in the order of the table. -/
def XsdType.all : List XsdType :=
  [.string, .boolean, .decimal, .integer, .double, .float, .date, .time, .dateTime,
   .dateTimeStamp, .gYear, .gMonth, .gDay, .gYearMonth, .gMonthDay, .duration,
   .yearMonthDuration, .dayTimeDuration, .byte, .short, .int, .long, .unsignedByte,
   .unsignedShort, .unsignedInt, .unsignedLong, .positiveInteger, .nonNegativeInteger,
   .negativeInteger, .nonPositiveInteger, .hexBinary, .base64Binary, .anyURI, .language,
   .normalizedString, .token, .NMTOKEN, .Name, .NCName]

theorem XsdType.all_complete (t : XsdType) : t ∈ XsdType.all := by cases t <;> decide

theorem XsdType.all_length : XsdType.all.length = 39 := by decide

theorem XsdType.iri_injective : ∀ a ∈ XsdType.all, ∀ b ∈ XsdType.all, a.iri = b.iri → a = b := by
  decide

/-- The table of section 5.1: datatype, group heading, informative value space. -/
def xsdTable : List (XsdType × String × String) :=
  [(.string, "Core types", "Character strings (but not all Unicode character strings)"),
   (.boolean, "Core types", "true, false"),
   (.decimal, "Core types", "Arbitrary-precision decimal numbers"),
   (.integer, "Core types", "Arbitrary-size integer numbers"),
   (.double, "IEEE floating-point numbers", "64-bit floating point numbers incl. ±Inf, ±0, NaN"),
   (.float, "IEEE floating-point numbers", "32-bit floating point numbers incl. ±Inf, ±0, NaN"),
   (.date, "Time and date", "Dates (yyyy-mm-dd) with or without timezone"),
   (.time, "Time and date", "Times (hh:mm:ss.sss…) with or without timezone"),
   (.dateTime, "Time and date", "Date and time with or without timezone"),
   (.dateTimeStamp, "Time and date", "Date and time with required timezone"),
   (.gYear, "Recurring and partial dates", "Gregorian calendar year"),
   (.gMonth, "Recurring and partial dates", "Gregorian calendar month"),
   (.gDay, "Recurring and partial dates", "Gregorian calendar day of the month"),
   (.gYearMonth, "Recurring and partial dates", "Gregorian calendar year and month"),
   (.gMonthDay, "Recurring and partial dates", "Gregorian calendar month and day"),
   (.duration, "Recurring and partial dates", "Duration of time"),
   (.yearMonthDuration, "Recurring and partial dates", "Duration of time (months and years only)"),
   (.dayTimeDuration, "Recurring and partial dates", "Duration of time (days, hours, minutes, seconds only)"),
   (.byte, "Limited-range integer numbers", "-128…+127 (8 bit)"),
   (.short, "Limited-range integer numbers", "-32768…+32767 (16 bit)"),
   (.int, "Limited-range integer numbers", "-2147483648…+2147483647 (32 bit)"),
   (.long, "Limited-range integer numbers", "-9223372036854775808…+9223372036854775807 (64 bit)"),
   (.unsignedByte, "Limited-range integer numbers", "0…255 (8 bit)"),
   (.unsignedShort, "Limited-range integer numbers", "0…65535 (16 bit)"),
   (.unsignedInt, "Limited-range integer numbers", "0…4294967295 (32 bit)"),
   (.unsignedLong, "Limited-range integer numbers", "0…18446744073709551615 (64 bit)"),
   (.positiveInteger, "Limited-range integer numbers", "Integer numbers >0"),
   (.nonNegativeInteger, "Limited-range integer numbers", "Integer numbers ≥0"),
   (.negativeInteger, "Limited-range integer numbers", "Integer numbers <0"),
   (.nonPositiveInteger, "Limited-range integer numbers", "Integer numbers ≤0"),
   (.hexBinary, "Encoded binary data", "Hex-encoded binary data"),
   (.base64Binary, "Encoded binary data", "Base64-encoded binary data"),
   (.anyURI, "Miscellaneous XSD types", "Absolute or relative URIs and IRIs"),
   (.language, "Miscellaneous XSD types", "Language tags per [BCP47]"),
   (.normalizedString, "Miscellaneous XSD types", "Whitespace-normalized strings"),
   (.token, "Miscellaneous XSD types", "Tokenized strings"),
   (.NMTOKEN, "Miscellaneous XSD types", "XML NMTOKENs"),
   (.Name, "Miscellaneous XSD types", "XML Names"),
   (.NCName, "Miscellaneous XSD types", "XML NCNames")]

/-- The table has exactly one row for each RDF-compatible XSD type, in the order of `all`. -/
theorem xsdTable_rows : xsdTable.map (·.1) = XsdType.all := by decide

/-- Section 5.1: "The other built-in XML Schema datatypes are unsuitable for various reasons
    and SHOULD NOT be used": xsd:QName, xsd:ENTITY (need an enclosing XML document context),
    xsd:ID, xsd:IDREF (cross references within an XML document), xsd:NOTATION (not intended
    for direct use), xsd:IDREFS, xsd:ENTITIES, xsd:NMTOKENS (sequence-valued). -/
def xsdDiscouraged : List String :=
  ["QName", "ENTITY", "ID", "IDREF", "NOTATION", "IDREFS", "ENTITIES", "NMTOKENS"]

/-- None of the discouraged names is an RDF-compatible type. -/
theorem discouraged_disjoint : ∀ n ∈ xsdDiscouraged, ∀ t ∈ XsdType.all, t.name ≠ n := by decide

/-! ### Concrete XSD datatypes expressible in core Lean -/

/-- XML 1.0 `Char` production (the lexical space of xsd:string is the finite sequences of
    these characters: "Character strings (but not all Unicode character strings)"). -/
def isXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) ||
    (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- A datatype whose value space is the strings of its lexical space, mapped identically. -/
def stringLike (ok : String → Prop) : Datatype where
  Val := String
  valSpace := ok
  veq := Eq
  veq_equiv := eqEquiv String
  lexSpace := ok
  l2v s v := ok s ∧ v = s
  l2v_lex := fun _ _ h => h.1
  l2v_val := fun _ v h => by rw [h.2]; exact h.1
  l2v_total := fun s h => ⟨s, h, rfl⟩
  l2v_unique := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

/-- xsd:string. -/
def dtString : Datatype := stringLike (fun s => ∀ c ∈ s.toList, isXmlChar c = true)

/-- xsd:normalizedString: no tab, line feed or carriage return. -/
def dtNormalizedString : Datatype :=
  stringLike (fun s => (∀ c ∈ s.toList, isXmlChar c = true) ∧
    ∀ c ∈ s.toList, c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\r')

/-- No two consecutive spaces. -/
def noDoubleSpace : List Char → Bool
  | ' ' :: ' ' :: _ => false
  | _ :: r => noDoubleSpace r
  | [] => true

/-- xsd:token: normalizedString without leading or trailing space and without internal
    runs of spaces. -/
def dtToken : Datatype :=
  stringLike (fun s => (∀ c ∈ s.toList, isXmlChar c = true) ∧
    (∀ c ∈ s.toList, c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\r') ∧
    s.toList.head? ≠ some ' ' ∧ s.toList.getLast? ≠ some ' ' ∧ noDoubleSpace s.toList = true)

/-- xsd:boolean, transcribed from the document: lexical space {"true", "false", "1", "0"},
    value space {true, false}, mapping {<"true", true>, <"false", false>, <"1", true>,
    <"0", false>}. -/
def dtBoolean : Datatype where
  Val := Bool
  valSpace _ := True
  veq := Eq
  veq_equiv := eqEquiv Bool
  lexSpace s := s = "true" ∨ s = "false" ∨ s = "1" ∨ s = "0"
  l2v s v := (s = "true" ∧ v = true) ∨ (s = "false" ∧ v = false) ∨
             (s = "1" ∧ v = true) ∨ (s = "0" ∧ v = false)
  l2v_lex := by
    rintro s v (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
  l2v_val := fun _ _ _ => trivial
  l2v_total := by
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
  l2v_unique := by
    rintro s v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;>
      first | rfl | (exfalso; revert h; decide)

/-- Value of an ASCII digit. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat
/-- Value of a digit string. -/
def digitsToNat (ds : List Char) : Nat := ds.foldl (fun a c => a * 10 + digitVal c) 0
/-- A non-empty string of ASCII digits. -/
def allDigits (ds : List Char) : Bool := !ds.isEmpty && ds.all Char.isDigit

/-- Lexical mapping of xsd:integer: `(\+|-)?[0-9]+` read as a decimal integer. -/
def parseInteger (s : String) : Option Int :=
  match s.toList with
  | '+' :: ds => if allDigits ds then some (Int.ofNat (digitsToNat ds)) else none
  | '-' :: ds => if allDigits ds then some (-(Int.ofNat (digitsToNat ds))) else none
  | ds => if allDigits ds then some (Int.ofNat (digitsToNat ds)) else none

/-- Optional lower and upper bound. -/
def inRange (lo hi : Option Int) (n : Int) : Prop :=
  (∀ a, lo = some a → a ≤ n) ∧ (∀ b, hi = some b → n ≤ b)

/-- The integer datatypes of the table: xsd:integer (no bounds) and the limited-range types
    (bounds from the table). -/
def intDatatype (lo hi : Option Int) : Datatype where
  Val := Int
  valSpace := inRange lo hi
  veq := Eq
  veq_equiv := eqEquiv Int
  lexSpace s := ∃ n, parseInteger s = some n ∧ inRange lo hi n
  l2v s v := parseInteger s = some v ∧ inRange lo hi v
  l2v_lex := fun _ v h => ⟨v, h.1, h.2⟩
  l2v_val := fun _ _ h => h.2
  l2v_total := fun _ ⟨n, h1, h2⟩ => ⟨n, h1, h2⟩
  l2v_unique := fun _ _ _ h1 h2 => Option.some.inj (h1.1.symm.trans h2.1)

def dtInteger : Datatype := intDatatype none none
def dtNonPositiveInteger : Datatype := intDatatype none (some 0)
def dtNegativeInteger : Datatype := intDatatype none (some (-1))
def dtNonNegativeInteger : Datatype := intDatatype (some 0) none
def dtPositiveInteger : Datatype := intDatatype (some 1) none
def dtLong : Datatype := intDatatype (some (-9223372036854775808)) (some 9223372036854775807)
def dtInt : Datatype := intDatatype (some (-2147483648)) (some 2147483647)
def dtShort : Datatype := intDatatype (some (-32768)) (some 32767)
def dtByte : Datatype := intDatatype (some (-128)) (some 127)
def dtUnsignedLong : Datatype := intDatatype (some 0) (some 18446744073709551615)
def dtUnsignedInt : Datatype := intDatatype (some 0) (some 4294967295)
def dtUnsignedShort : Datatype := intDatatype (some 0) (some 65535)
def dtUnsignedByte : Datatype := intDatatype (some 0) (some 255)

/-- Value of a hexadecimal digit, below 16. -/
def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some ((c.toNat - 48) % 16)
  else if 'a' ≤ c ∧ c ≤ 'f' then some ((c.toNat - 87) % 16)
  else if 'A' ≤ c ∧ c ≤ 'F' then some ((c.toNat - 55) % 16)
  else none

/-- Octets of a hexadecimal string: pairs of hex digits. -/
def parseHex : List Char → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: r =>
    match hexNibble a, hexNibble b, parseHex r with
    | some x, some y, some rest => some ((x * 16 + y) :: rest)
    | _, _, _ => none

theorem hexNibble_lt {c : Char} {n : Nat} (h : hexNibble c = some n) : n < 16 := by
  unfold hexNibble at h
  split at h
  · cases h; exact Nat.mod_lt _ (by decide)
  · split at h
    · cases h; exact Nat.mod_lt _ (by decide)
    · split at h
      · cases h; exact Nat.mod_lt _ (by decide)
      · cases h

theorem parseHex_lt : ∀ (cs : List Char) (v : List Nat), parseHex cs = some v → ∀ x ∈ v, x < 256
  | [], v, h => by cases h; simp
  | [_], v, h => by cases h
  | a :: b :: r, v, h => by
    unfold parseHex at h
    split at h
    · rename_i x y rest hx hy hr
      cases h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have := hexNibble_lt hx; have := hexNibble_lt hy; omega
      · exact parseHex_lt r rest hr z hz
    · cases h

/-- xsd:hexBinary: lexical space `([0-9a-fA-F]{2})*`; values are finite sequences of octets. -/
def dtHexBinary : Datatype where
  Val := List Nat
  valSpace v := ∀ x ∈ v, x < 256
  veq := Eq
  veq_equiv := eqEquiv (List Nat)
  lexSpace s := ∃ v, parseHex s.toList = some v
  l2v s v := parseHex s.toList = some v
  l2v_lex := fun _ v h => ⟨v, h⟩
  l2v_val := fun _ _ h => parseHex_lt _ _ h
  l2v_total := fun _ h => h
  l2v_unique := fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

/-! ### Types added in the completion pass (XSD 1.1 Part 2, XML 1.0 fifth edition) -/

/-- XSD 1.1 Part 2, 3.3.17 anyURI: lexical space "the set of finite-length sequences of zero
    or more characters ... that match the Char production from [XML]"; value space the same
    set; "if two 'equivalent' URIs or IRIs are different character sequences, they map to
    different values" (identity mapping). -/
def dtAnyURI : Datatype := stringLike (fun s => ∀ c ∈ s.toList, isXmlChar c = true)

/-- XSD 1.1 Part 2, 3.4.3 language: lexical space given by the pattern
    `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*` (values: the strings themselves). -/
def languagePattern : Abnf.Rx :=
  Abnf.seqs [.rep 1 (some 8) Abnf.ALPHA,
    Abnf.star (Abnf.seqs [Abnf.chr '-', .rep 1 (some 8) (.cls [(0x41, 0x5A), (0x61, 0x7A), (0x30, 0x39)])])]

def dtLanguage : Datatype := stringLike (fun s => Abnf.accepts languagePattern s = true)

/-- XML 1.0 (fifth edition) [4] `NameStartChar ::= ":" | [A-Z] | "_" | [a-z] | [#xC0-#xD6] |
    [#xD8-#xF6] | [#xF8-#x2FF] | [#x370-#x37D] | [#x37F-#x1FFF] | [#x200C-#x200D] |
    [#x2070-#x218F] | [#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] |
    [#x10000-#xEFFFF]` -/
def nameStartRanges : List (Nat × Nat) :=
  [(0x3A, 0x3A), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A), (0xC0, 0xD6), (0xD8, 0xF6),
   (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F),
   (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- XML 1.0 [4a] `NameChar ::= NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] |
    [#x203F-#x2040]` -/
def nameCharRanges : List (Nat × Nat) :=
  nameStartRanges ++ [(0x2D, 0x2D), (0x2E, 0x2E), (0x30, 0x39), (0xB7, 0xB7), (0x300, 0x36F),
    (0x203F, 0x2040)]

/-- XML 1.0 [5] `Name ::= NameStartChar (NameChar)*` -/
def xmlName : Abnf.Rx := Abnf.seqs [.cls nameStartRanges, Abnf.star (.cls nameCharRanges)]
/-- XML 1.0 [7] `Nmtoken ::= (NameChar)+` -/
def xmlNmtoken : Abnf.Rx := Abnf.plus (.cls nameCharRanges)

/-- XSD 1.1 Part 2, 3.4.4 NMTOKEN: strings matching `Nmtoken` of [XML]. -/
def dtNMTOKEN : Datatype := stringLike (fun s => Abnf.accepts xmlNmtoken s = true)
/-- XSD 1.1 Part 2, 3.4.6 Name: strings matching `Name` of [XML]. -/
def dtName : Datatype := stringLike (fun s => Abnf.accepts xmlName s = true)
/-- XSD 1.1 Part 2, 3.4.7 NCName: Namespaces in XML 1.0 [4] `NCName ::= Name - (Char* ':'
    Char*)`, "An XML Name, minus the ':'". -/
def dtNCName : Datatype :=
  stringLike (fun s => Abnf.accepts xmlName s = true ∧ ':' ∉ s.toList)

/-- Value of an ASCII decimal digit string. -/
def decDigits (ds : List Char) : Nat := ds.foldl (fun a c => a * 10 + digitVal c) 0

/-- Remove trailing decimal zeros: `(m, k)` stands for m / 10^k. -/
def normDec : Int → Nat → Int × Nat
  | m, 0 => (m, 0)
  | m, k + 1 => if m % 10 = 0 then normDec (m / 10) k else (m, k + 1)

theorem normDec_idem : ∀ (k : Nat) (m : Int), normDec (normDec m k).1 (normDec m k).2 = normDec m k
  | 0, _ => rfl
  | k + 1, m => by
    by_cases h : m % 10 = 0
    · have e : normDec m (k + 1) = normDec (m / 10) k := by simp [normDec, h]
      rw [e]; exact normDec_idem k (m / 10)
    · have e : normDec m (k + 1) = (m, k + 1) := by simp [normDec, h]
      rw [e]; simp [normDec, h]

/-- XSD 1.1 Part 2, 3.3.3 decimal: lexical space `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)`,
    "The mapping from lexical representations to values is the usual one for decimal
    numerals".  Values are rationals m / 10^k in lowest decimal form. -/
def parseDecimalRaw (s : String) : Option (Int × Nat) :=
  let (neg, body) := match s.toList with
    | '+' :: r => (false, r)
    | '-' :: r => (true, r)
    | r => (false, r)
  let ip := body.takeWhile Char.isDigit
  let rest := body.dropWhile Char.isDigit
  let (fp, ok) := match rest with
    | [] => ([], true)
    | '.' :: r => (r, r.all Char.isDigit)
    | _ => ([], false)
  if ok && (!ip.isEmpty || !fp.isEmpty) then
    let m : Int := Int.ofNat (decDigits (ip ++ fp))
    some (if neg then -m else m, fp.length)
  else none

/-- The decimal lexical mapping, value in lowest decimal form. -/
def parseDecimal (s : String) : Option (Int × Nat) :=
  (parseDecimalRaw s).map (fun p => normDec p.1 p.2)

def dtDecimal : Datatype where
  Val := Int × Nat
  valSpace v := normDec v.1 v.2 = v
  veq := Eq
  veq_equiv := eqEquiv (Int × Nat)
  lexSpace s := ∃ v, parseDecimal s = some v
  l2v s v := parseDecimal s = some v
  l2v_lex := fun _ v h => ⟨v, h⟩
  l2v_val := by
    intro s v h
    simp only [parseDecimal, Option.map_eq_some_iff] at h
    obtain ⟨p, _, rfl⟩ := h
    exact normDec_idem _ _
  l2v_total := fun _ h => h
  l2v_unique := fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

/-- XSD 1.1 Part 2, 3.3.16 base64Binary, productions [27]-[38]:
    `Base64Binary ::= (B64quad* B64final)?`, `B64quad ::= (B64 B64 B64 B64)`,
    `B64final ::= B64finalquad | Padded16 | Padded8`, `B64finalquad ::= (B64 B64 B64 B64char)`,
    `Padded16 ::= B64 B64 B16 '='`, `Padded8 ::= B64 B04 '=' #x20? '='`,
    `B64 ::= B64char #x20?`, `B64char ::= [A-Za-z0-9+/]`, `B16 ::= B16char #x20?`,
    `B16char ::= [AEIMQUYcgkosw048]`, `B04 ::= B04char #x20?`, `B04char ::= [AQgw]`. -/
def b64char : Abnf.Rx := .cls [(0x41, 0x5A), (0x61, 0x7A), (0x30, 0x39), (0x2B, 0x2B), (0x2F, 0x2F)]
def b64 : Abnf.Rx := Abnf.seqs [b64char, Abnf.opt (Abnf.xch 0x20)]
def b16 : Abnf.Rx := Abnf.seqs [Abnf.oneOf "AEIMQUYcgkosw048", Abnf.opt (Abnf.xch 0x20)]
def b04 : Abnf.Rx := Abnf.seqs [Abnf.oneOf "AQgw", Abnf.opt (Abnf.xch 0x20)]
def b64quad : Abnf.Rx := Abnf.seqs [b64, b64, b64, b64]
def b64finalquad : Abnf.Rx := Abnf.seqs [b64, b64, b64, b64char]
def padded16 : Abnf.Rx := Abnf.seqs [b64, b64, b16, Abnf.xch 0x3D]
def padded8 : Abnf.Rx := Abnf.seqs [b64, b04, Abnf.xch 0x3D, Abnf.opt (Abnf.xch 0x20), Abnf.xch 0x3D]
def base64Grammar : Abnf.Rx :=
  Abnf.opt (Abnf.seqs [Abnf.star b64quad, Abnf.alts [b64finalquad, padded16, padded8]])

/-- Six-bit value of a Base64 character (RFC 2045 Table 1). -/
def b64Val (c : Char) : Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then c.toNat - 65
  else if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 71
  else if '0' ≤ c ∧ c ≤ '9' then c.toNat + 4
  else if c = '+' then 62 else 63

/-- RFC 2045 decoding: concatenate the six-bit groups, emit octets; pad characters and the
    (grammar-zero) leftover bits are dropped. -/
def b64DecodeAux : List Char → Nat → Nat → List Nat
  | [], _, _ => []
  | c :: cs, acc, bits =>
    if c = ' ' ∨ c = '=' then b64DecodeAux cs acc bits
    else
      let acc' := acc * 64 + b64Val c
      if bits + 6 ≥ 8 then
        (acc' / 2 ^ (bits + 6 - 8)) % 256 :: b64DecodeAux cs (acc' % 2 ^ (bits + 6 - 8)) (bits + 6 - 8)
      else b64DecodeAux cs acc' (bits + 6)

def b64Decode (s : String) : List Nat := b64DecodeAux s.toList 0 0

theorem b64DecodeAux_lt : ∀ (cs : List Char) (acc bits : Nat), ∀ x ∈ b64DecodeAux cs acc bits, x < 256
  | [], _, _ => by simp [b64DecodeAux]
  | c :: cs, acc, bits => by
    unfold b64DecodeAux
    split
    · exact b64DecodeAux_lt cs acc bits
    · split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.mod_lt _ (by decide)
        · exact b64DecodeAux_lt cs _ _ x hx
      · exact b64DecodeAux_lt cs _ _

/-- XSD 1.1 Part 2, 3.3.16 base64Binary: "The lexical mapping for base64Binary is as given in
    [RFC 2045] and [RFC 3548]"; values are finite sequences of octets. -/
def dtBase64Binary : Datatype where
  Val := List Nat
  valSpace v := ∀ x ∈ v, x < 256
  veq := Eq
  veq_equiv := eqEquiv (List Nat)
  lexSpace s := Abnf.accepts base64Grammar s = true
  l2v s v := Abnf.accepts base64Grammar s = true ∧ v = b64Decode s
  l2v_lex := fun _ _ h => h.1
  l2v_val := fun _ _ h => by rw [h.2]; exact b64DecodeAux_lt _ _ _
  l2v_total := fun s h => ⟨_, h, rfl⟩
  l2v_unique := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

/-- The XSD types defined concretely above. -/
def xsdConcrete : XsdType → Option Datatype
  | .decimal => some dtDecimal
  | .anyURI => some dtAnyURI
  | .language => some dtLanguage
  | .NMTOKEN => some dtNMTOKEN
  | .Name => some dtName
  | .NCName => some dtNCName
  | .base64Binary => some dtBase64Binary
  | .string => some dtString
  | .normalizedString => some dtNormalizedString
  | .token => some dtToken
  | .boolean => some dtBoolean
  | .integer => some dtInteger
  | .nonPositiveInteger => some dtNonPositiveInteger
  | .negativeInteger => some dtNegativeInteger
  | .nonNegativeInteger => some dtNonNegativeInteger
  | .positiveInteger => some dtPositiveInteger
  | .long => some dtLong
  | .int => some dtInt
  | .short => some dtShort
  | .byte => some dtByte
  | .unsignedLong => some dtUnsignedLong
  | .unsignedInt => some dtUnsignedInt
  | .unsignedShort => some dtUnsignedShort
  | .unsignedByte => some dtUnsignedByte
  | .hexBinary => some dtHexBinary
  | _ => none

/-- Parameters for the RDF-compatible XSD types that are not defined concretely (float,
    double, date, time, dateTime, dateTimeStamp, gYear, gMonth, gDay, gYearMonth, gMonthDay,
    duration, yearMonthDuration, dayTimeDuration): the XSD 1.1 Part 2 datatypes, one per table
    row, agreeing with the concrete definitions where those exist. -/
structure XsdParams where
  dt : XsdType → Datatype
  agrees : ∀ t d, xsdConcrete t = some d → dt t = d

/-! ## 5.2 rdf:HTML and 5.3 rdf:XMLLiteral -/

/-- Parameters for DOM4, the HTML5 fragment parsing algorithm, XML well-formedness and
    exclusive XML canonicalization.  `Frag` is the set of DOM `DocumentFragment` nodes. -/
structure DomParams where
  Frag : Type
  /-- "A.isEqualNode(B) returns true" -/
  isEqualNode : Frag → Frag → Prop
  isEqualNode_equiv : Equivalence isEqualNode
  /-- "domfrag [is] a DOM DocumentFragment whose childNodes attribute is equal to domnodes",
      where domnodes results "from applying the HTML fragment parsing algorithm [HTML5] to
      the input string, without a context element" -/
  htmlFragment : String → Frag
  /-- `domfrag.normalize()` -/
  normalize : Frag → Frag
  /-- "the set of all strings which are well-balanced, self-contained XML content [XML10];
      and for which embedding between an arbitrary XML start tag and an end tag yields a
      document conforming to XML Namespaces [XML-NAMES]" -/
  xmlWellFormed : String → Prop
  /-- "a DOM DocumentFragment node corresponding to the input string" -/
  xmlFragment : String → Frag
  /-- the canonical mapping: exclusive XML canonicalization (with comments, with empty
      InclusiveNamespaces PrefixList) -/
  canonical : Frag → String
  /-- a canonical lexical form is in the lexical space ... -/
  canonical_lex : ∀ s, xmlWellFormed s → xmlWellFormed (canonical (normalize (xmlFragment s)))
  /-- ... and maps back to the same value (the XSD notion of canonical mapping). -/
  canonical_inv : ∀ s, xmlWellFormed s →
    isEqualNode (normalize (xmlFragment (canonical (normalize (xmlFragment s)))))
      (normalize (xmlFragment s))

/-- Section 5.2 (non-normative): the rdf:HTML datatype.  Lexical space: "the set of Unicode
    strings"; value space: DocumentFragment nodes with equality `isEqualNode`; mapping:
    parse, wrap in a fragment, `normalize()`. -/
def htmlDatatype (D : DomParams) : Datatype where
  Val := D.Frag
  valSpace v := ∃ s, v = D.normalize (D.htmlFragment s)
  veq := D.isEqualNode
  veq_equiv := D.isEqualNode_equiv
  lexSpace _ := True
  l2v s v := v = D.normalize (D.htmlFragment s)
  l2v_lex := fun _ _ _ => trivial
  l2v_val := fun s _ h => ⟨s, h⟩
  l2v_total := fun _ _ => ⟨_, rfl⟩
  l2v_unique := fun _ _ _ h1 h2 => h1.trans h2.symm

/-- Section 5.3 (non-normative): the rdf:XMLLiteral datatype. -/
def xmlLiteralDatatype (D : DomParams) : Datatype where
  Val := D.Frag
  valSpace v := ∃ s, D.xmlWellFormed s ∧ v = D.normalize (D.xmlFragment s)
  veq := D.isEqualNode
  veq_equiv := D.isEqualNode_equiv
  lexSpace := D.xmlWellFormed
  l2v s v := D.xmlWellFormed s ∧ v = D.normalize (D.xmlFragment s)
  l2v_lex := fun _ _ h => h.1
  l2v_val := fun s _ h => ⟨s, h.1, h.2⟩
  l2v_total := fun s h => ⟨_, h, rfl⟩
  l2v_unique := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

/-- Section 5.3: "The canonical mapping defines a canonical lexical form for each member of
    the value space": the canonical form of a value is in the lexical space and maps back to
    an equal value. -/
theorem xmlLiteral_canonical (D : DomParams) (s : String) (h : D.xmlWellFormed s) :
    (xmlLiteralDatatype D).lexSpace (D.canonical (D.normalize (D.xmlFragment s))) ∧
    D.isEqualNode (D.normalize (D.xmlFragment (D.canonical (D.normalize (D.xmlFragment s)))))
      (D.normalize (D.xmlFragment s)) :=
  ⟨D.canonical_lex s h, D.canonical_inv s h⟩

/-! ## 5.4 Datatype IRIs -/

/-- Section 5.4: a choice of recognized datatype IRIs satisfying "If any IRI of the form
    http://www.w3.org/2001/XMLSchema#xxx is recognized, it MUST refer to the RDF-compatible
    XSD type named xsd:xxx for every XSD type listed in section 5.1", and the allocation of
    the IRIs `rdf:XMLLiteral` and `rdf:HTML` to their (non-normative) datatypes.  "RDF
    processors are not required to recognize datatype IRIs": any subset may be recognized
    (`Recognition.empty`). -/
structure Recognition (X : XsdParams) (D : DomParams) where
  lookup : RecognizedMap
  xsd_fixed : ∀ t : XsdType, lookup t.iri ≠ none → lookup t.iri = some (X.dt t)
  xml_fixed : lookup rdfXMLLiteral ≠ none → lookup rdfXMLLiteral = some (xmlLiteralDatatype D)
  html_fixed : lookup rdfHTML ≠ none → lookup rdfHTML = some (htmlDatatype D)

/-- The processor that recognizes no datatype IRI. -/
def Recognition.empty (X : XsdParams) (D : DomParams) : Recognition X D where
  lookup _ := none
  xsd_fixed _ h := absurd rfl h
  xml_fixed h := absurd rfl h
  html_fixed h := absurd rfl h

/-- The processor that recognizes exactly the concretely defined XSD types (no `XsdParams`
    needed for them). -/
def concreteMap : RecognizedMap := fun i =>
  match XsdType.all.find? (fun t => t.iri == i) with
  | some t => xsdConcrete t
  | none => none

/-- Section 5.4, "Recognized IRIs have fixed referents": every IRI recognized by
    `concreteMap` refers to the datatype named by its XSD local name. -/
theorem concreteMap_fixed (t : XsdType) (d : Datatype) (h : xsdConcrete t = some d) :
    concreteMap t.iri = some d := by
  cases t <;> simp [xsdConcrete] at h <;> subst h <;> rfl

/-! ### Checks against the document's examples -/

/-- Section 5, the xsd:boolean example: lexical space {"true","false","1","0"}. -/
theorem boolean_lexical_space (s : String) :
    dtBoolean.lexSpace s ↔ s ∈ ["true", "false", "1", "0"] := by
  simp [dtBoolean]

/-- Section 5, the xsd:boolean example: the lexical-to-value mapping is exactly
    {<"true",true>, <"false",false>, <"1",true>, <"0",false>}. -/
theorem boolean_l2v (s : String) (v : Bool) :
    dtBoolean.l2v s v ↔ (s, v) ∈ [("true", true), ("false", false), ("1", true), ("0", false)] := by
  simp [dtBoolean]

/-- Section 5, the table "literals of type xsd:boolean": `<"1", xsd:boolean>` has value true. -/
theorem boolean_literal_table :
    LiteralValue concreteMap ⟨"true", XsdType.boolean.iri, none⟩ (.typed dtBoolean true) ∧
    LiteralValue concreteMap ⟨"false", XsdType.boolean.iri, none⟩ (.typed dtBoolean false) ∧
    LiteralValue concreteMap ⟨"1", XsdType.boolean.iri, none⟩ (.typed dtBoolean true) ∧
    LiteralValue concreteMap ⟨"0", XsdType.boolean.iri, none⟩ (.typed dtBoolean false) := by
  have hm : concreteMap XsdType.boolean.iri = some dtBoolean := concreteMap_fixed _ _ rfl
  exact ⟨.typed rfl hm (by simp [dtBoolean]), .typed rfl hm (by simp [dtBoolean]),
    .typed rfl hm (by simp [dtBoolean]), .typed rfl hm (by simp [dtBoolean])⟩

/-- Section 3.3: `"1"^^xsd:integer` and `"01"^^xsd:integer` "denote the same value, but are
    not the same literal RDF terms and are not term-equal because their lexical form
    differs". -/
theorem section33_example :
    let l1 : Literal := ⟨"1", XsdType.integer.iri, none⟩
    let l2 : Literal := ⟨"01", XsdType.integer.iri, none⟩
    SameValue concreteMap l1 l2 ∧ ¬ l1.TermEq l2 := by
  intro l1 l2
  have hm : concreteMap XsdType.integer.iri = some dtInteger := concreteMap_fixed _ _ rfl
  refine ⟨Or.inr ⟨dtInteger, (1 : Int), (1 : Int), .typed rfl hm ?_, .typed rfl hm ?_, rfl⟩, ?_⟩
  · exact ⟨by decide, by simp [inRange]⟩
  · exact ⟨by decide, by simp [inRange]⟩
  · rintro ⟨h, _⟩; revert h; decide

/-- Section 3.3, ill-typed literals: "abc"^^xsd:integer and "128"^^xsd:byte have no value. -/
theorem illTyped_examples :
    IllTyped concreteMap ⟨"abc", XsdType.integer.iri, none⟩ ∧
    IllTyped concreteMap ⟨"128", XsdType.byte.iri, none⟩ ∧
    ¬ IllTyped concreteMap ⟨"127", XsdType.byte.iri, none⟩ := by
  have hi : concreteMap XsdType.integer.iri = some dtInteger := concreteMap_fixed _ _ rfl
  have hb : concreteMap XsdType.byte.iri = some dtByte := concreteMap_fixed _ _ rfl
  refine ⟨⟨rfl, dtInteger, hi, ?_⟩, ⟨rfl, dtByte, hb, ?_⟩, ?_⟩
  · rintro ⟨n, h, _⟩
    have h' : parseInteger "abc" = some n := h
    rw [(by decide : parseInteger "abc" = none)] at h'; cases h'
  · rintro ⟨n, h, h2⟩
    have h' : parseInteger "128" = some n := h
    have : n = 128 := Option.some.inj (h'.symm.trans (by decide : parseInteger "128" = some 128))
    subst this
    exact absurd (h2.2 127 rfl) (by decide)
  · rintro ⟨_, d, hd, hn⟩
    rw [hb] at hd; cases hd
    exact hn ⟨127, by decide, by simp [inRange]⟩

/-- Section 3.3: a literal whose datatype IRI is not recognized has no value defined by the
    specification. -/
theorem unrecognized_example :
    ValueUndefined concreteMap ⟨"2001-01-01", XsdType.date.iri, none⟩ := by
  refine ⟨rfl, ?_⟩
  unfold concreteMap; simp [XsdType.all, XsdType.iri, xsdConcrete]
  decide

/-- Section 3.3: the value of `"chat"@FR` is the pair ("chat", "fr"): "The value space of
    language tags is always in lower case." -/
theorem lang_value_example :
    LiteralValue concreteMap (Literal.langString "chat" "FR") (.langPair "chat" "fr") :=
  LiteralValue.lang (t := "FR") rfl

/-- Section 5.1: xsd:string "(but not all Unicode character strings)": the string containing
    U+0000 is not in the lexical space, an ordinary string is. -/
theorem string_not_all_unicode :
    ¬ dtString.lexSpace "\x00" ∧ dtString.lexSpace "abc" := by
  constructor
  · intro h; have := h '\x00' (by decide); revert this; decide
  · intro c hc; revert c; decide

/-- The integer table: the bounds are as listed in section 5.1. -/
theorem integer_ranges :
    dtByte.lexSpace "-128" ∧ ¬ dtByte.lexSpace "-129" ∧
    dtUnsignedByte.lexSpace "255" ∧ ¬ dtUnsignedByte.lexSpace "256" ∧ ¬ dtUnsignedByte.lexSpace "-1" ∧
    dtPositiveInteger.lexSpace "+1" ∧ ¬ dtPositiveInteger.lexSpace "0" ∧
    dtNonNegativeInteger.lexSpace "0" ∧ dtNegativeInteger.lexSpace "-1" ∧ ¬ dtNegativeInteger.lexSpace "0" ∧
    dtNonPositiveInteger.lexSpace "-0" ∧
    dtUnsignedLong.lexSpace "18446744073709551615" ∧ ¬ dtUnsignedLong.lexSpace "18446744073709551616" := by
  have key : ∀ (lo hi : Option Int) (s : String) (n : Int), parseInteger s = some n →
      ((intDatatype lo hi).lexSpace s ↔ inRange lo hi n) := by
    intro lo hi s n h
    simp only [intDatatype]
    constructor
    · rintro ⟨m, hm, hr⟩; rw [h] at hm; cases hm; exact hr
    · intro hr; exact ⟨n, h, hr⟩
  refine ⟨(key _ _ "-128" (-128) (by decide)).mpr (by simp [inRange]),
    fun h => by have := (key _ _ "-129" (-129) (by decide)).mp h; simp [inRange] at this,
    (key _ _ "255" 255 (by decide)).mpr (by simp [inRange]),
    fun h => by have := (key _ _ "256" 256 (by decide)).mp h; simp [inRange] at this,
    fun h => by have := (key _ _ "-1" (-1) (by decide)).mp h; simp [inRange] at this,
    (key _ _ "+1" 1 (by decide)).mpr (by simp [inRange]),
    fun h => by have := (key _ _ "0" 0 (by decide)).mp h; simp [inRange] at this,
    (key _ _ "0" 0 (by decide)).mpr (by simp [inRange]),
    (key _ _ "-1" (-1) (by decide)).mpr (by simp [inRange]),
    fun h => by have := (key _ _ "0" 0 (by decide)).mp h; simp [inRange] at this,
    (key _ _ "-0" 0 (by decide)).mpr (by simp [inRange]),
    (key _ _ "18446744073709551615" 18446744073709551615 (by decide)).mpr (by simp [inRange]),
    fun h => by
      have := (key _ _ "18446744073709551616" 18446744073709551616 (by decide)).mp h
      simp [inRange] at this⟩

/-- xsd:hexBinary: "0FB8" has the octets 15, 184; odd length is not in the lexical space. -/
theorem hexBinary_example :
    dtHexBinary.l2v "0FB8" [15, 184] ∧ ¬ dtHexBinary.lexSpace "0FB" ∧ ¬ dtHexBinary.lexSpace "0G" := by
  have e1 : parseHex "0FB".toList = none := by decide
  have e2 : parseHex "0G".toList = none := by decide
  refine ⟨(by decide : parseHex "0FB8".toList = some [15, 184]), ?_, ?_⟩
  · rintro ⟨v, h⟩; rw [e1] at h; cases h
  · rintro ⟨v, h⟩; rw [e2] at h; cases h

/-! ### Checks of the types added in the completion pass -/

/-- XSD 1.1 Part 2, 3.3.3.1, the examples "'-1.23', '12678967.543233', '+100000.00', '210'"
    are in the lexical space (with their usual values); "1.0", "01" and "1" have the same
    value; ".", "" and "1e3" are not decimal numerals. -/
theorem decimal_examples :
    parseDecimal "-1.23" = some (-123, 2) ∧ parseDecimal "12678967.543233" = some (12678967543233, 6) ∧
    parseDecimal "+100000.00" = some (100000, 0) ∧ parseDecimal "210" = some (210, 0) ∧
    parseDecimal "1.0" = parseDecimal "01" ∧ parseDecimal "01" = parseDecimal "1" ∧
    parseDecimal ".5" = some (5, 1) ∧ parseDecimal "5." = some (5, 0) ∧
    parseDecimal "." = none ∧ parseDecimal "" = none ∧ parseDecimal "1e3" = none := by
  decide +kernel

/-- base64Binary: "Zm9v" is the three octets of "foo", padding forms decode to two and one
    octets, single spaces after characters are allowed; a non-multiple of four, a final
    character with non-zero spare bits and a misplaced "=" are not in the lexical space. -/
theorem base64_examples :
    Abnf.accepts base64Grammar "Zm9v" = true ∧ b64Decode "Zm9v" = [102, 111, 111] ∧
    Abnf.accepts base64Grammar "Zm8=" = true ∧ b64Decode "Zm8=" = [102, 111] ∧
    Abnf.accepts base64Grammar "Zg==" = true ∧ b64Decode "Zg==" = [102] ∧
    Abnf.accepts base64Grammar "Zm 9v" = true ∧ Abnf.accepts base64Grammar "" = true ∧
    Abnf.accepts base64Grammar "Zm9" = false ∧ Abnf.accepts base64Grammar "Zh==" = false ∧
    Abnf.accepts base64Grammar "Z=g=" = false := by decide +kernel

/-- Name, NCName, NMTOKEN, language. -/
theorem name_examples :
    Abnf.accepts xmlName "xs:foo" = true ∧ Abnf.accepts xmlName "1a" = false ∧
    Abnf.accepts xmlNmtoken "1a" = true ∧ Abnf.accepts xmlName "_é1" = true ∧
    Abnf.accepts languagePattern "en-US" = true ∧ Abnf.accepts languagePattern "abcdefghi" = false ∧
    Abnf.accepts languagePattern "de-1901" = true := by decide +kernel

theorem ncname_example : dtNCName.lexSpace "_a1" ∧ ¬ dtNCName.lexSpace "xs:foo" := by
  refine ⟨⟨by decide +kernel, by decide⟩, fun h => h.2 (by decide)⟩

/-- With the extended table, xsd:decimal literals get values: `"1.50"^^xsd:decimal` and
    `"1.5"^^xsd:decimal` have the same value (15, 1), i.e. 15 / 10, `"1.5e0"^^xsd:decimal` is ill-typed. -/
theorem decimal_literals :
    LiteralValue concreteMap ⟨"1.50", XsdType.decimal.iri, none⟩ (.typed dtDecimal ((15 : Int), 1)) ∧
    LiteralValue concreteMap ⟨"1.5", XsdType.decimal.iri, none⟩ (.typed dtDecimal ((15 : Int), 1)) ∧
    IllTyped concreteMap ⟨"1.5e0", XsdType.decimal.iri, none⟩ := by
  have hm : concreteMap XsdType.decimal.iri = some dtDecimal := concreteMap_fixed _ _ rfl
  refine ⟨.typed rfl hm (show parseDecimal "1.50" = some ((15 : Int), 1) by decide +kernel),
    .typed rfl hm (show parseDecimal "1.5" = some ((15 : Int), 1) by decide +kernel), ⟨rfl, dtDecimal, hm, ?_⟩⟩
  rintro ⟨v, h⟩
  have h' : parseDecimal "1.5e0" = some v := h
  rw [(by decide +kernel : parseDecimal "1.5e0" = none)] at h'
  cases h'

end Owl2Verify.SemWeb.Full.RdfConcepts
