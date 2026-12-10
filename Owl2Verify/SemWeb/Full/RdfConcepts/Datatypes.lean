import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax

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
    concretely: xsd:string, normalizedString, token, boolean, the thirteen integer types and
    hexBinary.  The other RDF-compatible XSD types (decimal, float, double, dates and times,
    durations, base64Binary, anyURI, language, NMTOKEN, Name, NCName) come from `XsdParams`.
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

/-- The XSD types defined concretely above. -/
def xsdConcrete : XsdType → Option Datatype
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

/-- Parameters for the RDF-compatible XSD types that are not defined concretely (decimal,
    float, double, date/time types, durations, base64Binary, anyURI, language, NMTOKEN, Name,
    NCName): the XSD 1.1 Part 2 datatypes, one per table row, agreeing with the concrete
    definitions where those exist. -/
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

end Owl2Verify.SemWeb.Full.RdfConcepts
