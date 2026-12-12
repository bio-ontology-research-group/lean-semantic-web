/-!
  Owl2Verify.SemWeb.Full.FhirRdf.Basics

  Complete Lean translation of the FHIR RDF Representation page of HL7 FHIR R5 (v5.0.0,
  generated 26 March 2023, https://hl7.org/fhir/R5/rdf.html, section 2.1.6.6), part 1 of 4:

  * a local RDF model (terms, triples, graphs) and the IRIs FHIR RDF uses (2.1.6.6.2,
    2.1.6.6.3);
  * the media types `application/fhir+turtle` and `text/shex` (2.1.6.6.3);
  * the twenty FHIR primitive types of the Datatypes page (2.1.28.0.1) with their XML Schema
    representations, the XSD types named by 2.1.6.6.3.6, and the datatypes the published
    ShEx schema `fhir.shex` requires;
  * lexical recognisers for every primitive type (the regexes of 2.1.28.0.1, which that page
    calls informative, plus the prose constraints: valid dates, ranges, length limits);
  * the choice of XSD datatype for a `fhir:v` literal (2.1.6.6.3.6), as a parameter
    (`TypingPolicy`) with two instances: the list of 2.1.6.6.3.6 read literally, and the
    datatypes of `fhir.shex`.

  No other `Owl2Verify` module is imported.  Coverage: audit/semweb/coverage/fhir-rdf.md.
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf

/-! ## Character-list helpers (structural recursion, so `decide` can evaluate them) -/

/-- `l` starts with `p`. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

def strStartsWith (s p : String) : Bool := startsWithL s.toList p.toList

/-- ASCII digit. -/
def isDig (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- ASCII letter. -/
def isAsciiAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- The regex class `\s` (space, tab, line feed, form feed, carriage return). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12

/-- Split off the longest prefix of digits. -/
def spanDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if isDig c then let r := spanDigits cs; (c :: r.1, r.2) else ([], c :: cs)

/-- Decimal value of a digit list. -/
def digitsVal (l : List Char) : Nat :=
  l.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

theorem spanDigits_append (l : List Char) : (spanDigits l).1 ++ (spanDigits l).2 = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    unfold spanDigits
    by_cases h : isDig c = true
    · simp [h, ih]
    · simp [h]

/-! ## RDF terms and graphs (local model; RDF 1.1 Concepts is referenced by the page) -/

/-- An RDF term.  `lit lex none` is a simple literal (an `xsd:string` in RDF 1.1);
    `lit lex (some d)` has datatype IRI `d`.  Language-tagged literals do not occur in FHIR
    RDF (no FHIR rule produces them) and are not modelled.  Blank nodes are numbered. -/
inductive Term where
  | iri (s : String)
  | bnode (n : Nat)
  | lit (lex : String) (dt : Option String)
  deriving DecidableEq, Repr

/-- An RDF triple; the predicate is an IRI. -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, as a list of triples (compare with `sameGraph` for set equality). -/
abbrev Graph := List Triple

/-- Set equality of two graphs (each triple of one is in the other). -/
def sameGraph (g h : Graph) : Bool := g.all (fun t => h.contains t) && h.all (fun t => g.contains t)

/-- `Term.isLit`. -/
def Term.isLit : Term → Bool
  | .lit _ _ => true
  | _ => false

/-! ## Namespaces and IRIs used by FHIR RDF -/

/-- 2.1.6.6.2 `PREFIX fhir: <http://hl7.org/fhir/>`. -/
def fhirNs : String := "http://hl7.org/fhir/"
/-- A name in the FHIR namespace. -/
def fhir (n : String) : String := fhirNs ++ n
/-- 2.1.6.6.2 `PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>`. -/
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
/-- 2.1.6.6.2 `PREFIX owl: <http://www.w3.org/2002/07/owl#>`. -/
def owlNs : String := "http://www.w3.org/2002/07/owl#"
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- `rdf:type`, written `a` in Turtle. -/
def rdfType : String := rdfNs ++ "type"
/-- 2.1.6.6.3.5 RDF collections: `rdf:first`, `rdf:rest`, `rdf:nil`. -/
def rdfFirst : String := rdfNs ++ "first"
def rdfRest : String := rdfNs ++ "rest"
def rdfNil : String := rdfNs ++ "nil"
/-- 2.1.6.6.3.1 `fhir:nodeRole` and `fhir:treeRoot`. -/
def fhirNodeRole : String := fhir "nodeRole"
def fhirTreeRoot : String := fhir "treeRoot"
/-- 2.1.6.6.3.6 `fhir:v`, "the only FHIR property that directly holds an RDF literal". -/
def fhirV : String := fhir "v"
/-- 2.1.6.6.3.7 `fhir:link`, the optional direct link to the target of a reference. -/
def fhirLink : String := fhir "link"
/-- 2.1.6.6.3.12 `fhir:modifierExtensionClass` and `fhir:modifierExtensionProperty`. -/
def fhirModifierExtensionClass : String := fhir "modifierExtensionClass"
def fhirModifierExtensionProperty : String := fhir "modifierExtensionProperty"
/-- 2.1.6.6.2 ontology header vocabulary. -/
def owlOntology : String := owlNs ++ "Ontology"
def owlImports : String := owlNs ++ "imports"
def owlVersionIRI : String := owlNs ++ "versionIRI"

/-! ## Media types (2.1.6.6.3) -/

/-- "the use of Turtle for FHIR RDF uses the specialized media type application/fhir+turtle". -/
def fhirTurtleMediaType : String := "application/fhir+turtle"
/-- "the standard media type for Turtle is text/turtle". -/
def turtleMediaType : String := "text/turtle"
/-- "The media type for ShEx is text/shex." -/
def shexMediaType : String := "text/shex"

/-- "FHIR RDF mandates support specifically for Turtle": a FHIR RDF processor's supported
    syntaxes include Turtle (served as `application/fhir+turtle`). -/
def SupportsTurtle (mediaTypes : List String) : Prop := fhirTurtleMediaType ∈ mediaTypes

/-! ## XML Schema datatypes -/

/-- The XML Schema datatypes that occur in 2.1.6.6.3.6, in the XML Representation column of
    the Datatypes page (2.1.28.0.1), and in `fhir.shex`. -/
inductive XsdType where
  | string | boolean | int | integer | long | decimal | double | base64Binary
  | dateTime | date | gYear | gYearMonth | time | anyURI | token
  | positiveInteger | nonNegativeInteger
  deriving DecidableEq, Repr

/-- Local name of an XSD datatype. -/
def XsdType.name : XsdType → String
  | .string => "string" | .boolean => "boolean" | .int => "int" | .integer => "integer"
  | .long => "long" | .decimal => "decimal" | .double => "double"
  | .base64Binary => "base64Binary" | .dateTime => "dateTime" | .date => "date"
  | .gYear => "gYear" | .gYearMonth => "gYearMonth" | .time => "time" | .anyURI => "anyURI"
  | .token => "token" | .positiveInteger => "positiveInteger"
  | .nonNegativeInteger => "nonNegativeInteger"

/-- IRI of an XSD datatype. -/
def XsdType.iri (t : XsdType) : String := xsdNs ++ t.name

/-- 2.1.6.6.3.6 "if applicable, one of the following schema types: boolean, integer, decimal,
    base64Binary, dateTime, date, gYear, gYearMonth, time". -/
def rdfListedTypes : List XsdType :=
  [.boolean, .integer, .decimal, .base64Binary, .dateTime, .date, .gYear, .gYearMonth, .time]

/-! ## FHIR primitive types (Datatypes page, 2.1.28.0.1) -/

/-- The primitive types of the Datatypes page (2.1.28.0.1 table "Primitive Types"). `xhtml`
    is a special-purpose type and is handled separately (`Kind.xhtml` in `Model`). -/
inductive PrimType where
  | base64Binary | boolean | canonical | code | date | dateTime | decimal | id | instant
  | integer | integer64 | markdown | oid | positiveInt | string | time | unsignedInt
  | uri | url | uuid
  deriving DecidableEq, Repr

/-- All primitive types. -/
def PrimType.all : List PrimType :=
  [.base64Binary, .boolean, .canonical, .code, .date, .dateTime, .decimal, .id, .instant,
   .integer, .integer64, .markdown, .oid, .positiveInt, .string, .time, .unsignedInt,
   .uri, .url, .uuid]

/-- The FHIR name of a primitive type (also its class local name, `fhir:string` etc.). -/
def PrimType.name : PrimType → String
  | .base64Binary => "base64Binary" | .boolean => "boolean" | .canonical => "canonical"
  | .code => "code" | .date => "date" | .dateTime => "dateTime" | .decimal => "decimal"
  | .id => "id" | .instant => "instant" | .integer => "integer" | .integer64 => "integer64"
  | .markdown => "markdown" | .oid => "oid" | .positiveInt => "positiveInt"
  | .string => "string" | .time => "time" | .unsignedInt => "unsignedInt" | .uri => "uri"
  | .url => "url" | .uuid => "uuid"

/-- Look a primitive type up by name. -/
def PrimType.ofName (n : String) : Option PrimType := PrimType.all.find? (·.name == n)

/-- Specialisation among primitive types ("url and canonical are specializations of uri";
    the `EXTENDS` clauses of `fhir.shex`: code, id, markdown extend string; canonical, oid,
    url, uuid extend uri; positiveInt, unsignedInt extend integer). -/
def PrimType.parent : PrimType → Option PrimType
  | .code | .id | .markdown => some .string
  | .canonical | .oid | .url | .uuid => some .uri
  | .positiveInt | .unsignedInt => some .integer
  | _ => none

/-- 2.1.28.0.1 column "XML Representation" (the XSD type or union of types of the value). -/
def xmlRepresentation : PrimType → List XsdType
  | .base64Binary => [.base64Binary]
  | .boolean => [.boolean]            -- "except that 0 and 1 are not valid values"
  | .canonical => [.anyURI]
  | .code => [.token]
  | .date => [.date, .gYearMonth, .gYear]
  | .dateTime => [.dateTime, .date, .gYearMonth, .gYear]
  | .decimal => [.decimal, .double]
  | .id => [.string]
  | .instant => [.dateTime]
  | .integer => [.int]                 -- "except that leading 0 digits are not allowed"
  | .integer64 => [.long]
  | .markdown => [.string]
  | .oid => [.anyURI]
  | .string => [.string]
  | .positiveInt => [.positiveInteger]
  | .time => [.time]
  | .unsignedInt => [.nonNegativeInteger]
  | .uri => [.anyURI]
  | .url => [.anyURI]
  | .uuid => [.anyURI]

/-- The datatypes `fhir.shex` (R5) allows for `fhir:v` of each primitive shape, after
    following `EXTENDS` (e.g. `<positiveInt> EXTENDS @<integer>`, `<integer>` has
    `fhir:v xsd:int`). -/
def shexDatatypes : PrimType → List XsdType
  | .base64Binary => [.base64Binary]
  | .boolean => [.boolean]
  | .date => [.gYear, .gYearMonth, .date]
  | .dateTime => [.gYear, .gYearMonth, .date, .dateTime]
  | .decimal => [.decimal, .double]
  | .instant => [.dateTime]
  | .integer => [.int]
  | .integer64 => [.long]
  | .string => [.string]
  | .time => [.time]
  | .uri => [.anyURI]
  | .code | .id | .markdown => [.string]
  | .canonical | .oid | .url | .uuid => [.anyURI]
  | .positiveInt | .unsignedInt => [.int]

/-- The ShEx table is inherited along `EXTENDS`. -/
theorem shexDatatypes_parent :
    ∀ p ∈ PrimType.all, ∀ q, p.parent = some q → shexDatatypes p = shexDatatypes q := by
  intro p hp q hq
  simp [PrimType.all] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp [PrimType.parent] at hq <;> subst hq <;> rfl

/-! ## Lexical forms of the primitive types (2.1.28.0.1 regexes and prose) -/

/-- Year `([0-9]([0-9]([0-9][1-9]|[1-9]0)|[1-9]00)|[1-9]000)`: four digits, not `0000`. -/
def yearOk (a b c d : Char) : Bool :=
  isDig a && isDig b && isDig c && isDig d && !(a == '0' && b == '0' && c == '0' && d == '0')

/-- Month `(0[1-9]|1[0-2])`. -/
def monthOk (a b : Char) : Bool :=
  (a == '0' && '1' ≤ b && b ≤ '9') || (a == '1' && '0' ≤ b && b ≤ '2')

/-- Day `(0[1-9]|[1-2][0-9]|3[0-1])`. -/
def dayOk (a b : Char) : Bool :=
  (a == '0' && '1' ≤ b && b ≤ '9') || (('1' ≤ a && a ≤ '2') && isDig b) ||
  (a == '3' && (b == '0' || b == '1'))

/-- Gregorian leap year. -/
def leap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Days in a month. -/
def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- "Dates SHALL be valid dates." -/
def validDate (y m d : Nat) : Bool := 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysIn y m

/-- Hour `([01][0-9]|2[0-3])`, minute `[0-5][0-9]`, second `([0-5][0-9]|60)` (leap seconds
    are allowed). -/
def hourOk (a b : Char) : Bool := ((a == '0' || a == '1') && isDig b) || (a == '2' && '0' ≤ b && b ≤ '3')
def minOk (a b : Char) : Bool := '0' ≤ a && a ≤ '5' && isDig b
def secOk (a b : Char) : Bool := minOk a b || (a == '6' && b == '0')

/-- Optional fraction `(\.[0-9]{1,9})?`; returns the rest. -/
def fracOpt : List Char → Option (List Char)
  | '.' :: rest =>
    let r := spanDigits rest
    if 1 ≤ r.1.length && r.1.length ≤ 9 then some r.2 else none
  | l => some l

/-- `hh:mm:ss(.fff)?`; returns the rest. -/
def timeCore : List Char → Option (List Char)
  | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: rest =>
    if hourOk h1 h2 && minOk m1 m2 && secOk s1 s2 then fracOpt rest else none
  | _ => none

/-- Time-zone offset `(Z|(\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00))`, the whole remainder. -/
def tzOk : List Char → Bool
  | ['Z'] => true
  | [s, a, b, ':', c, d] =>
    (s == '+' || s == '-') &&
      ((((a == '0' && isDig b) || (a == '1' && '0' ≤ b && b ≤ '3')) && minOk c d) ||
       (a == '1' && b == '4' && c == '0' && d == '0'))
  | _ => false

/-- Kinds of date-like lexical forms. -/
inductive DateForm where
  | year | yearMonth | fullDate | dateTimeTz
  deriving DecidableEq, Repr

/-- Classify a date / dateTime lexical form: `YYYY`, `YYYY-MM`, `YYYY-MM-DD` (a valid date) or
    `YYYY-MM-DDThh:mm:ss(.f)?` followed by a time-zone offset ("If hours and minutes are
    specified, a timezone offset SHALL be populated"). -/
def dateForm : List Char → Option DateForm
  | [a, b, c, d] => if yearOk a b c d then some .year else none
  | [a, b, c, d, '-', m1, m2] =>
    if yearOk a b c d && monthOk m1 m2 then some .yearMonth else none
  | a :: b :: c :: d :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: rest =>
    if yearOk a b c d && monthOk m1 m2 && dayOk d1 d2 &&
        validDate (digitsVal [a, b, c, d]) (digitsVal [m1, m2]) (digitsVal [d1, d2]) then
      match rest with
      | [] => some .fullDate
      | 'T' :: t =>
        match timeCore t with
        | some z => if tzOk z then some .dateTimeTz else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- `date`: "YYYY, YYYY-MM, or YYYY-MM-DD ... There SHALL be no timezone offset. Dates SHALL
    be valid dates." -/
def isDateLex (l : List Char) : Bool :=
  match dateForm l with
  | some .year | some .yearMonth | some .fullDate => true
  | _ => false

/-- `dateTime`: "YYYY, YYYY-MM, YYYY-MM-DD or YYYY-MM-DDThh:mm:ss+zz:zz". -/
def isDateTimeLex (l : List Char) : Bool := (dateForm l).isSome

/-- `instant`: "YYYY-MM-DDThh:mm:ss.sss+zz:zz ... SHALL specified at least to the second and
    SHALL include a timezone offset". -/
def isInstantLex (l : List Char) : Bool := dateForm l == some .dateTimeTz

/-- `time`: "hh:mm:ss ... A timezone offset SHALL NOT be present"; "24:00" is excluded by the
    hour pattern. -/
def isTimeLex (l : List Char) : Bool := timeCore l == some []

/-- Exponent part `[eE][+-]?[0-9]{1,9}` (the page writes `[0-9]{1,9}}`, Observation 3). -/
def expOk : List Char → Bool
  | [] => true
  | e :: rest =>
    (e == 'e' || e == 'E') &&
      (let r := match rest with
         | '+' :: x => x
         | '-' :: x => x
         | x => x
       let d := spanDigits r
       1 ≤ d.1.length && d.1.length ≤ 9 && d.2.isEmpty)

/-- `decimal`: `-?(0|[1-9][0-9]{0,17})(\.[0-9]{1,17})?([eE][+-]?[0-9]{1,9})?`. -/
def isDecimalLex (l : List Char) : Bool :=
  let l1 := match l with
    | '-' :: x => x
    | x => x
  let ip := spanDigits l1
  let intOk := ip.1 == ['0'] || (1 ≤ ip.1.length && ip.1.length ≤ 18 && ip.1.head? != some '0')
  intOk &&
    (match ip.2 with
     | '.' :: rest =>
       let fp := spanDigits rest
       1 ≤ fp.1.length && fp.1.length ≤ 17 && expOk fp.2
     | rest => expOk rest)

/-- Signed integer `[0]|[-+]?[1-9][0-9]*` as an integer value. -/
def intLexVal : List Char → Option Int
  | ['0'] => some 0
  | '-' :: d :: ds => if d != '0' && isDig d && (d :: ds).all isDig then some (-(digitsVal (d :: ds) : Int)) else none
  | '+' :: d :: ds => if d != '0' && isDig d && (d :: ds).all isDig then some (digitsVal (d :: ds) : Int) else none
  | d :: ds => if d != '0' && isDig d && (d :: ds).all isDig then some (digitsVal (d :: ds) : Int) else none
  | [] => none

/-- `integer`: "A signed integer in the range −2,147,483,648..2,147,483,647". -/
def isIntegerLex (l : List Char) : Bool :=
  match intLexVal l with
  | some v => decide (-2147483648 ≤ v) && decide (v ≤ 2147483647)
  | none => false

/-- `integer64`: "-9,223,372,036,854,775,808 to +9,223,372,036,854,775,807". -/
def isInteger64Lex (l : List Char) : Bool :=
  match intLexVal l with
  | some v => decide (-9223372036854775808 ≤ v) && decide (v ≤ 9223372036854775807)
  | none => false

/-- `positiveInt`: `[1-9][0-9]*`, "range 1..2,147,483,647". -/
def isPositiveIntLex : List Char → Bool
  | d :: ds => d != '0' && isDig d && ds.all isDig && digitsVal (d :: ds) ≤ 2147483647
  | [] => false

/-- `unsignedInt`: `[0]|([1-9][0-9]*)`, "range 0..2,147,483,647". -/
def isUnsignedIntLex (l : List Char) : Bool := l == ['0'] || isPositiveIntLex l

/-- `boolean`: `true|false`. -/
def isBooleanLex (l : List Char) : Bool := l == "true".toList || l == "false".toList

/-- `id`: `[A-Za-z0-9\-\.]{1,64}`. -/
def isIdLex (l : List Char) : Bool :=
  1 ≤ l.length && l.length ≤ 64 && l.all (fun c => isAsciiAlpha c || isDig c || c == '-' || c == '.')

/-- `code`: `[^\s]+( [^\s]+)*` ("at least one character and no leading or trailing
    whitespace, and ... no whitespace other than single spaces"). -/
def isCodeLex : List Char → Bool
  | [] => false
  | l =>
    let rec go (prevSpace : Bool) : List Char → Bool
      | [] => !prevSpace
      | ' ' :: r => !prevSpace && go true r
      | c :: r => !isWs c && go false r
    go true l

/-- `oid`: `urn:oid:[0-2](\.(0|[1-9][0-9]*))+`. -/
def isOidLex (l : List Char) : Bool :=
  startsWithL l "urn:oid:".toList &&
    (match l.drop 8 with
     | a :: rest =>
       ('0' ≤ a && a ≤ '2') && !rest.isEmpty &&
         (let rec arcs : Nat → List Char → Bool
            | 0, _ => false
            | _ + 1, [] => true
            | n + 1, '.' :: r =>
              let d := spanDigits r
              (d.1 == ['0'] || (d.1.head?.isSome && d.1.head? != some '0')) && arcs n d.2
            | _ + 1, _ => false
          arcs (rest.length + 1) rest)
     | [] => false)

/-- Lower-case hexadecimal digit. -/
def isLowerHex (c : Char) : Bool := isDig c || ('a' ≤ c && c ≤ 'f')

/-- `uuid`: `urn:uuid:[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}`. -/
def isUuidLex (l : List Char) : Bool :=
  startsWithL l "urn:uuid:".toList &&
    (let r := l.drop 9
     r.length == 36 &&
       (List.range 36).all (fun i =>
         if i == 8 || i == 13 || i == 18 || i == 23 then r.getD i ' ' == '-'
         else isLowerHex (r.getD i ' ')))

/-- Base64 alphabet `[A-Za-z0-9+/]`. -/
def isB64 (c : Char) : Bool := isAsciiAlpha c || isDig c || c == '+' || c == '/'

/-- `base64Binary`: `(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?`. -/
def isBase64Lex : List Char → Bool
  | [] => true
  | [a, b, '=', '='] => isB64 a && isB64 b
  | [a, b, c, '='] => isB64 a && isB64 b && isB64 c
  | a :: b :: c :: d :: rest => isB64 a && isB64 b && isB64 c && isB64 d && isBase64Lex rest
  | _ => false

/-- `string` (and `markdown`): non-empty ("properties are never a 0 length string"), at most
    1,048,576 characters ("strings SHALL NOT exceed 1,048,576 (1024*1024) characters"). -/
def isStringLex (l : List Char) : Bool := !l.isEmpty && l.length ≤ 1048576

/-- `uri`, `url`, `canonical`: `\S*` (the regex; "URIs must be valid" is delegated to RFC
    3986, see `Env.validUri` in `Model`). -/
def isUriLex (l : List Char) : Bool := !l.any isWs

/-- Lexical validity of a value of a primitive type, as far as the Datatypes page states it
    checkably. -/
def lexValid (p : PrimType) (s : String) : Bool :=
  let l := s.toList
  match p with
  | .base64Binary => isBase64Lex l
  | .boolean => isBooleanLex l
  | .canonical | .uri | .url => isUriLex l
  | .code => isCodeLex l
  | .date => isDateLex l
  | .dateTime => isDateTimeLex l
  | .decimal => isDecimalLex l
  | .id => isIdLex l
  | .instant => isInstantLex l
  | .integer => isIntegerLex l
  | .integer64 => isInteger64Lex l
  | .markdown | .string => isStringLex l
  | .oid => isOidLex l
  | .positiveInt => isPositiveIntLex l
  | .time => isTimeLex l
  | .unsignedInt => isUnsignedIntLex l
  | .uuid => isUuidLex l

/-- 2.1.28.0.1.1 "Primitive types other than string SHALL NOT have leading or trailing
    whitespace" (markdown is a string). -/
def noOuterWs (p : PrimType) (s : String) : Bool :=
  p == .string || p == .markdown ||
    (match s.toList, s.toList.reverse with
     | c :: _, d :: _ => !isWs c && !isWs d
     | _, _ => true)

/-! ## Datatype of a `fhir:v` literal (2.1.6.6.3.6) -/

/-- 2.1.6.6.3.6 "In the case of FHIR decimal, which is a union of XSD decimal and double, any
    value with an 'e' or 'E' in it is a double, otherwise it is a decimal." -/
def decimalXsd (lex : String) : XsdType :=
  if lex.toList.any (fun c => c == 'e' || c == 'E') then .double else .decimal

/-- 2.1.6.6.3.6 "the correct XSD type for a FHIR ... date, or dateTime must be determined by
    inspecting the value of the date for conformance with one of the union types for that
    type."  `none` when the value conforms to none of them. -/
def dateXsd (lex : String) : Option XsdType :=
  match dateForm lex.toList with
  | some .year => some .gYear
  | some .yearMonth => some .gYearMonth
  | some .fullDate => some .date
  | some .dateTimeTz => some .dateTime
  | none => none

/-- PARAMETER: how the datatype of the `fhir:v` literal is chosen for a primitive value
    (`none`: a simple literal, i.e. `xsd:string`).  2.1.6.6.3.6 says only "if applicable, one
    of the following schema types"; which XSD type is "applicable" to which FHIR primitive
    type is not tabulated on the RDF page (Observation 5). -/
structure TypingPolicy where
  dt : PrimType → String → Option XsdType

/-- Instance 1: the list of 2.1.6.6.3.6 read literally.  Only the nine listed XSD types are
    ever used; the four FHIR integer types get `xsd:integer`, instant gets `xsd:dateTime`,
    every other type (string, code, uri, ...) a simple literal. -/
def listPolicy : TypingPolicy where
  dt p lex := match p with
    | .boolean => some .boolean
    | .integer | .integer64 | .positiveInt | .unsignedInt => some .integer
    | .decimal => some (decimalXsd lex)
    | .base64Binary => some .base64Binary
    | .date | .dateTime => dateXsd lex
    | .instant => some .dateTime
    | .time => some .time
    | _ => none

/-- Instance 2: the datatypes of `fhir.shex` (string-like types as simple literals, which are
    `xsd:string` in RDF 1.1; uri-like types `xsd:anyURI`; integer types `xsd:int` /
    `xsd:long`).  This is the policy the page's own Observation example follows
    (`"185"^^xsd:decimal`, `"http://loinc.org"^^xsd:anyURI`, `"final"`). -/
def shexPolicy : TypingPolicy where
  dt p lex := match p with
    | .boolean => some .boolean
    | .integer | .positiveInt | .unsignedInt => some .int
    | .integer64 => some .long
    | .decimal => some (decimalXsd lex)
    | .base64Binary => some .base64Binary
    | .date | .dateTime => dateXsd lex
    | .instant => some .dateTime
    | .time => some .time
    | .uri | .url | .canonical | .oid | .uuid => some .anyURI
    | .string | .code | .id | .markdown => none

/-- The literal of a primitive value under a policy. -/
def primLiteral (P : TypingPolicy) (p : PrimType) (lex : String) : Term :=
  .lit lex ((P.dt p lex).map XsdType.iri)

/-- `listPolicy` uses only the XSD types listed in 2.1.6.6.3.6, and `xsd:double`, which the
    same section assigns to decimals with an exponent although its list omits it
    (Observation 6). -/
theorem listPolicy_listed (p : PrimType) (lex : String) (t : XsdType) :
    listPolicy.dt p lex = some t → t ∈ rdfListedTypes ∨ t = .double := by
  intro h
  cases p <;> simp only [listPolicy] at h
  all_goals first
    | (cases h; decide)
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; unfold decimalXsd; split <;> decide)
    | (unfold dateXsd at h; split at h <;> simp at h <;> (subst h; decide))

end Owl2Verify.SemWeb.Full.FhirRdf
