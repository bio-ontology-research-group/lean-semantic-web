import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Appendices

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Datatypes

  RDF 1.1 Semantics, part 10 (completion pass, December 2026): Section 7, "The IRIs for these
  datatypes [RDF Concepts Section 5] MUST be interpreted as described there" and "If the IRI
  rdf:PlainLiteral is recognized, it MUST be interpreted to refer to the datatype defined in
  [RDF-PLAIN-LITERAL]".  A datatype theory `XsdT` whose lexical-to-value maps are transcribed
  by hand from XML Schema 1.1 Part 2 (lexical grammars and value spaces), XML 1.0 Fifth
  Edition (Name, NCName, Nmtoken), BCP 47 / RFC 5646 (the langtag production) and the
  rdf:PlainLiteral specification, for:
    xsd:string, xsd:boolean, xsd:decimal, xsd:integer and its twelve derived integer types,
    xsd:normalizedString, xsd:token, xsd:language, xsd:NMTOKEN, xsd:Name, xsd:NCName,
    xsd:hexBinary, xsd:base64Binary, xsd:anyURI, rdf:PlainLiteral.
  Not transcribed (they stay a parameter): xsd:double, xsd:float (IEEE 754 arithmetic), the
  seven date/time and five Gregorian datatypes, the three duration datatypes, rdf:HTML and
  rdf:XMLLiteral (DOM fragments).

  IRIs without a constructor in `Iri` are written `.other "xsd:byte"` and so on.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Values -/

/-- Data values.  XML Schema 1.1, Section 2.2.1: the value spaces of the primitive datatypes
    are disjoint; derived datatypes share the values of their base type.  `dec m k` is the
    decimal number m / 10^k in lowest terms (k = 0 or 10 does not divide m); integers are
    decimals with k = 0 (xsd:integer is derived from xsd:decimal). -/
inductive XsdV where
  | str (s : String)
  | lang (s t : String)
  | dec (m : Int) (k : Nat)
  | bool (b : Bool)
  | hex (bs : List Nat)
  | b64 (bs : List Nat)
  | uri (s : String)
  deriving DecidableEq

/-! ## Character classes -/

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAlphaC (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAlnumC (c : Char) : Bool := isDigitC c || isAlphaC c

def digitN (c : Char) : Nat := c.toNat - '0'.toNat

/-- Value of a non-empty digit string. -/
def digitsN : List Char → Option Nat
  | [] => none
  | cs => if cs.all isDigitC then some (cs.foldl (fun a c => 10 * a + digitN c) 0) else none

/-- Lowest terms for m / 10^k. -/
def normDec : Int → Nat → Int × Nat
  | m, 0 => (m, 0)
  | m, k + 1 => if m % 10 = 0 then normDec (m / 10) k else (m, k + 1)

/-! ## xsd:boolean (XSD 1.1 3.3.2: booleanRep ::= 'true' | 'false' | '1' | '0') -/

def boolL2V (s : String) : Option XsdV :=
  if s = "true" ∨ s = "1" then some (.bool true)
  else if s = "false" ∨ s = "0" then some (.bool false) else none

/-! ## xsd:decimal (XSD 1.1 3.3.3, decimalLexicalRep):
    noDecimalPtNumeral ::= ('+' | '-')? digit+
    decimalPtNumeral ::= ('+' | '-')? ((digit+ '.' digit*) | ('.' digit+)) -/

def splitDotL : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '.' :: r => ([], some r)
  | c :: r => let p := splitDotL r; (c :: p.1, p.2)

def signL : List Char → Int × List Char
  | '+' :: r => (1, r)
  | '-' :: r => (-1, r)
  | r => (1, r)

/-- Unsigned decimal numeral to (numerator, scale). -/
def udecL (cs : List Char) : Option (Nat × Nat) :=
  match splitDotL cs with
  | (ip, none) => (digitsN ip).map fun n => (n, 0)
  | (ip, some fp) =>
    if (ip.isEmpty && fp.isEmpty) || !(ip.all isDigitC) || !(fp.all isDigitC) then none
    else
      let a := ip.foldl (fun a c => 10 * a + digitN c) 0
      let b := fp.foldl (fun a c => 10 * a + digitN c) 0
      some (a * 10 ^ fp.length + b, fp.length)

def decL2V (s : String) : Option XsdV :=
  let (sg, r) := signL s.toList
  (udecL r).map fun (n, k) => let p := normDec (sg * (n : Int)) k; .dec p.1 p.2

/-! ## xsd:integer and derived types (XSD 1.1 3.4.13 to 3.4.25: pattern [\-+]?[0-9]+ and
    the minInclusive / maxInclusive facets) -/

def intL (s : String) : Option Int :=
  let (sg, r) := signL s.toList
  (digitsN r).map fun n => sg * (n : Int)

def intRangeL2V (lo hi : Option Int) (s : String) : Option XsdV :=
  match intL s with
  | some v =>
    if (match lo with | some l => decide (l ≤ v) | none => true) &&
       (match hi with | some h => decide (v ≤ h) | none => true) then some (.dec v 0) else none
  | none => none

/-! ## String-derived datatypes (XSD 1.1 3.4.1 to 3.4.7) -/

def noCrLfTab (cs : List Char) : Bool :=
  cs.all fun c => c.toNat != 0xD && c.toNat != 0xA && c.toNat != 0x9

/-- No leading or trailing #x20 and no two consecutive #x20 (token). -/
def tokenSpaces : List Char → Bool
  | [] => true
  | ' ' :: _ => false
  | cs => cs.getLast? != some ' ' && !(cs.zip cs.tail).any (fun p => p.1 = ' ' && p.2 = ' ')

/-- XML 1.0 Fifth Edition [4] NameStartChar. -/
def nameStartC (c : Char) : Bool :=
  let n := c.toNat
  c = ':' || ('A' ≤ c && c ≤ 'Z') || c = '_' || ('a' ≤ c && c ≤ 'z') ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 Fifth Edition [4a] NameChar. -/
def nameC (c : Char) : Bool :=
  let n := c.toNat
  nameStartC c || c = '-' || c = '.' || isDigitC c || n = 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- [5] Name ::= NameStartChar (NameChar)* -/
def isName : List Char → Bool
  | [] => false
  | c :: r => nameStartC c && r.all nameC

/-- [7] Nmtoken ::= (NameChar)+ -/
def isNmtoken (cs : List Char) : Bool := !cs.isEmpty && cs.all nameC

/-- NCName: a Name without ':' (Namespaces in XML, as used by XSD 1.1 3.4.7). -/
def isNCName (cs : List Char) : Bool := isName cs && !cs.contains ':'

/-- Split at a separator character. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: r => if c = sep then [] :: splitOn sep r else
      match splitOn sep r with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- xsd:language pattern [a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})* -/
def isLanguage (cs : List Char) : Bool :=
  match splitOn '-' cs with
  | [] => false
  | w :: ws => (1 ≤ w.length && w.length ≤ 8 && w.all isAlphaC) &&
      ws.all fun v => 1 ≤ v.length && v.length ≤ 8 && v.all isAlnumC

def strL2V (ok : List Char → Bool) (s : String) : Option XsdV :=
  if xmlValid s && ok s.toList then some (.str s) else none

/-! ## xsd:hexBinary (XSD 1.1 3.3.15: hexBinary ::= hexOctet*, hexOctet ::= hexDigit hexDigit) -/

def hexDigitV (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

def hexOctets : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: r => match hexDigitV a, hexDigitV b, hexOctets r with
    | some x, some y, some l => some ((16 * x + y) :: l)
    | _, _, _ => none
  | [_] => none

def hexL2V (s : String) : Option XsdV := (hexOctets s.toList).map XsdV.hex

/-! ## xsd:base64Binary (XSD 1.1 3.3.16, productions [27] to [38]) -/

/-- B64char ::= [A-Za-z0-9+/], with its sextet value. -/
def b64V (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62 else if c = '/' then some 63 else none

/-- Quads of sextets (64 marks '='), decoded to octets.  B16char (value ending in bits 00)
    is `c % 4 = 0`; B04char (ending in 0000) is `b % 16 = 0`. -/
def b64Quads : List Nat → Option (List Nat)
  | [] => some []
  | [a, b, c, d] =>
    if a < 64 && b < 64 && c < 64 && d < 64 then
      some [4 * a + b / 16, 16 * (b % 16) + c / 4, 64 * (c % 4) + d]
    else if a < 64 && b < 64 && c < 64 && d = 64 && c % 4 = 0 then
      some [4 * a + b / 16, 16 * (b % 16) + c / 4]
    else if a < 64 && b < 64 && c = 64 && d = 64 && b % 16 = 0 then
      some [4 * a + b / 16]
    else none
  | a :: b :: c :: d :: e :: r =>
    if a < 64 && b < 64 && c < 64 && d < 64 then
      (b64Quads (e :: r)).map fun l => [4 * a + b / 16, 16 * (b % 16) + c / 4, 64 * (c % 4) + d] ++ l
    else none
  | _ => none

/-- The productions allow one optional #x20 after every character except the last, so: no
    leading space, no two consecutive spaces, no trailing space. -/
def b64L2V (s : String) : Option XsdV :=
  let cs := s.toList
  if !tokenSpaces cs then none else
  let ns := (cs.filter (· ≠ ' ')).map fun c => if c = '=' then some 64 else b64V c
  if ns.all Option.isSome then (b64Quads (ns.map fun o => o.getD 0)).map XsdV.b64 else none

/-! ## BCP 47 (RFC 5646 Section 2.1) langtag, for rdf:PlainLiteral -/

def allAlpha (w : List Char) : Bool := w.all isAlphaC
def allAlnum (w : List Char) : Bool := w.all isAlnumC
def lenIn (w : List Char) (a b : Nat) : Bool := a ≤ w.length && w.length ≤ b

/-- Possible remainders after an optional element. -/
def optP (p : List (List Char) → List (List (List Char))) (ws : List (List Char)) :
    List (List (List Char)) := ws :: p ws

/-- Zero or more repetitions (bounded by the input length). -/
def manyP (p : List (List Char) → List (List (List Char))) :
    Nat → List (List Char) → List (List (List Char))
  | 0, ws => [ws]
  | n + 1, ws => ws :: (p ws).flatMap (manyP p n)

/-- language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA;
    extlang = 3ALPHA *2("-" 3ALPHA). -/
def languageP : List (List Char) → List (List (List Char))
  | w :: r =>
    if allAlpha w && lenIn w 2 3 then
      let ext3 : List (List Char) → List (List (List Char)) := fun
        | v :: r' => if allAlpha v && v.length = 3 then [r'] else []
        | [] => []
      -- extlang: one 3ALPHA then up to two more
      r :: (ext3 r ++ (ext3 r).flatMap ext3 ++ ((ext3 r).flatMap ext3).flatMap ext3)
    else if allAlpha w && lenIn w 4 8 then [r] else []
  | [] => []

def scriptP : List (List Char) → List (List (List Char))
  | w :: r => if allAlpha w && w.length = 4 then [r] else []
  | [] => []

def regionP : List (List Char) → List (List (List Char))
  | w :: r => if (allAlpha w && w.length = 2) || (w.all isDigitC && w.length = 3) then [r] else []
  | [] => []

/-- variant = 5*8alphanum / (DIGIT 3alphanum) -/
def variantP : List (List Char) → List (List (List Char))
  | w :: r =>
    if (allAlnum w && lenIn w 5 8) ||
       (w.length = 4 && allAlnum w && (match w.head? with | some c => isDigitC c | none => false))
    then [r] else []
  | [] => []

/-- singleton: an alphanumeric other than x / X. -/
def singletonC (w : List Char) : Bool :=
  match w with
  | [c] => isAlnumC c && c ≠ 'x' && c ≠ 'X'
  | _ => false

/-- extension = singleton 1*("-" (2*8alphanum)) -/
def extensionP (ws : List (List Char)) : List (List (List Char)) :=
  match ws with
  | w :: r =>
    if singletonC w then
      let one : List (List Char) → List (List (List Char)) := fun
        | v :: r' => if allAlnum v && lenIn v 2 8 then [r'] else []
        | [] => []
      (one r).flatMap (manyP one r.length)
    else []
  | [] => []

/-- privateuse = "x" 1*("-" (1*8alphanum)) -/
def privateuseP (ws : List (List Char)) : List (List (List Char)) :=
  match ws with
  | w :: r =>
    if w = ['x'] || w = ['X'] then
      let one : List (List Char) → List (List (List Char)) := fun
        | v :: r' => if allAlnum v && lenIn v 1 8 then [r'] else []
        | [] => []
      (one r).flatMap (manyP one r.length)
    else []
  | [] => []

/-- langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
    ["-" privateuse] -/
def isLangtag (cs : List Char) : Bool :=
  let ws := splitOn '-' cs
  let n := ws.length
  let ends := ((((languageP ws).flatMap (optP scriptP)).flatMap (optP regionP)).flatMap
    (manyP variantP n)).flatMap (manyP extensionP n) |>.flatMap (optP privateuseP)
  ends.any List.isEmpty

/-! ## rdf:PlainLiteral ([RDF-PLAIN-LITERAL] Section 3) -/

/-- "An rdf:PlainLiteral lexical form is a string of the form "abc@langTag" where "abc" is an
    arbitrary (possibly empty) string, and "langTag" is either the empty string or a (not
    necessarily lowercase) language tag."  "abc" is read as an xsd:string value (XML Char
    sequence), the string data values of rdf:PlainLiteral being those of xsd:string. -/
def plainL2V (s : String) : Option XsdV :=
  let cs := s.toList
  match cs.reverse.findIdx? (· = '@') with
  | none => none
  | some i =>
    let tag := (cs.reverse.take i).reverse
    let abc := (cs.reverse.drop (i + 1)).reverse
    if !xmlValid (String.ofList abc) then none
    else if tag.isEmpty then some (.str (String.ofList abc))
    else if isLangtag tag then some (.lang (String.ofList abc) (lowerAscii (String.ofList tag)))
    else none

/-! ## The datatype theory -/

/-- Lexical-to-value maps of the transcribed datatypes. -/
def xsdL2V : Iri → String → Option XsdV
  | .xsdString => fun s => if xmlValid s then some (.str s) else none
  | .xsdBoolean => boolL2V
  | .xsdDecimal => decL2V
  | .xsdInteger => intRangeL2V none none
  | .PlainLiteral => plainL2V
  | .other n =>
    if n = "xsd:long" then intRangeL2V (some (-9223372036854775808)) (some 9223372036854775807)
    else if n = "xsd:int" then intRangeL2V (some (-2147483648)) (some 2147483647)
    else if n = "xsd:short" then intRangeL2V (some (-32768)) (some 32767)
    else if n = "xsd:byte" then intRangeL2V (some (-128)) (some 127)
    else if n = "xsd:nonNegativeInteger" then intRangeL2V (some 0) none
    else if n = "xsd:positiveInteger" then intRangeL2V (some 1) none
    else if n = "xsd:unsignedLong" then intRangeL2V (some 0) (some 18446744073709551615)
    else if n = "xsd:unsignedInt" then intRangeL2V (some 0) (some 4294967295)
    else if n = "xsd:unsignedShort" then intRangeL2V (some 0) (some 65535)
    else if n = "xsd:unsignedByte" then intRangeL2V (some 0) (some 255)
    else if n = "xsd:nonPositiveInteger" then intRangeL2V none (some 0)
    else if n = "xsd:negativeInteger" then intRangeL2V none (some (-1))
    else if n = "xsd:normalizedString" then strL2V noCrLfTab
    else if n = "xsd:token" then strL2V fun cs => noCrLfTab cs && tokenSpaces cs
    else if n = "xsd:language" then strL2V isLanguage
    else if n = "xsd:NMTOKEN" then strL2V isNmtoken
    else if n = "xsd:Name" then strL2V isName
    else if n = "xsd:NCName" then strL2V isNCName
    else if n = "xsd:hexBinary" then hexL2V
    else if n = "xsd:base64Binary" then b64L2V
    else if n = "xsd:anyURI" then fun s => if xmlValid s then some (.uri s) else none
    else fun _ => none
  | _ => fun _ => none

/-- The IRIs of the transcribed datatypes (and rdf:langString). -/
def xsdNames : List String :=
  ["xsd:long", "xsd:int", "xsd:short", "xsd:byte", "xsd:nonNegativeInteger",
   "xsd:positiveInteger", "xsd:unsignedLong", "xsd:unsignedInt", "xsd:unsignedShort",
   "xsd:unsignedByte", "xsd:nonPositiveInteger", "xsd:negativeInteger",
   "xsd:normalizedString", "xsd:token", "xsd:language", "xsd:NMTOKEN", "xsd:Name",
   "xsd:NCName", "xsd:hexBinary", "xsd:base64Binary", "xsd:anyURI"]

def xsdRecognized : Iri → Bool
  | .xsdString | .xsdBoolean | .xsdDecimal | .xsdInteger | .PlainLiteral | .langString => true
  | .other n => xsdNames.contains n
  | _ => false

/-- The datatype theory of the transcribed datatypes: datatypes are their IRIs. -/
def XsdT : DatatypeTheory where
  Val := XsdV
  Dt := Iri
  ident := fun a => if xsdRecognized a then some a else none
  L2V := xsdL2V
  langPair := XsdV.lang
  langPair_inj := fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩

theorem XsdT_stringConforms : XsdT.StringConforms :=
  ⟨⟨.langString, rfl⟩, .xsdString, rfl, fun s => by
    show (if xmlValid s then some (XsdV.str s) else none).isSome = xmlValid s
    cases xmlValid s <;> rfl⟩

/-- Section 7 / 7.1, the semantic condition for every transcribed datatype: in a
    D-interpretation over `XsdT` recognizing a, IL("sss"^^a) = L2V(I(a))(sss). -/
theorem xsd_semantic_condition {D : Iri → Prop} (I : DInterp XsdT D) (a : Iri) (ha : D a)
    (hr : xsdRecognized a = true) (hne : a ≠ .langString) (s : String) :
    I.IL (.typed s a) = (xsdL2V a s).map I.val :=
  I.IL_typed a ha hne a (by show (if xsdRecognized a then some a else none) = some a; rw [if_pos hr]) s

/-- The literal is ill-typed when L2V gives no value (and the graph containing it is
    D-unsatisfiable, `illTyped_unsat`). -/
theorem xsd_illTyped {D : Iri → Prop} (a : Iri) (ha : D a) (hr : xsdRecognized a = true)
    (hne : a ≠ .langString) (s : String) (h : xsdL2V a s = none) :
    IllTyped XsdT D (.typed s a) :=
  ⟨ha, hne, a, by show (if xsdRecognized a then some a else none) = some a; rw [if_pos hr], h⟩

/-- Two literals of recognized datatypes with the same value are interchangeable in
    D-entailment (Section 7.2.1), over `XsdT`. -/
theorem xsd_same_value_entails (D : Iri → Prop) (x p : Term) (s1 s2 : String) (a1 a2 : Iri)
    (h1 : D a1) (h2 : D a2) (r1 : xsdRecognized a1 = true) (r2 : xsdRecognized a2 = true)
    (n1 : a1 ≠ .langString) (n2 : a2 ≠ .langString)
    (hv : ∃ v, xsdL2V a1 s1 = some v ∧ xsdL2V a2 s2 = some v) :
    DEntails XsdT D (ofList [⟨x, p, .lit (.typed s1 a1)⟩]) (ofList [⟨x, p, .lit (.typed s2 a2)⟩]) := by
  rintro I ⟨A, hA, hS⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
  obtain ⟨sv, pv, ov, hs, hp, ho, hip, hext⟩ := hS ⟨x, p, .lit (.typed s1 a1)⟩ (by simp [ofList])
  obtain ⟨v, e1, e2⟩ := hv
  refine ⟨sv, pv, ov, hs, hp, ?_, hip, hext⟩
  change I.IL (.typed s1 a1) = some ov at ho
  change I.IL (.typed s2 a2) = some ov
  rw [xsd_semantic_condition I a1 h1 r1 n1, e1] at ho
  rw [xsd_semantic_condition I a2 h2 r2 n2, e2]; exact ho

/-- A recognized typed literal and a language-tagged literal with the same value. -/
theorem xsd_same_value_lang (D : Iri → Prop) (x p : Term) (s1 : String) (a1 : Iri) (s t : String)
    (h1 : D a1) (r1 : xsdRecognized a1 = true) (n1 : a1 ≠ .langString) (hl : D .langString)
    (hv : xsdL2V a1 s1 = some (.lang s (lowerAscii t))) :
    DEntails XsdT D (ofList [⟨x, p, .lit (.typed s1 a1)⟩]) (ofList [⟨x, p, .lit (.lang s t)⟩]) := by
  rintro I ⟨A, hA, hS⟩
  refine ⟨A, hA, fun u hu => ?_⟩
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
  obtain ⟨sv, pv, ov, hs, hp, ho, hip, hext⟩ := hS ⟨x, p, .lit (.typed s1 a1)⟩ (by simp [ofList])
  refine ⟨sv, pv, ov, hs, hp, ?_, hip, hext⟩
  change I.IL (.typed s1 a1) = some ov at ho
  change I.IL (.lang s t) = some ov
  rw [xsd_semantic_condition I a1 h1 r1 n1, hv] at ho
  rw [I.lang_cond hl]; exact ho

/-- All transcribed datatypes and rdf:langString recognized. -/
abbrev D_xsd (a : Iri) : Prop := xsdRecognized a = true

def xsd (n : String) : Iri := .other n

/-! ## Validation: lexical-to-value maps, transcribed checks (by kernel evaluation) -/

-- xsd:boolean
example : xsdL2V .xsdBoolean "1" = xsdL2V .xsdBoolean "true" := by decide
example : xsdL2V .xsdBoolean "0" = some (.bool false) := by decide
example : xsdL2V .xsdBoolean "TRUE" = none := by decide
-- xsd:decimal
example : xsdL2V .xsdDecimal "+1.50" = some (.dec 15 1) := by decide
example : xsdL2V .xsdDecimal "-.5" = some (.dec (-5) 1) := by decide
example : xsdL2V .xsdDecimal "5." = some (.dec 5 0) := by decide
example : xsdL2V .xsdDecimal "-0.0" = xsdL2V .xsdDecimal "0" := by decide
example : xsdL2V .xsdDecimal "." = none := by decide
example : xsdL2V .xsdDecimal "1e3" = none := by decide
-- xsd:integer and derived types
example : xsdL2V .xsdInteger "-0" = xsdL2V .xsdInteger "+0" := by decide
example : xsdL2V .xsdInteger "1.0" = none := by decide
example : xsdL2V .xsdInteger "007" = xsdL2V .xsdDecimal "7.000" := by decide
example : xsdL2V (xsd "xsd:byte") "127" = some (.dec 127 0) := by decide
example : xsdL2V (xsd "xsd:byte") "128" = none := by decide
example : xsdL2V (xsd "xsd:byte") "-128" = some (.dec (-128) 0) := by decide
example : xsdL2V (xsd "xsd:byte") "-129" = none := by decide
example : xsdL2V (xsd "xsd:short") "32768" = none := by decide
example : xsdL2V (xsd "xsd:int") "2147483647" = some (.dec 2147483647 0) := by decide
example : xsdL2V (xsd "xsd:long") "9223372036854775808" = none := by decide
example : xsdL2V (xsd "xsd:unsignedByte") "255" = some (.dec 255 0) := by decide
example : xsdL2V (xsd "xsd:unsignedByte") "256" = none := by decide
example : xsdL2V (xsd "xsd:unsignedShort") "65536" = none := by decide
example : xsdL2V (xsd "xsd:unsignedInt") "4294967296" = none := by decide
example : xsdL2V (xsd "xsd:unsignedLong") "18446744073709551615" = some (.dec 18446744073709551615 0) := by decide
example : xsdL2V (xsd "xsd:nonNegativeInteger") "-0" = some (.dec 0 0) := by decide
example : xsdL2V (xsd "xsd:positiveInteger") "0" = none := by decide
example : xsdL2V (xsd "xsd:negativeInteger") "-1" = some (.dec (-1) 0) := by decide
example : xsdL2V (xsd "xsd:negativeInteger") "0" = none := by decide
example : xsdL2V (xsd "xsd:nonPositiveInteger") "1" = none := by decide
-- string-derived types
example : xsdL2V (xsd "xsd:normalizedString") "a\tb" = none := by decide
example : xsdL2V (xsd "xsd:normalizedString") " a  b " = some (.str " a  b ") := by decide
example : xsdL2V (xsd "xsd:token") " a" = none := by decide
example : xsdL2V (xsd "xsd:token") "a  b" = none := by decide
example : xsdL2V (xsd "xsd:token") "a b" = xsdL2V .xsdString "a b" := by decide
example : xsdL2V (xsd "xsd:language") "en-US" = some (.str "en-US") := by decide
example : xsdL2V (xsd "xsd:language") "toolonglanguage" = none := by decide
example : xsdL2V (xsd "xsd:NMTOKEN") "1abc" = some (.str "1abc") := by decide
example : xsdL2V (xsd "xsd:Name") "1abc" = none := by decide
example : xsdL2V (xsd "xsd:Name") "a:b" = some (.str "a:b") := by decide
example : xsdL2V (xsd "xsd:NCName") "a:b" = none := by decide
-- binary types
example : xsdL2V (xsd "xsd:hexBinary") "0FB7" = some (.hex [15, 183]) := by decide
example : xsdL2V (xsd "xsd:hexBinary") "0fb7" = xsdL2V (xsd "xsd:hexBinary") "0FB7" := by decide
example : xsdL2V (xsd "xsd:hexBinary") "ABC" = none := by decide
example : xsdL2V (xsd "xsd:hexBinary") "" = some (.hex []) := by decide
example : xsdL2V (xsd "xsd:base64Binary") "Dw==" = some (.b64 [15]) := by decide
example : xsdL2V (xsd "xsd:base64Binary") "D w = =" = some (.b64 [15]) := by decide
example : xsdL2V (xsd "xsd:base64Binary") "Dx==" = none := by decide
example : xsdL2V (xsd "xsd:base64Binary") "TWFu" = some (.b64 [77, 97, 110]) := by decide
example : xsdL2V (xsd "xsd:base64Binary") " TWFu" = none := by decide
example : xsdL2V (xsd "xsd:base64Binary") "TWE=" = some (.b64 [77, 97]) := by decide
-- hexBinary and base64Binary are different primitive datatypes: same octets, different values
example : xsdL2V (xsd "xsd:hexBinary") "0F" ≠ xsdL2V (xsd "xsd:base64Binary") "Dw==" := by decide
-- anyURI (a primitive datatype: its values are not strings)
example : xsdL2V (xsd "xsd:anyURI") "http://example.org/" ≠ xsdL2V .xsdString "http://example.org/" := by
  decide
-- BCP 47 langtag
example : isLangtag "en".toList = true := by decide
example : isLangtag "zh-Hant-CN".toList = true := by decide
example : isLangtag "de-CH-1901".toList = true := by decide
example : isLangtag "sl-rozaj-biske".toList = true := by decide
example : isLangtag "zh-yue-HK".toList = true := by decide
example : isLangtag "en-a-bbb-x-a-ccc".toList = true := by decide
example : isLangtag "en-fubar".toList = true := by decide
example : isLangtag "en-GB-oed".toList = false := by decide
example : isLangtag "i-klingon".toList = false := by decide
example : isLangtag "x-whatever".toList = false := by decide
example : isLangtag "en--US".toList = false := by decide
example : isLangtag "a".toList = false := by decide
-- rdf:PlainLiteral (both tables of [RDF-PLAIN-LITERAL] Section 3)
example : xsdL2V .PlainLiteral "Family Guy@" = some (.str "Family Guy") := by decide
example : xsdL2V .PlainLiteral "Family Guy@EN" = some (.lang "Family Guy" "en") := by decide
example : xsdL2V .PlainLiteral "Family Guy@en" = some (.lang "Family Guy" "en") := by decide
example : xsdL2V .PlainLiteral "Family Guy@FOX@en" = some (.lang "Family Guy@FOX" "en") := by decide
example : xsdL2V .PlainLiteral "Family Guy@FOX@" = some (.str "Family Guy@FOX") := by decide
example : xsdL2V .PlainLiteral "Family Guy@12" = none := by decide
example : xsdL2V .PlainLiteral "Family Guy@en-fubar" = some (.lang "Family Guy" "en-fubar") := by decide
example : xsdL2V .PlainLiteral "Family Guy" = none := by decide
example : xsdL2V .PlainLiteral "Family Guy@123" = none := by decide

/-! ## Validation: datatype entailments over `XsdT` -/

/-- "1"^^xsd:integer and "1.0"^^xsd:decimal denote the same value (xsd:integer is derived
    from xsd:decimal), so either entails the other. -/
theorem integer_decimal_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "1" .xsdInteger)⟩])
      (ofList [⟨exA, exP, .lit (.typed "1.0" .xsdDecimal)⟩]) :=
  xsd_same_value_entails D_xsd exA exP "1" "1.0" _ _ rfl rfl rfl rfl (by decide) (by decide)
    ⟨.dec 1 0, by decide, by decide⟩

/-- "01"^^xsd:byte entails "1"^^xsd:unsignedLong. -/
theorem byte_unsignedLong_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "01" (xsd "xsd:byte"))⟩])
      (ofList [⟨exA, exP, .lit (.typed "1" (xsd "xsd:unsignedLong"))⟩]) :=
  xsd_same_value_entails D_xsd exA exP _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨XsdV.dec 1 0, by decide, by decide⟩

/-- "a b"^^xsd:token entails "a b"^^xsd:string (token is derived from string). -/
theorem token_string_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "a b" (xsd "xsd:token"))⟩])
      (ofList [⟨exA, exP, .lit (.typed "a b" .xsdString)⟩]) :=
  xsd_same_value_entails D_xsd exA exP _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨XsdV.str "a b", by decide, by decide⟩

/-- "abc@"^^rdf:PlainLiteral entails "abc"^^xsd:string. -/
theorem plain_string_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "abc@" .PlainLiteral)⟩])
      (ofList [⟨exA, exP, .lit (.typed "abc" .xsdString)⟩]) :=
  xsd_same_value_entails D_xsd exA exP _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨XsdV.str "abc", by decide, by decide⟩

/-- "abc@EN"^^rdf:PlainLiteral entails "abc"@en (recognizing rdf:langString). -/
theorem plain_lang_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "abc@EN" .PlainLiteral)⟩])
      (ofList [⟨exA, exP, .lit (.lang "abc" "en")⟩]) :=
  xsd_same_value_lang D_xsd exA exP _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- "0FB7"^^xsd:hexBinary entails "0fb7"^^xsd:hexBinary. -/
theorem hex_case_entails :
    DEntails XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "0FB7" (xsd "xsd:hexBinary"))⟩])
      (ofList [⟨exA, exP, .lit (.typed "0fb7" (xsd "xsd:hexBinary"))⟩]) :=
  xsd_same_value_entails D_xsd exA exP _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨XsdV.hex [15, 183], by decide, by decide⟩

/-- "128"^^xsd:byte is ill-typed, so any graph containing it is D-unsatisfiable. -/
theorem byte_128_unsat :
    ¬ DSatisfiable XsdT D_xsd (ofList [⟨exA, exP, .lit (.typed "128" (xsd "xsd:byte"))⟩]) :=
  illTyped_unsat XsdT D_xsd _ (.typed "128" (xsd "xsd:byte"))
    (xsd_illTyped _ (by decide) (by decide) (by decide) _ (by decide))
    ⟨_, List.mem_singleton.2 rfl, Or.inr (Or.inr (Or.inl rfl))⟩

/-- "Family Guy@123"^^rdf:PlainLiteral is ill-typed (123 is not a BCP 47 langtag). -/
theorem plain_badtag_unsat :
    ¬ DSatisfiable XsdT D_xsd
      (ofList [⟨exA, exP, .lit (.typed "Family Guy@123" .PlainLiteral)⟩]) :=
  illTyped_unsat XsdT D_xsd _ (.typed "Family Guy@123" .PlainLiteral)
    (xsd_illTyped _ (by decide) (by decide) (by decide) _ (by decide))
    ⟨_, List.mem_singleton.2 rfl, Or.inr (Or.inr (Or.inl rfl))⟩

/-! ## Section 4.1: the merge as a relation; Section 6: freshness against other graphs -/

/-- Section 4.1: "merging, takes the union after forcing any shared blank nodes, which occur in
    more than one graph, to be distinct in each graph. The resulting graph is called the merge."
    `M` is a merge of `G` and `H` when it is the union of images of `G` and `H` under blank-node
    renamings `f`, `g` that are 1:1 and whose ranges do not meet.  Any such choice of fresh
    names is a merge; `Graph.merge` is one. -/
def Graph.IsMerge (G H M : Graph) : Prop :=
  ∃ f g : Nat → Nat, (∀ a b, f a = f b → a = b) ∧ (∀ a b, g a = g b → a = b) ∧
    (∀ a b, f a ≠ g b) ∧
    M = (G.inst (renameB f)).union (H.inst (renameB g))

theorem Graph.merge_isMerge (G H : Graph) : Graph.IsMerge G H (G.merge H) :=
  ⟨fun b => 2 * b, fun b => 2 * b + 1, fun a b h => by simp only at h; omega,
    fun a b h => by simp only at h; omega, fun a b h => by simp only at h; omega, rfl⟩

/-- Section 6: "new" IRIs are "guaranteed to not occur in any other RDF graph (at the time of
    creation)".  The set `others` of graphs existing at that time is an argument. -/
def Skolemization.FreshFor {G : Graph} (k : Skolemization G) (others : Graph → Prop) : Prop :=
  ∀ H, others H → ∀ b, G.bnodes b → ¬ H.hasIri (k.sk b)

/-- Section 6, property 3 as stated. -/
def Skolemization.Property3Claim {G : Graph} (k : Skolemization G) : Prop :=
  ∀ H, SimpleEntails (k.apply G) H → ∃ H', SimpleEntails G H' ∧ H = k.apply H'

/-- Section 6, property 3 read literally ("For any graph H, if sk(G) simply entails H then there
    is a graph H' such that G entails H' and H=sk(H')") fails when H shares a blank node of G:
    sk(H') never contains a blank node of G, yet H = G does. -/
theorem Skolemization.entails_skolem_image_literal_fails {G : Graph} (k : Skolemization G)
    (hG : G.NoBNodePred) (hb : ∃ b, G.bnodes b) :
    ∃ H, SimpleEntails (k.apply G) H ∧ ¬ ∃ H', SimpleEntails G H' ∧ H = k.apply H' := by
  refine ⟨G, k.sk_entails hG, ?_⟩
  rintro ⟨H', _, hH⟩
  obtain ⟨b, t, ht, hbt⟩ := hb
  have hGb : G.bnodes b := ⟨t, ht, hbt⟩
  have key : ∀ x : Term, x.inst k.map = .bnode b → False := by
    intro x hx
    cases x with
    | bnode c =>
      simp only [Term.inst, Skolemization.map] at hx
      by_cases hc : G.bnodes c
      · simp [hc] at hx
      · simp [hc] at hx; subst hx; exact hc hGb
    | iri i => simp [Term.inst] at hx
    | lit l => simp [Term.inst] at hx
  have h2 : (k.apply H') t := by
    have : k.apply H' t := by rw [← hH]; exact ht
    exact this
  obtain ⟨u, _, rfl⟩ := h2
  rcases hbt with h | h | h
  · exact key u.s h
  · exact key u.p h
  · exact key u.o h

/-- The literal property 3 is false for every skolemization of a graph with a blank node. -/
theorem Skolemization.property3Claim_fails {G : Graph} (k : Skolemization G)
    (hG : G.NoBNodePred) (hb : ∃ b, G.bnodes b) : ¬ k.Property3Claim := by
  intro h
  obtain ⟨H, hH, hn⟩ := k.entails_skolem_image_literal_fails hG hb
  exact hn (h H hH)

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
