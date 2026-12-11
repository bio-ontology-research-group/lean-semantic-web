import Owl2Verify.SemWeb.Full.OwlDatatypes.Core
import Owl2Verify.SemWeb.Full.OwlDatatypes.Strings

/-!
# OWL 2 Datatype Maps: Sections 4.4, 4.5, 4.6 and 4.8

Boolean values (xsd:boolean), binary data (xsd:hexBinary, xsd:base64Binary), IRIs (xsd:anyURI)
and XML literals (rdf:XMLLiteral).
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-! ## 4.4 Boolean values -/

/-- XSD 3.3.2: lexical space `{true, false, 1, 0}`. -/
def booleanLex (s : Str) : Option Bool :=
  if s = "true".toList ∨ s = "1".toList then some true
  else if s = "false".toList ∨ s = "0".toList then some false else none

/-- xsd:boolean. "No constraining facet is normative for this datatype": the facet space modelled is
empty (XSD's pattern facet is not normative in OWL 2 and is omitted). -/
def xsdBoolean (M : RealModel) : Datatype M where
  iri := xsd "boolean"
  valueSpace := fun v => ∃ b, v = .bool b
  lexicalSpace := fun s => (booleanLex s).isSome = true
  lexMap := fun s => (booleanLex s).map DataValue.bool
  facetSpace := fun _ => False
  facetMap := fun _ _ => False
  normativeFacets := []
  minLexical := fun _ => False

/-! ## 4.5 Binary data -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- XSD 3.3.15: `hexBinary ::= hexOctet*`, `hexOctet ::= hexDigit hexDigit`; the value is the
sequence of octets. -/
def hexBinaryMap : Str → Option (List Nat)
  | [] => some []
  | a :: b :: r =>
      match hexVal a, hexVal b, hexBinaryMap r with
      | some x, some y, some o => some ((x * 16 + y) :: o)
      | _, _, _ => none
  | [_] => none

def b64Val (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 65)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 71)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat + 4)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

/-! ### Lexical space of base64Binary: XSD 1.1 3.3.16.1, productions [27]-[38] -/

/-- [34] `B64char ::= [A-Za-z0-9+/]` -/
def isB64Char (c : Char) : Bool := isAlnum c || c == '+' || c == '/'
/-- [36] `B16char ::= [AEIMQUYcgkosw048]` ("Base64 characters whose bit-string value ends in
'00'") -/
def isB16Char (c : Char) : Bool := "AEIMQUYcgkosw048".toList.contains c
/-- [38] `B04char ::= [AQgw]` ("Base64 characters whose bit-string value ends in '0000'") -/
def isB04Char (c : Char) : Bool := "AQgw".toList.contains c

/-- `#x20?` -/
def reOptSpace : Re Char := Re.opt (Re.lit [' '])
/-- [33] `B64 ::= B64char #x20?` -/
def reB64 : Re Char := Re.seq (Re.ch isB64Char) reOptSpace
/-- [35] `B16 ::= B16char #x20?` -/
def reB16 : Re Char := Re.seq (Re.ch isB16Char) reOptSpace
/-- [37] `B04 ::= B04char #x20?` -/
def reB04 : Re Char := Re.seq (Re.ch isB04Char) reOptSpace
/-- [28] `B64quad ::= (B64 B64 B64 B64)` -/
def reB64quad : Re Char := Re.seqs [reB64, reB64, reB64, reB64]
/-- [30] `B64finalquad ::= (B64 B64 B64 B64char)` -/
def reB64finalquad : Re Char := Re.seqs [reB64, reB64, reB64, Re.ch isB64Char]
/-- [31] `Padded16 ::= B64 B64 B16 '='` -/
def rePadded16 : Re Char := Re.seqs [reB64, reB64, reB16, Re.lit ['=']]
/-- [32] `Padded8 ::= B64 B04 '=' #x20? '='` -/
def rePadded8 : Re Char := Re.seqs [reB64, reB04, Re.lit ['='], reOptSpace, Re.lit ['=']]
/-- [29] `B64final ::= B64finalquad | Padded16 | Padded8` -/
def reB64final : Re Char := Re.alt reB64finalquad (Re.alt rePadded16 rePadded8)
/-- [27] `Base64Binary ::= (B64quad* B64final)?`: "The ·lexical space· of base64Binary is the set
of literals which ·match· the base64Binary production." -/
def base64BinaryRe : Re Char := Re.opt (Re.seq (Re.star reB64quad) reB64final)

def isBase64Binary (s : Str) : Bool := base64BinaryRe.accepts s

/-- XSD 3.3.16: base64 decoding (RFC 2045 / RFC 3548) of the characters of a lexical form with
its spaces removed, with the padding rules `B16` (third character before one `=`) and `B04`
(second character before `==`). Used by `base64BinaryMap` only on members of the lexical space
(`isBase64Binary`), where the spaces are exactly the optional `#x20` of productions [32], [33],
[35], [37]. -/
def b64Decode : Str → Option (List Nat)
  | [] => some []
  | [a, b, c, d] =>
      if c = '=' ∧ d = '=' then
        match b64Val a, b64Val b with
        | some x, some y => if y % 16 = 0 then some [x * 4 + y / 16] else none
        | _, _ => none
      else if d = '=' then
        match b64Val a, b64Val b, b64Val c with
        | some x, some y, some z => if z % 4 = 0 then some [x * 4 + y / 16, (y % 16) * 16 + z / 4] else none
        | _, _, _ => none
      else
        match b64Val a, b64Val b, b64Val c, b64Val d with
        | some x, some y, some z, some w =>
            some [x * 4 + y / 16, (y % 16) * 16 + z / 4, (z % 4) * 64 + w]
        | _, _, _, _ => none
  | a :: b :: c :: d :: r =>
      match b64Val a, b64Val b, b64Val c, b64Val d, b64Decode r with
      | some x, some y, some z, some w, some o =>
          some ((x * 4 + y / 16) :: ((y % 16) * 16 + z / 4) :: ((z % 4) * 64 + w) :: o)
      | _, _, _, _, _ => none
  | _ => none

/-- The lexical mapping of base64Binary: defined exactly on the lexical space (production [27]);
"The ·lexical mapping· for base64Binary is as given in [RFC 2045] and [RFC 3548]". (Completion
pass: the lexical space was "spaces dropped, then decoded" before, which accepted spaces in
places where the grammar forbids them.) -/
def base64BinaryMap (s : Str) : Option (List Nat) :=
  if isBase64Binary s then b64Decode (s.filter (· != ' ')) else none

/-- "binary octets": integers between 0 and 255. -/
def octetsValid (o : List Nat) : Prop := ∀ x ∈ o, x < 256

/-- Octet sequences produced by a lexical mapping; the guard `all (· < 256)` is defensive (the
mappings above only produce octets below 256, as the examples check) and makes the value-space
membership of lexical-to-value images immediate. -/
def octetGuard (o : Option (List Nat)) : Option (List Nat) := o.filter (fun l => l.all (· < 256))

theorem octetGuard_valid {o : Option (List Nat)} {l : List Nat} (h : octetGuard o = some l) :
    octetsValid l := by
  unfold octetGuard at h
  cases o with
  | none => simp at h
  | some l' =>
    simp [Option.filter] at h
    obtain ⟨hl', h2⟩ := h
    subst h2
    intro x hx; exact hl' x hx

/-- The length facets of the binary datatypes: `xsd:length`, `xsd:minLength`, `xsd:maxLength`
(no `xsd:pattern`), mapped by the number of octets. -/
def binaryDatatype (M : RealModel) (P : Params M) (i : IRI) (mk : List Nat → DataValue M)
    (lex : Str → Option (List Nat)) : Datatype M where
  iri := i
  valueSpace := fun v => ∃ o, v = mk o ∧ octetsValid o
  lexicalSpace := fun s => (octetGuard (lex s)).isSome = true
  lexMap := fun s => (octetGuard (lex s)).map mk
  facetSpace := lengthFacetSpace P false
  facetMap := fun p x => lengthFacetSpace P false p ∧
    lengthFacetMap P (fun v => ∃ o, v = mk o ∧ octetsValid o) p x
  normativeFacets := [minLengthF, maxLengthF, lengthF]
  minLexical := fun _ => False

def xsdHexBinary (M : RealModel) (P : Params M) : Datatype M :=
  binaryDatatype M P (xsd "hexBinary") DataValue.hex hexBinaryMap
def xsdBase64Binary (M : RealModel) (P : Params M) : Datatype M :=
  binaryDatatype M P (xsd "base64Binary") DataValue.b64 base64BinaryMap

/-! ## 4.6 IRIs -/

open Classical in
/-- xsd:anyURI. The lexical space (the sequences of characters that are IRI references, "include
relative IRIs") is the parameter `Params.anyURILexical`; the value is the string itself: "the
lexical forms representing relative IRIs MUST be parsed as they are" -- there is no resolution
against a base IRI, which the identity lexical-to-value mapping expresses
(`anyURI_no_resolution`). The value space is an isomorphic copy (`DataValue.iri`) of a subset of
the strings, disjoint from xsd:string. -/
noncomputable def xsdAnyURI (M : RealModel) (P : Params M) : Datatype M where
  iri := xsd "anyURI"
  valueSpace := fun v => ∃ s, v = .iri s ∧ P.anyURILexical s
  lexicalSpace := fun s => P.anyURILexical s
  lexMap := fun s => if P.anyURILexical s then some (.iri s) else none
  facetSpace := lengthFacetSpace P true
  facetMap := fun p x => lengthFacetSpace P true p ∧
    lengthFacetMap P (fun v => ∃ s, v = .iri s ∧ P.anyURILexical s) p x
  normativeFacets := [minLengthF, maxLengthF, lengthF, patternF]
  minLexical := fun _ => False

open Classical in
/-- Section 4.6: relative IRI lexical forms are parsed as they are: the value of a lexical form
is the form itself, whatever base IRI a syntax might supply. -/
theorem anyURI_no_resolution (M : RealModel) (P : Params M) (s : Str) (h : P.anyURILexical s) :
    (xsdAnyURI M P).lexMap s = some (.iri s) := by
  simp [xsdAnyURI, h]

/-- XSD 1.1 3.3.17.1 takes all sequences of XML characters as the lexical (and value) space of
anyURI; OWL 2 Section 4.6 says instead that the value space "is the set of all IRIs". The
parameter can be instantiated either way; this is the XSD 1.1 instance. -/
def xsd11AnyURILexical (s : Str) : Prop := s.isXml

/-- The disjointness of xsd:anyURI and xsd:string value spaces: the same character sequence
gives two different values. -/
theorem anyURI_string_disjoint (M : RealModel) (s t : Str) : (DataValue.iri s : DataValue M) ≠ DataValue.str t := by
  intro h; cases h

/-! ## 4.8 XML literals -/

open Classical in
/-- rdf:XMLLiteral (RDF Concepts 5.1): the lexical space is `Params.xmlLexical`; "The value space is
a set of entities, called XML values, which is disjoint from the lexical space; disjoint from the
value space of any XML schema datatype; disjoint from the set of Unicode character strings; and in
1:1 correspondence with the lexical space", with a lexical-to-value mapping that is "a one-one
mapping from the lexical space onto the value space". The value of a lexical form is the tagged
copy `DataValue.xml` of the form. "It has no normative constraining facets." -/
noncomputable def rdfXMLLiteral (M : RealModel) (P : Params M) : Datatype M where
  iri := rdf "XMLLiteral"
  valueSpace := fun v => ∃ s, v = .xml s ∧ P.xmlLexical s
  lexicalSpace := P.xmlLexical
  lexMap := fun s => if P.xmlLexical s then some (.xml s) else none
  facetSpace := fun _ => False
  facetMap := fun _ _ => False
  normativeFacets := []
  minLexical := fun _ => False

open Classical in
/-- RDF Concepts 5.1: the lexical-to-value mapping is injective and onto the value space. -/
theorem xmlLiteral_bijective (M : RealModel) (P : Params M) :
    (∀ s t v, (rdfXMLLiteral M P).lexMap s = some v → (rdfXMLLiteral M P).lexMap t = some v → s = t) ∧
    (∀ v, (rdfXMLLiteral M P).valueSpace v → ∃ s, (rdfXMLLiteral M P).lexMap s = some v) := by
  constructor
  · intro s t v hs ht
    simp only [rdfXMLLiteral] at hs ht
    split at hs <;> split at ht <;> simp at hs ht
    subst hs; cases ht; rfl
  · rintro v ⟨s, rfl, h⟩
    exact ⟨s, by simp [rdfXMLLiteral, h]⟩

/-! ## Well-formedness -/

section WF
open Classical
variable (M : RealModel) (P : Params M)

theorem xsdBoolean_wf : (xsdBoolean M).WellFormed where
  lex_iff := fun _ => by simp [xsdBoolean, Option.isSome_map]
  lex_value := by
    intro s v h
    simp only [xsdBoolean] at h
    cases e : booleanLex s <;> simp [e] at h
    exact ⟨_, h.symm⟩
  facet_subset := fun _ _ h => h.elim
  facet_outside := fun _ _ _ h => h
  minLexical_sub := fun _ h => h.elim

theorem binaryDatatype_wf (i : IRI) (mk : List Nat → DataValue M) (lex : Str → Option (List Nat)) :
    (binaryDatatype M P i mk lex).WellFormed where
  lex_iff := fun _ => by simp only [binaryDatatype, Option.isSome_map]
  lex_value := by
    intro s v h
    simp only [binaryDatatype] at h
    cases e : octetGuard (lex s) with
    | none => simp [e] at h
    | some l => simp [e] at h; exact ⟨l, h.symm, octetGuard_valid e⟩
  facet_subset := fun _ _ _ h => h.2.1
  facet_outside := fun _ _ h h' => h h'.1
  minLexical_sub := fun _ h => h.elim

theorem xsdAnyURI_wf : (xsdAnyURI M P).WellFormed where
  lex_iff := by
    intro s
    simp only [xsdAnyURI]
    by_cases h : P.anyURILexical s <;> simp [h]
  lex_value := by
    intro s v h
    simp only [xsdAnyURI] at h
    by_cases hs : P.anyURILexical s
    · simp [hs] at h; exact ⟨s, h.symm, hs⟩
    · simp [hs] at h
  facet_subset := fun _ _ _ h => h.2.1
  facet_outside := fun _ _ h h' => h h'.1
  minLexical_sub := fun _ h => h.elim

theorem rdfXMLLiteral_wf : (rdfXMLLiteral M P).WellFormed where
  lex_iff := by
    intro s
    simp only [rdfXMLLiteral]
    by_cases h : P.xmlLexical s <;> simp [h]
  lex_value := by
    intro s v h
    simp only [rdfXMLLiteral] at h
    by_cases hs : P.xmlLexical s
    · simp [hs] at h; exact ⟨s, h.symm, hs⟩
    · simp [hs] at h
  facet_subset := fun _ _ h => h.elim
  facet_outside := fun _ _ _ h => h
  minLexical_sub := fun _ h => h.elim

end WF

/-! ## Validation: examples of Sections 4.4 to 4.8 -/

example : booleanLex "true".toList = some true := by decide
example : booleanLex "1".toList = some true := by decide
example : booleanLex "false".toList = some false := by decide
example : booleanLex "0".toList = some false := by decide
example : booleanLex "TRUE".toList = none := by decide
example : booleanLex "".toList = none := by decide

/-- XSD 3.3.15: '0FB7' is a lexical representation of the two-octet value 00001111 10110111. -/
example : hexBinaryMap "0FB7".toList = some [15, 183] := by decide
/-- Section 4.5: `"0203"^^xsd:hexBinary` is the octet sequence consisting of the octets 2 and 3. -/
example : hexBinaryMap "0203".toList = some [2, 3] := by decide
example : hexBinaryMap "020".toList = none := by decide
example : hexBinaryMap "0G".toList = none := by decide
example : hexBinaryMap "".toList = some [] := by decide
example : hexBinaryMap "0fB7".toList = hexBinaryMap "0Fb7".toList := by decide
/-- Base64 (RFC 3548 test vectors). -/
example : base64BinaryMap "TWFu".toList = some [77, 97, 110] := by decide
example : base64BinaryMap "TWE=".toList = some [77, 97] := by decide
example : base64BinaryMap "TQ==".toList = some [77] := by decide
example : base64BinaryMap "TWFuTWE=".toList = some [77, 97, 110, 77, 97] := by decide
example : base64BinaryMap "T W F u".toList = some [77, 97, 110] := by decide
example : base64BinaryMap "TR==".toList = none := by decide
example : base64BinaryMap "TWF=".toList = none := by decide
example : base64BinaryMap "TWF".toList = none := by decide
example : base64BinaryMap "".toList = some [] := by decide
/-- The grammar of XSD 3.3.16.1: at most one space after a character, none at the start, none
after the last character of a final quad, an optional space between the two `=` of Padded8; the
number of non-space characters is a multiple of four. -/
example : base64BinaryMap "TQ= =".toList = some [77] := by decide
example : base64BinaryMap "T Q = =".toList = some [77] := by decide
example : base64BinaryMap "TW E=".toList = some [77, 97] := by decide
example : base64BinaryMap " TWFu".toList = none := by decide
example : base64BinaryMap "TWFu ".toList = none := by decide
example : base64BinaryMap "T  WFu".toList = none := by decide
example : base64BinaryMap "TWFuT".toList = none := by decide
example : base64BinaryMap "TQ=".toList = none := by decide
example : base64BinaryMap "TQ==TWFu".toList = none := by decide
example : isBase64Binary "TWFu TWFu".toList = true := by decide
/-- More samples of the lexical space (production [27]) and of strings outside it. -/
example : ["", "TWFu", "TWE=", "TQ==", "T W F u", "TQ= =", "TWFuTWE="].all (fun s => isBase64Binary s.toList) = true := by decide
example : [" TWFu", "TWFu ", "TR==", "TWF=", "=", "TWF"].all (fun s => !isBase64Binary s.toList) = true := by decide

/-- The example of Section 4.5: the hexBinary value `[2, 3]` is not a value of base64Binary,
because the two value spaces are disjoint copies of the octet sequences. So
`DataPropertyRange( a:personID xsd:base64Binary )` together with
`"0203"^^xsd:hexBinary` is inconsistent. -/
theorem hex_b64_disjoint (M : RealModel) (o p : List Nat) : (DataValue.hex o : DataValue M) ≠ DataValue.b64 p := by
  intro h; cases h
theorem personID_value_not_base64 (M : RealModel) (P : Params M) :
    ∃ v, (xsdHexBinary M P).lexMap "0203".toList = some v ∧ ¬ (xsdBase64Binary M P).valueSpace v := by
  have h : hexBinaryMap ['0', '2', '0', '3'] = some [2, 3] := by decide
  refine ⟨.hex [2, 3], by simp [xsdHexBinary, binaryDatatype, octetGuard, h], ?_⟩
  rintro ⟨o, h, _⟩; cases h

end Owl2Verify.SemWeb.Full.OwlDatatypes
