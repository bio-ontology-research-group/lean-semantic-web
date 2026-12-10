import Owl2Verify.SemWeb.Full.OwlDatatypes.Core

/-!
# OWL 2 Datatype Maps: Section 4.3 and the rdf:PlainLiteral specification

Section 4.3 (Strings: rdf:PlainLiteral, xsd:string, xsd:normalizedString, xsd:token,
xsd:language, xsd:Name, xsd:NCName, xsd:NMTOKEN) and Sections 2 to 5 of "rdf:PlainLiteral: A
Datatype for RDF Plain Literals (Second Edition)": value space, lexical space, facet space
(Table 1), the syntax rule of Section 4, and the functions of Section 5.
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-! ## Language tags (BCP 47 / RFC 4646) and language ranges (RFC 4647) -/

def stAlpha (lo hi : Nat) (w : Str) : Bool := decide (lo ≤ w.length ∧ w.length ≤ hi) && w.all isAlpha
def stDigits (n : Nat) (w : Str) : Bool := w.length == n && w.all Char.isDigit
def stAlnum (lo hi : Nat) (w : Str) : Bool := decide (lo ≤ w.length ∧ w.length ≤ hi) && w.all isAlnum
def stSingleton (w : Str) : Bool := w.length == 1 && w.all isAlnum && w != ['x'] && w != ['X']
def stX (w : Str) : Bool := w == ['x'] || w == ['X']
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)` -/
def stVariant (w : Str) : Bool :=
  stAlnum 5 8 w || (match w with | c :: _ => w.length == 4 && c.isDigit && w.all isAlnum | [] => false)

/-- RFC 4646 Figure 1, production `langtag`, as a regular expression over the list of hyphen
separated subtags (the hyphens are the separators):
`language ["-" script] ["-" region] *("-" variant) *("-" extension) ["-" privateuse]`. -/
def langtagRe : Re Str :=
  Re.seqs
    [ Re.alt (Re.seq (Re.ch (stAlpha 2 3)) (Re.rep (Re.ch (stAlpha 3 3)) 0 3))
        (Re.alt (Re.ch (stAlpha 4 4)) (Re.ch (stAlpha 5 8))),
      Re.opt (Re.ch (stAlpha 4 4)),
      Re.opt (Re.alt (Re.ch (stAlpha 2 2)) (Re.ch (stDigits 3))),
      Re.star (Re.ch stVariant),
      Re.star (Re.seq (Re.ch stSingleton) (Re.plus (Re.ch (stAlnum 2 8)))),
      Re.opt (Re.seq (Re.ch stX) (Re.plus (Re.ch (stAlnum 1 8)))) ]

/-- "A language tag is a string matching the langtag production from BCP 47" (rdf:PlainLiteral
Section 2). Well-formedness, not validity against the IANA registry: "en-fubar" is a language
tag. -/
def isLangtag (s : Str) : Bool := langtagRe.accepts (splitOnChar '-' s)

/-- RFC 4647 2.2: `extended-language-range = (1*8ALPHA / "*") *("-" (1*8alphanum / "*"))`. -/
def isExtendedRange (s : Str) : Bool :=
  match splitOnChar '-' s with
  | [] => false
  | f :: r => (f == ['*'] || stAlpha 1 8 f) && r.all (fun w => w == ['*'] || stAlnum 1 8 w)

/-- RFC 4647 2.1: `basic-language-range = (1*8ALPHA *("-" 1*8alphanum)) / "*"`; Section 4.3 of
OWL 2: "only basic language ranges [BCP 47] are supported in the rdf:langRange constraining
facet". -/
def isBasicRange (s : Str) : Bool :=
  s == ['*'] ||
  (match splitOnChar '-' s with
   | [] => false
   | f :: r => stAlpha 1 8 f && r.all (stAlnum 1 8))

def eqCI (a b : Str) : Bool := lowerStr a == lowerStr b

theorem toLower_of_not (d : Char) (h : ¬ (65 ≤ d.val ∧ d.val ≤ 90)) : d.toLower = d := by
  simp [Char.toLower, h]

theorem toLower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  by_cases h : 65 ≤ c.val ∧ c.val ≤ 90
  · have hv : c.toLower.val = c.val + 32 := by simp [Char.toLower, h]
    have h3 : ¬ (65 ≤ c.toLower.val ∧ c.toLower.val ≤ 90) := by
      rw [hv]
      rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le] at *
      simp [UInt32.toNat_add] at *
      omega
    exact toLower_of_not _ h3
  · rw [toLower_of_not c h]
    exact toLower_of_not _ h

theorem lowerStr_idem (s : Str) : lowerStr (lowerStr s) = lowerStr s := by
  simp [lowerStr, List.map_map, Function.comp_def, toLower_idem]

/-- The loop of step 3 of RFC 4647 3.3.2 (Extended Filtering), with explicit fuel. Modelling
note: every recursive call shortens the range, the tag, or both, so the fuel
`range.length + tag.length + 1` supplied by `extendedMatch` always suffices. -/
def extLoop : Nat → List Str → List Str → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, r :: rs, ts =>
      if r == ['*'] then extLoop n rs ts
      else match ts with
        | [] => false
        | t :: ts' =>
            if eqCI r t then extLoop n rs ts'
            else if t.length == 1 then false
            else extLoop n (r :: rs) ts'

/-- RFC 4647 3.3.2 "Extended Filtering": does the extended language range match the tag?
Steps 1-2 (first subtags) followed by the loop of step 3; step 4: "When the language range's list
has no more subtags, the match succeeds". -/
def extendedMatch (range tag : Str) : Bool :=
  match splitOnChar '-' range, splitOnChar '-' tag with
  | r :: rs, t :: ts => (r == ['*'] || eqCI r t) && extLoop (rs.length + ts.length + 1) rs ts
  | _, _ => false

/-! ## The rdf:PlainLiteral datatype (Section 3 of RDF:PLAINLITERAL) -/

/-- Section 3, Value Space: "all strings, and all pairs of the form < "abc" , "lc-langtag" >
where "abc" is a string and "lc-langtag" is a lowercase language tag." -/
def plValueSpace (M : RealModel) : DataValue M → Prop
  | .str s => s.isXml
  | .langStr s l => s.isXml ∧ ∃ t, isLangtag t = true ∧ l = lowerStr t
  | _ => False

/-- Value-space pairs carry lowercase tags ("lc-langtag" is "a lowercase language tag"). The
value space is stated as the lowercase normalisation of language tags; this is the same set
because `lowerStr` is idempotent (and the langtag grammar is case-insensitive). -/
theorem plValueSpace_lower (M : RealModel) (s l : Str) (h : plValueSpace M (.langStr s l)) :
    l = lowerStr l := by
  obtain ⟨_, t, _, rfl⟩ := h
  exact (lowerStr_idem t).symm

/-- Split at the last `@`: the string before and the (possibly empty) text after it. -/
def splitLastAt (s : Str) : Option (Str × Str) :=
  let rs := s.reverse
  let tagR := rs.takeWhile (· != '@')
  let rest := rs.dropWhile (· != '@')
  match rest with
  | [] => none
  | _ :: rest' => some (rest'.reverse, tagR.reverse)

/-- Section 3, Lexical Space and its mapping: "a string of the form "abc@langTag" where "abc" is an
arbitrary (possibly empty) string, and "langTag" is either the empty string or a (not necessarily
lowercase) language tag. ... If "langTag" is empty, then dv is equal to the string "abc" and if
"langTag" is not empty, then dv is equal to the pair < "abc", "lc-langtag" >". As the language tag
contains no `@`, the decomposition is the split at the last `@`. -/
def plLexMap (M : RealModel) (s : Str) : Option (DataValue M) :=
  if s.all isXmlChar = true then
    match splitLastAt s with
    | some (abc, tag) =>
        if tag.isEmpty then some (.str abc)
        else if isLangtag tag then some (.langStr abc (lowerStr tag)) else none
    | none => none
  else none

/-- The lexical-to-value relation exactly as worded in Section 3. -/
def PLLexRel (M : RealModel) (s : Str) (dv : DataValue M) : Prop :=
  ∃ abc tag, s = abc ++ '@' :: tag ∧
    ((tag = [] ∧ dv = .str abc) ∨ (tag ≠ [] ∧ isLangtag tag = true ∧ dv = .langStr abc (lowerStr tag)))

theorem splitLastAt_spec (s abc tag : Str) (h : splitLastAt s = some (abc, tag)) :
    s = abc ++ '@' :: tag := by
  unfold splitLastAt at h
  simp only [] at h
  have h1 := List.takeWhile_append_dropWhile (p := fun x => x != '@') (l := s.reverse)
  have h2 := List.head?_dropWhile_not (fun x => x != '@') s.reverse
  generalize hd : List.dropWhile (fun x => x != '@') s.reverse = d at h h1 h2
  generalize ht : List.takeWhile (fun x => x != '@') s.reverse = t at h h1 h2
  cases d with
  | nil => simp at h
  | cons a r =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp at h2
    subst h2
    have : s = (t ++ '@' :: r).reverse := by rw [h1]; simp
    rw [this]; simp

/-- The executable lexical mapping implies the relation of the specification. -/
theorem plLexMap_sound (M : RealModel) (s : Str) (dv : DataValue M) (h : plLexMap M s = some dv) :
    PLLexRel M s dv := by
  unfold plLexMap at h
  split at h
  · cases e : splitLastAt s with
    | none => simp [e] at h
    | some p =>
      obtain ⟨abc, tag⟩ := p
      have hs := splitLastAt_spec s abc tag e
      simp only [e] at h
      by_cases ht : tag.isEmpty = true
      · simp [ht] at h
        subst h
        have : tag = [] := by simpa using ht
        exact ⟨abc, tag, hs, Or.inl ⟨this, rfl⟩⟩
      · have ht' : tag ≠ [] := by simpa using ht
        simp [ht] at h
        obtain ⟨hl, rfl⟩ := h
        exact ⟨abc, tag, hs, Or.inr ⟨ht', hl, rfl⟩⟩
  · simp at h

/-- IRI of a non-negative integer constraining value (`n`). -/
def IsNat {M : RealModel} (v : DataValue M) (n : Nat) : Prop :=
  v = DataValue.real (M.ofRat (ratOfNat n))

/-- Length of a data value in characters (strings, plain-literal pairs, IRIs) or octets. -/
def DataValue.len? {M : RealModel} : DataValue M → Option Nat
  | .str s => some s.length
  | .langStr s _ => some s.length
  | .iri s => some s.length
  | .hex o => some o.length
  | .b64 o => some o.length
  | _ => none

/-- The string a pattern is matched against. -/
def DataValue.strPart? {M : RealModel} : DataValue M → Option Str
  | .str s => some s
  | .langStr s _ => some s
  | .iri s => some s
  | _ => none

/-- Facet space of the length-like facets and (if `withPattern`) `xsd:pattern`: "(xsd:length n)"
etc. with n a non-negative integer, and `(xsd:pattern r)` with r a regular expression. -/
def lengthFacetSpace {M : RealModel} (P : Params M) (withPattern : Bool) (p : FacetPair M) : Prop :=
  ((p.1 = lengthF ∨ p.1 = minLengthF ∨ p.1 = maxLengthF) ∧ ∃ n, IsNat p.2 n) ∨
  (withPattern = true ∧ p.1 = patternF ∧ ∃ r, p.2 = .str r ∧ P.regexValid r)

/-- The subset of `vs` picked by a length-like or pattern facet pair. -/
def lengthFacetMap {M : RealModel} (P : Params M) (vs : DataValue M → Prop) (p : FacetPair M)
    (x : DataValue M) : Prop :=
  vs x ∧
  ((p.1 = lengthF ∧ ∃ n, IsNat p.2 n ∧ x.len? = some n) ∨
   (p.1 = minLengthF ∧ ∃ n l, IsNat p.2 n ∧ x.len? = some l ∧ n ≤ l) ∨
   (p.1 = maxLengthF ∧ ∃ n l, IsNat p.2 n ∧ x.len? = some l ∧ l ≤ n) ∨
   (p.1 = patternF ∧ ∃ r s, p.2 = .str r ∧ P.regexValid r ∧ x.strPart? = some s ∧
      P.regexMatches r s))

/-- Table 1 (langRange part): `( rdf:langRange v )` with v an extended language range is mapped
to "all pairs of the form < "abc" , "lc-langtag" > such that "lc-langtag" matches v under
extended filtering". -/
def langRangeMap {M : RealModel} (p : FacetPair M) (x : DataValue M) : Prop :=
  p.1 = langRangeF ∧ ∃ r s l, p.2 = .str r ∧ isExtendedRange r = true ∧ x = .langStr s l ∧
    extendedMatch r l = true

/-- rdf:PlainLiteral as defined in the rdf:PlainLiteral specification (Table 1), restricted to the
constraining facets that the OWL 2 specification calls normative: xsd:length, xsd:minLength,
xsd:maxLength, xsd:pattern and rdf:langRange. (xs:enumeration and xs:assertion of Table 1 are
omitted: they are not normative in OWL 2 and their constraining value is not a single data
value.) The langRange facet space allows any extended language range here. -/
def plainLiteralDoc (M : RealModel) (P : Params M) : Datatype M where
  iri := rdf "PlainLiteral"
  valueSpace := plValueSpace M
  lexicalSpace := fun s => (plLexMap M s).isSome = true
  lexMap := plLexMap M
  facetSpace := fun p => lengthFacetSpace P true p ∨
    (p.1 = langRangeF ∧ ∃ r, p.2 = .str r ∧ isExtendedRange r = true)
  facetMap := fun p x => (lengthFacetSpace P true p ∧ lengthFacetMap P (plValueSpace M) p x) ∨
    (plValueSpace M x ∧ (∃ r, p.2 = .str r ∧ isExtendedRange r = true) ∧ langRangeMap p x)
  normativeFacets := [lengthF, minLengthF, maxLengthF, patternF, langRangeF]
  minLexical := fun _ => False

/-- Section 4.3: the OWL 2 datatype rdf:PlainLiteral: "only basic language ranges [BCP 47] are
supported in the rdf:langRange constraining facet". -/
def plainLiteral (M : RealModel) (P : Params M) : Datatype M :=
  { plainLiteralDoc M P with
    facetSpace := fun p => lengthFacetSpace P true p ∨
      (p.1 = langRangeF ∧ ∃ r, p.2 = .str r ∧ isBasicRange r = true)
    facetMap := fun p x => (lengthFacetSpace P true p ∧ lengthFacetMap P (plValueSpace M) p x) ∨
      (plValueSpace M x ∧ (∃ r, p.2 = .str r ∧ isBasicRange r = true) ∧ langRangeMap p x) }

/-! ## The XSD string datatypes of Section 4.3 -/

def inRanges (rs : List (Nat × Nat)) (c : Char) : Bool :=
  rs.any (fun r => decide (r.1 ≤ c.toNat ∧ c.toNat ≤ r.2))

/-- XML 1.0 (Fifth Edition) production [4] `NameStartChar`. -/
def nameStartRanges : List (Nat × Nat) :=
  [(0x3A, 0x3A), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF),
   (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF),
   (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]
/-- Production [4a] `NameChar`: NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] |
[#x203F-#x2040]. -/
def nameCharRanges : List (Nat × Nat) :=
  nameStartRanges ++ [(0x2D, 0x2D), (0x2E, 0x2E), (0x30, 0x39), (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)]

def isNameStartChar (c : Char) : Bool := inRanges nameStartRanges c
def isNameChar (c : Char) : Bool := inRanges nameCharRanges c

/-- `Name ::= NameStartChar (NameChar)*` -/
def isName : Str → Bool
  | c :: cs => isNameStartChar c && cs.all isNameChar
  | [] => false
/-- `NCName ::= Name - (Char* ':' Char*)` (Namespaces in XML). -/
def isNCName (s : Str) : Bool := isName s && !(s.contains ':')
/-- `Nmtoken ::= (NameChar)+` -/
def isNmtoken (s : Str) : Bool := !s.isEmpty && s.all isNameChar

/-- xsd:normalizedString: no carriage return, line feed or tab. -/
def isNormalizedString (s : Str) : Bool := s.all (fun c => c != '\t' && c != '\n' && c != '\r')

def noDoubleSpace : Str → Bool
  | ' ' :: ' ' :: _ => false
  | _ :: r => noDoubleSpace r
  | [] => true

/-- xsd:token: normalizedString, no leading or trailing space, no internal sequences of two or
more spaces. -/
def isToken (s : Str) : Bool :=
  isNormalizedString s && s.head? != some ' ' && s.getLast? != some ' ' && noDoubleSpace s

/-- xsd:language: the pattern `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*` (XSD 1.1 3.4.3). -/
def languageRe : Re Char :=
  Re.seq (Re.rep (Re.ch isAlpha) 1 8)
    (Re.star (Re.seq (Re.lit ['-']) (Re.rep (Re.ch isAlnum) 1 8)))
def isLanguage (s : Str) : Bool := languageRe.accepts s

/-- A string datatype whose value space is `{ str s | s ∈ chars, ok s }`; identity lexical mapping
(whitespace pre-processing of XSD is not modelled). Normative facets: xsd:length, xsd:minLength,
xsd:maxLength, xsd:pattern (Section 4.3). -/
def stringDatatype (M : RealModel) (P : Params M) (i : IRI) (ok : Str → Bool) : Datatype M where
  iri := i
  valueSpace := fun v => ∃ s, v = .str s ∧ s.isXml ∧ ok s = true
  lexicalSpace := fun s => s.isXml ∧ ok s = true
  lexMap := fun s => if s.all isXmlChar = true ∧ ok s = true then some (.str s) else none
  facetSpace := lengthFacetSpace P true
  facetMap := fun p x => lengthFacetSpace P true p ∧
    lengthFacetMap P (fun v => ∃ s, v = .str s ∧ s.isXml ∧ ok s = true) p x
  normativeFacets := [lengthF, minLengthF, maxLengthF, patternF]
  minLexical := fun _ => False

def xsdString (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "string") (fun _ => true)
def xsdNormalizedString (M : RealModel) (P : Params M) : Datatype M :=
  stringDatatype M P (xsd "normalizedString") isNormalizedString
def xsdToken (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "token") isToken
def xsdLanguage (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "language") isLanguage
def xsdName (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "Name") isName
def xsdNCName (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "NCName") isNCName
def xsdNMTOKEN (M : RealModel) (P : Params M) : Datatype M := stringDatatype M P (xsd "NMTOKEN") isNmtoken

theorem plainLiteral_wf (M : RealModel) (P : Params M) : (plainLiteral M P).WellFormed where
  lex_iff := fun _ => Iff.rfl
  lex_value := by
    intro s v h
    show plValueSpace M v
    have h : plLexMap M s = some v := h
    unfold plLexMap at h
    split at h
    · rename_i hc
      cases e : splitLastAt s with
      | none => simp [e] at h
      | some p =>
        obtain ⟨abc, tag⟩ := p
        simp only [e] at h
        have hs := splitLastAt_spec s abc tag e
        have hx : abc.isXml := by
          intro c hc'
          have : c ∈ s := by rw [hs]; simp [hc']
          exact (List.all_eq_true.mp hc) c this
        by_cases ht : tag.isEmpty = true
        · simp [ht] at h; subst h; exact hx
        · simp [ht] at h
          obtain ⟨hl, rfl⟩ := h
          exact ⟨hx, tag, hl, rfl⟩
    · simp at h
  facet_subset := by
    intro f v _ h
    rcases h with ⟨_, h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h
  facet_outside := by
    intro f v h h'
    apply h
    rcases h' with h' | ⟨_, ⟨r, hr, hb⟩, hm⟩
    · exact Or.inl h'.1
    · exact Or.inr ⟨hm.1, r, hr, hb⟩
  minLexical_sub := fun _ h => h.elim

/-! ## Section 5 of RDF:PLAINLITERAL: functions on rdf:PlainLiteral data values

The XPath type errors (`err:FORG0006`) are not modelled: an argument outside the value space of
rdf:PlainLiteral yields `none` (as does the "empty sequence" result of `plfn:compare`). -/

section Functions
variable {M : RealModel}

/-- 5.1.1 `plfn:PlainLiteral-from-string-lang`: "returns the data value < $arg1, lowercase($arg2) >
if $arg2 is present, and returns the data value $arg1 otherwise ... $arg2 -- if present -- must be
a (nonempty) language tag". -/
def plfnFromStringLang (s : Str) (lang : Option Str) : Option (DataValue M) :=
  if s.all isXmlChar = true then
    match lang with
    | none => some (.str s)
    | some l => if isLangtag l = true then some (.langStr s (lowerStr l)) else none
  else none

/-- 5.1.2 `plfn:string-from-PlainLiteral`: "returns the string part s". -/
def plfnString : DataValue M → Option Str
  | .str s => some s
  | .langStr s _ => some s
  | _ => none

/-- 5.1.3 `plfn:lang-from-PlainLiteral`: "returns the language tag l ..., and returns the empty
string if $arg is an rdf:PlainLiteral data value of the form s". -/
def plfnLang : DataValue M → Option Str
  | .str _ => some []
  | .langStr _ l => some l
  | _ => none

/-- The default collation of `fn:compare`: comparison of code point sequences (the XPath default
collation is implementation-defined; this is the Unicode codepoint collation). -/
def codepointCompare : Str → Str → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if a.toNat < b.toNat then -1 else if b.toNat < a.toNat then 1 else codepointCompare as bs

/-- 5.2.1 `plfn:compare`: "returns the empty sequence if one of the arguments is empty, if one of
$comparand1 and $comparand2 has a language tag and the other one does not, or if the language
parts ... are unequal; otherwise, this function returns -1, 0, or 1" comparing the string parts
under the collation. -/
def plfnCompare (collation : Str → Str → Int) :
    Option (DataValue M) → Option (DataValue M) → Option Int
  | some a, some b =>
      match plfnLang a, plfnLang b, plfnString a, plfnString b with
      | some la, some lb, some sa, some sb => if la = lb then some (collation sa sb) else none
      | _, _, _, _ => none
  | _, _ => none

/-- 5.3.1 `plfn:length`: "the number of characters in the string part". -/
def plfnLength (a : DataValue M) : Option Nat := (plfnString a).map List.length

/-- 5.3.2 `plfn:matches-language-range`: "returns true in case $arg is an rdf:PlainLiteral data
value of the form < s, l > with l a language tag that matches the extended language range $range
as specified by the extended filtering algorithm ...; otherwise, it returns false", in particular
for a string value and for the empty sequence. -/
def plfnMatchesLanguageRange (arg : Option (DataValue M)) (range : Str) : Bool :=
  match arg with
  | some (.langStr _ l) => extendedMatch range l
  | _ => false

end Functions

/-! ## Section 4 of RDF:PLAINLITERAL: syntax -/

/-- "typed literals with rdf:PlainLiteral as the datatype are considered by this specification to
be not valid in syntaxes for RDF graphs or SPARQL". -/
def typedLiteralValidInRdfSyntax (datatypeIri : IRI) : Prop := datatypeIri ≠ rdf "PlainLiteral"

/-- The plain literal that stands for the rdf:PlainLiteral lexical form "abc@langTag": the string
and the (optional) language tag, i.e. `"abc"` or `"abc"@langTag` (OWL 2 Section 5.7 abbreviations). -/
def plainLiteralSyntax (lex : Str) : Option (Str × Option Str) :=
  match splitLastAt lex with
  | some (abc, []) => some (abc, none)
  | some (abc, tag) => if isLangtag tag = true then some (abc, some tag) else none
  | none => none

/-! ## Containment of the XSD string datatypes (Section 4.3)

"the value spaces of all of these datatypes are contained in the value space of rdf:PlainLiteral" -/

theorem stringDatatype_sub_plainLiteral (M : RealModel) (P : Params M) (i : IRI) (ok : Str → Bool)
    (v : DataValue M) (h : (stringDatatype M P i ok).valueSpace v) : plValueSpace M v := by
  obtain ⟨s, rfl, hx, _⟩ := h
  exact hx

theorem token_sub_normalizedString (s : Str) (h : isToken s = true) : isNormalizedString s = true := by
  simp [isToken] at h
  exact h.1.1.1

theorem ncname_sub_name (s : Str) (h : isNCName s = true) : isName s = true := by
  simp [isNCName] at h
  exact h.1

/-! ## Validation: the examples of RDF:PLAINLITERAL Sections 2 and 3 and of OWL 2 Section 4.3 -/

instance (s : Str) : Decidable s.isXml := inferInstanceAs (Decidable (∀ c ∈ s, isXmlChar c = true))
theorem abc_xml : Str.isXml "abc".toList := by decide

/-- The table of lexical forms of Section 3. -/
example : plLexMap ratModel "Family Guy@en".toList = some (.langStr "Family Guy".toList "en".toList) := by rfl
example : plLexMap ratModel "Family Guy@EN".toList = some (.langStr "Family Guy".toList "en".toList) := by rfl
example : plLexMap ratModel "Family Guy@FOX@en".toList = some (.langStr "Family Guy@FOX".toList "en".toList) := by rfl
example : plLexMap ratModel "Family Guy@".toList = some (.str "Family Guy".toList) := by rfl
example : plLexMap ratModel "Family Guy@FOX@".toList = some (.str "Family Guy@FOX".toList) := by rfl
/-- Strings that are not lexical forms: no `@`, and `12` is not a language tag. -/
example : (plLexMap ratModel "Family Guy".toList).isSome = false := by rfl
example : (plLexMap ratModel "Family Guy@12".toList).isSome = false := by rfl

/-- "The language tag "en-fubar" ... matches the langtag production": a perfectly valid language
tag for the purpose of the specification; so < "some string" , "en-fubar" > is in the value space. -/
example : isLangtag "en-fubar".toList = true := by decide
example : isLangtag "en-US".toList = true := by decide
example : isLangtag "de-Latn-DE-1996".toList = true := by decide
example : isLangtag "zh-yue-HK".toList = true := by decide
example : isLangtag "en-a-bbb-x-a-ccc".toList = true := by decide
example : isLangtag "12".toList = false := by decide
example : isLangtag "".toList = false := by decide
example : isLangtag "en-".toList = false := by decide
example : isLangtag "x-private".toList = false := by decide
example (M : RealModel) :
    plValueSpace M (.langStr "some string".toList "en-fubar".toList) :=
  ⟨(by decide : Str.isXml "some string".toList), "en-fubar".toList, by decide, rfl⟩

/-- RFC 4647 3.3.2 examples: "de-*-DE" (synonym "de-DE") matches `de-DE`, `de-de`, `de-Latn-DE`,
`de-Latf-DE`, `de-DE-x-goethe`, `de-Latn-DE-1996`, `de-Deva-DE`; it does not match `de`,
`de-x-DE`, `de-Deva`. -/
example : ["de-DE", "de-de", "de-Latn-DE", "de-Latf-DE", "de-DE-x-goethe", "de-Latn-DE-1996",
    "de-Deva-DE"].all (fun t => extendedMatch "de-DE".toList t.toList) = true := by decide
example : ["de", "de-x-DE", "de-Deva"].all (fun t => !extendedMatch "de-DE".toList t.toList) = true := by decide
example : extendedMatch "de-*-DE".toList "de-Latn-DE".toList = true := by decide
example : extendedMatch "*".toList "xx-yy".toList = true := by decide

/-- The langRange example of Section 3: "contains the pairs < "abc" , "de-de" > and
< "abc" , "de-de-1996" > ..., but not ... < "abc" , "de-deva" >". -/
example : extendedMatch "de-DE".toList "de-de".toList = true := by decide
example : extendedMatch "de-DE".toList "de-de-1996".toList = true := by decide
example : extendedMatch "de-DE".toList "de-deva".toList = false := by decide
/-- The same paragraph also claims that "de-DE" does not match `< "abc" , "de-latn-de" >`; extended
filtering as specified in RFC 4647 3.3.2 (and its own example `de-Latn-DE`) matches it. The
executable translation of RFC 4647 therefore contradicts the sentence of Section 3 of
RDF:PLAINLITERAL (see Observations). -/
theorem langRange_example_contradicts_rfc4647 :
    extendedMatch "de-DE".toList "de-latn-de".toList = true := by decide

/-- `( rdf:langRange "*" )` is mapped to exactly the pairs with a language tag: it contains
`< "abc" , "en" >` and, as a plain string is not a pair, not "abc". -/
example (M : RealModel) (P : Params M) :
    (plainLiteral M P).facetMap (langRangeF, .str "*".toList) (.langStr "abc".toList "en".toList) :=
  Or.inr ⟨⟨abc_xml, "en".toList, by decide, rfl⟩, ⟨"*".toList, rfl, by decide⟩,
    rfl, "*".toList, "abc".toList, "en".toList, rfl, by decide, rfl, by decide⟩
example (M : RealModel) (P : Params M) :
    ¬ (plainLiteral M P).facetMap (langRangeF, .str "*".toList) (.str "abc".toList) := by
  rintro (⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩)
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp [langRangeF, lengthF, minLengthF, maxLengthF, patternF, rdf, xsd, rdfNS, xsdNS] at h
  · cases h

/-- "the subset ... corresponding to the facet pair ( xs:length 3 ) contains the string "abc", as
well as the pairs < "abc" , "en" > and < "abc" , "de" >." -/
example (M : RealModel) (P : Params M) :
    let three : DataValue M := .real (M.ofRat (ratOfNat 3))
    (plainLiteral M P).facetMap (lengthF, three) (.str "abc".toList) ∧
    (plainLiteral M P).facetMap (lengthF, three) (.langStr "abc".toList "en".toList) ∧
    (plainLiteral M P).facetMap (lengthF, three) (.langStr "abc".toList "de".toList) := by
  intro three
  refine ⟨Or.inl ⟨Or.inl ⟨Or.inl rfl, 3, rfl⟩, abc_xml, Or.inl ⟨rfl, 3, rfl, rfl⟩⟩,
          Or.inl ⟨Or.inl ⟨Or.inl rfl, 3, rfl⟩, ⟨abc_xml, "en".toList, by decide, rfl⟩, Or.inl ⟨rfl, 3, rfl, rfl⟩⟩,
          Or.inl ⟨Or.inl ⟨Or.inl rfl, 3, rfl⟩, ⟨abc_xml, "de".toList, by decide, rfl⟩, Or.inl ⟨rfl, 3, rfl, rfl⟩⟩⟩

/-- Section 5: functions. -/
example : (plfnFromStringLang (M := ratModel) "abc".toList (some "EN".toList)).isSome = true := by decide
example : (plfnFromStringLang (M := ratModel) "abc".toList (some "12".toList)).isSome = false := by decide
example : plfnMatchesLanguageRange (M := ratModel) none "*".toList = false := by decide
example : plfnMatchesLanguageRange (M := ratModel) (some (.str "abc".toList)) "*".toList = false := by decide
example : plfnMatchesLanguageRange (M := ratModel) (some (.langStr "abc".toList "de-de".toList)) "de-DE".toList = true := by decide
example : plfnLength (M := ratModel) (.langStr "abc".toList "de".toList) = some 3 := by decide
example : plfnCompare (M := ratModel) codepointCompare (some (.str "a".toList)) (some (.str "b".toList)) = some (-1) := by decide
example : plfnCompare (M := ratModel) codepointCompare (some (.str "a".toList)) (some (.langStr "a".toList "en".toList)) = none := by decide
example : plfnCompare (M := ratModel) codepointCompare (some (.langStr "b".toList "en".toList)) (some (.langStr "a".toList "en".toList)) = some 1 := by decide
example : plfnCompare (M := ratModel) codepointCompare (some (.langStr "b".toList "en".toList)) (some (.langStr "a".toList "de".toList)) = none := by decide
example : plainLiteralSyntax "Family Guy@".toList = some ("Family Guy".toList, none) := by decide
example : plainLiteralSyntax "Padre de familia@es".toList = some ("Padre de familia".toList, some "es".toList) := by decide

/-- Section 2: the language tag "12" is not a tag; XML characters. -/
example : isXmlChar 'a' = true := by decide
example : isXmlChar '\u0001' = false := by decide
example : isXmlChar '\uFFFE' = false := by decide
example : isXmlChar '\n' = true := by decide

/-- The XSD string types of Section 4.3. -/
example : isNormalizedString "a b".toList = true := by decide
example : isNormalizedString "a\tb".toList = false := by decide
example : isToken " a".toList = false := by decide
example : isToken "a  b".toList = false := by decide
example : isToken "a b".toList = true := by decide
example : isLanguage "en-US".toList = true := by decide
example : isLanguage "toolongsubtag-x".toList = false := by decide
example : isLanguage "".toList = false := by decide
example : isName "a:b".toList = true := by decide
example : isNCName "a:b".toList = false := by decide
example : isName "1a".toList = false := by decide
example : isNmtoken "1a".toList = true := by decide
example : isNmtoken "".toList = false := by decide

/-! ## Observations checked in Lean -/

/-- RDF:PLAINLITERAL Section 2 explains the count 1,112,033 by "The Char production from XML,
however, excludes the surrogate code points and the code points U+FFFE and U+FFFF". That would give
1,114,112 - 2,048 - 2 = 1,112,062; the stated 1,112,033 is the count of the XML `Char` production,
which additionally excludes the 29 control characters U+0000-U+0008, U+000B, U+000C and
U+000E-U+001F. -/
theorem char_count_explanation :
    1114112 - 2048 - 2 = 1112062 ∧ 1112062 - 1112033 = 29 ∧
    ((List.range 0x20).filter (fun n => !isXmlChar (Char.ofNat n))).length = 29 := by decide

/-- RDF:PLAINLITERAL 5.1.3: `plfn:lang-from-PlainLiteral( $arg as rdf:PlainLiteral ) as xs:language`
"returns the empty string if $arg is an rdf:PlainLiteral data value of the form s", but the empty
string is not in the value space of xs:language (XSD 1.1 3.4.3, Note: "The empty string is not a
member of the value space of language"). -/
theorem lang_from_PlainLiteral_result_not_language (M : RealModel) (s : Str) :
    plfnLang (M := M) (.str s) = some [] ∧ isLanguage [] = false := ⟨rfl, by decide⟩

end Owl2Verify.SemWeb.Full.OwlDatatypes
