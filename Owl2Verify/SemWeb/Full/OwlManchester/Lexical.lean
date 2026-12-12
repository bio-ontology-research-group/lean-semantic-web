import Owl2Verify.SemWeb.Full.OwlManchester.Structural

/-!
# OWL 2 Manchester Syntax §2 (preamble) and §2.1: lexical level

* the white space and comment conventions of §2;
* the terminal definitions of §2.1 (`fullIRI`, `prefixName`, `abbreviatedIRI`, `simpleIRI`,
  `nodeID`, `quotedString`, `languageTag`, the number literals, `nonNegativeInteger`), with the
  SPARQL productions they cite (`PNAME_NS`, `PNAME_LN`, `PN_LOCAL`, `BLANK_NODE_LABEL` and the
  character classes, transcribed from SPARQL Query Language for RDF, W3C Recommendation
  15 January 2008, productions [71]-[73], [95]-[100], which is the version the Note cites);
* the set of keyword terminals (every single-quoted terminal of the grammar);
* a total tokenizer (fuel = length of the input + 1).

Parameters (delegated by the Note to other documents): `LexParams.isIRI` (RFC 3987 `IRI`) and
`LexParams.isLangtag` (BCP 47 `langtag`).  `defaultLex` instantiates them with simplified checks
(scheme followed by allowed characters; SPARQL's LANGTAG shape).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-! ## Character classes (SPARQL 2008 [95]-[98]) -/

/-- `[A-Z]`. -/
def isUpper (c : Nat) : Bool := 65 ≤ c && c ≤ 90
/-- `[a-z]`. -/
def isLower (c : Nat) : Bool := 97 ≤ c && c ≤ 122
/-- `[0-9]`. -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- SPARQL [95] `PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]`. -/
def isPNCharsBase (c : Nat) : Bool :=
  isUpper c || isLower c || (0xC0 ≤ c && c ≤ 0xD6) || (0xD8 ≤ c && c ≤ 0xF6) ||
  (0xF8 ≤ c && c ≤ 0x2FF) || (0x370 ≤ c && c ≤ 0x37D) || (0x37F ≤ c && c ≤ 0x1FFF) ||
  (0x200C ≤ c && c ≤ 0x200D) || (0x2070 ≤ c && c ≤ 0x218F) || (0x2C00 ≤ c && c ≤ 0x2FEF) ||
  (0x3001 ≤ c && c ≤ 0xD7FF) || (0xF900 ≤ c && c ≤ 0xFDCF) || (0xFDF0 ≤ c && c ≤ 0xFFFD) ||
  (0x10000 ≤ c && c ≤ 0xEFFFF)

/-- SPARQL [96] `PN_CHARS_U ::= PN_CHARS_BASE | '_'`. -/
def isPNCharsU (c : Nat) : Bool := isPNCharsBase c || c = 95

/-- SPARQL [98] `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] |
[#x203F-#x2040]`. -/
def isPNChars (c : Nat) : Bool :=
  isPNCharsU c || c = 45 || isDigit c || c = 0xB7 || (0x300 ≤ c && c ≤ 0x36F) ||
  (0x203F ≤ c && c ≤ 0x2040)

/-- The tail `((PN_CHARS|'.')* PN_CHARS)?` shared by [99] and [100]. -/
def pnTail (cs : Text) : Bool :=
  cs.all (fun c => isPNChars c || c = 46) && (match cs.getLast? with
    | none => true
    | some l => isPNChars l)

/-- SPARQL [99] `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)?`. -/
def isPNPrefix : Text → Bool
  | [] => false
  | c :: cs => isPNCharsBase c && pnTail cs

/-- SPARQL [100] `PN_LOCAL ::= ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)?`. -/
def isPNLocal : Text → Bool
  | [] => false
  | c :: cs => (isPNCharsU c || isDigit c) && pnTail cs

/-- SPARQL [71] `PNAME_NS ::= PN_PREFIX? ':'`. -/
def isPNameNS (t : Text) : Bool :=
  match t.reverse with
  | 58 :: rp => rp.isEmpty || isPNPrefix rp.reverse
  | _ => false

/-- Split a text at its first colon: the part before it, and the part after it. -/
def splitColon : Text → Option (Text × Text)
  | [] => none
  | c :: cs =>
    if c = 58 then some ([], cs) else
    match splitColon cs with
    | some (a, b) => some (c :: a, b)
    | none => none

/-- SPARQL [72] `PNAME_LN ::= PNAME_NS PN_LOCAL`.  `PN_PREFIX` and `PN_LOCAL` contain no colon,
so the split is at the first colon.  Returns the prefix (without colon) and the local part. -/
def pnameLN (t : Text) : Option (Text × Text) :=
  match splitColon t with
  | some (p, l) => if (p.isEmpty || isPNPrefix p) && isPNLocal l then some (p, l) else none
  | none => none

/-- SPARQL [73] `BLANK_NODE_LABEL ::= '_:' PN_LOCAL`. -/
def isBlankNodeLabel : Text → Bool
  | 95 :: 58 :: l => isPNLocal l
  | _ => false

/-- SPARQL [76] `LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`, here without the `@` (used by
`defaultLex` as a stand-in for BCP 47). -/
def isSparqlLangtag (t : Text) : Bool :=
  let isAlpha := fun c => isUpper c || isLower c
  let rec go (first : Bool) (seen : Nat) : Text → Bool
    | [] => seen > 0
    | c :: cs =>
      if c = 45 then seen > 0 && go false 0 cs
      else if isAlpha c || (!first && isDigit c) then go first (seen + 1) cs
      else false
  go true 0 t

/-! ## Keyword terminals

"Prefixes in abbreviated IRIs must not match any of the keywords of this syntax ... Local parts
with no prefix ... must not match any keyword of this syntax" (§2.1).  The keyword terminals are
all single-quoted terminals of the grammar, listed here in order of appearance. -/

/-- Every single-quoted terminal of the grammar of §2 (in order of first appearance). -/
def keywords : List Text :=
  [ omn! ",", omn! "1", omn! "2", omn! "3", omn! "4", omn! "5", omn! "6", omn! "7", omn! "8",
    omn! "9", omn! "0", omn! "integer", omn! "decimal", omn! "float", omn! "string", omn! "^^",
    omn! "+", omn! "-", omn! ".", omn! "f", omn! "F", omn! "e", omn! "E", omn! "Datatype",
    omn! "(", omn! ")", omn! "Class", omn! "ObjectProperty", omn! "DataProperty",
    omn! "AnnotationProperty", omn! "NamedIndividual",
    omn! "Annotations:", omn! "Prefix:", omn! "Ontology:", omn! "Import:",
    omn! "inverse", omn! "or", omn! "and", omn! "not", omn! "{", omn! "}", omn! "[", omn! "]",
    omn! "length", omn! "minLength", omn! "maxLength", omn! "pattern", omn! "langRange",
    omn! "<=", omn! "<", omn! ">=", omn! ">",
    omn! "that", omn! "some", omn! "only", omn! "value", omn! "Self", omn! "min", omn! "max",
    omn! "exactly",
    omn! "Datatype:", omn! "EquivalentTo:", omn! "Class:", omn! "SubClassOf:",
    omn! "DisjointWith:", omn! "DisjointUnionOf:", omn! "HasKey:", omn! "ObjectProperty:",
    omn! "Domain:", omn! "Range:", omn! "Characteristics:", omn! "SubPropertyOf:",
    omn! "InverseOf:", omn! "SubPropertyChain:", omn! "o", omn! "Functional",
    omn! "InverseFunctional", omn! "Reflexive", omn! "Irreflexive", omn! "Symmetric",
    omn! "Asymmetric", omn! "Transitive", omn! "DataProperty:", omn! "AnnotationProperty:",
    omn! "Individual:", omn! "Types:", omn! "Facts:", omn! "SameAs:", omn! "DifferentFrom:",
    omn! "EquivalentClasses:", omn! "DisjointClasses:", omn! "EquivalentProperties:",
    omn! "DisjointProperties:", omn! "SameIndividual:", omn! "DifferentIndividuals:" ]

/-- The single characters that are quoted terminals only inside the lexical productions of §2.1
(`nonZero`, `zero`, the signs, the decimal point, the exponent marker `e`/`E` and the float
suffix `f`/`F`).  Completion pass (review NOWLS-17): these are characters of numbers, not
"keywords of this syntax"; treating them as keywords (so that `e`, `E` or `1` could not be a
simple IRI) is not a reading a careful reader would take.  `o` (the chain operator of
`SubPropertyChain:`) is a real keyword and stays one. -/
def lexicalCharTerminals : List Text :=
  [ omn! "0", omn! "1", omn! "2", omn! "3", omn! "4", omn! "5", omn! "6", omn! "7", omn! "8",
    omn! "9", omn! "+", omn! "-", omn! ".", omn! "f", omn! "F", omn! "e", omn! "E" ]

/-- Is the text one of the quoted terminals of the grammar (including the characters of the
lexical productions)?  The reading used before the completion pass. -/
def isQuotedTerminal (t : Text) : Bool := keywords.elem t

/-- Is the text a keyword of the syntax: a quoted terminal that is not merely a character of a
lexical production (`lexicalCharTerminals`, review NOWLS-17)? -/
def isKeyword (t : Text) : Bool := keywords.elem t && !lexicalCharTerminals.elem t

/-! ## Terminals of §2.1 -/

/-- §2.1 "prefixName := a finite sequence of characters matching the PNAME_NS production of
[SPARQL] and not matching any of the keyword terminals of the syntax". -/
def isPrefixName (t : Text) : Bool := isPNameNS t && !isKeyword t

/-- §2.1 "abbreviatedIRI := a finite sequence of characters matching the PNAME_LN production of
[SPARQL]", with the prose condition "Prefixes in abbreviated IRIs must not match any of the
keywords of this syntax" (the prefix is taken with its colon). -/
def abbreviatedIRI (t : Text) : Option (Text × Text) :=
  match pnameLN t with
  | some (p, l) => if isKeyword (p ++ [58]) then none else some (p, l)
  | none => none

/-- §2.1 "simpleIRI := a finite sequence of characters matching the PN_LOCAL production of
[SPARQL] and not matching any of the keyword terminals of the syntax". -/
def isSimpleIRI (t : Text) : Bool := isPNLocal t && !isKeyword t

/-- §2.1 "nodeID := a finite sequence of characters matching the BLANK_NODE_LABEL production of
[SPARQL]". -/
def isNodeID (t : Text) : Bool := isBlankNodeLabel t

/-- §2.1 `digits ::= digit { digit }`. -/
def isDigits (t : Text) : Bool := !t.isEmpty && t.all isDigit

/-- §2.1 `nonNegativeInteger ::= zero | positiveInteger`, `positiveInteger ::= nonZero { digit }`
(so no leading zeros). -/
def isNonNegativeInteger : Text → Bool
  | [48] => true
  | c :: cs => 49 ≤ c && c ≤ 57 && cs.all isDigit
  | [] => false

/-- Value of a digit string. -/
def digitsValue (t : Text) : Nat := t.foldl (fun n c => 10 * n + (c - 48)) 0

/-- Optional sign `['+' | '-']`. -/
def dropSign : Text → Text
  | 43 :: cs => cs
  | 45 :: cs => cs
  | cs => cs

/-- §2.1 `integerLiteral ::= ['+' | '-'] digits`. -/
def isIntegerLiteral (t : Text) : Bool := isDigits (dropSign t)

/-- Split at the first occurrence of a code point. -/
def splitAt? (x : Nat) : Text → Option (Text × Text)
  | [] => none
  | c :: cs =>
    if c = x then some ([], cs) else
    match splitAt? x cs with
    | some (a, b) => some (c :: a, b)
    | none => none

/-- §2.1 `decimalLiteral ::= ['+' | '-'] digits '.' digits`. -/
def isDecimalLiteral (t : Text) : Bool :=
  match splitAt? 46 (dropSign t) with
  | some (a, b) => isDigits a && isDigits b
  | none => false

/-- §2.1 `exponent ::= ('e' | 'E') ['+' | '-'] digits`. -/
def isExponent : Text → Bool
  | c :: cs => (c = 101 || c = 69) && isDigits (dropSign cs)
  | [] => false

/-- Split off an optional exponent: the part before the first `e`/`E`, and the exponent. -/
def splitExp : Text → Text × Text
  | [] => ([], [])
  | c :: cs =>
    if c = 101 || c = 69 then ([], c :: cs) else
    let (a, b) := splitExp cs
    (c :: a, b)

/-- §2.1 `floatingPointLiteral ::= [ '+' | '-'] ( digits ['.'digits] [exponent] |
'.' digits[exponent]) ( 'f' | 'F' )`. -/
def isFloatLiteral (t : Text) : Bool :=
  match t.reverse with
  | l :: rbody =>
    (l = 102 || l = 70) &&
    (let body := dropSign rbody.reverse
     let (mant, ex) := splitExp body
     (ex.isEmpty || isExponent ex) &&
     (match splitAt? 46 mant with
      | none => isDigits mant
      | some (a, b) => (a.isEmpty || isDigits a) && isDigits b))
  | [] => false

/-! ## White space and comments (§2)

"White space is a sequence of blanks (U+20), tabs (U+9), line feeds (U+A), carriage returns
(U+D), and comments.  Comments are maximal sequences of Unicode characters starting with a '#'
and not containing a line feed or a carriage return." -/

/-- Blank, tab, line feed, carriage return. -/
def isWS (c : Nat) : Bool := c = 32 || c = 9 || c = 10 || c = 13

/-- Drop a comment body: everything up to (not including) the next line feed or carriage
return. -/
def dropComment : Text → Text
  | [] => []
  | c :: cs => if c = 10 || c = 13 then c :: cs else dropComment cs

/-! ## Tokens and the tokenizer -/

/-- What follows a quoted string inside a literal: nothing, a language tag, or `^^` and a
datatype (written as a full IRI or as a word, which the parser classifies). -/
inductive LitSuffix where
  | none
  | lang (tag : Text)
  | typedFull (iri : Text)
  | typedWord (w : Text)
  deriving DecidableEq, Repr

/-- Tokens.  Words (maximal runs of non-delimiter characters) are classified by the parser
according to the grammar position, because the same characters can be a keyword, an IRI, a
number or a node ID (e.g. `2008` matches both `simpleIRI` and `integerLiteral`). -/
inductive Tok where
  | word (w : Text)
  | fullIRI (iri : Text)
  | str (lex : Text) (suf : LitSuffix)
  | comma | lparen | rparen | lbrace | rbrace | lbrack | rbrack
  | le | lt | ge | gt
  deriving DecidableEq, Repr

/-! ## Delegated lexical definitions, transcribed (completion pass)

The Note delegates three lexical definitions to other documents.  They are small and purely
syntactic, so they are transcribed here from their own normative text (saved under
`full/owl-manchester/src/`):

* §2 "encoded in UTF-8 [RFC 3629]": the `UTF8-octets` grammar of RFC 3629 §4 and the decoding of
  §3 (`decodeUTF8`, `encodeUTF8`);
* §2.1 "languageTag := @ (U+40) followed a nonempty sequence of characters matching the langtag
  production from [BCP 47]": the `langtag` production of RFC 4646 §2.1 (September 2006, the BCP
  47 edition the Note's reference names) (`isBCP47Langtag`);
* §2.1 "fullIRI := an IRI as defined in [RFC 3987]": the `IRI` production of RFC 3987 §2.2 with
  the rules it takes from RFC 3986 (`isRFC3987IRI`).

ABNF quoted strings are case-insensitive (RFC 4234 §2.3); this matters only for `x`/`X` and
`v`/`V` below. -/

/-- `lo ≤ c ≤ hi`. -/
def inR (lo hi c : Nat) : Bool := lo ≤ c && c ≤ hi

/-- Split a text at every occurrence of a code point (`"a-b"` ↦ `["a", "b"]`; empty pieces are
kept, so `"a-"` ↦ `["a", ""]`). -/
def splitOn (x : Nat) : Text → List Text
  | [] => [[]]
  | c :: cs =>
    if c = x then [] :: splitOn x cs else
    match splitOn x cs with
    | [] => [[c]]
    | w :: ws => (c :: w) :: ws

/-! ### RFC 3629 (UTF-8) -/

/-- RFC 3629 §4 `UTF8-tail = %x80-BF`. -/
def isUTF8Tail (b : Nat) : Bool := inR 0x80 0xBF b

/-- RFC 3629 §4 `UTF8-octets = *( UTF8-char )` with
`UTF8-1 = %x00-7F`, `UTF8-2 = %xC2-DF UTF8-tail`,
`UTF8-3 = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) / %xED %x80-9F UTF8-tail /
%xEE-EF 2( UTF8-tail )`,
`UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) / %xF4 %x80-8F 2( UTF8-tail )`,
decoded as in the table of §3 (the `x` bits of each octet, high-order first).  `none` on an
ill-formed octet sequence. -/
def decodeUTF8 : List Nat → Option Text
  | [] => some []
  | b :: bs =>
    if b ≤ 0x7F then (decodeUTF8 bs).map (b :: ·) else
    match bs with
    | [] => none
    | b1 :: r1 =>
      if inR 0xC2 0xDF b && isUTF8Tail b1 then (decodeUTF8 r1).map (((b % 32) * 64 + b1 % 64) :: ·)
      else
      match r1 with
      | [] => none
      | b2 :: r2 =>
        if ((b = 0xE0 && inR 0xA0 0xBF b1) || (inR 0xE1 0xEC b && isUTF8Tail b1) ||
            (b = 0xED && inR 0x80 0x9F b1) || (inR 0xEE 0xEF b && isUTF8Tail b1)) &&
           isUTF8Tail b2 then
          (decodeUTF8 r2).map (((b % 16) * 4096 + (b1 % 64) * 64 + b2 % 64) :: ·)
        else
        match r2 with
        | [] => none
        | b3 :: r3 =>
          if ((b = 0xF0 && inR 0x90 0xBF b1) || (inR 0xF1 0xF3 b && isUTF8Tail b1) ||
              (b = 0xF4 && inR 0x80 0x8F b1)) && isUTF8Tail b2 && isUTF8Tail b3 then
            (decodeUTF8 r3).map
              (((b % 8) * 262144 + (b1 % 64) * 4096 + (b2 % 64) * 64 + b3 % 64) :: ·)
          else none

/-- RFC 3629 §3 encoding of one code point (U+0000-U+10FFFF; surrogates are not excluded here,
the decoder rejects their encodings). -/
def encodeUTF8Char (c : Nat) : List Nat :=
  if c ≤ 0x7F then [c]
  else if c ≤ 0x7FF then [0xC0 + c / 64, 0x80 + c % 64]
  else if c ≤ 0xFFFF then [0xE0 + c / 4096, 0x80 + (c / 64) % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + (c / 4096) % 64, 0x80 + (c / 64) % 64, 0x80 + c % 64]

/-- RFC 3629 §3 encoding of a text. -/
def encodeUTF8 (t : Text) : List Nat := t.flatMap encodeUTF8Char

/-! ### BCP 47 `langtag` (RFC 4646 §2.1) -/

/-- RFC 4234 `ALPHA = %x41-5A / %x61-7A`. -/
def isAlpha (c : Nat) : Bool := isUpper c || isLower c
/-- RFC 4646 `alphanum = (ALPHA / DIGIT)`. -/
def isAlphanum (c : Nat) : Bool := isAlpha c || isDigit c

/-- `m*n` repetitions of a character class, as one subtag. -/
def subtagOf (p : Nat → Bool) (m n : Nat) (s : Text) : Bool :=
  m ≤ s.length && s.length ≤ n && s.all p

/-- `region = 2ALPHA / 3DIGIT`. -/
def isRegionSubtag (s : Text) : Bool := subtagOf isAlpha 2 2 s || subtagOf isDigit 3 3 s

/-- `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def isVariantSubtag (s : Text) : Bool :=
  subtagOf isAlphanum 5 8 s ||
  (match s with
   | [d, a, b, c] => isDigit d && isAlphanum a && isAlphanum b && isAlphanum c
   | _ => false)

/-- `singleton = %x41-57 / %x59-5A / %x61-77 / %x79-7A / DIGIT` (every alphanumeric except
`x`/`X`). -/
def isSingletonSubtag (s : Text) : Bool :=
  match s with
  | [c] => isAlphanum c && c ≠ 120 && c ≠ 88
  | _ => false

/-- `"x"/"X"`, the private-use introducer. -/
def isXSubtag (s : Text) : Bool := s == [120] || s == [88]

/-- Where a reader of `langtag` is, after some subtags (states of the automaton for
`langtag = (language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse])`). -/
inductive LangState where
  /-- nothing read yet -/
  | start
  /-- after `language`; the number says how many `extlang` subtags may still follow -/
  | language (extlangLeft : Nat)
  | script | region | variant
  /-- after a `singleton`: at least one `2*8alphanum` must follow -/
  | extNeed
  /-- inside an `extension`, after at least one `2*8alphanum` -/
  | ext
  /-- after `x`: at least one `1*8alphanum` must follow -/
  | privNeed
  | priv
  deriving DecidableEq, Repr

/-- How far along the optional parts a state is (language 1, script 2, region 3, variant 4,
extension 5). -/
def LangState.rank : LangState → Nat
  | .start => 0 | .language _ => 1 | .script => 2 | .region => 3 | .variant => 4 | _ => 5

/-- One step: read the next subtag.  The alternatives are disjoint (by length and character
class), so the automaton is deterministic.
`language = (2*3ALPHA [ extlang ]) / 4ALPHA / 5*8ALPHA`, `extlang = *3("-" 3ALPHA)`,
`script = 4ALPHA`, `extension = singleton 1*("-" (2*8alphanum))`,
`privateuse = ("x"/"X") 1*("-" (1*8alphanum))`. -/
def LangState.step (st : LangState) (s : Text) : Option LangState :=
  match st with
  | .start =>
    if subtagOf isAlpha 2 3 s then some (.language 3)
    else if subtagOf isAlpha 4 8 s then some (.language 0)
    else none
  | .extNeed => if subtagOf isAlphanum 2 8 s then some .ext else none
  | .privNeed | .priv => if subtagOf isAlphanum 1 8 s then some .priv else none
  | _ =>
    let r := st.rank
    let extlangOK : Bool := match st with
      | .language (_ + 1) => subtagOf isAlpha 3 3 s
      | _ => false
    if extlangOK then
      (match st with
       | .language k => some (.language (k - 1))
       | _ => none)
    else if r ≤ 1 && subtagOf isAlpha 4 4 s then some .script
    else if r ≤ 2 && isRegionSubtag s then some .region
    else if r ≤ 4 && isVariantSubtag s then some .variant
    else if st == .ext && subtagOf isAlphanum 2 8 s then some .ext
    else if isSingletonSubtag s then some .extNeed
    else if isXSubtag s then some .privNeed
    else none

/-- Run the automaton over the subtags. -/
def LangState.run : LangState → List Text → Option LangState
  | st, [] => some st
  | st, s :: ss => (st.step s).bind (·.run ss)

/-- RFC 4646 §2.1 `langtag` (the production the Note names; the other two alternatives of
`Language-Tag`, a bare `privateuse` such as `x-whatever` and the `grandfathered` tags such as
`i-enochian`, are not `langtag` and so are not Manchester language tags).  Only the ABNF: the
further conditions of RFC 4646 §2.2.9 on "well-formed" tags (for example no repeated
singleton) are not part of the production. -/
def isBCP47Langtag (t : Text) : Bool :=
  match LangState.start.run (splitOn 45 t) with
  | some st => st != .start && st != .extNeed && st != .privNeed
  | none => false

/-! ### RFC 3987 `IRI` (§2.2, with the rules taken from RFC 3986) -/

/-- RFC 4234 `HEXDIG` (case-insensitive). -/
def isHexDig (c : Nat) : Bool := isDigit c || inR 65 70 c || inR 97 102 c

/-- RFC 3987 `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD / %x20000-2FFFD /
... / %xD0000-DFFFD / %xE1000-EFFFD`. -/
def isUcschar (c : Nat) : Bool :=
  inR 0xA0 0xD7FF c || inR 0xF900 0xFDCF c || inR 0xFDF0 0xFFEF c ||
  inR 0x10000 0x1FFFD c || inR 0x20000 0x2FFFD c || inR 0x30000 0x3FFFD c ||
  inR 0x40000 0x4FFFD c || inR 0x50000 0x5FFFD c || inR 0x60000 0x6FFFD c ||
  inR 0x70000 0x7FFFD c || inR 0x80000 0x8FFFD c || inR 0x90000 0x9FFFD c ||
  inR 0xA0000 0xAFFFD c || inR 0xB0000 0xBFFFD c || inR 0xC0000 0xCFFFD c ||
  inR 0xD0000 0xDFFFD c || inR 0xE1000 0xEFFFD c

/-- RFC 3987 `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD`. -/
def isIprivate (c : Nat) : Bool :=
  inR 0xE000 0xF8FF c || inR 0xF0000 0xFFFFD c || inR 0x100000 0x10FFFD c

/-- RFC 3986 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Nat) : Bool := isAlphanum c || c = 45 || c = 46 || c = 95 || c = 126

/-- RFC 3987 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Nat) : Bool := isUnreserved c || isUcschar c

/-- RFC 3986 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Nat) : Bool :=
  c = 33 || c = 36 || c = 38 || c = 39 || c = 40 || c = 41 || c = 42 || c = 43 || c = 44 ||
  c = 59 || c = 61

/-- The single characters of RFC 3987 `ipchar = iunreserved / pct-encoded / sub-delims / ":" /
"@"` (the `pct-encoded` alternative is handled by `starPct`). -/
def isIpcharChar (c : Nat) : Bool := isIunreserved c || isSubDelim c || c = 58 || c = 64

/-- `*( X / pct-encoded )` for a class `X` of single characters, with RFC 3986
`pct-encoded = "%" HEXDIG HEXDIG` (`%` is in none of the classes used). -/
def starPct (p : Nat → Bool) : Text → Bool
  | [] => true
  | 37 :: a :: b :: r => isHexDig a && isHexDig b && starPct p r
  | 37 :: _ => false
  | c :: r => p c && starPct p r

/-- RFC 3986 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def isScheme : Text → Bool
  | [] => false
  | c :: cs => isAlpha c && cs.all fun d => isAlphanum d || d = 43 || d = 45 || d = 46

/-- RFC 3986 `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT /
"25" %x30-35`. -/
def isDecOctet : Text → Bool
  | [d] => isDigit d
  | [a, b] => inR 0x31 0x39 a && isDigit b
  | [a, b, c] =>
    (a = 49 && isDigit b && isDigit c) || (a = 50 && inR 0x30 0x34 b && isDigit c) ||
    (a = 50 && b = 53 && inR 0x30 0x35 c)
  | _ => false

/-- RFC 3986 `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`. -/
def isIPv4address (t : Text) : Bool :=
  match splitOn 46 t with
  | [a, b, c, d] => isDecOctet a && isDecOctet b && isDecOctet c && isDecOctet d
  | _ => false

/-- RFC 3986 `h16 = 1*4HEXDIG`. -/
def isH16 (t : Text) : Bool := subtagOf isHexDig 1 4 t

/-- Number of 16-bit pieces in `h16 *(":" h16)`, where the last piece may instead be an
`IPv4address` (counting two pieces, as in `ls32`). -/
def h16Count : List Text → Option Nat
  | [] => some 0
  | [p] => if isH16 p then some 1 else if isIPv4address p then some 2 else none
  | p :: ps => if isH16 p then (h16Count ps).map (· + 1) else none

/-- Split at the first `::`. -/
def splitDoubleColon : Text → Option (Text × Text)
  | [] => none
  | 58 :: 58 :: r => some ([], r)
  | c :: r => (splitDoubleColon r).map fun (a, b) => (c :: a, b)

/-- RFC 3986 `IPv6address`, the nine alternatives
`6( h16 ":" ) ls32 / "::" 5( h16 ":" ) ls32 / [ h16 ] "::" 4( h16 ":" ) ls32 / ... /
[ *6( h16 ":" ) h16 ] "::"`.  Without `::` there are exactly eight pieces; with `::` the
pieces before it are `h16` and the pieces after it end in `h16` or `ls32`, and alternative
`k` allows at most `7 - (pieces after)` pieces before it, i.e. at most seven pieces in all. -/
def isIPv6address (t : Text) : Bool :=
  match splitDoubleColon t with
  | none => h16Count (splitOn 58 t) == some 8
  | some (l, r) =>
    let nl : Option Nat :=
      if l.isEmpty then some 0
      else if (splitOn 58 l).all isH16 then some (splitOn 58 l).length else none
    let nr : Option Nat := if r.isEmpty then some 0 else h16Count (splitOn 58 r)
    match nl, nr with
    | some a, some b => a + b ≤ 7
    | _, _ => false

/-- RFC 3986 `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isIPvFuture : Text → Bool
  | c :: r =>
    (c = 118 || c = 86) &&
    (match splitAt? 46 r with
     | some (h, rest) =>
       !h.isEmpty && h.all isHexDig && !rest.isEmpty &&
       rest.all fun d => isUnreserved d || isSubDelim d || d = 58
     | none => false)
  | [] => false

/-- RFC 3987 `ihost = IP-literal / IPv4address / ireg-name` and `[ ":" port ]`, with
`IP-literal = "[" ( IPv6address / IPvFuture ) "]"`, `ireg-name = *( iunreserved /
pct-encoded / sub-delims )`, `port = *DIGIT`.  `ireg-name` contains no `:`, so the port starts
at the first colon after the host. -/
def isHostPort (t : Text) : Bool :=
  let portOK (r : Text) : Bool := match r with
    | [] => true
    | 58 :: ds => ds.all isDigit
    | _ => false
  match t with
  | 91 :: r =>
    match splitAt? 93 r with
    | some (lit, rest) => (isIPv6address lit || isIPvFuture lit) && portOK rest
    | none => false
  | _ =>
    let hostOK (h : Text) : Bool :=
      isIPv4address h || starPct (fun c => isIunreserved c || isSubDelim c) h
    match splitAt? 58 t with
    | some (host, port) => hostOK host && port.all isDigit
    | none => hostOK t

/-- RFC 3987 `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]`,
`iuserinfo = *( iunreserved / pct-encoded / sub-delims / ":" )`.  Neither `iuserinfo` nor
`ihost` contains `@`, so the user information ends at the first `@`. -/
def isIauthority (t : Text) : Bool :=
  match splitAt? 64 t with
  | some (u, hp) => starPct (fun c => isIunreserved c || isSubDelim c || c = 58) u && isHostPort hp
  | none => isHostPort t

/-- RFC 3987 `ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless /
ipath-empty`.  Apart from the `//` form, the three path alternatives together are the strings
of `ipchar` and `/` that do not begin with `//`; `ipath-abempty = *( "/" isegment )` is empty or
begins with `/`. -/
def isIhierPart (t : Text) : Bool :=
  let pathChars := starPct fun c => isIpcharChar c || c = 47
  match t with
  | 47 :: 47 :: r =>
    match splitAt? 47 r with
    | some (auth, path) => isIauthority auth && pathChars (47 :: path)
    | none => isIauthority r
  | _ => pathChars t

/-- RFC 3987 §2.2 `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]`,
`iquery = *( ipchar / iprivate / "/" / "?" )`, `ifragment = *( ipchar / "/" / "?" )`.
`scheme` has no `:`, `ihier-part` no `?` or `#`, `iquery` no `#`, so the parts are found at the
first `:`, `#` and `?`. -/
def isRFC3987IRI (t : Text) : Bool :=
  match splitColon t with
  | none => false
  | some (sch, rest) =>
    let (beforeFrag, frag) : Text × Option Text := match splitAt? 35 rest with
      | some (a, b) => (a, some b)
      | none => (rest, none)
    let (hier, query) : Text × Option Text := match splitAt? 63 beforeFrag with
      | some (a, b) => (a, some b)
      | none => (beforeFrag, none)
    isScheme sch && isIhierPart hier &&
    (match query with
     | some q => starPct (fun c => isIpcharChar c || isIprivate c || c = 47 || c = 63) q
     | none => true) &&
    (match frag with
     | some f => starPct (fun c => isIpcharChar c || c = 47 || c = 63) f
     | none => true)

/-- Parameters the Note delegates: RFC 3987 IRIs and BCP 47 language tags. -/
structure LexParams where
  /-- RFC 3987 `IRI` (the text between `<` and `>`). -/
  isIRI : Text → Bool
  /-- BCP 47 `langtag` (the text after `@`). -/
  isLangtag : Text → Bool

/-- Characters that may not occur inside `<...>`: SPARQL [70] `IRI_REF` excludes
`<>"{}|^`\` and U+0000-U+0020 (used as the outer bound of an IRI). -/
def iriExcluded (c : Nat) : Bool :=
  c ≤ 32 || c = 60 || c = 62 || c = 34 || c = 123 || c = 125 || c = 124 || c = 94 || c = 96 ||
  c = 92

/-- A simplified RFC 3987 absolute-IRI check: `scheme ":" rest` with
`scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` and no excluded character. -/
def simpleIsIRI (t : Text) : Bool :=
  match splitColon t with
  | some (c :: cs, _) =>
    (isUpper c || isLower c) &&
    cs.all (fun d => isUpper d || isLower d || isDigit d || d = 43 || d = 45 || d = 46) &&
    !t.any iriExcluded
  | _ => false

/-- Default parameters (completion pass): the transcribed RFC 3987 `IRI` and RFC 4646 `langtag`
productions.  (Before the completion pass: `simpleIsIRI` and `isSparqlLangtag`, still available
as `simpleLex`.) -/
def defaultLex : LexParams := ⟨isRFC3987IRI, isBCP47Langtag⟩

/-- The simplified stand-ins used before the completion pass. -/
def simpleLex : LexParams := ⟨simpleIsIRI, isSparqlLangtag⟩

/-- Delimiters: white space, `#`, `,`, `(`, `)`, `{`, `}`, `[`, `]`, `"`, `<`, `>`, `^`, `@`.
Every other character belongs to a word. -/
def isDelim (c : Nat) : Bool :=
  isWS c || c = 35 || c = 44 || c = 40 || c = 41 || c = 123 || c = 125 || c = 91 || c = 93 ||
  c = 34 || c = 60 || c = 62 || c = 94 || c = 64

/-- Longest prefix satisfying a predicate, and the rest. -/
def spanP (p : Nat → Bool) : Text → Text × Text
  | [] => ([], [])
  | c :: cs => if p c then (let (a, b) := spanP p cs; (c :: a, b)) else ([], c :: cs)

/-- §2.1 `quotedString`: after the opening `"`, read up to the closing `"`; `"` and `\` occur
only as `\"` and `\\`.  Returns the unescaped lexical value and the rest. -/
def lexQuoted : Text → Option (Text × Text)
  | [] => none
  | 34 :: rest => some ([], rest)
  | 92 :: 34 :: rest => (lexQuoted rest).map (fun (a, b) => (34 :: a, b))
  | 92 :: 92 :: rest => (lexQuoted rest).map (fun (a, b) => (92 :: a, b))
  | 92 :: _ => none
  | c :: rest => (lexQuoted rest).map (fun (a, b) => (c :: a, b))

/-- Try a full IRI after `<`: the longest run of allowed characters followed by `>`, accepted
if `isIRI` holds.  Returns the IRI and the rest after `>`. -/
def lexFullIRI (P : LexParams) (cs : Text) : Option (Text × Text) :=
  match spanP (fun c => !iriExcluded c) cs with
  | (body, 62 :: rest) => if P.isIRI body then some (body, rest) else none
  | _ => none

/-- The suffix of a literal: `@langtag`, `^^<iri>`, `^^word`, or nothing.  No white space is
allowed inside a literal (§2), so the suffix must follow the closing quote immediately. -/
def lexSuffix (P : LexParams) : Text → Option (LitSuffix × Text)
  | 64 :: rest =>
    let (tag, r) := spanP (fun c => isUpper c || isLower c || isDigit c || c = 45) rest
    if P.isLangtag tag then some (.lang tag, r) else none
  | 94 :: 94 :: 60 :: rest =>
    match lexFullIRI P rest with
    | some (i, r) => some (.typedFull i, r)
    | none => none
  | 94 :: 94 :: rest =>
    match spanP (fun c => !isDelim c) rest with
    | ([], _) => none
    | (w, r) => some (.typedWord w, r)
  | rest => some (.none, rest)

/-- The tokenizer, by structural recursion on fuel (each step consumes at least one character,
so `length + 1` fuel suffices; `tokenize` supplies it). -/
def lexAux (P : LexParams) : Nat → Text → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | f + 1, c :: cs, acc =>
    if isWS c then lexAux P f cs acc
    else if c = 35 then lexAux P f (dropComment cs) acc
    else if c = 44 then lexAux P f cs (.comma :: acc)
    else if c = 40 then lexAux P f cs (.lparen :: acc)
    else if c = 41 then lexAux P f cs (.rparen :: acc)
    else if c = 123 then lexAux P f cs (.lbrace :: acc)
    else if c = 125 then lexAux P f cs (.rbrace :: acc)
    else if c = 91 then lexAux P f cs (.lbrack :: acc)
    else if c = 93 then lexAux P f cs (.rbrack :: acc)
    else if c = 34 then
      match lexQuoted cs with
      | some (lex, r) =>
        match lexSuffix P r with
        | some (suf, r') => lexAux P f r' (.str lex suf :: acc)
        | none => none
      | none => none
    else if c = 60 then
      match lexFullIRI P cs with
      | some (i, r) => lexAux P f r (.fullIRI i :: acc)
      | none =>
        match cs with
        | 61 :: r => lexAux P f r (.le :: acc)
        | r => lexAux P f r (.lt :: acc)
    else if c = 62 then
      match cs with
      | 61 :: r => lexAux P f r (.ge :: acc)
      | r => lexAux P f r (.gt :: acc)
    else if c = 94 || c = 64 then none
    else
      let (w, r) := spanP (fun d => !isDelim d) (c :: cs)
      lexAux P f r (.word w :: acc)

/-- Tokenize a document (none on a lexical error). -/
def tokenize (P : LexParams) (t : Text) : Option (List Tok) := lexAux P (t.length + 1) t []

/-! ## Checks -/

example : isPrefixName (omn! "g:") = true := by decide
example : isPrefixName (omn! ":") = true := by decide
example : isPrefixName (omn! "Class:") = false := by decide
example : abbreviatedIRI (omn! "owl:Thing") = some (omn! "owl", omn! "Thing") := by decide
example : abbreviatedIRI (omn! "Class:Person") = none := by decide
example : isSimpleIRI (omn! "Person") = true := by decide
example : isSimpleIRI (omn! "some") = false := by decide
/-- "2008" is both a simple IRI and an integer literal (Observation in the coverage file). -/
example : isSimpleIRI (omn! "2008") = true ∧ isIntegerLiteral (omn! "2008") = true := by decide
/-- `o` is a keyword (the chain operator), so not a simple IRI; the characters of the lexical
productions (`1`, `e`, `E`, `f`) are not keywords (review NOWLS-17), so they are simple IRIs. -/
example : isSimpleIRI (omn! "o") = false ∧ isSimpleIRI (omn! "1") = true ∧
    isSimpleIRI (omn! "e") = true ∧ isSimpleIRI (omn! "E") = true ∧
    isQuotedTerminal (omn! "E") = true := by decide
example : isNodeID (omn! "_:child1") = true := by decide
example : isFloatLiteral (omn! "1.5e10f") = true ∧ isFloatLiteral (omn! ".5F") = true ∧
    isFloatLiteral (omn! "1.5") = false := by decide
example : isDecimalLiteral (omn! "-1.5") = true ∧ isDecimalLiteral (omn! "1.") = false := by decide
example : isNonNegativeInteger (omn! "0") = true ∧ isNonNegativeInteger (omn! "01") = false := by
  decide

example : tokenize defaultLex (omn! "integer[< 0]") =
    some [.word (omn! "integer"), .lbrack, .lt, .word (omn! "0"), .rbrack] := by decide
example : tokenize defaultLex (omn! "<http://ex.com/a#> # comment\n\"x\\\"y\"@en \"5\"^^xsd:integer") =
    some [.fullIRI (omn! "http://ex.com/a#"), .str (omn! "x\"y") (.lang (omn! "en")),
          .str (omn! "5") (.typedWord (omn! "xsd:integer"))] := by decide
/-- White space inside a literal is not allowed: `"5" ^^xsd:integer` is a lexical error. -/
example : tokenize defaultLex (omn! "\"5\" ^^xsd:integer") = none := by decide

/-! ### Checks of the transcribed delegated definitions (completion pass) -/

/-- RFC 3629 §7, the four examples: "A<NOT IDENTICAL TO><ALPHA>." = `41 E2 89 A2 CE 91 2E`;
Korean "hangugeo" = `ED 95 9C EA B5 AD EC 96 B4`; Japanese "nihongo" =
`E6 97 A5 E6 9C AC E8 AA 9E`; U+233B4 after a BOM = `EF BB BF F0 A3 8E B4`. -/
theorem utf8_rfc3629_examples :
    decodeUTF8 [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] = some [0x41, 0x2262, 0x391, 0x2E] ∧
    decodeUTF8 [0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4] =
      some [0xD55C, 0xAD6D, 0xC5B4] ∧
    decodeUTF8 [0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0xE8, 0xAA, 0x9E] =
      some [0x65E5, 0x672C, 0x8A9E] ∧
    decodeUTF8 [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] = some [0xFEFF, 0x233B4] ∧
    encodeUTF8 [0x41, 0x2262, 0x391, 0x2E] = [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] ∧
    encodeUTF8 [0xFEFF, 0x233B4] = [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] := by decide

/-- RFC 3629 §4 and §10: ill-formed sequences are rejected: overlong `C0 80` (U+0000), the
overlong `E0 80 AF`, a surrogate `ED A0 80` (U+D800), a value above U+10FFFF `F4 90 80 80`, a
lone tail byte, a truncated sequence. -/
example : decodeUTF8 [0xC0, 0x80] = none ∧ decodeUTF8 [0xE0, 0x80, 0xAF] = none ∧
    decodeUTF8 [0xED, 0xA0, 0x80] = none ∧ decodeUTF8 [0xF4, 0x90, 0x80, 0x80] = none ∧
    decodeUTF8 [0x80] = none ∧ decodeUTF8 [0xE6, 0x97] = none := by decide

/-- RFC 4646 Appendix B: the valid examples that are `langtag`s are accepted. -/
theorem langtag_rfc4646_examples :
    [omn! "de", omn! "fr", omn! "ja", omn! "zh-Hant", omn! "zh-Hans", omn! "sr-Cyrl",
     omn! "sr-Latn", omn! "zh-Hans-CN", omn! "sr-Latn-CS", omn! "sl-rozaj", omn! "sl-nedis",
     omn! "de-CH-1901", omn! "sl-IT-nedis", omn! "sl-Latn-IT-nedis", omn! "de-DE", omn! "en-US",
     omn! "es-419", omn! "de-CH-x-phonebk", omn! "az-Arab-x-AZE-derbend", omn! "zh-min",
     omn! "zh-min-nan-Hant-CN", omn! "qaa-Qaaa-QM-x-southern", omn! "de-Qaaa",
     omn! "sr-Latn-QM", omn! "sr-Qaaa-CS", omn! "en-US-u-islamCal",
     omn! "zh-CN-a-myExt-x-private", omn! "en-a-myExt-b-another"].all isBCP47Langtag = true := by
  decide

/-- RFC 4646 Appendix B, "Some Invalid Tags": `de-419-DE` (two regions) and `a-DE` (singleton in
first position) do not match `langtag`; `ar-a-aaa-b-bbb-a-ccc` (a repeated singleton) matches
the production and is excluded only by the prose of §2.2.9, which the Note does not cite.  The
`Language-Tag` alternatives that are not `langtag` (`i-enochian`, `x-whatever`) are not
Manchester language tags; SPARQL's LANGTAG shape (the earlier stand-in) accepted them. -/
theorem langtag_rfc4646_invalid :
    isBCP47Langtag (omn! "de-419-DE") = false ∧ isBCP47Langtag (omn! "a-DE") = false ∧
    isBCP47Langtag (omn! "ar-a-aaa-b-bbb-a-ccc") = true ∧
    isBCP47Langtag (omn! "i-enochian") = false ∧ isBCP47Langtag (omn! "x-whatever") = false ∧
    isSparqlLangtag (omn! "i-enochian") = true ∧ isBCP47Langtag (omn! "en-") = false ∧
    isBCP47Langtag (omn! "en-x") = false := by decide

/-- RFC 3986 §1.1.2 example URIs, and RFC 3987 §3.1/§3.2 example IRIs (non-ASCII characters,
characters outside the BMP, percent-encodings) are `IRI`s. -/
theorem iri_rfc_examples :
    [omn! "ftp://ftp.is.co.za/rfc/rfc1808.txt", omn! "http://www.ietf.org/rfc/rfc2396.txt",
     omn! "ldap://[2001:db8::7]/c=GB?objectClass?one", omn! "mailto:John.Doe@example.com",
     omn! "news:comp.infosystems.www.servers.unix", omn! "tel:+1-816-555-1212",
     omn! "telnet://192.0.2.16:80/", omn! "urn:oasis:names:specification:docbook:dtd:xml:4.1.2",
     omn! "http://résumé.example.org", omn! "http://r%C3%A9sum%C3%A9.example.org",
     omn! "http://www.example.org/red%09rosé#red", omn! "http://example.com/𐌀𐌁𐌂",
     omn! "http://www.example.org/Dürst"].all isRFC3987IRI = true := by decide

/-- Not `IRI`s: no scheme (a relative reference), a scheme starting with a digit, a bad
percent-encoding, a second `#`, nine IPv6 pieces, two `::`, an unclosed IP literal, a port
with a letter. -/
theorem iri_rfc_invalid :
    [omn! "//example.org/a", omn! "1http://a", omn! "http://a/%GZ", omn! "http://a/b#c#d",
     omn! "http://[1:2:3:4:5:6:7:8:9]/", omn! "http://[1::2::3]/", omn! "http://[::1/",
     omn! "http://a:8x/"].all (fun t => !isRFC3987IRI t) = true ∧
    [omn! "http://[::]/", omn! "http://[::1]:80/", omn! "http://[1:2:3:4:5:6:7:8]/",
     omn! "http://[::ffff:192.0.2.1]/", omn! "http://[v7.a:b]/"].all isRFC3987IRI = true := by
  decide

/-- The tokenizer with the transcribed parameters: a BCP 47 tag with a script and a region is
accepted, a grandfathered tag is not; a full IRI must be an RFC 3987 `IRI`. -/
example : tokenize defaultLex (omn! "\"x\"@sr-Latn-CS") =
      some [.str (omn! "x") (.lang (omn! "sr-Latn-CS"))] ∧
    tokenize defaultLex (omn! "\"x\"@i-enochian") = none ∧
    tokenize defaultLex (omn! "<http://a/%GZ>") ≠ some [.fullIRI (omn! "http://a/%GZ")] := by
  decide

end Owl2Verify.SemWeb.Full.OwlManchester
