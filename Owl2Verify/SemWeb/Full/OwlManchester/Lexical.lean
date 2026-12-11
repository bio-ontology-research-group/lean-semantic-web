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

/-- Is the text one of the keyword terminals? -/
def isKeyword (t : Text) : Bool := keywords.elem t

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

/-- Default parameters: simplified IRI check, SPARQL LANGTAG shape for language tags. -/
def defaultLex : LexParams := ⟨simpleIsIRI, isSparqlLangtag⟩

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
/-- The single-character terminals `1`, `e`, `f`, `o` are keywords, so not simple IRIs. -/
example : isSimpleIRI (omn! "1") = false ∧ isSimpleIRI (omn! "o") = false ∧
    isSimpleIRI (omn! "e") = false := by decide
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

end Owl2Verify.SemWeb.Full.OwlManchester
