/-
  SPARQL 1.1 Query Language, section 19 (part 1): the lexical level.
  19.2 codepoint escape sequences, 19.7 string escapes, 19.8 keyword matching, and the productions
  for terminals [139]-[173], each as a recogniser on the matched text.
  Not translated: the tokenizer itself (longest match, white space and comment skipping of 19.3 and
  19.4) and the LL(1) parsing algorithm: they describe a parser, not the language.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-! ## Character classes -/

def inR (c : Char) (lo hi : Nat) : Bool := decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi)
def isDigitC (c : Char) : Bool := inR c 0x30 0x39
def isAlphaC (c : Char) : Bool := inR c 0x41 0x5A || inR c 0x61 0x7A
def isAlnumC (c : Char) : Bool := isAlphaC c || isDigitC c
/-- [172] HEX ::= [0-9] | [A-F] | [a-f] -/
def isHexC (c : Char) : Bool := isDigitC c || inR c 0x41 0x46 || inR c 0x61 0x66
/-- [162] WS ::= #x20 | #x9 | #xD | #xA -/
def isWS (c : Char) : Bool := c.toNat == 0x20 || c.toNat == 0x9 || c.toNat == 0xD || c.toNat == 0xA

/-- [164] PN_CHARS_BASE -/
def pnCharsBase (c : Char) : Bool :=
  isAlphaC c || inR c 0xC0 0xD6 || inR c 0xD8 0xF6 || inR c 0xF8 0x2FF || inR c 0x370 0x37D ||
  inR c 0x37F 0x1FFF || inR c 0x200C 0x200D || inR c 0x2070 0x218F || inR c 0x2C00 0x2FEF ||
  inR c 0x3001 0xD7FF || inR c 0xF900 0xFDCF || inR c 0xFDF0 0xFFFD || inR c 0x10000 0xEFFFF
/-- [165] PN_CHARS_U ::= PN_CHARS_BASE | '_' -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'
/-- [167] PN_CHARS -/
def pnChars (c : Char) : Bool :=
  pnCharsU c || c == '-' || isDigitC c || c.toNat == 0xB7 || inR c 0x300 0x36F || inR c 0x203F 0x2040

/-- [166] VARNAME -/
def isVARNAME : List Char → Bool
  | [] => false
  | c :: r =>
      (pnCharsU c || isDigitC c) &&
      r.all (fun x => pnCharsU x || isDigitC x || x.toNat == 0xB7 || inR x 0x300 0x36F || inR x 0x203F 0x2040)

/-- [168] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)? -/
def isPNPrefix : List Char → Bool
  | [] => false
  | c :: r =>
      pnCharsBase c &&
      (match r.getLast? with
       | none => true
       | some l => r.all (fun x => pnChars x || x == '.') && pnChars l)

/-- [173] PN_LOCAL_ESC characters. -/
def isLocalEscChar (c : Char) : Bool :=
  ['_', '~', '.', '-', '!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '=', '/', '?', '#', '@', '%'].contains c

/-- An atom of PN_LOCAL: a plain character or a PLX unit ([170] PLX ::= PERCENT | PN_LOCAL_ESC). -/
inductive PAtom where
  | ch (c : Char)
  | plx
  deriving DecidableEq

/-- Split into characters and PLX units ([171] PERCENT ::= '%' HEX HEX). -/
def plxAtoms : Nat → List Char → Option (List PAtom)
  | _, [] => some []
  | 0, _ => none
  | n + 1, '%' :: a :: b :: r =>
      if isHexC a && isHexC b then (plxAtoms n r).map (PAtom.plx :: ·) else none
  | n + 1, '\\' :: c :: r =>
      if isLocalEscChar c then (plxAtoms n r).map (PAtom.plx :: ·) else none
  | n + 1, c :: r => (plxAtoms n r).map (PAtom.ch c :: ·)

/-- [169] PN_LOCAL ::= (PN_CHARS_U | ':' | [0-9] | PLX) ((PN_CHARS | '.' | ':' | PLX)* (PN_CHARS | ':' | PLX))? -/
def isPNLocal (cs : List Char) : Bool :=
  match plxAtoms (cs.length + 1) cs with
  | none => false
  | some [] => false
  | some (a :: r) =>
      (match a with
       | .plx => true
       | .ch c => pnCharsU c || c == ':' || isDigitC c) &&
      (match r.getLast? with
       | none => true
       | some l =>
          r.all (fun x => match x with | .plx => true | .ch c => pnChars c || c == '.' || c == ':') &&
          (match l with | .plx => true | .ch c => pnChars c || c == ':'))

/-! ## Terminal productions -/

/-- [139] IRIREF ::= '<' ([^<>"{}|^`\]-[#x00-#x20])* '>' -/
def isIRIREF (cs : List Char) : Bool :=
  match cs with
  | '<' :: r =>
      (match r.getLast? with
       | some '>' =>
          r.dropLast.all (fun c => !(['<', '>', '"', '{', '}', '|', '^', '`', '\\'].contains c) && decide (c.toNat > 0x20))
       | _ => false)
  | _ => false

/-- [140] PNAME_NS ::= PN_PREFIX? ':' -/
def isPNAME_NS (cs : List Char) : Bool :=
  match cs.getLast? with
  | some ':' => cs.dropLast.isEmpty || isPNPrefix cs.dropLast
  | _ => false

/-- [141] PNAME_LN ::= PNAME_NS PN_LOCAL -/
def isPNAME_LN (cs : List Char) : Bool :=
  let p := cs.span (· != ':')
  match p.2 with
  | ':' :: loc => (p.1.isEmpty || isPNPrefix p.1) && isPNLocal loc
  | _ => false

/-- [142] BLANK_NODE_LABEL ::= '_:' ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)? -/
def isBLANK_NODE_LABEL : List Char → Bool
  | '_' :: ':' :: c :: r =>
      (pnCharsU c || isDigitC c) &&
      (match r.getLast? with
       | none => true
       | some l => r.all (fun x => pnChars x || x == '.') && pnChars l)
  | _ => false

/-- [143] VAR1 ::= '?' VARNAME -/
def isVAR1 : List Char → Bool
  | '?' :: r => isVARNAME r
  | _ => false
/-- [144] VAR2 ::= '$' VARNAME -/
def isVAR2 : List Char → Bool
  | '$' :: r => isVARNAME r
  | _ => false

/-- [145] LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)* -/
def isLANGTAG : List Char → Bool
  | '@' :: r =>
      match r.splitOn '-' with
      | [] => false
      | first :: rest =>
          (!first.isEmpty && first.all isAlphaC) && rest.all (fun p => !p.isEmpty && p.all isAlnumC)
  | _ => false

/-- [146] INTEGER ::= [0-9]+ -/
def isINTEGER (cs : List Char) : Bool := !cs.isEmpty && cs.all isDigitC
/-- [147] DECIMAL ::= [0-9]* '.' [0-9]+ -/
def isDECIMAL (cs : List Char) : Bool :=
  let p := cs.span isDigitC
  match p.2 with
  | '.' :: b => isINTEGER b
  | _ => false
/-- [155] EXPONENT ::= [eE] [+-]? [0-9]+ -/
def isEXPONENT : List Char → Bool
  | e :: r => (e == 'e' || e == 'E') &&
      (match r with
       | '+' :: d => isINTEGER d
       | '-' :: d => isINTEGER d
       | d => isINTEGER d)
  | [] => false
/-- [148] DOUBLE ::= [0-9]+ '.' [0-9]* EXPONENT | '.' ([0-9])+ EXPONENT | ([0-9])+ EXPONENT -/
def isDOUBLE (cs : List Char) : Bool :=
  let p := cs.span isDigitC
  match p.2 with
  | '.' :: r =>
      let q := r.span isDigitC
      if p.1.isEmpty then !q.1.isEmpty && isEXPONENT q.2 else isEXPONENT q.2
  | r => !p.1.isEmpty && isEXPONENT r

def isSigned (f : List Char → Bool) (sign : Char) : List Char → Bool
  | c :: r => c == sign && f r
  | [] => false
/-- [149]-[154] -/
def isINTEGER_POSITIVE := isSigned isINTEGER '+'
def isDECIMAL_POSITIVE := isSigned isDECIMAL '+'
def isDOUBLE_POSITIVE := isSigned isDOUBLE '+'
def isINTEGER_NEGATIVE := isSigned isINTEGER '-'
def isDECIMAL_NEGATIVE := isSigned isDECIMAL '-'
def isDOUBLE_NEGATIVE := isSigned isDOUBLE '-'

/-- [160] ECHAR ::= '\' [tbnrf\"'] -/
def isEcharChar (c : Char) : Bool := ['t', 'b', 'n', 'r', 'f', '\\', '"', '\''].contains c

/-- Body of a short string literal delimited by `q`: ([^q\#xA#xD] | ECHAR)*. -/
def shortBody (q : Char) : List Char → Bool
  | [] => true
  | '\\' :: c :: r => isEcharChar c && shortBody q r
  | c :: r => c != q && c != '\\' && c.toNat != 0xA && c.toNat != 0xD && shortBody q r

/-- Body of a long string literal delimited by `q`: (( q | qq )? ([^q\] | ECHAR))* (fuel = length). -/
def longBody (q : Char) : Nat → List Char → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, s =>
      let k := (s.takeWhile (· == q)).length
      decide (k ≤ 2) &&
      (match s.drop k with
       | '\\' :: c :: r => isEcharChar c && longBody q n r
       | c :: r => c != q && c != '\\' && longBody q n r
       | [] => false)

/-- [156] STRING_LITERAL1 ::= "'" ( ([^#x27#x5C#xA#xD]) | ECHAR )* "'" -/
def isSTRING_LITERAL1 : List Char → Bool
  | '\'' :: r => (match r.getLast? with | some '\'' => shortBody '\'' r.dropLast | _ => false)
  | _ => false
/-- [157] STRING_LITERAL2 -/
def isSTRING_LITERAL2 : List Char → Bool
  | '"' :: r => (match r.getLast? with | some '"' => shortBody '"' r.dropLast | _ => false)
  | _ => false
/-- [158] STRING_LITERAL_LONG1 ::= "'''" ( ( "'" | "''" )? ( [^'\] | ECHAR ) )* "'''" -/
def isSTRING_LITERAL_LONG1 (cs : List Char) : Bool :=
  decide (cs.length ≥ 6) && cs.take 3 == ['\'', '\'', '\''] && cs.drop (cs.length - 3) == ['\'', '\'', '\''] &&
  longBody '\'' cs.length ((cs.drop 3).take (cs.length - 6))
/-- [159] STRING_LITERAL_LONG2 -/
def isSTRING_LITERAL_LONG2 (cs : List Char) : Bool :=
  decide (cs.length ≥ 6) && cs.take 3 == ['"', '"', '"'] && cs.drop (cs.length - 3) == ['"', '"', '"'] &&
  longBody '"' cs.length ((cs.drop 3).take (cs.length - 6))

/-- [161] NIL ::= '(' WS* ')' -/
def isNIL : List Char → Bool
  | '(' :: r => (match r.getLast? with | some ')' => r.dropLast.all isWS | _ => false)
  | _ => false
/-- [163] ANON ::= '[' WS* ']' -/
def isANON : List Char → Bool
  | '[' :: r => (match r.getLast? with | some ']' => r.dropLast.all isWS | _ => false)
  | _ => false

/-- The terminals of the grammar that occur in the abstract syntax. -/
inductive TokenKind where
  | IRIREF | PNAME_NS | PNAME_LN | BLANK_NODE_LABEL | VAR1 | VAR2 | LANGTAG
  | INTEGER | DECIMAL | DOUBLE
  | INTEGER_POSITIVE | DECIMAL_POSITIVE | DOUBLE_POSITIVE
  | INTEGER_NEGATIVE | DECIMAL_NEGATIVE | DOUBLE_NEGATIVE
  | STRING_LITERAL1 | STRING_LITERAL2 | STRING_LITERAL_LONG1 | STRING_LITERAL_LONG2
  | NIL | ANON
  deriving DecidableEq, Repr

/-- Does the text match the production of the terminal? -/
def TokenKind.matches : TokenKind → List Char → Bool
  | .IRIREF => isIRIREF | .PNAME_NS => isPNAME_NS | .PNAME_LN => isPNAME_LN
  | .BLANK_NODE_LABEL => isBLANK_NODE_LABEL | .VAR1 => isVAR1 | .VAR2 => isVAR2
  | .LANGTAG => isLANGTAG | .INTEGER => isINTEGER | .DECIMAL => isDECIMAL | .DOUBLE => isDOUBLE
  | .INTEGER_POSITIVE => isINTEGER_POSITIVE | .DECIMAL_POSITIVE => isDECIMAL_POSITIVE
  | .DOUBLE_POSITIVE => isDOUBLE_POSITIVE | .INTEGER_NEGATIVE => isINTEGER_NEGATIVE
  | .DECIMAL_NEGATIVE => isDECIMAL_NEGATIVE | .DOUBLE_NEGATIVE => isDOUBLE_NEGATIVE
  | .STRING_LITERAL1 => isSTRING_LITERAL1 | .STRING_LITERAL2 => isSTRING_LITERAL2
  | .STRING_LITERAL_LONG1 => isSTRING_LITERAL_LONG1 | .STRING_LITERAL_LONG2 => isSTRING_LITERAL_LONG2
  | .NIL => isNIL | .ANON => isANON

/-- A token: the text matched by a terminal production (including delimiters such as `<>`,
quotes, `?`, `@`). -/
structure Token (k : TokenKind) where
  text : String
  deriving DecidableEq, Repr

/-- The token's text really matches its production. -/
def Token.wf {k : TokenKind} (t : Token k) : Bool := k.matches t.text.toList

/-! ## 19.2 Codepoint escape sequences -/

def hexVal (c : Char) : Nat :=
  if isDigitC c then c.toNat - 0x30 else if inR c 0x41 0x46 then c.toNat - 0x41 + 10 else c.toNat - 0x61 + 10

def hexNat (cs : List Char) : Nat := cs.foldl (fun a c => a * 16 + hexVal c) 0

/-- 19.2: replace `\uXXXX` and `\UXXXXXXXX` by the code point.  An escape that does not denote a
Unicode scalar value (surrogates, above U+10FFFF) is left as it is (it can then not parse). The
recursion has fuel = length. -/
def unescapeCodepoints : Nat → List Char → List Char
  | _, [] => []
  | 0, s => s
  | n + 1, '\\' :: 'u' :: a :: b :: c :: d :: r =>
      if [a, b, c, d].all isHexC && (hexNat [a, b, c, d]).isValidChar then
        Char.ofNat (hexNat [a, b, c, d]) :: unescapeCodepoints n r
      else '\\' :: unescapeCodepoints n ('u' :: a :: b :: c :: d :: r)
  | n + 1, '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
      if [a, b, c, d, e, f, g, h].all isHexC && (hexNat [a, b, c, d, e, f, g, h]).isValidChar then
        Char.ofNat (hexNat [a, b, c, d, e, f, g, h]) :: unescapeCodepoints n r
      else '\\' :: unescapeCodepoints n ('U' :: a :: b :: c :: d :: e :: f :: g :: h :: r)
  | n + 1, c :: r => c :: unescapeCodepoints n r

/-! ## 19.7 Escape sequences in strings -/

/-- The single-character escapes of 19.7 (the character after the backslash and its code point). -/
def stringEscapes : List (Char × Nat) :=
  [('t', 0x09), ('n', 0x0A), ('r', 0x0D), ('b', 0x08), ('f', 0x0C), ('"', 0x22), ('\'', 0x27), ('\\', 0x5C)]

/-- Interpret the escapes of 19.7 in the body of a string literal; `none` on an unknown escape. -/
def unescapeString : Nat → List Char → Option (List Char)
  | _, [] => some []
  | 0, _ => none
  | n + 1, '\\' :: c :: r =>
      match stringEscapes.lookup c with
      | some k => (unescapeString n r).map (Char.ofNat k :: ·)
      | none => none
  | _, ['\\'] => none
  | n + 1, c :: r => (unescapeString n r).map (c :: ·)

/-! ## 19.8 Keywords -/

/-- "Keywords are matched in a case-insensitive manner with the exception of the keyword 'a'". -/
def keywordMatches (kw text : String) : Bool :=
  if kw == "a" then text == "a" else text.toList.map Char.toUpper == kw.toList.map Char.toUpper

/-- The keywords of the grammar, in order of first occurrence (productions [1]-[138]). -/
def keywords : List String :=
  ["BASE", "PREFIX", "SELECT", "DISTINCT", "REDUCED", "AS", "CONSTRUCT", "WHERE", "DESCRIBE", "ASK",
   "FROM", "NAMED", "GROUP", "BY", "HAVING", "ORDER", "ASC", "DESC", "LIMIT", "OFFSET", "VALUES",
   "LOAD", "SILENT", "INTO", "CLEAR", "DROP", "CREATE", "ADD", "TO", "MOVE", "COPY", "INSERT DATA",
   "DELETE DATA", "DELETE WHERE", "WITH", "DELETE", "INSERT", "USING", "DEFAULT", "GRAPH", "ALL",
   "OPTIONAL", "SERVICE", "BIND", "UNDEF", "MINUS", "UNION", "FILTER", "a", "IN", "NOT", "STR",
   "LANG", "LANGMATCHES", "DATATYPE", "BOUND", "IRI", "URI", "BNODE", "RAND", "ABS", "CEIL", "FLOOR",
   "ROUND", "CONCAT", "STRLEN", "UCASE", "LCASE", "ENCODE_FOR_URI", "CONTAINS", "STRSTARTS", "STRENDS",
   "STRBEFORE", "STRAFTER", "YEAR", "MONTH", "DAY", "HOURS", "MINUTES", "SECONDS", "TIMEZONE", "TZ",
   "NOW", "UUID", "STRUUID", "MD5", "SHA1", "SHA256", "SHA384", "SHA512", "COALESCE", "IF", "STRLANG",
   "STRDT", "sameTerm", "isIRI", "isURI", "isBLANK", "isLITERAL", "isNUMERIC", "REGEX", "SUBSTR",
   "REPLACE", "EXISTS", "COUNT", "SUM", "MIN", "MAX", "AVG", "SAMPLE", "GROUP_CONCAT", "SEPARATOR",
   "true", "false"]

end Owl2Verify.SemWeb.Full.SparqlExpressions
