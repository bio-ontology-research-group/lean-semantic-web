import Owl2Verify.SemWeb.Full.SparqlQueryForms.Basic

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Lexer

  SPARQL 1.1 Query Language, section 19 parts that turn a request string into tokens:

  * 19.1 the request string is a Unicode character string (here `List Char`);
  * 19.2 codepoint escape sequences, processed before parsing (`unescapeCodepoints`);
  * 19.3 white space (WS) separates terminals and is otherwise ignored;
  * 19.4 comments ('#' to the end of line) are treated as white space;
  * 19.7 escape sequences in strings (`unescapeString`);
  * 19.8 the terminal productions [139]-[173] as longest-prefix recognisers, the keyword
    rules of notes 1 and 2 (case-insensitive keywords, except 'a'; case-sensitive
    escapes), note 3 (longest match), note 7 (INSERT DATA / DELETE DATA / DELETE WHERE
    with any white space between the words).

  Every recogniser has type `List Char → Option Nat`: the length of the longest prefix of
  the input that the production matches, `none` if no non-empty prefix matches.
  The tokenizer `tokenize` repeatedly skips white space and comments and takes the longest
  match among all terminals (19.8 note 3); its fuel is the input length.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## Character classes of 19.8 -/

/-- Code point in an inclusive range. -/
def inR (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- [164] PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF] -/
def isPnCharsBase (c : Char) : Bool :=
  inR c 0x41 0x5A || inR c 0x61 0x7A || inR c 0xC0 0xD6 || inR c 0xD8 0xF6 ||
  inR c 0xF8 0x2FF || inR c 0x370 0x37D || inR c 0x37F 0x1FFF || inR c 0x200C 0x200D ||
  inR c 0x2070 0x218F || inR c 0x2C00 0x2FEF || inR c 0x3001 0xD7FF || inR c 0xF900 0xFDCF ||
  inR c 0xFDF0 0xFFFD || inR c 0x10000 0xEFFFF

/-- [165] PN_CHARS_U ::= PN_CHARS_BASE | '_' -/
def isPnCharsU (c : Char) : Bool := isPnCharsBase c || c == '_'

/-- [167] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040] -/
def isPnChars (c : Char) : Bool :=
  isPnCharsU c || c == '-' || c.isDigit || c.toNat == 0xB7 || inR c 0x300 0x36F ||
  inR c 0x203F 0x2040

/-- The continuation characters of [166] VARNAME:
( PN_CHARS_U | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040] ). -/
def isVarNameRest (c : Char) : Bool :=
  isPnCharsU c || c.isDigit || c.toNat == 0xB7 || inR c 0x300 0x36F || inR c 0x203F 0x2040

/-- [172] HEX ::= [0-9] | [A-F] | [a-f] (also the HEX of 19.2). -/
def isHex (c : Char) : Bool := c.isDigit || inR c 0x41 0x46 || inR c 0x61 0x66

/-- [162] WS ::= #x20 | #x9 | #xD | #xA -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Value of a hex digit. -/
def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if inR c 0x41 0x46 then c.toNat - 55 else c.toNat - 87

/-- Value of a list of hex digits (`none` if one is not a hex digit). -/
def hexListVal (cs : List Char) : Option Nat :=
  cs.foldl (fun acc c => acc.bind fun n => if isHex c then some (16 * n + hexVal c) else none)
    (some 0)

/-! ## 19.2 Codepoint escape sequences -/

/-- 19.2 "'\u' HEX HEX HEX HEX: A Unicode code point in the range U+0 to U+FFFF" and
"'\U' HEX HEX HEX HEX HEX HEX HEX HEX: A Unicode code point in the range U+0 to U+10FFFF".
"A SPARQL Query String is processed for codepoint escape sequences before parsing" and
"Codepoint escape sequences can appear anywhere in the query string."
Returns `none` if an escape denotes a code point that is not a Unicode scalar value
(a surrogate, or above U+10FFFF): such code points are not characters of a Lean string
(modelling note). A backslash not followed by a complete escape is kept. Fuel: the input
length. -/
def unescapeCodepoints (s : List Char) : Option (List Char) :=
  let rec go : Nat → List Char → Option (List Char)
    | 0, rest => some rest
    | fuel + 1, '\\' :: 'u' :: rest =>
      let h := rest.take 4
      if h.length == 4 && h.all isHex then
        match hexListVal h with
        | some n => if h : n.isValidChar then (Char.ofNatAux n h :: ·) <$> go fuel (rest.drop 4)
                    else none
        | none => none
      else ('\\' :: ·) <$> go fuel ('u' :: rest)
    | fuel + 1, '\\' :: 'U' :: rest =>
      let h := rest.take 8
      if h.length == 8 && h.all isHex then
        match hexListVal h with
        | some n => if h : n.isValidChar then (Char.ofNatAux n h :: ·) <$> go fuel (rest.drop 8)
                    else none
        | none => none
      else ('\\' :: ·) <$> go fuel ('U' :: rest)
    | _ + 1, [] => some []
    | fuel + 1, c :: rest => (c :: ·) <$> go fuel rest
  go (s.length + 1) s

/-! ## 19.7 Escape sequences in strings -/

/-- 19.7 the eight string escapes ('\t' U+0009, '\n' U+000A, '\r' U+000D, '\b' U+0008,
'\f' U+000C, '\"' U+0022, "\'" U+0027, '\\' U+005C) and [160] ECHAR ::= '\' [tbnrf\"'].
19.8 note 2: "Escape sequences are case sensitive." -/
def echarValue : Char → Option Char
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | '"' => some '"'
  | '\'' => some '\''
  | '\\' => some '\\'
  | _ => none

/-- Replace ECHAR escapes in a string body by the characters they stand for. -/
def unescapeString : List Char → Option (List Char)
  | [] => some []
  | '\\' :: c :: rest => do
    let v ← echarValue c
    let r ← unescapeString rest
    return v :: r
  | ['\\'] => none
  | c :: rest => (c :: ·) <$> unescapeString rest

/-! ## Terminal recognisers ([139]-[173]) -/

/-- Length of the longest prefix all of whose characters satisfy `p`. -/
def spanLen (p : Char → Bool) (cs : List Char) : Nat := (cs.takeWhile p).length

/-- [139] IRIREF ::= '<' ([^<>"{}|^`\]-[#x00-#x20])* '>' -/
def isIriRefChar (c : Char) : Bool :=
  c.toNat > 0x20 && !['<', '>', '"', '{', '}', '|', '^', '`', '\\'].contains c

def recIRIREF : List Char → Option Nat
  | '<' :: rest =>
    let n := spanLen isIriRefChar rest
    if (rest.drop n).head? == some '>' then some (n + 2) else none
  | _ => none

/-- Remove trailing characters equal to `c` from a list (for the productions whose last
character may not be '.'). -/
def dropTrailing (c : Char) (l : List Char) : List Char :=
  (l.reverse.dropWhile (· == c)).reverse

/-- [168] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)?  (exact match of a whole
list). -/
def isPnPrefix : List Char → Bool
  | [] => false
  | c :: rest => isPnCharsBase c && rest.all (fun d => isPnChars d || d == '.') &&
      (rest.getLast?.map isPnChars).getD true

/-- [140] PNAME_NS ::= PN_PREFIX? ':'  The prefix part cannot contain ':', so a match ends
at the first ':'. -/
def recPNAME_NS (cs : List Char) : Option Nat :=
  let pre := cs.takeWhile (fun d => isPnChars d || d == '.')
  if (cs.drop pre.length).head? == some ':' && (pre.isEmpty || isPnPrefix pre)
  then some (pre.length + 1) else none

/-- [173] PN_LOCAL_ESC ::= '\' ( '_' | '~' | '.' | '-' | '!' | '$' | '&' | "'" | '(' | ')' |
'*' | '+' | ',' | ';' | '=' | '/' | '?' | '#' | '@' | '%' ) -/
def pnLocalEscChars : List Char :=
  ['_', '~', '.', '-', '!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '=', '/', '?', '#',
   '@', '%']

/-- [170] PLX ::= PERCENT | PN_LOCAL_ESC; [171] PERCENT ::= '%' HEX HEX.
Length of a PLX at the start of the input. -/
def plxLen : List Char → Option Nat
  | '%' :: a :: b :: _ => if isHex a && isHex b then some 3 else none
  | '\\' :: c :: _ => if pnLocalEscChars.contains c then some 2 else none
  | _ => none

/-- The units of a PN_LOCAL body, greedily: each unit is one character of
(PN_CHARS | '.' | ':') or one PLX ([170]: '%' HEX HEX, or '\' and an escapable character).
Returns the unit lengths and whether each unit is a '.' (structural recursion). -/
def pnLocalUnits : List Char → List (Nat × Bool)
  | '%' :: a :: b :: rest =>
    if isHex a && isHex b then (3, false) :: pnLocalUnits rest else []
  | '\\' :: c :: rest =>
    if pnLocalEscChars.contains c then (2, false) :: pnLocalUnits rest else []
  | c :: rest =>
    if isPnChars c || c == '.' || c == ':' then (1, c == '.') :: pnLocalUnits rest else []
  | [] => []

/-- [169] PN_LOCAL ::= (PN_CHARS_U | ':' | [0-9] | PLX )
((PN_CHARS | '.' | ':' | PLX)* (PN_CHARS | ':' | PLX) )?
Longest match: the first unit, then all continuation units, then trailing '.' removed. -/
def recPN_LOCAL (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | c :: rest =>
    let first : Option Nat :=
      match plxLen cs with
      | some n => some n
      | none => if isPnCharsU c || c == ':' || c.isDigit then some 1 else none
    match first with
    | none => none
    | some n =>
      let units := pnLocalUnits (cs.drop n)
      let kept := (units.reverse.dropWhile (·.2)).reverse
      let _ := rest
      some (n + (kept.map Prod.fst).foldl (· + ·) 0)

/-- [141] PNAME_LN ::= PNAME_NS PN_LOCAL -/
def recPNAME_LN (cs : List Char) : Option Nat := do
  let n ← recPNAME_NS cs
  let m ← recPN_LOCAL (cs.drop n)
  return n + m

/-- [142] BLANK_NODE_LABEL ::= '_:' ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)? -/
def recBLANK_NODE_LABEL : List Char → Option Nat
  | '_' :: ':' :: c :: rest =>
    if isPnCharsU c || c.isDigit then
      let body := rest.takeWhile (fun d => isPnChars d || d == '.')
      some (3 + (dropTrailing '.' body).length)
    else none
  | _ => none

/-- [166] VARNAME ::= ( PN_CHARS_U | [0-9] ) ( PN_CHARS_U | [0-9] | #x00B7 |
[#x0300-#x036F] | [#x203F-#x2040] )* -/
def recVARNAME : List Char → Option Nat
  | c :: rest => if isPnCharsU c || c.isDigit then some (1 + spanLen isVarNameRest rest) else none
  | [] => none

/-- [143] VAR1 ::= '?' VARNAME -/
def recVAR1 : List Char → Option Nat
  | '?' :: rest => (· + 1) <$> recVARNAME rest
  | _ => none

/-- [144] VAR2 ::= '$' VARNAME -/
def recVAR2 : List Char → Option Nat
  | '$' :: rest => (· + 1) <$> recVARNAME rest
  | _ => none

/-- The ('-' [a-zA-Z0-9]+)* part of LANGTAG; fuel is the input length. -/
def langSubtags : Nat → List Char → Nat
  | 0, _ => 0
  | fuel + 1, '-' :: rest =>
    let n := spanLen (fun c => c.isAlpha || c.isDigit) rest
    if n == 0 then 0 else 1 + n + langSubtags fuel (rest.drop n)
  | _ + 1, _ => 0

/-- [145] LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)* -/
def recLANGTAG : List Char → Option Nat
  | '@' :: rest =>
    let n := spanLen Char.isAlpha rest
    if n == 0 then none else some (1 + n + langSubtags rest.length (rest.drop n))
  | _ => none

/-- [146] INTEGER ::= [0-9]+ -/
def recINTEGER (cs : List Char) : Option Nat :=
  let n := spanLen Char.isDigit cs
  if n == 0 then none else some n

/-- [147] DECIMAL ::= [0-9]* '.' [0-9]+ -/
def recDECIMAL (cs : List Char) : Option Nat :=
  let n := spanLen Char.isDigit cs
  match cs.drop n with
  | '.' :: rest => let m := spanLen Char.isDigit rest; if m == 0 then none else some (n + 1 + m)
  | _ => none

/-- [155] EXPONENT ::= [eE] [+-]? [0-9]+ -/
def recEXPONENT : List Char → Option Nat
  | e :: rest =>
    if e == 'e' || e == 'E' then
      let (s, r) := match rest with
        | '+' :: r => (1, r)
        | '-' :: r => (1, r)
        | r => (0, r)
      let m := spanLen Char.isDigit r
      if m == 0 then none else some (1 + s + m)
    else none
  | [] => none

/-- [148] DOUBLE ::= [0-9]+ '.' [0-9]* EXPONENT | '.' ([0-9])+ EXPONENT | ([0-9])+ EXPONENT
(longest of the three alternatives). -/
def recDOUBLE (cs : List Char) : Option Nat :=
  let n := spanLen Char.isDigit cs
  let alt1 : Option Nat :=
    if n == 0 then none else
    match cs.drop n with
    | '.' :: rest =>
      let m := spanLen Char.isDigit rest
      (fun e => n + 1 + m + e) <$> recEXPONENT (rest.drop m)
    | _ => none
  let alt2 : Option Nat :=
    match cs with
    | '.' :: rest =>
      let m := spanLen Char.isDigit rest
      if m == 0 then none else (fun e => 1 + m + e) <$> recEXPONENT (rest.drop m)
    | _ => none
  let alt3 : Option Nat := if n == 0 then none else (n + ·) <$> recEXPONENT (cs.drop n)
  [alt1, alt2, alt3].foldl (fun acc o => match acc, o with
    | some a, some b => some (max a b) | none, o => o | a, none => a) none

/-- [149]-[154] signed numbers: a sign followed by the unsigned number, with no white
space between them (19.8 note 6). -/
def recSigned (sign : Char) (r : List Char → Option Nat) : List Char → Option Nat
  | c :: rest => if c == sign then (· + 1) <$> r rest else none
  | [] => none

/-- Body of a short string: [^q #x5C #xA #xD] or ECHAR, until the closing quote `q`. -/
def shortStringBody (q : Char) : List Char → Option Nat
  | [] => none
  | '\\' :: e :: rest =>
    if (echarValue e).isSome then (· + 2) <$> shortStringBody q rest else none
  | c :: rest =>
    if c == q then some 0
    else if c == '\\' || c == '\n' || c == '\r' then none
    else (· + 1) <$> shortStringBody q rest

/-- [156] STRING_LITERAL1 ::= "'" ( ([^#x27#x5C#xA#xD]) | ECHAR )* "'"
and [157] STRING_LITERAL2 ::= '"' ( ([^#x22#x5C#xA#xD]) | ECHAR )* '"' -/
def recShortString (q : Char) : List Char → Option Nat
  | c :: rest => if c == q then (· + 2) <$> shortStringBody q rest else none
  | [] => none

/-- Body of a long string: ( ( q | q q )? ( [^q\] | ECHAR ) )* followed by q q q. A body unit
cannot contain three quotes in a row, so the body ends at the first q q q. -/
def longStringBody (q : Char) : List Char → Option Nat
  | [] => none
  | '\\' :: e :: rest =>
    if (echarValue e).isSome then (· + 2) <$> longStringBody q rest else none
  | c :: rest =>
    if c == q && rest.take 2 == [q, q] then some 0
    else if c == '\\' then none
    else (· + 1) <$> longStringBody q rest

/-- [158] STRING_LITERAL_LONG1 ::= "'''" ( ( "'" | "''" )? ( [^'\] | ECHAR ) )* "'''"
and [159] STRING_LITERAL_LONG2 ::= '"""' ( ( '"' | '""' )? ( [^"\] | ECHAR ) )* '"""' -/
def recLongString (q : Char) (cs : List Char) : Option Nat :=
  if cs.take 3 == [q, q, q] then
    (· + 6) <$> longStringBody q (cs.drop 3)
  else none

/-- [161] NIL ::= '(' WS* ')' and [163] ANON ::= '[' WS* ']' -/
def recBracketPair (o c : Char) : List Char → Option Nat
  | x :: rest =>
    if x == o then
      let n := spanLen isWS rest
      if (rest.drop n).head? == some c then some (n + 2) else none
    else none
  | [] => none

/-! ## Keywords (19.8 notes 1 and 7) -/

/-- Every keyword of the grammar [1]-[138], in the spelling of the grammar. -/
def keywords : List (List Char) :=
  [ k!"BASE", k!"PREFIX", k!"SELECT", k!"DISTINCT", k!"REDUCED", k!"AS", k!"CONSTRUCT", k!"WHERE",
    k!"DESCRIBE", k!"ASK", k!"FROM", k!"NAMED", k!"GROUP", k!"BY", k!"HAVING", k!"ORDER", k!"ASC", k!"DESC",
    k!"LIMIT", k!"OFFSET", k!"VALUES", k!"LOAD", k!"SILENT", k!"INTO", k!"CLEAR", k!"DROP", k!"CREATE", k!"ADD",
    k!"TO", k!"MOVE", k!"COPY", k!"WITH", k!"DELETE", k!"INSERT", k!"USING", k!"DEFAULT", k!"GRAPH", k!"ALL",
    k!"OPTIONAL", k!"SERVICE", k!"BIND", k!"UNDEF", k!"MINUS", k!"UNION", k!"FILTER", k!"IN", k!"NOT",
    k!"STR", k!"LANG", k!"LANGMATCHES", k!"DATATYPE", k!"BOUND", k!"IRI", k!"URI", k!"BNODE", k!"RAND", k!"ABS",
    k!"CEIL", k!"FLOOR", k!"ROUND", k!"CONCAT", k!"STRLEN", k!"UCASE", k!"LCASE", k!"ENCODE_FOR_URI",
    k!"CONTAINS", k!"STRSTARTS", k!"STRENDS", k!"STRBEFORE", k!"STRAFTER", k!"YEAR", k!"MONTH", k!"DAY",
    k!"HOURS", k!"MINUTES", k!"SECONDS", k!"TIMEZONE", k!"TZ", k!"NOW", k!"UUID", k!"STRUUID", k!"MD5", k!"SHA1",
    k!"SHA256", k!"SHA384", k!"SHA512", k!"COALESCE", k!"IF", k!"STRLANG", k!"STRDT", k!"sameTerm", k!"isIRI",
    k!"isURI", k!"isBLANK", k!"isLITERAL", k!"isNUMERIC", k!"REGEX", k!"SUBSTR", k!"REPLACE", k!"EXISTS",
    k!"COUNT", k!"SUM", k!"MIN", k!"MAX", k!"AVG", k!"SAMPLE", k!"GROUP_CONCAT", k!"SEPARATOR", k!"true",
    k!"false" ]

/-- ASCII upper case of a character. -/
def upC (c : Char) : Char := if inR c 0x61 0x7A then Char.ofNat (c.toNat - 32) else c

/-- 19.8 note 1: "Keywords are matched in a case-insensitive manner with the exception of the
keyword 'a'". Does keyword `k` match a prefix of the input? -/
def kwPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: kl, b :: cs => upC a == upC b && kwPrefix kl cs

/-- Longest keyword matching a prefix of the input (as its index in `keywords`); the
keyword 'a' is matched case-sensitively. -/
def recKeyword (cs : List Char) : Option (List Char × Nat) :=
  let best := keywords.foldl (fun (acc : Option (List Char × Nat)) k =>
    if kwPrefix k cs then
      match acc with
      | some (_, n) => if k.length > n then some (k, k.length) else acc
      | none => some (k, k.length)
    else acc) none
  match best with
  | some r => some r
  | none => if cs.head? == some 'a' then some (['a'], 1) else none

/-- 19.4 "Comments in SPARQL queries take the form of '#', outside an IRI or string, and
continue to the end of line (marked by characters 0x0D or 0x0A) or end of file if there is no
end of line after the comment marker. Comments are treated as white space."
19.3 "white space is ignored between tokens". Skip white space and comments. -/
def skipWsComments (inComment : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    if inComment then
      if c == '\n' || c == '\r' then skipWsComments false rest else skipWsComments true rest
    else if isWS c then skipWsComments false rest
    else if c == '#' then skipWsComments true rest
    else c :: rest

/-- 19.8 note 7: "The tokens INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of
white space between the words." Recognises the two-word tokens. Since 19.4 says "Comments
are treated as white space", a comment between the words counts as white space (completion
pass: the first version accepted only WS characters, which rejected the W3C positive tests
syntax-update-26 and -36). At least one white space character or comment is required. -/
def recTwoWord (w1 w2 : List Char) (cs : List Char) : Option Nat :=
  if kwPrefix w1 cs then
    let rest := cs.drop w1.length
    let rest' := skipWsComments false rest
    if rest'.length < rest.length && kwPrefix w2 rest' then
      some (w1.length + (rest.length - rest'.length) + w2.length)
    else none
  else none

/-- Punctuation terminals of the grammar (quoted strings in [1]-[138] that are not
keywords). -/
def puncts : List (List Char) :=
  [ k!"{", k!"}", k!"(", k!")", k!"[", k!"]", k!".", k!",", k!";", k!"*", k!"/", k!"|", k!"^", k!"^^", k!"+", k!"-", k!"!", k!"?",
    k!"=", k!"!=", k!"<", k!">", k!"<=", k!">=", k!"&&", k!"||" ]

/-- Longest punctuation terminal at the start of the input. -/
def recPunct (cs : List Char) : Option (List Char × Nat) :=
  puncts.foldl (fun acc pl =>
    if cs.take pl.length == pl then
      match acc with
      | some (_, n) => if pl.length > n then some (pl, pl.length) else acc
      | none => some (pl, pl.length)
    else acc) none

/-! ## Tokens and the tokenizer (19.3, 19.4, 19.8 note 3) -/

/-- The terminals of 19.8 (the rules with upper-case names), keywords and punctuation. -/
inductive TokKind where
  | IRIREF | PNAME_NS | PNAME_LN | BLANK_NODE_LABEL | VAR1 | VAR2 | LANGTAG
  | INTEGER | DECIMAL | DOUBLE
  | INTEGER_POSITIVE | DECIMAL_POSITIVE | DOUBLE_POSITIVE
  | INTEGER_NEGATIVE | DECIMAL_NEGATIVE | DOUBLE_NEGATIVE
  | STRING_LITERAL1 | STRING_LITERAL2 | STRING_LITERAL_LONG1 | STRING_LITERAL_LONG2
  | NIL | ANON
  /-- A keyword, in the spelling of `keywords` (two-word tokens with a single space). -/
  | kw (k : List Char)
  | punct (p : List Char)
  deriving DecidableEq, Repr

/-- A token: its kind and the text it matched. -/
structure Token where
  kind : TokKind
  text : Str
  deriving DecidableEq, Repr

/-- All candidate matches at the start of the input. The order of the list breaks ties
between matches of equal length (only keywords and `PNAME_NS`-free words can tie; see
`tokenize_keyword_tie` in the examples). -/
def candidates (cs : List Char) : List (TokKind × Nat) :=
  let simple : List (TokKind × Option Nat) :=
    [ (.IRIREF, recIRIREF cs), (.PNAME_LN, recPNAME_LN cs), (.PNAME_NS, recPNAME_NS cs),
      (.BLANK_NODE_LABEL, recBLANK_NODE_LABEL cs), (.VAR1, recVAR1 cs), (.VAR2, recVAR2 cs),
      (.LANGTAG, recLANGTAG cs),
      (.DOUBLE, recDOUBLE cs), (.DECIMAL, recDECIMAL cs), (.INTEGER, recINTEGER cs),
      (.DOUBLE_POSITIVE, recSigned '+' recDOUBLE cs),
      (.DECIMAL_POSITIVE, recSigned '+' recDECIMAL cs),
      (.INTEGER_POSITIVE, recSigned '+' recINTEGER cs),
      (.DOUBLE_NEGATIVE, recSigned '-' recDOUBLE cs),
      (.DECIMAL_NEGATIVE, recSigned '-' recDECIMAL cs),
      (.INTEGER_NEGATIVE, recSigned '-' recINTEGER cs),
      (.STRING_LITERAL_LONG1, recLongString '\'' cs),
      (.STRING_LITERAL_LONG2, recLongString '"' cs),
      (.STRING_LITERAL1, recShortString '\'' cs), (.STRING_LITERAL2, recShortString '"' cs),
      (.NIL, recBracketPair '(' ')' cs), (.ANON, recBracketPair '[' ']' cs),
      (.kw k!"INSERT DATA", recTwoWord k!"INSERT" k!"DATA" cs),
      (.kw k!"DELETE DATA", recTwoWord k!"DELETE" k!"DATA" cs),
      (.kw k!"DELETE WHERE", recTwoWord k!"DELETE" k!"WHERE" cs) ]
  let kws : List (TokKind × Nat) :=
    if (cs.head?.map Char.isAlpha).getD false then
      match recKeyword cs with | some (k, n) => [(.kw k, n)] | none => []
    else []
  let ps : List (TokKind × Nat) := match recPunct cs with | some (p, n) => [(.punct p, n)] | none => []
  (simple.filterMap fun (k, o) => o.map (k, ·)) ++ kws ++ ps

/-- 19.8 note 3: "When tokenizing the input and choosing grammar rules, the longest match is
chosen." The first candidate of maximal length. -/
def longest (cands : List (TokKind × Nat)) : Option (TokKind × Nat) :=
  cands.foldl (fun acc c => match acc with
    | some a => if c.2 > a.2 then some c else acc
    | none => some c) none

/-- Tokenize a request string (after codepoint escape processing). Returns the tokens or
the remaining unrecognised input. Fuel: input length + 1 (every token is non-empty). -/
def tokenizeChars : Nat → List Char → Except (List Char) (List Token)
  | 0, cs => if cs.isEmpty then .ok [] else .error cs
  | fuel + 1, cs =>
    match skipWsComments false cs with
    | [] => .ok []
    | cs' =>
      match longest (candidates cs') with
      | none => .error cs'
      | some (k, n) =>
        match tokenizeChars fuel (cs'.drop n) with
        | .ok ts => .ok (⟨k, cs'.take n⟩ :: ts)
        | .error e => .error e

/-- 19.1-19.4 and 19.8: request string to tokens: codepoint escapes first (19.2), then
tokenization with white space and comments ignored. -/
def tokenize (s : Str) : Except Str (List Token) :=
  match unescapeCodepoints s with
  | none => .error k!"invalid codepoint escape"
  | some cs =>
    match tokenizeChars (cs.length + 1) cs with
    | .ok ts => .ok ts
    | .error rest => .error (k!"cannot tokenize at: " ++ rest.take 20)

/-- The kinds of a token list (for checks). -/
def kinds (ts : List Token) : List TokKind := ts.map Token.kind

/-! ## Token values -/

/-- 4.1.1 "where the '<' and '>' delimiters do not form part of the IRI reference". -/
def iriRefValue (t : Str) : Str := (t.drop 1).dropLast

/-- Unescape a local name: 4.1.1.1 "SPARQL local names also allow the non-alphanumeric
characters allowed in IRIs via backslash character escapes (e.g. ns:id\=123)": the
backslash of a PN_LOCAL_ESC is dropped; percent encodings are kept as written. -/
def unescapeLocal : List Char → List Char
  | '\\' :: c :: rest => c :: unescapeLocal rest
  | c :: rest => c :: unescapeLocal rest
  | [] => []

/-- PNAME_NS / PNAME_LN text split into prefix label and (unescaped) local part. -/
def pnameParts (t : Str) : Str × Str :=
  let p := t.takeWhile (· != ':')
  (p, unescapeLocal (t.drop (p.length + 1)))

/-- The lexical form of a string token: the body without the quotes, with the escapes of
19.7 replaced. -/
def stringValue (k : TokKind) (t : Str) : Option Str :=
  let cs := t
  let n := match k with
    | .STRING_LITERAL_LONG1 | .STRING_LITERAL_LONG2 => 3
    | _ => 1
  let body := (cs.drop n).take (cs.length - 2 * n)
  unescapeString body

end Owl2Verify.SemWeb.Full.SparqlQueryForms
