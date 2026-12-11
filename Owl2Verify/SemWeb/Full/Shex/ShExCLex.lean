import Owl2Verify.SemWeb.Full.Shex.Syntax

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCLex

  Shape Expressions Language 2.1, Sec. 6 (ShEx Compact syntax, ShExC): the terminals.

  This file transcribes the terminal productions of Sec. 6 ([67] CODE, [68] REPEAT_RANGE,
  [69] RDF_TYPE, [18t] IRIREF, [140s] PNAME_NS, [141s] PNAME_LN, [70] ATPNAME_NS, [71]
  ATPNAME_LN, [72] REGEXP, [142s] BLANK_NODE_LABEL, [145s] LANGTAG, [19t] INTEGER, [20t]
  DECIMAL, [21t] DOUBLE, [155s] EXPONENT, [156s]-[159s] the four string literals, [73]-[76]
  the four language-tagged string literals, [26t] UCHAR, [160s] ECHAR, [164s]-[173s] the
  name productions, [98] PASSED TOKENS) as a tokenizer from a `String` to a list of tokens,
  together with the "returns:" clauses of the terminals (unescaping, language tag without
  the `@`, ...).  It also contains an implementation of RFC 3986 Sec. 5.2 reference
  resolution, which [18t] IRIREF delegates to ("Relative IRI resolution is performed per
  Turtle Section 6.3").

  Modelling notes
  * Input is the list of Unicode code points of the text (`String.toList`).
  * Every loop is a structural recursion on a fuel argument; the fuel is the length of the
    remaining input plus one, which suffices because every step consumes at least one code
    point.  A tokenizer failure (an input matching no terminal) is `none`.
  * A terminal is matched longest-first where two terminals overlap (CODE before
    REPEAT_RANGE before `{`; ATPNAME before LANGTAG before `@`; numbers before `+`, `-`, `.`;
    `//` before the comment `/*` before REGEXP).  The document states no such disambiguation
    rule (Observation 30).
  * Keywords are matched case-insensitively (Observation 31), except `a`, `true` and `false`.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExC

open Terminal

abbrev Cs := List Char

/-! ## Tokens -/

/-- The upper bound of a REPEAT_RANGE ([68]): `{m}` (same as the lower bound), `{m,}` and
    `{m,*}` (unbounded), `{m,n}`. -/
inductive RepHi where
  | same
  | unbounded
  | upto (n : Nat)
  deriving DecidableEq, Repr

/-- Sec. 6 tokens.  Each constructor carries the "returns:" value of its terminal. -/
inductive Tok where
  /-- [18t] IRIREF: the characters between `<` and `>` with numeric escapes unescaped
      (resolution against BASE happens in the parser). -/
  | iriref (s : String)
  /-- [140s] PNAME_NS: the prefix (possibly empty). -/
  | pnameNs (pre : String)
  /-- [141s] PNAME_LN: prefix and unescaped local part. -/
  | pnameLn (pre loc : String)
  /-- [70] ATPNAME_NS. -/
  | atPnameNs (pre : String)
  /-- [71] ATPNAME_LN. -/
  | atPnameLn (pre loc : String)
  /-- [142s] BLANK_NODE_LABEL: the characters after `_:`. -/
  | blank (s : String)
  /-- [145s] LANGTAG: the characters after `@`. -/
  | langtag (s : String)
  /-- [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE: lexical forms. -/
  | integer (lex : String)
  | decimal (lex : String)
  | double (lex : String)
  /-- [156s]-[159s] string literals: the unescaped lexical form. -/
  | str (lex : String)
  /-- [73]-[76] language-tagged string literals: lexical form and tag. -/
  | langStr (lex tag : String)
  /-- [72] REGEXP: `{ pattern:STRING flags:STRING? }`. -/
  | regexp (pat flags : String)
  /-- [67] CODE. -/
  | code (s : String)
  /-- [68] REPEAT_RANGE. -/
  | repeatRange (lo : Nat) (hi : RepHi)
  /-- [69] RDF_TYPE (`a`). -/
  | rdfType
  /-- `"true" | "false"` of [134s]. -/
  | boolean (b : Bool)
  /-- A keyword, stored in upper case. -/
  | kw (s : String)
  /-- Punctuation: `@ ~ - . ( ) { } [ ] ; | * + ? ^ ^^ $ & % = //`. -/
  | punct (s : String)
  deriving DecidableEq, Repr

/-! ## Character classes -/

def isWsChar (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def hexVal (c : Char) : Option Nat :=
  if inRange c 48 57 then some (c.toNat - 48)
  else if inRange c 65 70 then some (c.toNat - 55)
  else if inRange c 97 102 then some (c.toNat - 87)
  else none

def hexNum : Cs → Option Nat
  | [] => some 0
  | c :: r => do
    let v ← hexVal c
    let rest ← hexNum r
    some (v * (16 ^ r.length) + rest)

def validScalar (n : Nat) : Bool := n < 0xD800 || (0xE000 ≤ n && n < 0x110000)

/-- [26t] UCHAR after its backslash: `u` HEX{4} or `U` HEX{8}; returns the code point.
    Surrogate code points are rejected (they are not Unicode scalar values). -/
def scanUchar : Cs → Option (Char × Cs)
  | 'u' :: a :: b :: c :: d :: r => do
    let n ← hexNum [a, b, c, d]
    if validScalar n then some (Char.ofNat n, r) else none
  | 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r => do
    let n ← hexNum [a, b, c, d, e, f, g, h]
    if validScalar n then some (Char.ofNat n, r) else none
  | _ => none

/-- [160s] ECHAR after its backslash: `"\\" [tbnrf\\\"\\']`. -/
def scanEchar : Cs → Option (Char × Cs)
  | 't' :: r => some ('\t', r)
  | 'b' :: r => some (Char.ofNat 8, r)
  | 'n' :: r => some ('\n', r)
  | 'r' :: r => some ('\r', r)
  | 'f' :: r => some (Char.ofNat 12, r)
  | '\\' :: r => some ('\\', r)
  | '"' :: r => some ('"', r)
  | '\'' :: r => some ('\'', r)
  | _ => none

/-- Upper-casing of ASCII letters (keywords are ASCII). -/
def upperChar (c : Char) : Char := if inRange c 97 122 then Char.ofNat (c.toNat - 32) else c

/-! ## PASSED TOKENS [98] -/

/-- The block comment of [98], after `/*`: `([^*] | '*' ([^/] | '\\/'))* "*/"`.
    Note that a `*` directly followed by `*` is consumed as the pair `**`, so `**/` does not
    close a comment (Observation 32). -/
def skipBlockComment : Nat → Cs → Option Cs
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '*' :: '/' :: r => some r
  | f + 1, '*' :: '\\' :: '/' :: r => skipBlockComment f r
  | f + 1, '*' :: _ :: r => skipBlockComment f r
  | _ + 1, ['*'] => none
  | f + 1, _ :: r => skipBlockComment f r

/-- [98] PASSED TOKENS: `[ \t\r\n]+ | "#" [^\r\n]* | "/*" ... "*/"`, skipped repeatedly. -/
def skipWs : Nat → Cs → Option Cs
  | 0, cs => some cs
  | _ + 1, [] => some []
  | f + 1, c :: r =>
    if isWsChar c then skipWs f r
    else if c == '#' then skipWs f (r.dropWhile (fun x => x != '\n' && x != '\r'))
    else if c == '/' then
      match r with
      | '*' :: r' => do
        let r'' ← skipBlockComment (r'.length + 1) r'
        skipWs f r''
      | _ => some (c :: r)
    else some (c :: r)

/-! ## Names: [164s]-[173s], [140s], [141s], [142s], [145s] -/

def dropTrailingDots (cs : Cs) : Cs := (cs.reverse.dropWhile (· == '.')).reverse

/-- [168s] PN_PREFIX: `PN_CHARS_BASE ((PN_CHARS | ".")* PN_CHARS)?` (longest match). -/
def scanPnPrefix : Cs → Option (Cs × Cs)
  | c :: r =>
    if isPN_CHARS_BASE c then
      let run := dropTrailingDots (r.takeWhile (fun x => isPN_CHARS x || x == '.'))
      some (c :: run, r.drop run.length)
    else none
  | [] => none

/-- [173s] PN_LOCAL_ESC characters. -/
def localEscChars : List Char :=
  ['_', '~', '.', '-', '!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '=', '/', '?', '#',
   '@', '%']

/-- [170s] PLX = [171s] PERCENT | [173s] PN_LOCAL_ESC.  A percent sequence is kept verbatim,
    an escape is unescaped. -/
def scanPlx : Cs → Option (Cs × Cs)
  | '%' :: a :: b :: r => if isHEX a && isHEX b then some (['%', a, b], r) else none
  | '\\' :: c :: r => if localEscChars.contains c then some ([c], r) else none
  | _ => none

/-- The repetition `(PN_CHARS | "." | ":" | PLX)*` of [77] PN_LOCAL (longest match; as
    printed, the local name may end in `.`, Observation 33). -/
def scanLocalRest : Nat → Cs → Cs × Cs
  | 0, cs => ([], cs)
  | _ + 1, [] => ([], [])
  | f + 1, c :: r =>
    if isPN_CHARS c || c == '.' || c == ':' then
      let (a, b) := scanLocalRest f r
      (c :: a, b)
    else
      match scanPlx (c :: r) with
      | some (u, r') =>
        let (a, b) := scanLocalRest f r'
        (u ++ a, b)
      | none => ([], c :: r)

/-- [77] PN_LOCAL: `(PN_CHARS_U | ":" | [0-9] | PLX) (PN_CHARS | "." | ":" | PLX)*`;
    returns the unescaped local name. -/
def scanPnLocal : Cs → Option (Cs × Cs)
  | [] => none
  | c :: r =>
    if isPN_CHARS_U c || c == ':' || c.isDigit then
      let (a, b) := scanLocalRest (r.length + 1) r
      some (c :: a, b)
    else
      match scanPlx (c :: r) with
      | some (u, r') =>
        let (a, b) := scanLocalRest (r'.length + 1) r'
        some (u ++ a, b)
      | none => none

/-- The keywords of the grammar (matched case-insensitively, stored in upper case). -/
def keywords : List String :=
  ["BASE", "PREFIX", "IMPORT", "START", "EXTERNAL", "OR", "AND", "NOT", "LITERAL", "IRI",
   "BNODE", "NONLITERAL", "LENGTH", "MINLENGTH", "MAXLENGTH", "MININCLUSIVE", "MINEXCLUSIVE",
   "MAXINCLUSIVE", "MAXEXCLUSIVE", "TOTALDIGITS", "FRACTIONDIGITS", "CLOSED", "EXTRA"]

/-- A bare word: `a` is RDF_TYPE [69], `true`/`false` are boolean literals [134s], the rest
    must be a keyword. -/
def classifyWord (w : String) : Option Tok :=
  if w == "a" then some .rdfType
  else if w == "true" then some (.boolean true)
  else if w == "false" then some (.boolean false)
  else
    let u := String.ofList (w.toList.map upperChar)
    if keywords.contains u then some (.kw u) else none

/-- A token starting with a name character or `:`: PNAME_LN, PNAME_NS or a bare word. -/
def scanName (cs : Cs) : Option (Tok × Cs) :=
  let (pre, r) :=
    match scanPnPrefix cs with
    | some (p, r) => (p, r)
    | none => ([], cs)
  match r with
  | ':' :: r' =>
    match scanPnLocal r' with
    | some (loc, r'') => some (.pnameLn (String.ofList pre) (String.ofList loc), r'')
    | none => some (.pnameNs (String.ofList pre), r')
  | _ => if pre.isEmpty then none else (classifyWord (String.ofList pre)).map (fun t => (t, r))

/-- [142s] BLANK_NODE_LABEL after `_:`:
    `(PN_CHARS_U | [0-9]) ((PN_CHARS | ".")* PN_CHARS)?`. -/
def scanBlank : Cs → Option (Cs × Cs)
  | c :: r =>
    if isPN_CHARS_U c || c.isDigit then
      let run := dropTrailingDots (r.takeWhile (fun x => isPN_CHARS x || x == '.'))
      some (c :: run, r.drop run.length)
    else none
  | [] => none

/-- `('-' ([a-zA-Z0-9])+)*` of [145s]. -/
def scanSubtags : Nat → Cs → Cs × Cs
  | 0, cs => ([], cs)
  | f + 1, '-' :: r =>
    let t := r.takeWhile isAlnum
    if t.isEmpty then ([], '-' :: r)
    else
      let (a, b) := scanSubtags f (r.drop t.length)
      ('-' :: t ++ a, b)
  | _ + 1, cs => ([], cs)

/-- [145s] LANGTAG after `@`: `([a-zA-Z])+ ("-" ([a-zA-Z0-9])+)*`. -/
def scanLangtag (cs : Cs) : Option (Cs × Cs) :=
  let first := cs.takeWhile isAlpha
  if first.isEmpty then none
  else
    let (a, b) := scanSubtags (cs.length + 1) (cs.drop first.length)
    some (first ++ a, b)

/-- The tokens starting with `@`: [71] ATPNAME_LN, [70] ATPNAME_NS, [145s] LANGTAG, or the
    punctuation `@`. -/
def scanAt (r : Cs) : Option (Tok × Cs) :=
  let atName : Option (Tok × Cs) :=
    let (pre, r1) :=
      match scanPnPrefix r with
      | some (p, rr) => (p, rr)
      | none => ([], r)
    match r1 with
    | ':' :: r2 =>
      match scanPnLocal r2 with
      | some (loc, r3) => some (.atPnameLn (String.ofList pre) (String.ofList loc), r3)
      | none => some (.atPnameNs (String.ofList pre), r2)
    | _ => none
  match atName with
  | some x => some x
  | none =>
    match scanLangtag r with
    | some (t, r') => some (.langtag (String.ofList t), r')
    | none => some (.punct "@", r)

/-! ## Numbers: [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE, [155s] EXPONENT -/

/-- [155s] EXPONENT: `[eE] [+-]? [0-9]+`; returns its characters and the rest. -/
def scanExponent : Cs → Option (Cs × Cs)
  | e :: r =>
    if e == 'e' || e == 'E' then
      let (sgn, r1) :=
        match r with
        | '+' :: r' => (['+'], r')
        | '-' :: r' => (['-'], r')
        | _ => ([], r)
      let ds := r1.takeWhile Char.isDigit
      if ds.isEmpty then none else some (e :: sgn ++ ds, r1.drop ds.length)
    else none
  | [] => none

/-- A number token at `cs` (optional sign, then INTEGER, DECIMAL or DOUBLE, longest match). -/
def scanNumber (cs : Cs) : Option (Tok × Cs) :=
  let (sgn, r) :=
    match cs with
    | '+' :: r' => (['+'], r')
    | '-' :: r' => (['-'], r')
    | _ => ([], cs)
  let ip := r.takeWhile Char.isDigit
  let r1 := r.drop ip.length
  match r1 with
  | '.' :: r2 =>
    let fp := r2.takeWhile Char.isDigit
    let r3 := r2.drop fp.length
    if !fp.isEmpty then
      match scanExponent r3 with
      | some (ex, r4) => some (.double (String.ofList (sgn ++ ip ++ '.' :: fp ++ ex)), r4)
      | none => some (.decimal (String.ofList (sgn ++ ip ++ '.' :: fp)), r3)
    else if !ip.isEmpty then
      match scanExponent r3 with
      | some (ex, r4) => some (.double (String.ofList (sgn ++ ip ++ '.' :: ex)), r4)
      | none => some (.integer (String.ofList (sgn ++ ip)), r1)
    else none
  | _ =>
    if ip.isEmpty then none
    else
      match scanExponent r1 with
      | some (ex, r4) => some (.double (String.ofList (sgn ++ ip ++ ex)), r4)
      | none => some (.integer (String.ofList (sgn ++ ip)), r1)

/-! ## Strings: [156s]-[159s], [73]-[76] -/

/-- [156s]/[157s] after the opening quote `q`:
    `([^q\\\n\r] | ECHAR | UCHAR)* q`; returns the unescaped lexical form. -/
def scanShortStr (q : Char) : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: r =>
    if c == q then some ([], r)
    else if c == '\\' then
      match r with
      | 'u' :: _ | 'U' :: _ => do
        let (ch, r') ← scanUchar r
        let (a, b) ← scanShortStr q f r'
        some (ch :: a, b)
      | e :: r' => do
        let (ch, r'') ← scanEchar (e :: r')
        let (a, b) ← scanShortStr q f r''
        some (ch :: a, b)
      | [] => none
    else if c == '\n' || c == '\r' then none
    else do
      let (a, b) ← scanShortStr q f r
      some (c :: a, b)

/-- [158s]/[159s] after the opening `qqq`:
    `( (q | qq)? ([^q\\] | ECHAR | UCHAR) )* qqq`. -/
def scanLongStr (q : Char) : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: r =>
    if c == q && r.take 2 == [q, q] then some ([], r.drop 2)
    else if c == '\\' then
      match r with
      | 'u' :: _ | 'U' :: _ => do
        let (ch, r') ← scanUchar r
        let (a, b) ← scanLongStr q f r'
        some (ch :: a, b)
      | e :: r' => do
        let (ch, r'') ← scanEchar (e :: r')
        let (a, b) ← scanLongStr q f r''
        some (ch :: a, b)
      | [] => none
    else do
      let (a, b) ← scanLongStr q f r
      some (c :: a, b)

/-- A string literal token starting at the quote `q` (cs is the text after it): the long
    forms first, then the short forms; a directly following LANGTAG makes it a
    LANG_STRING_LITERAL. -/
def scanString (q : Char) (r : Cs) : Option (Tok × Cs) := do
  let (lex, rest) ←
    if r.take 2 == [q, q] then scanLongStr q (r.length + 1) (r.drop 2)
    else scanShortStr q (r.length + 1) r
  match rest with
  | '@' :: rt =>
    match scanLangtag rt with
    | some (t, rt') => some (.langStr (String.ofList lex) (String.ofList t), rt')
    | none => some (.str (String.ofList lex), rest)
  | _ => some (.str (String.ofList lex), rest)

/-! ## IRIREF [18t], REGEXP [72], CODE [67], REPEAT_RANGE [68] -/

/-- The characters forbidden unescaped in an IRIREF: `[^#x00-#x20<>\"{}|^`\\]`. -/
def iriForbidden (c : Char) : Bool :=
  c.toNat ≤ 0x20 || c == '<' || c == '>' || c == '"' || c == '{' || c == '}' || c == '|' ||
  c == '^' || c == '`' || c == '\\'

/-- [18t] after `<`: `([^...] | UCHAR)* ">"`; returns the unescaped IRI string. -/
def scanIriref : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: r =>
    if c == '>' then some ([], r)
    else if c == '\\' then do
      let (ch, r') ← scanUchar r
      let (a, b) ← scanIriref f r'
      some (ch :: a, b)
    else if iriForbidden c then none
    else do
      let (a, b) ← scanIriref f r
      some (c :: a, b)

/-- The characters allowed after a backslash in [72] REGEXP:
    `[nrt\\|.?*+(){}$-\[\]^/]` (Observation 34 on the `$-\[`). -/
def regexpEscChars : List Char :=
  ['n', 'r', 't', '\\', '|', '.', '?', '*', '+', '(', ')', '{', '}', '$', '-', '[', ']', '^', '/']

/-- [72] REGEXP after the opening `/`: `([^/\\\n\r] | '\\' [..] | UCHAR)+ '/'`.  Unescapes
    `\/` and UCHAR; other escapes stay verbatim.  This follows the rule ("by unescaping
    matches of '\\' '/' ... as well as the numeric escape sequences matched by UCHAR") and
    String Facets example 3; the illustration under the rule keeps `\U0001D4B8` verbatim
    (Observation 53). -/
def scanRegexp : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '/' :: r => some ([], r)
  | f + 1, '\\' :: e :: r =>
    if e == 'u' || e == 'U' then do
      let (ch, r') ← scanUchar (e :: r)
      let (a, b) ← scanRegexp f r'
      some (ch :: a, b)
    else if e == '/' then do
      let (a, b) ← scanRegexp f r
      some ('/' :: a, b)
    else if regexpEscChars.contains e then do
      let (a, b) ← scanRegexp f r
      some ('\\' :: e :: a, b)
    else none
  | _ + 1, ['\\'] => none
  | f + 1, c :: r =>
    if c == '\n' || c == '\r' then none
    else do
      let (a, b) ← scanRegexp f r
      some (c :: a, b)

/-- [67] CODE after `{`: `([^%\\] | "\\" [%\\] | UCHAR)* "%" "}"`; returns the unescaped
    content (Observation 35 on which escapes are unescaped). -/
def scanCode : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '%' :: '}' :: r => some ([], r)
  | _ + 1, '%' :: _ => none
  | f + 1, '\\' :: e :: r =>
    if e == '%' || e == '\\' then do
      let (a, b) ← scanCode f r
      some (e :: a, b)
    else do
      let (ch, r') ← scanUchar (e :: r)
      let (a, b) ← scanCode f r'
      some (ch :: a, b)
  | _ + 1, ['\\'] => none
  | f + 1, c :: r => do
    let (a, b) ← scanCode f r
    some (c :: a, b)

/-- A natural number `[+-]? [0-9]+` restricted to non-negative values (REPEAT_RANGE
    "non-negative integers"). -/
def scanNat (cs : Cs) : Option (Nat × Cs) :=
  let r :=
    match cs with
    | '+' :: r' => r'
    | _ => cs
  let ds := r.takeWhile Char.isDigit
  if ds.isEmpty then none
  else some (ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) 0, r.drop ds.length)

/-- [68] REPEAT_RANGE after `{`: `INTEGER ( "," (INTEGER | "*")? )? "}"`. -/
def scanRepeat (cs : Cs) : Option (Tok × Cs) := do
  let (lo, r) ← scanNat cs
  match r with
  | '}' :: r' => some (.repeatRange lo .same, r')
  | ',' :: '}' :: r' => some (.repeatRange lo .unbounded, r')
  | ',' :: '*' :: '}' :: r' => some (.repeatRange lo .unbounded, r')
  | ',' :: r' => do
    let (hi, r'') ← scanNat r'
    match r'' with
    | '}' :: r3 => some (.repeatRange lo (.upto hi), r3)
    | _ => none
  | _ => none

/-- The single-character punctuation of the grammar. -/
def singlePunct : List Char :=
  ['~', '-', '.', '(', ')', '}', '[', ']', ';', '|', '*', '+', '?', '^', '$', '&', '%', '=', '{']

/-! ## The tokenizer -/

/-- One token at `cs` (white space and comments already skipped, `cs` nonempty). -/
def lexOne (cs : Cs) : Option (Tok × Cs) :=
  match cs with
  | [] => none
  | '<' :: r => do
    let (a, b) ← scanIriref (r.length + 1) r
    some (.iriref (String.ofList a), b)
  | '"' :: r => scanString '"' r
  | '\'' :: r => scanString '\'' r
  | '_' :: ':' :: r => do
    let (a, b) ← scanBlank r
    some (.blank (String.ofList a), b)
  | '@' :: r => scanAt r
  | '{' :: r =>
    match scanCode (r.length + 1) r with
    | some (a, b) => some (.code (String.ofList a), b)
    | none =>
      match scanRepeat r with
      | some x => some x
      | none => some (.punct "{", r)
  | '/' :: '/' :: r => some (.punct "//", r)
  | '/' :: r => do
    let (a, b) ← scanRegexp (r.length + 1) r
    if a.isEmpty then none
    else
      let fl := b.takeWhile (fun x => x == 's' || x == 'm' || x == 'i' || x == 'x')
      some (.regexp (String.ofList a) (String.ofList fl), b.drop fl.length)
  | '^' :: '^' :: r => some (.punct "^^", r)
  | c :: r =>
    if c.isDigit || c == '+' || c == '-' || c == '.' then
      match scanNumber cs with
      | some x => some x
      | none => if singlePunct.contains c then some (.punct (String.singleton c), r) else none
    else if isPN_CHARS_BASE c || c == ':' then scanName cs
    else if singlePunct.contains c then some (.punct (String.singleton c), r)
    else none

/-- Tokenize with fuel (each step consumes at least one code point). -/
def lexAux : Nat → Cs → Option (List Tok)
  | 0, cs => if cs.isEmpty then some [] else none
  | f + 1, cs => do
    let cs' ← skipWs (cs.length + 1) cs
    match cs' with
    | [] => some []
    | _ => do
      let (t, r) ← lexOne cs'
      let ts ← lexAux f r
      some (t :: ts)

/-- Sec. 6: tokenize a ShExC document. -/
def lex (s : String) : Option (List Tok) :=
  let cs := s.toList
  lexAux (cs.length + 1) cs

/-! ## RFC 3986 Sec. 5.2 reference resolution (delegated by [18t] IRIREF) -/

/-- The five components of a URI reference (RFC 3986 Sec. 3). -/
structure UriParts where
  scheme : Option Cs := none
  authority : Option Cs := none
  path : Cs := []
  query : Option Cs := none
  fragment : Option Cs := none

/-- RFC 3986 Appendix B decomposition, with the scheme grammar
    `ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`. -/
def uriSplit (cs : Cs) : UriParts :=
  let (scheme, r0) : Option Cs × Cs :=
    match cs with
    | c :: r =>
      if isAlpha c then
        let sc := r.takeWhile (fun x => isAlnum x || x == '+' || x == '-' || x == '.')
        match r.drop sc.length with
        | ':' :: r' => (some (c :: sc), r')
        | _ => (none, cs)
      else (none, cs)
    | [] => (none, cs)
  let (authority, r1) : Option Cs × Cs :=
    match r0 with
    | '/' :: '/' :: r =>
      let a := r.takeWhile (fun x => x != '/' && x != '?' && x != '#')
      (some a, r.drop a.length)
    | _ => (none, r0)
  let p := r1.takeWhile (fun x => x != '?' && x != '#')
  let r2 := r1.drop p.length
  let (query, r3) : Option Cs × Cs :=
    match r2 with
    | '?' :: r =>
      let q := r.takeWhile (fun x => x != '#')
      (some q, r.drop q.length)
    | _ => (none, r2)
  let fragment : Option Cs :=
    match r3 with
    | '#' :: r => some r
    | _ => none
  { scheme := scheme, authority := authority, path := p, query := query, fragment := fragment }

/-- RFC 3986 Sec. 5.2.4 remove_dot_segments, on the list of path segments; the input is
    processed segment by segment (`out` is the reversed output). -/
def removeDots : Nat → List Cs → List Cs → List Cs
  | 0, _, out => out.reverse
  | _ + 1, [], out => out.reverse
  | f + 1, seg :: rest, out =>
    if seg == ['.'] then
      -- "." as the last segment leaves a trailing slash
      if rest.isEmpty then removeDots f [] ([] :: out) else removeDots f rest out
    else if seg == ['.', '.'] then
      let out' := match out with | _ :: o => o | [] => []
      if rest.isEmpty then removeDots f [] ([] :: out') else removeDots f rest out'
    else removeDots f rest (seg :: out)

/-- Split on `/` (kept as the separator between consecutive segments). -/
def splitSlash : Nat → Cs → List Cs
  | 0, cs => [cs]
  | f + 1, cs =>
    match cs.findIdx? (· == '/') with
    | none => [cs]
    | some i => cs.take i :: splitSlash f (cs.drop (i + 1))

def joinSlash : List Cs → Cs
  | [] => []
  | [s] => s
  | s :: rest => s ++ '/' :: joinSlash rest

/-- RFC 3986 Sec. 5.2.4. -/
def removeDotSegments (p : Cs) : Cs :=
  let isAbs := p.head? == some '/'
  let segs := splitSlash (p.length + 1) (if isAbs then p.drop 1 else p)
  let out := removeDots (segs.length + 1) segs []
  (if isAbs then ['/'] else []) ++ joinSlash out

/-- RFC 3986 Sec. 5.2.3 merge. -/
def mergePaths (base : UriParts) (refPath : Cs) : Cs :=
  if base.authority.isSome && base.path.isEmpty then '/' :: refPath
  else
    match base.path.reverse.dropWhile (· != '/') with
    | [] => refPath
    | rev => rev.reverse ++ refPath

/-- RFC 3986 Sec. 5.3 component recomposition. -/
def uriJoin (u : UriParts) : Cs :=
  (match u.scheme with | some s => s ++ [':'] | none => []) ++
  (match u.authority with | some a => '/' :: '/' :: a | none => []) ++
  u.path ++
  (match u.query with | some q => '?' :: q | none => []) ++
  (match u.fragment with | some f => '#' :: f | none => [])

/-- RFC 3986 Sec. 5.2.2 (strict): resolve the reference `ref` against the base IRI. -/
def resolveIRI (base ref : String) : String :=
  let b := uriSplit base.toList
  let r := uriSplit ref.toList
  let t : UriParts :=
    if r.scheme.isSome then
      { r with path := removeDotSegments r.path }
    else if r.authority.isSome then
      { scheme := b.scheme, authority := r.authority, path := removeDotSegments r.path,
        query := r.query, fragment := r.fragment }
    else if r.path.isEmpty then
      { scheme := b.scheme, authority := b.authority, path := b.path,
        query := if r.query.isSome then r.query else b.query, fragment := r.fragment }
    else if r.path.head? == some '/' then
      { scheme := b.scheme, authority := b.authority, path := removeDotSegments r.path,
        query := r.query, fragment := r.fragment }
    else
      { scheme := b.scheme, authority := b.authority,
        path := removeDotSegments (mergePaths b r.path), query := r.query,
        fragment := r.fragment }
  String.ofList (uriJoin t)

end ShExC

end Owl2Verify.SemWeb.Full.Shex
