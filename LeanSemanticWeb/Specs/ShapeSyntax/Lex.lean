/-!
  LeanSemanticWeb.Specs.ShapeSyntax.Lex

  Shared ground for the two compact languages translated in `ShapeSyntax`:

  * a local RDF term / triple / graph model (no other `LeanSemanticWeb` module is imported), with
    graph isomorphism given by an explicit blank-node mapping (`IsoUnder`, `Iso`);
  * the terminal productions both grammars take from Turtle 1.1 and SPARQL 1.1 (IRIREF,
    PN_CHARS_BASE ... PN_LOCAL, BLANK_NODE_LABEL, LANGTAG, INTEGER, DECIMAL, DOUBLE,
    EXPONENT, the four string literals, UCHAR, ECHAR, PASSED TOKENS / PASS and COMMENT) as
    scanners on lists of code points.

  ShapeMap Structure and Language (Draft CG Report 13 July 2017), Sec. 6 "Terminals", and the
  SHACL Compact Syntax (CG draft 9 January 2018), "Grammar and Production Rules", state the same
  terminals in two notations (W3C EBNF and ANTLR).  The only difference that matters is
  PN_CHARS_BASE: the ShapeMap grammar has the range [#10000-#EFFFF], the ANTLR grammar has not
  (ANTLR `\u` escapes stop at U+FFFF); the scanners take that as a flag (`astral`).

  Modelling notes
  * Every loop is structural recursion on a fuel argument; callers pass the input length plus
    one, which suffices because every step consumes at least one code point.
  * A scanner returns `none` when its terminal does not match.
-/

namespace LeanSemanticWeb.Specs.ShapeSyntax

abbrev Cs := List Char

/-! ## RDF terms, triples, graphs (RDF 1.1 Concepts, as used by both documents) -/

/-- RDF terms.  `bnode` is a blank node with a label (from a document or from a hand-written
    expected graph); `gen n` is the n-th fresh blank node made by a translator ("a new blank
    node").  A literal is lexical form, datatype IRI, and language tag (for
    `rdf:langString`). -/
inductive Term where
  | iri (s : String)
  | bnode (s : String)
  | gen (n : Nat)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr, Inhabited

namespace Term
def isBlank : Term → Bool
  | bnode _ => true
  | gen _ => true
  | _ => false
def isIri : Term → Bool
  | iri _ => true
  | _ => false
def isLit : Term → Bool
  | lit .. => true
  | _ => false
end Term

/-- An RDF triple (subject, predicate, object). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr, Inhabited

/-- "Graph: a set of Triples" (ShapeMap 1); a list read as a set. -/
abbrev Graph := List Triple

def xsd (local_ : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ local_
def rdfNs (local_ : String) : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ local_
def rdfsNs (local_ : String) : String := "http://www.w3.org/2000/01/rdf-schema#" ++ local_
def shNs (local_ : String) : String := "http://www.w3.org/ns/shacl#" ++ local_
def owlNs (local_ : String) : String := "http://www.w3.org/2002/07/owl#" ++ local_

/-- Simple literal (`xsd:string`). -/
def strLit (s : String) : Term := .lit s (xsd "string") none

/-! ## Graph isomorphism (RDF 1.1 Concepts 3.6), by an explicit blank-node mapping -/

def mapTriple (φ : Term → Term) (t : Triple) : Triple := ⟨φ t.s, φ t.p, φ t.o⟩

def Graph.blanks (g : Graph) : List Term :=
  g.foldr (fun t acc => [t.s, t.p, t.o].filter Term.isBlank ++ acc) []

def Graph.terms (g : Graph) : List Term :=
  g.foldr (fun t acc => t.s :: t.p :: t.o :: acc) []

/-- `φ` is a blank-node bijection from `g1` onto `g2`: it maps blank nodes to blank nodes,
    leaves every other term unchanged, is injective on the blank nodes of `g1`, and maps the
    set `g1` onto the set `g2`.  (RDF 1.1 Concepts 3.6: "a bijection M between the sets of
    nodes ... such that M maps blank nodes to blank nodes, M(lit)=lit ..., M(iri)=iri ...,
    and the triple (s, p, o) is in G if and only if (M(s), p, M(o)) is in G'".) -/
def IsoUnder (φ : Term → Term) (g1 g2 : Graph) : Prop :=
  (∀ t ∈ g1.terms, (t.isBlank = true → (φ t).isBlank = true) ∧
      (t.isBlank = false → φ t = t)) ∧
  (∀ a ∈ g1.blanks, ∀ b ∈ g1.blanks, φ a = φ b → a = b) ∧
  (∀ t ∈ g1, mapTriple φ t ∈ g2) ∧
  (∀ t ∈ g2, ∃ u ∈ g1, mapTriple φ u = t)

instance (φ : Term → Term) (g1 g2 : Graph) : Decidable (IsoUnder φ g1 g2) := by
  unfold IsoUnder; exact inferInstance

/-- Graph isomorphism. -/
def Iso (g1 g2 : Graph) : Prop := ∃ φ, IsoUnder φ g1 g2

/-- A mapping given by a finite table on fresh blank nodes; identity elsewhere.  Used as a
    witness for `Iso` in the example checks. -/
def tableMap (tbl : List (Nat × String)) : Term → Term
  | .gen n => match tbl.lookup n with
    | some s => .bnode s
    | none => .gen n
  | t => t

/-! ## Character classes (Turtle [163s]-[173s] / SPARQL [164s]-[173s]) -/

def inR (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

def isDigit (c : Char) : Bool := inR c 48 57
def isAlpha (c : Char) : Bool := inR c 65 90 || inR c 97 122
def isAlnum (c : Char) : Bool := isAlpha c || isDigit c
def isHex (c : Char) : Bool := isDigit c || inR c 65 70 || inR c 97 102

/-- [164s] PN_CHARS_BASE.  `astral` adds the range [#10000-#EFFFF] (present in the ShapeMap
    grammar, absent from the ANTLR grammar of the SHACL Compact Syntax). -/
def isPnCharsBase (astral : Bool) (c : Char) : Bool :=
  isAlpha c || inR c 0xC0 0xD6 || inR c 0xD8 0xF6 || inR c 0xF8 0x2FF ||
  inR c 0x370 0x37D || inR c 0x37F 0x1FFF || inR c 0x200C 0x200D ||
  inR c 0x2070 0x218F || inR c 0x2C00 0x2FEF || inR c 0x3001 0xD7FF ||
  inR c 0xF900 0xFDCF || inR c 0xFDF0 0xFFFD || (astral && inR c 0x10000 0xEFFFF)

/-- [165s] PN_CHARS_U. -/
def isPnCharsU (astral : Bool) (c : Char) : Bool := isPnCharsBase astral c || c == '_'

/-- [167s] PN_CHARS. -/
def isPnChars (astral : Bool) (c : Char) : Bool :=
  isPnCharsU astral c || c == '-' || isDigit c || c.toNat == 0xB7 ||
  inR c 0x300 0x36F || inR c 0x203F 0x2040

/-- [98] / ANTLR `PASS`: `[ \t\r\n]`. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - 48
  else if inR c 65 70 then c.toNat - 55
  else c.toNat - 87

def hexNum (cs : Cs) : Nat := cs.foldl (fun acc c => acc * 16 + hexVal c) 0

def validScalar (n : Nat) : Bool := n < 0xD800 || (0xE000 ≤ n && n < 0x110000)

/-- [26t] UCHAR, after its backslash: `u` HEX×4 or `U` HEX×8; returns the code point.  A
    surrogate or out-of-range value is rejected (it is not a character). -/
def scanUchar : Cs → Option (Char × Cs)
  | 'u' :: a :: b :: c :: d :: r =>
    if [a, b, c, d].all isHex then
      let n := hexNum [a, b, c, d]
      if validScalar n then some (Char.ofNat n, r) else none
    else none
  | 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    if [a, b, c, d, e, f, g, h].all isHex then
      let n := hexNum [a, b, c, d, e, f, g, h]
      if validScalar n then some (Char.ofNat n, r) else none
    else none
  | _ => none

/-- [160s] ECHAR, after its backslash: `[tbnrf\\"']`. -/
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

/-! ## PASSED TOKENS (ShapeMap) / PASS and COMMENT (ANTLR): whitespace and `#` comments -/

def skipToEol : Cs → Cs
  | [] => []
  | c :: r => if c == '\n' || c == '\r' then c :: r else skipToEol r

/-- Skip `[ \t\r\n]+ | "#" [^\r\n]*` repeatedly. -/
def skipWs : Nat → Cs → Cs
  | 0, cs => cs
  | n + 1, c :: r =>
    if isWs c then skipWs n r
    else if c == '#' then skipWs n (skipToEol r)
    else c :: r
  | _ + 1, [] => []

/-! ## [18t] IRIREF -/

/-- Characters excluded from IRIREF: `#x00-#x20 < > " { } | ^ \` \\`. -/
def iriForbidden (c : Char) : Bool :=
  c.toNat ≤ 0x20 || c == '<' || c == '>' || c == '"' || c == '{' || c == '}' || c == '|' ||
  c == '^' || c == '`' || c == '\\'

/-- IRIREF after `<`: the characters up to `>`, UCHARs unescaped.  `forbidEq` also excludes
    `=`, as the ANTLR rule of the SHACL Compact Syntax does
    (`~[\u0000-\u0020=<>\"{}|^`\\]`). -/
def scanIriBody (forbidEq : Bool) : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c == '>' then some ([], r)
    else if c == '\\' then do
      let (u, r') ← scanUchar r
      let (b, r'') ← scanIriBody forbidEq n r'
      some (u :: b, r'')
    else if iriForbidden c || (forbidEq && c == '=') then none
    else do
      let (b, r') ← scanIriBody forbidEq n r
      some (c :: b, r')

/-! ## Prefixed names and blank node labels -/

/-- Greedy scan of `(PN_CHARS | '.')*`. -/
def spanPnDot (astral : Bool) : Cs → Cs × Cs
  | [] => ([], [])
  | c :: r =>
    if isPnChars astral c || c == '.' then
      let (a, b) := spanPnDot astral r
      (c :: a, b)
    else ([], c :: r)

/-- Move trailing `.` characters of a scanned run back to the input (the productions end with
    a PN_CHARS, never with `.`). -/
def trimDots (run rest : Cs) : Cs × Cs :=
  let rev := run.reverse
  let dots := rev.takeWhile (· == '.')
  ((rev.dropWhile (· == '.')).reverse, dots ++ rest)

/-- [168s] PN_PREFIX: `PN_CHARS_BASE ((PN_CHARS | ".")* PN_CHARS)?`. -/
def scanPnPrefix (astral : Bool) : Cs → Option (Cs × Cs)
  | c :: r =>
    if isPnCharsBase astral c then
      let (run, rest) := spanPnDot astral r
      let (run', rest') := trimDots run rest
      some (c :: run', rest')
    else none
  | [] => none

/-- [170s] PLX = PERCENT | PN_LOCAL_ESC.  PERCENT is kept as written; PN_LOCAL_ESC is
    unescaped (Turtle 6.3 / SPARQL 19.8: "\\" followed by the character). -/
def scanPlx : Cs → Option (Cs × Cs)
  | '%' :: a :: b :: r => if isHex a && isHex b then some (['%', a, b], r) else none
  | '\\' :: c :: r =>
    if "_~.-!$&'()*+,;=/?#@%".toList.contains c then some ([c], r) else none
  | _ => none

/-- Rest of PN_LOCAL: `(PN_CHARS | "." | ":" | PLX)*`, greedy, with PLX unescaped; also returns
    how many raw characters were consumed by each piece so that trailing dots can be undone. -/
def scanLocalRest (astral : Bool) : Nat → Cs → Cs × Cs
  | 0, cs => ([], cs)
  | _ + 1, [] => ([], [])
  | n + 1, c :: r =>
    if isPnChars astral c || c == '.' || c == ':' then
      let (a, b) := scanLocalRest astral n r
      (c :: a, b)
    else match scanPlx (c :: r) with
      | some (p, r') =>
        let (a, b) := scanLocalRest astral n r'
        (p ++ a, b)
      | none => ([], c :: r)

/-- [169s] PN_LOCAL: `(PN_CHARS_U | ":" | [0-9] | PLX) ((PN_CHARS | "." | ":" | PLX)*
    (PN_CHARS | ":" | PLX))?`. -/
def scanPnLocal (astral : Bool) (cs : Cs) : Option (Cs × Cs) :=
  match cs with
  | [] => none
  | c :: r =>
    let first : Option (Cs × Cs) :=
      if isPnCharsU astral c || c == ':' || isDigit c then some ([c], r) else scanPlx (c :: r)
    match first with
    | none => none
    | some (f, r1) =>
      let (run, rest) := scanLocalRest astral (r1.length + 1) r1
      let (run', rest') := trimDots run rest
      some (f ++ run', rest')

/-- [142s] BLANK_NODE_LABEL after `_:`: `(PN_CHARS_U | [0-9]) ((PN_CHARS | ".")* PN_CHARS)?`. -/
def scanBlankLabel (astral : Bool) : Cs → Option (Cs × Cs)
  | c :: r =>
    if isPnCharsU astral c || isDigit c then
      let (run, rest) := spanPnDot astral r
      let (run', rest') := trimDots run rest
      some (c :: run', rest')
    else none
  | [] => none

/-! ## [145s] LANGTAG -/

def spanAlnum : Cs → Cs × Cs
  | [] => ([], [])
  | c :: r => if isAlnum c then let (a, b) := spanAlnum r; (c :: a, b) else ([], c :: r)

def spanAlpha : Cs → Cs × Cs
  | [] => ([], [])
  | c :: r => if isAlpha c then let (a, b) := spanAlpha r; (c :: a, b) else ([], c :: r)

def scanSubtags : Nat → Cs → Cs × Cs
  | 0, cs => ([], cs)
  | n + 1, '-' :: r =>
    let (a, b) := spanAlnum r
    if a.isEmpty then ([], '-' :: r)
    else let (x, y) := scanSubtags n b; ('-' :: a ++ x, y)
  | _ + 1, cs => ([], cs)

/-- [145s] LANGTAG after `@`: `[a-zA-Z]+ ("-" [a-zA-Z0-9]+)*`; returns the tag. -/
def scanLangtag (cs : Cs) : Option (Cs × Cs) :=
  let (a, b) := spanAlpha cs
  if a.isEmpty then none
  else let (x, y) := scanSubtags (b.length + 1) b; some (a ++ x, y)

/-! ## [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE, [155s] EXPONENT -/

inductive NumKind where
  | integer | decimal | double
  deriving DecidableEq, Repr

def spanDigits : Cs → Cs × Cs
  | [] => ([], [])
  | c :: r => if isDigit c then let (a, b) := spanDigits r; (c :: a, b) else ([], c :: r)

/-- [155s] EXPONENT: `[eE] [+-]? [0-9]+`. -/
def scanExponent : Cs → Option (Cs × Cs)
  | e :: r =>
    if e == 'e' || e == 'E' then
      let (sgn, r1) : Cs × Cs := match r with
        | '+' :: r' => (['+'], r')
        | '-' :: r' => (['-'], r')
        | _ => ([], r)
      let (d, r2) := spanDigits r1
      if d.isEmpty then none else some (e :: sgn ++ d, r2)
    else none
  | [] => none

/-- The longest of INTEGER, DECIMAL, DOUBLE at the start of the input; returns the kind and the
    lexical form as written. -/
def scanNumber (cs : Cs) : Option (NumKind × Cs × Cs) :=
  let (sgn, r0) : Cs × Cs := match cs with
    | '+' :: r => (['+'], r)
    | '-' :: r => (['-'], r)
    | _ => ([], cs)
  let (d1, r1) := spanDigits r0
  match r1 with
  | '.' :: r2 =>
    let (d2, r3) := spanDigits r2
    match scanExponent r3 with
    | some (e, r4) =>
      if d1.isEmpty && d2.isEmpty then none
      else some (.double, sgn ++ d1 ++ '.' :: d2 ++ e, r4)
    | none =>
      if !d2.isEmpty then some (.decimal, sgn ++ d1 ++ '.' :: d2, r3)
      else if !d1.isEmpty then some (.integer, sgn ++ d1, '.' :: r2)
      else none
  | _ =>
    if d1.isEmpty then none
    else match scanExponent r1 with
      | some (e, r4) => some (.double, sgn ++ d1 ++ e, r4)
      | none => some (.integer, sgn ++ d1, r1)

/-- Turtle 7.2 numeric literal datatypes. -/
def NumKind.dt : NumKind → String
  | .integer => xsd "integer"
  | .decimal => xsd "decimal"
  | .double => xsd "double"

/-! ## [156s]-[159s] string literals -/

/-- STRING_LITERAL1 / STRING_LITERAL2 body after the opening quote `q`:
    `([^q\\\n\r] | ECHAR | UCHAR)* q`; returns the unescaped lexical form. -/
def scanShortStr (q : Char) : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c == q then some ([], r)
    else if c == '\n' || c == '\r' then none
    else if c == '\\' then
      match scanEchar r with
      | some (e, r') => do let (a, b) ← scanShortStr q n r'; some (e :: a, b)
      | none => do
        let (u, r') ← scanUchar r
        let (a, b) ← scanShortStr q n r'
        some (u :: a, b)
    else do let (a, b) ← scanShortStr q n r; some (c :: a, b)

/-- STRING_LITERAL_LONG1 / _LONG2 body after the opening `qqq`:
    `(("q" | "qq")? ([^q\\] | ECHAR | UCHAR))* qqq`.  The first `qqq` ends the literal: a run of
    three quotes cannot occur inside the body, since each repetition ends with a non-quote. -/
def scanLongStr (q : Char) : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if (match r with | b :: d :: _ => c == q && b == q && d == q | _ => false) then
      some ([], r.drop 2)
    else if c == '\\' then
      match scanEchar r with
      | some (e, r') => do let (a, b) ← scanLongStr q n r'; some (e :: a, b)
      | none => do
        let (u, r') ← scanUchar r
        let (a, b) ← scanLongStr q n r'
        some (u :: a, b)
    else do let (a, b) ← scanLongStr q n r; some (c :: a, b)

/-- Any of the four string terminals, starting at its opening quote; returns the lexical form. -/
def scanString (cs : Cs) : Option (Cs × Cs) :=
  match cs with
  | '\'' :: '\'' :: '\'' :: r => scanLongStr '\'' (r.length + 1) r
  | '"' :: '"' :: '"' :: r => scanLongStr '"' (r.length + 1) r
  | '\'' :: r => scanShortStr '\'' (r.length + 1) r
  | '"' :: r => scanShortStr '"' (r.length + 1) r
  | _ => none

/-! ## Checks -/

example : scanNumber "0..1".toList = some (.integer, "0".toList, "..1".toList) := by decide
example : scanNumber "-1.5e3 x".toList = some (.double, "-1.5e3".toList, " x".toList) := by decide
example : scanNumber ".5".toList = some (.decimal, ".5".toList, []) := by decide
example : scanNumber "5.".toList = some (.integer, "5".toList, ".".toList) := by decide
example : scanString "'''a''b'''x".toList = some ("a''b".toList, "x".toList) := by decide
example : scanString "\"a\\tb\" ".toList = some (['a', '\t', 'b'], " ".toList) := by decide
example : scanLangtag "en-fr@<".toList = some ("en-fr".toList, "@<".toList) := by decide
example : scanPnLocal false "Person .".toList = some ("Person".toList, " .".toList) := by decide
example : scanPnLocal false "a.b.".toList = some ("a.b".toList, ".".toList) := by decide

end LeanSemanticWeb.Specs.ShapeSyntax
