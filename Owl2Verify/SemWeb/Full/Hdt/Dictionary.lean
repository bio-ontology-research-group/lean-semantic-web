import Owl2Verify.SemWeb.Full.Hdt.Control

/-!
  Owl2Verify.SemWeb.Full.Hdt.Dictionary

  HDT (W3C Member Submission, 30 March 2011), Section 3.3 (Dictionary).

  * 3.3.1 Dictionary encoding: RDF terms, their N3-like text form (`render`), the parser
    (`parseEntry`) with angle-bracket URIs (whitespace ignored, relative URIs resolved against a
    base, prefixes), blank nodes `_:`, quoted and long-quoted literals, bare numbers and
    booleans, the predefined prefixes `a`, `=`, `=>`, `<=`, and the string escapes (`unescape`).
  * 3.3.2 Dictionary codification by default (`hdt#dictionaryPlain`): the four subsets SO, S, O,
    P with their ID ranges (`Layout`, `Layout.WF`, `Layout.subjectId`, ...), the physical
    dictionary with the reserved `\2` separator after each string and each vocabulary
    (`Layout.serialise`, `parseDictionary`), the user defined properties (`DictConfig`), and
    chunks reassembled by `$dictionarySequence`.

  Parameters: IRI resolution against the base (`DictConfig.resolve`), the character encoding
  of the text (`$dictionaryEncoding`; the model stays at the level of characters), the meaning
  of a `$dictionaryOrder` value (`orderOf`).
-/

namespace Owl2Verify.SemWeb.Full.Hdt

/-! ## RDF terms (local model) -/

/-- The tag of a literal: none, a language tag (used by Example 3, `"Label1"@en`), or a
datatype IRI. -/
inductive LitTag where
  | plain
  | lang (tag : String)
  | datatype (iri : String)
  deriving DecidableEq, Repr

/-- 3.3.1: "The distinction between URIs, literals and blanks". -/
inductive Term where
  | iri (s : String)
  | blank (id : String)
  | literal (lex : String) (tag : LitTag)
  deriving DecidableEq, Repr

/-- An RDF triple of terms. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, as a list read as a set. -/
abbrev Graph := List Triple

/-! ## 3.3.1 Dictionary encoding: vocabulary -/

def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def owlSameAs : String := "http://www.w3.org/2002/07/owl#sameAs"
def logImplies : String := "http://www.w3.org/2000/10/swap/log#implies"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def xsdInteger : String := xsdNS ++ "integer"
def xsdDecimal : String := xsdNS ++ "decimal"
def xsdDouble : String := xsdNS ++ "double"
def xsdBoolean : String := xsdNS ++ "boolean"

/-- 3.3.1 "Predefined prefixes" table: `a`, `=`, `=>`, `<=`. The Boolean says "but in the
inverse direction" (only for `<=`). -/
def predefinedPrefix : List Char → Option (String × Bool)
  | ['a'] => some (rdfType, false)
  | ['='] => some (owlSameAs, false)
  | ['=', '>'] => some (logImplies, false)
  | ['<', '='] => some (logImplies, true)
  | _ => none

/-! ## 3.3.1 String escapes -/

/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Value of a list of hexadecimal digits. -/
def hexValue (l : List Char) : Option Nat :=
  l.foldl (fun acc c => do let a ← acc; let d ← hexVal c; pure (16 * a + d)) (some 0)

/-- 3.3.1 "String escaping sequences" table, as a decoder: `\newline` ignored, `\\`, `\'`,
`\"`, `\n`, `\r`, `\t`, `\uhhhh` (BMP), `\U00hhhhhh` (planes 1-16). A backslash followed by
anything else is an error. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | '\\' :: '\n' :: rest => unescape rest
  | '\\' :: '\\' :: rest => ('\\' :: ·) <$> unescape rest
  | '\\' :: '\'' :: rest => ('\'' :: ·) <$> unescape rest
  | '\\' :: '"' :: rest => ('"' :: ·) <$> unescape rest
  | '\\' :: 'n' :: rest => ('\n' :: ·) <$> unescape rest
  | '\\' :: 'r' :: rest => ('\r' :: ·) <$> unescape rest
  | '\\' :: 't' :: rest => ('\t' :: ·) <$> unescape rest
  | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
      match hexValue [h1, h2, h3, h4] with
      | some v => if v < 0xD800 ∨ (0xDFFF < v ∧ v ≤ 0xFFFF)
                  then (Char.ofNat v :: ·) <$> unescape rest else none
      | none => none
  | '\\' :: 'U' :: '0' :: '0' :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: rest =>
      match hexValue [h1, h2, h3, h4, h5, h6] with
      | some v => if 0x10000 ≤ v ∧ v ≤ 0x10FFFF
                  then (Char.ofNat v :: ·) <$> unescape rest else none
      | none => none
  | '\\' :: _ => none
  | c :: rest => (c :: ·) <$> unescape rest

/-- The escaping used by the encoder in the short quoted form: backslash, double quote and the
three control characters of the table. -/
def escapeChar (c : Char) : List Char :=
  if c = '\\' then ['\\', '\\']
  else if c = '"' then ['\\', '"']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else [c]

def escape (l : List Char) : List Char := l.flatMap escapeChar

private theorem unescape_plain (c : Char) (rest : List Char) (h : c ≠ '\\') :
    unescape (c :: rest) = (c :: ·) <$> unescape rest := by
  conv => lhs; unfold unescape
  split <;> simp_all

private theorem unescape_escapeChar (c : Char) (rest : List Char) :
    unescape (escapeChar c ++ rest) = (c :: ·) <$> unescape rest := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; simp [unescape]
  by_cases h2 : c = '"'
  · subst h2; simp [unescape]
  by_cases h3 : c = '\n'
  · subst h3; simp [unescape]
  by_cases h4 : c = '\r'
  · subst h4; simp [unescape]
  by_cases h5 : c = '\t'
  · subst h5; simp [unescape]
  simp only [h1, h2, h3, h4, h5, ite_false, List.singleton_append]
  exact unescape_plain c rest h1

/-- Escaping is undone by `unescape`. -/
theorem unescape_escape (l : List Char) : unescape (escape l) = some l := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [escape, List.flatMap_cons] at ih ⊢
    rw [unescape_escapeChar, ih]; rfl

/-! ## 3.3.1 Bare numbers and booleans (lexical forms of N3 / Turtle) -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def dropSign : List Char → List Char
  | '+' :: r => r
  | '-' :: r => r
  | r => r

/-- `[0-9]+` -/
def allDigits1 (l : List Char) : Bool := !l.isEmpty && l.all isDigit

/-- xsd:integer bare form `[+-]?[0-9]+`. -/
def isIntegerLex (l : List Char) : Bool := allDigits1 (dropSign l)

/-- xsd:decimal bare form `[+-]?[0-9]*.[0-9]+`. -/
def isDecimalLex (l : List Char) : Bool :=
  let r := dropSign l
  let a := r.takeWhile isDigit
  match r.drop a.length with
  | '.' :: b => allDigits1 b
  | _ => false

/-- Split off an exponent `[eE][+-]?[0-9]+` at the end. -/
def splitExp (l : List Char) : Option (List Char) :=
  let m := l.takeWhile (fun c => c ≠ 'e' && c ≠ 'E')
  match l.drop m.length with
  | _ :: e => if isIntegerLex e then some m else none
  | [] => none

/-- xsd:double bare form: mantissa `[0-9]+.[0-9]* | .[0-9]+ | [0-9]+` and an exponent. -/
def isDoubleLex (l : List Char) : Bool :=
  match splitExp (dropSign l) with
  | none => false
  | some m =>
    let a := m.takeWhile isDigit
    match m.drop a.length with
    | [] => !a.isEmpty
    | '.' :: b => (!a.isEmpty || !b.isEmpty) && b.all isDigit
    | _ => false

/-- xsd:boolean bare form. -/
def isBooleanLex (l : List Char) : Bool := l == "true".toList || l == "false".toList

/-- 3.3.1: "Literals represented numbers or booleans can be written directly corresponding to
the right XML Schema Datatype: xsd:integer, xsd:double, xsd:decimal or xsd:boolean." -/
def bareDatatype (l : List Char) : Option String :=
  if isIntegerLex l then some xsdInteger
  else if isDecimalLex l then some xsdDecimal
  else if isDoubleLex l then some xsdDouble
  else if isBooleanLex l then some xsdBoolean
  else none

/-! ## 3.3.1 Rendering terms -/

/-- 3.3.1: "URIs are delimited by angle brackets '<' and '>'". -/
def renderIri (s : String) : List Char := '<' :: s.toList ++ ['>']

/-- 3.3.1: "Literals are written using double-quotes ... The """literal""" string form is used
when they may contain linebreaks." The encoder uses the long form exactly when the lexical form
holds a line break; there it escapes only backslash and `"`. -/
def renderLex (lex : List Char) : List Char :=
  if '\n' ∈ lex then
    ['"', '"', '"'] ++ lex.flatMap (fun c => if c = '\\' ∨ c = '"' then ['\\', c] else [c]) ++
      ['"', '"', '"']
  else '"' :: escape lex ++ ['"']

/-- 3.3.1: text form of a term in the dictionary. Datatyped literals of the four XML Schema
datatypes whose lexical form is the bare form of that datatype are written directly. -/
def render : Term → List Char
  | .iri s => renderIri s
  | .blank b => '_' :: ':' :: b.toList
  | .literal lex .plain => renderLex lex.toList
  | .literal lex (.lang t) => renderLex lex.toList ++ '@' :: t.toList
  | .literal lex (.datatype dt) =>
      if bareDatatype lex.toList = some dt then lex.toList
      else renderLex lex.toList ++ ['^', '^'] ++ renderIri dt

/-! ## 3.3.1 Parsing terms -/

/-- Configuration taken from the user defined meta-data or the Header (3.3.1, 3.3.2). -/
structure DictConfig where
  /-- `$dictionarySeparator`: "The default value is '\2'". -/
  separator : Char := Char.ofNat 2
  /-- `$dictionaryPrefixBaseURI`. -/
  base : Option String := none
  /-- `$dictionaryPrefixLabel_i` / `$dictionaryPrefixURI_i` pairs. -/
  prefixes : List (String × String) := []
  /-- `$dictionaryEncoding`: "By default, utf8." (the model is at character level). -/
  encoding : String := "utf8"
  /-- `$dictionaryOrder`: "By default there is no implicit order." -/
  order : Option String := none

/-- Parameters delegated elsewhere: IRI reference resolution (RFC 3986) and the test for an
absolute IRI. -/
structure IriOps where
  isAbsolute : String → Bool
  resolve : String → String → String

/-- 3.3.1: "Whitespace within the angle brackets is to be ignored." -/
def isWs (c : Char) : Bool := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- 3.3.1: "URIs can be absolute or relative to the base URI". -/
def resolveIri (ops : IriOps) (cfg : DictConfig) (s : String) : String :=
  if ops.isAbsolute s then s else
  match cfg.base with
  | some b => ops.resolve b s
  | none => s

/-- 3.3.1 angle-bracket URI: `<...>` with whitespace dropped. -/
def parseIriRef (ops : IriOps) (cfg : DictConfig) (l : List Char) : Option String :=
  match l with
  | '<' :: rest =>
    if rest.getLast? = some '>' then
      some (resolveIri ops cfg (String.ofList ((rest.dropLast).filter (fun c => !isWs c))))
    else none
  | _ => none

/-- 3.3.1: "URIs can make use of prefixes (defined in the user defined meta-data or in the
Header component)": `label:local`. -/
def parsePrefixed (cfg : DictConfig) (l : List Char) : Option String :=
  let lbl := l.takeWhile (· ≠ ':')
  match l.drop lbl.length with
  | ':' :: loc =>
    match cfg.prefixes.find? (fun p => p.1.toList == lbl) with
    | some (_, ns) => some (ns ++ String.ofList loc)
    | none => none
  | _ => none

/-- A URI written either way. -/
def parseUri (ops : IriOps) (cfg : DictConfig) (l : List Char) : Option String :=
  match parseIriRef ops cfg l with
  | some s => some s
  | none => parsePrefixed cfg l

/-- Split a quoted literal into its body (still escaped) and what follows; long form first. -/
def splitQuoted (l : List Char) : Option (Bool × List Char × List Char) :=
  match l with
  | '"' :: '"' :: '"' :: rest =>
    -- long form: the body ends at the last `"""`
    let n := rest.length
    let idx := (List.range n).reverse.find? (fun i =>
      decide (i + 3 ≤ n) && ((rest.drop i).take 3 == ['"', '"', '"']) &&
        (i == 0 || rest[i - 1]? != some '\\'))
    match idx with
    | some i => some (true, rest.take i, rest.drop (i + 3))
    | none => none
  | '"' :: rest =>
    -- short form: the body ends at the first unescaped `"`
    let rec go : List Char → List Char → Option (List Char × List Char)
      | [], _ => none
      | '\\' :: c :: r, acc => go r (c :: '\\' :: acc)
      | '"' :: r, acc => some (acc.reverse, r)
      | c :: r, acc => go r (c :: acc)
    match go rest [] with
    | some (b, after) => some (false, b, after)
    | none => none
  | _ => none

/-- 3.3.1: a literal `"..."` / `"""..."""`, with an optional `@lang` or `^^datatype`. -/
def parseLiteral (ops : IriOps) (cfg : DictConfig) (l : List Char) : Option Term := do
  let (_, body, after) ← splitQuoted l
  let lex ← unescape body
  match after with
  | [] => pure (.literal (String.ofList lex) .plain)
  | '@' :: t => if t.isEmpty then none else pure (.literal (String.ofList lex) (.lang (String.ofList t)))
  | '^' :: '^' :: dt => do
      let d ← parseUri ops cfg dt
      pure (.literal (String.ofList lex) (.datatype d))
  | _ => none

/-- 3.3.1: parse one dictionary entry. Result: the term, and whether the predefined prefix
`<=` asked for the inverse direction. "Comments are not allowed in any form." -/
def parseEntry (ops : IriOps) (cfg : DictConfig) (l : List Char) : Option (Term × Bool) :=
  match predefinedPrefix l with
  | some (u, inv) => some (.iri u, inv)
  | none =>
    match l with
    | '<' :: _ => (fun s => (.iri s, false)) <$> parseIriRef ops cfg l
    | '_' :: ':' :: b => if b.isEmpty then none else some (.blank (String.ofList b), false)
    | '"' :: _ => (fun t => (t, false)) <$> parseLiteral ops cfg l
    | _ =>
      match bareDatatype l with
      | some dt => some (.literal (String.ofList l) (.datatype dt), false)
      | none => (fun s => (.iri s, false)) <$> parsePrefixed cfg l

/-! ## 3.3.2 Dictionary codification by default -/

/-- Duplicate-free insertion (keeps first appearance). -/
def addUniq {α : Type} [DecidableEq α] (l : List α) (x : α) : List α :=
  if x ∈ l then l else l ++ [x]

def dedup {α : Type} [DecidableEq α] (l : List α) : List α := l.foldl addUniq []

/-- 3.3.2: "SG, PG, OG the different subjects, predicates and objects". -/
def subjectsOf (g : Graph) : List Term := dedup (g.map (·.s))
def predicatesOf (g : Graph) : List Term := dedup (g.map (·.p))
def objectsOf (g : Graph) : List Term := dedup (g.map (·.o))

/-- 3.3.2: SOG, the common subject-objects. -/
def soOf (g : Graph) : List Term := (subjectsOf g).filter (· ∈ objectsOf g)

/-- 3.3.2: the four subsets with the order chosen inside each ("$dictionaryOrder ... By
default there is no implicit order"). -/
structure Layout where
  so : List Term
  s : List Term
  o : List Term
  p : List Term
  deriving DecidableEq, Repr

/-- Same elements, no duplicates. -/
def Enumerates (l : List Term) (P : Term → Prop) : Prop := l.Nodup ∧ ∀ t, t ∈ l ↔ P t

/-- 3.3.2: "1. Common subject-objects (SOG) ... 2. Non common subjects (SG-SOG) ... 3. Non
common objects (OG-SOG) ... 4. Predicates". -/
def Layout.WF (g : Graph) (L : Layout) : Prop :=
  Enumerates L.so (fun t => (∃ x ∈ g, x.s = t) ∧ (∃ x ∈ g, x.o = t)) ∧
  Enumerates L.s (fun t => (∃ x ∈ g, x.s = t) ∧ ¬ (∃ x ∈ g, x.o = t)) ∧
  Enumerates L.o (fun t => (∃ x ∈ g, x.o = t) ∧ ¬ (∃ x ∈ g, x.s = t)) ∧
  Enumerates L.p (fun t => ∃ x ∈ g, x.p = t)

/-- Decidable form of `Layout.WF`. -/
def Layout.check (g : Graph) (L : Layout) : Bool :=
  let S := subjectsOf g; let O := objectsOf g; let P := predicatesOf g
  L.so.Nodup && L.s.Nodup && L.o.Nodup && L.p.Nodup &&
  L.so.all (fun t => t ∈ S ∧ t ∈ O) && L.s.all (fun t => t ∈ S ∧ t ∉ O) &&
  L.o.all (fun t => t ∈ O ∧ t ∉ S) && L.p.all (· ∈ P) &&
  S.all (fun t => if t ∈ O then t ∈ L.so else t ∈ L.s) &&
  O.all (fun t => if t ∈ S then t ∈ L.so else t ∈ L.o) && P.all (· ∈ L.p)

/-- One admissible layout: order of first appearance. -/
def Layout.firstAppearance (g : Graph) : Layout :=
  let O := objectsOf g; let S := subjectsOf g
  { so := S.filter (· ∈ O), s := S.filter (· ∉ O), o := O.filter (· ∉ S),
    p := predicatesOf g }

/-- 1-based position. -/
def indexOf1 (l : List Term) (t : Term) : Option Nat :=
  match l.idxOf? t with
  | some i => some (i + 1)
  | none => none

/-- 3.3.2: subject IDs: SO in `[1, |SOG|]`, then S in `[|SOG|+1, |SG|]`. -/
def Layout.subjectId (L : Layout) (t : Term) : Option Nat :=
  match indexOf1 L.so t with
  | some i => some i
  | none => (· + L.so.length) <$> indexOf1 L.s t

/-- 3.3.2: object IDs: SO in `[1, |SOG|]`, then O in `[|SOG|+1, |OG|]`. -/
def Layout.objectId (L : Layout) (t : Term) : Option Nat :=
  match indexOf1 L.so t with
  | some i => some i
  | none => (· + L.so.length) <$> indexOf1 L.o t

/-- 3.3.2: predicate IDs in `[1, |PG|]`. -/
def Layout.predicateId (L : Layout) (t : Term) : Option Nat := indexOf1 L.p t

/-- Inverse mappings. -/
def Layout.subjectTerm (L : Layout) (i : Nat) : Option Term :=
  if i = 0 then none
  else if i ≤ L.so.length then L.so[i - 1]? else L.s[i - 1 - L.so.length]?

def Layout.objectTerm (L : Layout) (i : Nat) : Option Term :=
  if i = 0 then none
  else if i ≤ L.so.length then L.so[i - 1]? else L.o[i - 1 - L.so.length]?

def Layout.predicateTerm (L : Layout) (i : Nat) : Option Term :=
  if i = 0 then none else L.p[i - 1]?

/-- Number of subject, predicate and object IDs (`|SG|`, `|PG|`, `|OG|`). -/
def Layout.nSubjects (L : Layout) : Nat := L.so.length + L.s.length
def Layout.nPredicates (L : Layout) : Nat := L.p.length
def Layout.nObjects (L : Layout) : Nat := L.so.length + L.o.length

/-! ### Physical dictionary -/

/-- 3.3.2: "The physical Dictionary component consists in a list of strings matching the
mapping of the four subsets, in order from (1) to (4) ... A reserved '\2' character is
appended to the end of each string and each vocabulary to delimit their size." -/
def Layout.serialise (sep : Char) (L : Layout) : List Char :=
  [L.so, L.s, L.o, L.p].flatMap (fun voc => voc.flatMap (fun t => render t ++ [sep]) ++ [sep])

/-- Split text at a separator: the pieces between separators, and the trailing piece. -/
def splitSep (sep : Char) : List Char → List (List Char) → List Char → List (List Char) × List Char
  | [], acc, cur => (acc.reverse, cur.reverse)
  | c :: rest, acc, cur =>
      if c = sep then splitSep sep rest (cur.reverse :: acc) [] else splitSep sep rest acc (c :: cur)

/-- Group pieces into vocabularies: an empty piece closes a vocabulary. -/
def groupVocabularies : List (List Char) → List (List (List Char)) → List (List Char) →
    List (List (List Char)) × List (List Char)
  | [], acc, cur => (acc.reverse, cur.reverse)
  | p :: rest, acc, cur =>
      if p.isEmpty then groupVocabularies rest (cur.reverse :: acc) []
      else groupVocabularies rest acc (p :: cur)

/-- 3.3.2 read back: exactly four vocabularies and nothing after them. Entries are parsed with
`parseEntry`; the `<=` direction flag is dropped here (it matters only for predicates, see
`parseDictionaryFlags`). -/
def parseDictionaryRaw (sep : Char) (txt : List Char) : Option (List (List (List Char))) :=
  let (pieces, tail) := splitSep sep txt [] []
  if !tail.isEmpty then none else
  let (vocs, open_) := groupVocabularies pieces [] []
  if vocs.length = 4 ∧ open_.isEmpty then some vocs else none

def parseVocab (ops : IriOps) (cfg : DictConfig) (v : List (List Char)) :
    Option (List (Term × Bool)) :=
  v.mapM (parseEntry ops cfg)

/-- 3.3.2 decoder: the layout and the inverse-direction flags of the predicates. -/
def parseDictionaryFlags (ops : IriOps) (cfg : DictConfig) (txt : List Char) :
    Option (Layout × List Bool) := do
  let vocs ← parseDictionaryRaw cfg.separator txt
  match vocs with
  | [a, b, c, d] => do
    let a' ← parseVocab ops cfg a
    let b' ← parseVocab ops cfg b
    let c' ← parseVocab ops cfg c
    let d' ← parseVocab ops cfg d
    pure ({ so := a'.map (·.1), s := b'.map (·.1), o := c'.map (·.1), p := d'.map (·.1) },
          d'.map (·.2))
  | _ => none

def parseDictionary (ops : IriOps) (cfg : DictConfig) (txt : List Char) : Option Layout :=
  (·.1) <$> parseDictionaryFlags ops cfg txt

/-- 3.3.2: "A reserved '\2' character": the separator occurs in no rendered string. -/
def Layout.SepFree (sep : Char) (L : Layout) : Prop :=
  ∀ t ∈ L.so ++ L.s ++ L.o ++ L.p, sep ∉ render t

/-! ### 3.3.2 user defined properties -/

/-- 3.3.2 table: the user defined properties of the default dictionary codification. -/
def dictionaryProperties : List String :=
  ["$dictionaryEncoding", "$dictionarySeparator", "$dictionaryOrder",
   "$dictionaryPrefixBaseURI", "$dictionaryPrefixLabel_1", "$dictionaryPrefixURI_1",
   "$dictionarySequence"]

/-- 3.3.2: two of the property names in the document's own table break the 3.2.4 naming rule
("followed by alphanumeric characters"): the underscore of `$dictionaryPrefixLabel_1` and
`$dictionaryPrefixURI_1` (Observation). -/
theorem dictionaryProperties_naming :
    dictionaryProperties.map (validUserName .dictionary) =
      [true, true, true, true, false, false, true] := by decide

/-- Decimal value of a string of digits. -/
def decimalValue (s : String) : Option Nat :=
  if allDigits1 s.toList then
    some (s.toList.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0)
  else none

/-- `$dictionarySeparator`: a single character, or `\` followed by a decimal code (the form
used in the text, `'\2'`). -/
def separatorOf (v : String) : Option Char :=
  match v.toList with
  | [c] => some c
  | '\\' :: ds => Char.ofNat <$> decimalValue (String.ofList ds)
  | _ => none

/-- Prefix pairs `$dictionaryPrefixLabel_i` / `$dictionaryPrefixURI_i`, `i = 1, 2, ...`
(at most `bound` of them are looked for). -/
def prefixesOf (os : Options) (bound : Nat) : List (String × String) :=
  (List.range bound).filterMap (fun i =>
    match os.get ("$dictionaryPrefixLabel_" ++ toString (i + 1)),
          os.get ("$dictionaryPrefixURI_" ++ toString (i + 1)) with
    | some l, some u => some (l, u)
    | _, _ => none)

/-- 3.3.2: the dictionary configuration read from the (effective) options. -/
def DictConfig.ofOptions (os : Options) : DictConfig :=
  { separator := ((os.get "$dictionarySeparator").bind separatorOf).getD (Char.ofNat 2),
    base := os.get "$dictionaryPrefixBaseURI",
    prefixes := prefixesOf os os.length,
    encoding := (os.get "$dictionaryEncoding").getD "utf8",
    order := os.get "$dictionaryOrder" }

theorem default_separator : (DictConfig.ofOptions []).separator = Char.ofNat 2 := rfl
theorem default_encoding : (DictConfig.ofOptions []).encoding = "utf8" := rfl

/-- `$dictionaryOrder`: the order inside each subset, when one is named. Its meaning is a
parameter (`orderOf`: name to strict order on terms); no name means no requirement. -/
def Layout.RespectsOrder (orderOf : String → Option (Term → Term → Bool)) (cfg : DictConfig)
    (L : Layout) : Prop :=
  match cfg.order with
  | none => True
  | some n =>
    match orderOf n with
    | none => True
    | some lt => ∀ voc ∈ [L.so, L.s, L.o, L.p], voc.Pairwise (fun a b => lt a b = true)

/-! ### Chunks -/

/-- Insertion of a chunk by its sequence number (stable). -/
def insertBySeq {α : Type} (x : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertBySeq x ys

def sortBySeq {α : Type} (l : List (Nat × α)) : List (Nat × α) := l.foldr insertBySeq []

/-- 3.3.2: "If the dictionary is split in several files or streams, each chunk MUST be
interpreted as a continuous order in the mapping sequence, following the $dictionarySequence
property." Chunks are reassembled in sequence order and concatenated. -/
def reassembleChunks (chunks : List (Options × List Char)) : Option (List Char) := do
  let keyed ← chunks.mapM (fun c => do
    let v ← c.1.get "$dictionarySequence"
    let n ← decimalValue v
    pure (n, c.2))
  pure ((sortBySeq keyed).flatMap (·.2))

end Owl2Verify.SemWeb.Full.Hdt
