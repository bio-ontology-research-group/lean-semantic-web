import Owl2Verify.SemWeb.Full.TurtleFamily.Base

/-!
# RDF 1.1 Turtle (W3C Recommendation 25 February 2014): full translation

Section numbers refer to https://www.w3.org/TR/turtle/ .  Production numbers `[n]` / `[ns]` are
the document's own.  Pipeline: text (code points) -> `lex` (tokens by longest match, §6.5
notes) -> `parseDoc` (syntax tree of `turtleDoc`) -> `evalDoc` (§7: parser state, term
constructors, triple construction) -> triples.

Modelling notes:
* Blank nodes are numbered by a counter in the parser state (the spec: "a blank node is
  generated").  Compare outputs up to renaming with `isoTriples`.
* Recursive-descent parsing uses fuel `4 * (number of tokens) + 8`; every recursive call
  either consumes a token or passes through at most three non-consuming layers.
* Relative IRI resolution and the initial base IRI are the parameters in `Params`.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.Turtle

/-- Alternatives. -/
def alts (l : List Re) : Re := l.foldr Re.alt (Re.cls [])
/-- Sequence. -/
def seqs (l : List Re) : Re := l.foldr Re.seq Re.eps

/-! ## §6.5 Grammar: terminals -/

/-- `[18] IRIREF` -/
def IRIREF : Re := TurtleFamily.IRIREF
/-- `[26] UCHAR` -/
def UCHAR : Re := TurtleFamily.UCHAR
/-- `[159s] ECHAR` -/
def ECHAR : Re := TurtleFamily.ECHAR
/-- `[171s] HEX` -/
def HEX : Re := TurtleFamily.HEX
/-- `[144s] LANGTAG` -/
def LANGTAG : Re := TurtleFamily.LANGTAG
/-- `[22] STRING_LITERAL_QUOTE` -/
def STRING_LITERAL_QUOTE : Re := TurtleFamily.STRING_LITERAL_QUOTE
/-- `[161s] WS ::= #x20 | #x9 | #xD | #xA` -/
def WS : Re := TurtleFamily.WS
/-- `[163s] PN_CHARS_BASE` -/
def PN_CHARS_BASE : Re := TurtleFamily.PN_CHARS_BASE

/-- `[164s] PN_CHARS_U ::= PN_CHARS_BASE | '_'` -/
def PN_CHARS_U : Re := .alt PN_CHARS_BASE (.chr 0x5F)

/-- `[166s] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def PN_CHARS : Re := .alt PN_CHARS_U PN_CHARS_EXTRA

/-- `[167s] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS | '.')* PN_CHARS)?` -/
def PN_PREFIX : Re :=
  .seq PN_CHARS_BASE (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS))

/-- `[170s] PERCENT ::= '%' HEX HEX` -/
def PERCENT : Re := seqs [.chr 0x25, HEX, HEX]

/-- `[172s] PN_LOCAL_ESC ::= '\' ('_' | '~' | '.' | '-' | '!' | '$' | '&' | "'" | '(' | ')' | '*'
| '+' | ',' | ';' | '=' | '/' | '?' | '#' | '@' | '%')` -/
def PN_LOCAL_ESC : Re := .seq (.chr 0x5C) (.cls (reservedChars.map fun c => (c, c)))

/-- `[169s] PLX ::= PERCENT | PN_LOCAL_ESC` -/
def PLX : Re := .alt PERCENT PN_LOCAL_ESC

/-- `[168s] PN_LOCAL ::= (PN_CHARS_U | ':' | [0-9] | PLX) ((PN_CHARS | '.' | ':' | PLX)*
(PN_CHARS | ':' | PLX))?` -/
def PN_LOCAL : Re :=
  .seq (alts [PN_CHARS_U, .chr 0x3A, .cls [rDigit], PLX])
    (.opt (.seq (.star (alts [PN_CHARS, .chr 0x2E, .chr 0x3A, PLX]))
                (alts [PN_CHARS, .chr 0x3A, PLX])))

/-- `[139s] PNAME_NS ::= PN_PREFIX? ':'` -/
def PNAME_NS : Re := .seq (.opt PN_PREFIX) (.chr 0x3A)

/-- `[140s] PNAME_LN ::= PNAME_NS PN_LOCAL` -/
def PNAME_LN : Re := .seq PNAME_NS PN_LOCAL

/-- `[141s] BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?` -/
def BLANK_NODE_LABEL : Re :=
  .seq (.str "_:")
    (.seq (.alt PN_CHARS_U (.cls [rDigit]))
      (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS)))

/-- `[154s] EXPONENT ::= [eE] [+-]? [0-9]+` -/
def EXPONENT : Re := seqs [.cls [(0x45, 0x45), (0x65, 0x65)], .opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]), .plus (.cls [rDigit])]

/-- `[19] INTEGER ::= [+-]? [0-9]+` -/
def INTEGER : Re := seqs [.opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]), .plus (.cls [rDigit])]

/-- `[20] DECIMAL ::= [+-]? [0-9]* '.' [0-9]+` -/
def DECIMAL : Re :=
  seqs [.opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]), .star (.cls [rDigit]), .chr 0x2E, .plus (.cls [rDigit])]

/-- `[21] DOUBLE ::= [+-]? ([0-9]+ '.' [0-9]* EXPONENT | '.' [0-9]+ EXPONENT | [0-9]+ EXPONENT)` -/
def DOUBLE : Re :=
  seqs [.opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]),
    alts [seqs [.plus (.cls [rDigit]), .chr 0x2E, .star (.cls [rDigit]), EXPONENT],
          seqs [.chr 0x2E, .plus (.cls [rDigit]), EXPONENT],
          seqs [.plus (.cls [rDigit]), EXPONENT]]]

/-- `[23] STRING_LITERAL_SINGLE_QUOTE ::= "'" ([^#x27#x5C#xA#xD] | ECHAR | UCHAR)* "'"` -/
def STRING_LITERAL_SINGLE_QUOTE : Re :=
  seqs [.chr 0x27, .star (alts [.ncls [(0x27, 0x27), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)], ECHAR, UCHAR]), .chr 0x27]

/-- `[24] STRING_LITERAL_LONG_SINGLE_QUOTE ::= "'''" (("'" | "''")? ([^'\] | ECHAR | UCHAR))* "'''"` -/
def STRING_LITERAL_LONG_SINGLE_QUOTE : Re :=
  seqs [.str "'''",
    .star (seqs [.opt (.alt (.str "'") (.str "''")), alts [.ncls [(0x27, 0x27), (0x5C, 0x5C)], ECHAR, UCHAR]]),
    .str "'''"]

/-- `[25] STRING_LITERAL_LONG_QUOTE ::= '"""' (('"' | '""')? ([^"\] | ECHAR | UCHAR))* '"""'` -/
def STRING_LITERAL_LONG_QUOTE : Re :=
  seqs [.str "\"\"\"",
    .star (seqs [.opt (.alt (.str "\"") (.str "\"\"")), alts [.ncls [(0x22, 0x22), (0x5C, 0x5C)], ECHAR, UCHAR]]),
    .str "\"\"\""]

/-- `[162s] ANON ::= '[' WS* ']'` (the grammar's single-space version; the tokeniser below also
allows comments between the brackets, as the note says). -/
def ANON : Re := seqs [.chr 0x5B, .star WS, .chr 0x5D]

/-! ## §6.4 Escape sequences: where each kind may be used -/

/-- The three kinds of escape sequences of §6.4. -/
inductive EscapeKind where
  | numeric | string | reserved
  deriving DecidableEq, Repr

/-- The contexts of the table "Context where each kind of escape sequence can be used". -/
inductive EscapeContext where
  | iri | localName | strings
  deriving DecidableEq, Repr

/-- The table of §6.4, row by row:
IRIs: numeric yes, string no, reserved no; local names: no, no, yes; Strings: yes, yes, no. -/
def escapeAllowed : EscapeContext → EscapeKind → Bool
  | .iri, .numeric => true
  | .iri, .string => false
  | .iri, .reserved => false
  | .localName, .numeric => false
  | .localName, .string => false
  | .localName, .reserved => true
  | .strings, .numeric => true
  | .strings, .string => true
  | .strings, .reserved => false

/-- Unescape according to the table. -/
def unescapeIn (c : EscapeContext) : Text → Text :=
  unescape (escapeAllowed c .numeric) (escapeAllowed c .string) (escapeAllowed c .reserved)

theorem unescapeIri_table : unescapeIri = unescapeIn .iri := rfl
theorem unescapeString_table : unescapeString = unescapeIn .strings := rfl
theorem unescapeLocal_table : unescapeLocal = unescapeIn .localName := rfl

/-! ## §6.1-6.5 Tokens -/

/-- Strings come in four delimiter forms. -/
inductive StrKind where
  | quote | single | longSingle | longQuote
  deriving DecidableEq, Repr

/-- Terminal symbols of the Turtle grammar, carrying what the §7 constructors need. -/
inductive Tok where
  | iriref (raw : Text)               -- IRIREF, without the angle brackets, escapes unprocessed
  | pnameNs (pfx : Text)              -- PNAME_NS (prefix, possibly empty)
  | pnameLn (pfx loc : Text)          -- PNAME_LN (prefix, local part with escapes unprocessed)
  | blankLabel (label : Text)         -- BLANK_NODE_LABEL, the string after `_:`
  | langtag (tag : Text)              -- LANGTAG, the string after `@`
  | integer (lex : Text) | decimal (lex : Text) | double (lex : Text)
  | str (kind : StrKind) (raw : Text) -- the four string productions, without delimiters
  | anon                              -- ANON
  | atPrefix | atBase                 -- '@prefix', '@base'
  | sparqlPrefix | sparqlBase         -- "PREFIX", "BASE" (case-insensitive)
  | kwGraph                           -- "GRAPH" (TriG only)
  | kwA | kwTrue | kwFalse            -- 'a', 'true', 'false'
  | dot | semi | comma | lbrack | rbrack | lparen | rparen | lbrace | rbrace | hat
  deriving DecidableEq, Repr

/-- Text before the first `:`. -/
def beforeColon (t : Text) : Text := t.takeWhile fun c => c ≠ 0x3A

/-- Candidate terminals in priority order (ties on length go to the earlier one: `@prefix` and
`@base` also match LANGTAG, the keyword wins).  `trig` adds `{`, `}` and "GRAPH". -/
def candidates (trig : Bool) : List (Re × (Text → Tok)) :=
  [ (Re.str "@prefix", fun _ => .atPrefix),
    (Re.str "@base", fun _ => .atBase),
    (IRIREF, fun t => .iriref ((t.drop 1).dropLast)),
    (PNAME_LN, fun t => let p := beforeColon t; .pnameLn p (t.drop (p.length + 1))),
    (PNAME_NS, fun t => .pnameNs (t.dropLast)),
    (BLANK_NODE_LABEL, fun t => .blankLabel (t.drop 2)),
    (LANGTAG, fun t => .langtag (t.drop 1)),
    (DOUBLE, .double), (DECIMAL, .decimal), (INTEGER, .integer),
    (STRING_LITERAL_LONG_QUOTE, fun t => .str .longQuote ((t.drop 3).dropLast.dropLast.dropLast)),
    (STRING_LITERAL_LONG_SINGLE_QUOTE, fun t => .str .longSingle ((t.drop 3).dropLast.dropLast.dropLast)),
    (STRING_LITERAL_QUOTE, fun t => .str .quote ((t.drop 1).dropLast)),
    (STRING_LITERAL_SINGLE_QUOTE, fun t => .str .single ((t.drop 1).dropLast)),
    (Re.str "a", fun _ => .kwA), (Re.str "true", fun _ => .kwTrue), (Re.str "false", fun _ => .kwFalse),
    (Re.ci "BASE", fun _ => .sparqlBase), (Re.ci "PREFIX", fun _ => .sparqlPrefix),
    (Re.str ".", fun _ => .dot), (Re.str ";", fun _ => .semi), (Re.str ",", fun _ => .comma),
    (Re.str "[", fun _ => .lbrack), (Re.str "]", fun _ => .rbrack),
    (Re.str "(", fun _ => .lparen), (Re.str ")", fun _ => .rparen),
    (Re.str "^^", fun _ => .hat) ] ++
  (if trig then
    [ (Re.ci "GRAPH", fun _ => .kwGraph), (Re.str "{", fun _ => .lbrace), (Re.str "}", fun _ => .rbrace) ]
   else [])

/-- §6.1-6.2 White space and comments: `WS` characters, and `#` outside IRIREF/String up to
the end of line (U+000D or U+000A).  `inComment`: inside a comment. -/
def skipWs (inComment : Bool) : Text → Text
  | [] => []
  | c :: s =>
      if inComment then (if c = 0xA ∨ c = 0xD then skipWs false s else skipWs true s)
      else if c = 0x20 ∨ c = 0x9 ∨ c = 0xA ∨ c = 0xD then skipWs false s
      else if c = 0x23 then skipWs true s
      else c :: s

/-- ANON with "any amount of white space and comments between []s": `s` starts after `[`;
returns the text after `]` if the next non-white-space character is `]`. -/
def anonRest (s : Text) : Option Text :=
  match skipWs false s with
  | 0x5D :: r => some r
  | _ => none

/-- Tokeniser.  Fuel: one unit per token. -/
def lexAux (trig : Bool) : Nat → Text → Except Err (List Tok)
  | 0, s => if (skipWs false s).isEmpty then .ok [] else .error (.lexical s)
  | n + 1, s =>
      match skipWs false s with
      | [] => .ok []
      | 0x5B :: r =>
          match anonRest r with
          | some rest => (lexAux trig n rest).map (Tok.anon :: ·)
          | none => (lexAux trig n r).map (Tok.lbrack :: ·)
      | s' =>
        match pickLongest (candidates trig) s' with
        | none => .error (.lexical s')
        | some (tok, rem) => (lexAux trig n rem).map (tok :: ·)

/-- Tokenise a Turtle (`trig = false`) or TriG (`trig = true`) document. -/
def lex (trig : Bool) (doc : Text) : Except Err (List Tok) := lexAux trig (doc.length + 1) doc

/-! ## §6.5 Grammar: syntax tree -/

/-- `[135s] iri ::= IRIREF | PrefixedName`, `[136s] PrefixedName ::= PNAME_LN | PNAME_NS`. -/
inductive Iri where
  | ref (raw : Text)
  | ln (pfx loc : Text)
  | ns (pfx : Text)
  deriving DecidableEq, Repr

/-- `[137s] BlankNode ::= BLANK_NODE_LABEL | ANON` -/
inductive BlankNode where
  | label (l : Text)
  | anon
  deriving DecidableEq, Repr

/-- `[17] String` (the four string productions). -/
structure Str where
  kind : StrKind
  raw : Text
  deriving DecidableEq, Repr

/-- The optional tail of `[128s] RDFLiteral ::= String (LANGTAG | '^^' iri)?`. -/
inductive LitSuffix where
  | none
  | lang (tag : Text)
  | datatype (i : Iri)
  deriving DecidableEq, Repr

/-- `[16] NumericLiteral ::= INTEGER | DECIMAL | DOUBLE` -/
inductive NumericLiteral where
  | integer (lex : Text)
  | decimal (lex : Text)
  | double (lex : Text)
  deriving DecidableEq, Repr

/-- `[13] literal ::= RDFLiteral | NumericLiteral | BooleanLiteral`
(`[133s] BooleanLiteral ::= 'true' | 'false'`). -/
inductive Literal where
  | rdf (s : Str) (suffix : LitSuffix)
  | numeric (n : NumericLiteral)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

/-- `[9] verb ::= predicate | 'a'` (`[11] predicate ::= iri`). -/
inductive Verb where
  | predicate (i : Iri)
  | a
  deriving DecidableEq, Repr

/-- `[12] object ::= iri | BlankNode | collection | blankNodePropertyList | literal`.
`[15] collection ::= '(' object* ')'` is `collection items`;
`[14] blankNodePropertyList ::= '[' predicateObjectList ']'` is `bnpl pol`;
`[7] predicateObjectList ::= verb objectList (';' (verb objectList)?)*` is the list of its
`verb objectList` pairs (the optional empty `;` segments are not recorded);
`[8] objectList ::= object (',' object)*` is a non-empty list of objects. -/
inductive Obj where
  | iri (i : Iri)
  | blank (b : BlankNode)
  | collection (items : List Obj)
  | bnpl (pol : List (Verb × List Obj))
  | literal (l : Literal)

mutual
/-- Structural equality of objects (the nested type has no derived `DecidableEq`). -/
def Obj.beq : Obj → Obj → Bool
  | .iri a, .iri b => a == b
  | .blank a, .blank b => a == b
  | .collection a, .collection b => Obj.listBeq a b
  | .bnpl a, .bnpl b => Obj.polBeq a b
  | .literal a, .literal b => a == b
  | _, _ => false
def Obj.listBeq : List Obj → List Obj → Bool
  | [], [] => true
  | a :: as, b :: bs => Obj.beq a b && Obj.listBeq as bs
  | _, _ => false
def Obj.polBeq : List (Verb × List Obj) → List (Verb × List Obj) → Bool
  | [], [] => true
  | (v, os) :: as, (w, ps) :: bs => v == w && Obj.listBeq os ps && Obj.polBeq as bs
  | _, _ => false
end

instance : BEq Obj := ⟨Obj.beq⟩

/-- `[8] objectList`. -/
abbrev ObjectList := List Obj
/-- `[7] predicateObjectList`. -/
abbrev PredicateObjectList := List (Verb × List Obj)
/-- `[15] collection`. -/
abbrev Collection := List Obj
/-- `[14] blankNodePropertyList`. -/
abbrev BlankNodePropertyList := List (Verb × List Obj)

/-- `[10] subject ::= iri | BlankNode | collection` -/
inductive Subject where
  | iri (i : Iri)
  | blank (b : BlankNode)
  | collection (items : List Obj)
  deriving BEq

/-- `[6] triples ::= subject predicateObjectList | blankNodePropertyList predicateObjectList?` -/
inductive Triples where
  | subj (s : Subject) (pol : List (Verb × List Obj))
  | bnpl (pl : List (Verb × List Obj)) (pol : Option (List (Verb × List Obj)))
  deriving BEq

/-- `[3] directive ::= prefixID | base | sparqlPrefix | sparqlBase`
(`[4] prefixID`, `[5] base`, `[6s] sparqlPrefix`, `[5s] sparqlBase`). -/
inductive Directive where
  | prefixID (pfx : Text) (iri : Text)
  | base (iri : Text)
  | sparqlPrefix (pfx : Text) (iri : Text)
  | sparqlBase (iri : Text)
  deriving DecidableEq, Repr

/-- `[2] statement ::= directive | triples '.'` -/
inductive Statement where
  | directive (d : Directive)
  | triples (t : Triples)
  deriving BEq

/-- `[1] turtleDoc ::= statement*` -/
abbrev TurtleDoc := List Statement

/-! ## §6.5 Grammar: recogniser over tokens -/

/-- Recogniser for `[135s] iri`, `[136s] PrefixedName`. -/
def pIri : List Tok → Option (Iri × List Tok)
  | .iriref r :: ts => some (.ref r, ts)
  | .pnameLn p l :: ts => some (.ln p l, ts)
  | .pnameNs p :: ts => some (.ns p, ts)
  | _ => none

/-- Recogniser for `[137s] BlankNode`. -/
def pBlankNode : List Tok → Option (BlankNode × List Tok)
  | .blankLabel l :: ts => some (.label l, ts)
  | .anon :: ts => some (.anon, ts)
  | _ => none

/-- Recogniser for `[128s] RDFLiteral`.  `"A"@base` and `"A"@prefix`: the spec "does not
define whether" these are in the language; here the tokens `@base`/`@prefix` directly after a
string are read as language tags (Observation TTL-3). -/
def pRDFLiteral : List Tok → Option (Literal × List Tok)
  | .str k r :: .langtag t :: ts => some (.rdf ⟨k, r⟩ (.lang t), ts)
  | .str k r :: .atBase :: ts => some (.rdf ⟨k, r⟩ (.lang (cps "base")), ts)
  | .str k r :: .atPrefix :: ts => some (.rdf ⟨k, r⟩ (.lang (cps "prefix")), ts)
  | .str k r :: .hat :: ts =>
      match pIri ts with
      | some (i, ts) => some (.rdf ⟨k, r⟩ (.datatype i), ts)
      | none => none
  | .str k r :: ts => some (.rdf ⟨k, r⟩ .none, ts)
  | _ => none

/-- Recogniser for `[13] literal` (RDFLiteral, NumericLiteral, BooleanLiteral). -/
def pLiteral : List Tok → Option (Literal × List Tok)
  | .integer l :: ts => some (.numeric (.integer l), ts)
  | .decimal l :: ts => some (.numeric (.decimal l), ts)
  | .double l :: ts => some (.numeric (.double l), ts)
  | .kwTrue :: ts => some (.boolean true, ts)
  | .kwFalse :: ts => some (.boolean false, ts)
  | ts => pRDFLiteral ts

/-- Recogniser for `[9] verb`. -/
def pVerb : List Tok → Option (Verb × List Tok)
  | .kwA :: ts => some (.a, ts)
  | ts => (pIri ts).map fun p => (.predicate p.1, p.2)

/-- A `verb` can start here. -/
def startsVerb : List Tok → Bool
  | .kwA :: _ => true
  | .iriref _ :: _ => true
  | .pnameLn _ _ :: _ => true
  | .pnameNs _ :: _ => true
  | _ => false

mutual
/-- Recogniser for `[12] object` (with fuel). -/
def pObject : Nat → List Tok → Option (Obj × List Tok)
  | 0, _ => none
  | n + 1, ts =>
      match ts with
      | .lbrack :: ts =>
          match pPOL n ts with
          | some (pol, .rbrack :: ts) => some (.bnpl pol, ts)
          | _ => none
      | .lparen :: ts =>
          match pCollection n ts with
          | some (os, ts) => some (.collection os, ts)
          | none => none
      | _ =>
        match pBlankNode ts with
        | some (b, ts) => some (.blank b, ts)
        | none =>
          match pIri ts with
          | some (i, ts) => some (.iri i, ts)
          | none => (pLiteral ts).map fun p => (.literal p.1, p.2)

/-- Recogniser for the rest of `[15] collection ::= '(' object* ')'`, after the `(`. -/
def pCollection : Nat → List Tok → Option (List Obj × List Tok)
  | 0, _ => none
  | _ + 1, .rparen :: ts => some ([], ts)
  | n + 1, ts =>
      match pObject n ts with
      | some (o, ts) => (pCollection n ts).map fun p => (o :: p.1, p.2)
      | none => none

/-- Recogniser for `[8] objectList ::= object (',' object)*`. -/
def pObjectList : Nat → List Tok → Option (List Obj × List Tok)
  | 0, _ => none
  | n + 1, ts =>
      match pObject n ts with
      | some (o, .comma :: ts) => (pObjectList n ts).map fun p => (o :: p.1, p.2)
      | some (o, ts) => some ([o], ts)
      | none => none

/-- Recogniser for `[7] predicateObjectList ::= verb objectList (';' (verb objectList)?)*`. -/
def pPOL : Nat → List Tok → Option (List (Verb × List Obj) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
      match pVerb ts with
      | none => none
      | some (v, ts) =>
        match pObjectList n ts with
        | none => none
        | some (os, ts) => (pPOLTail n ts).map fun p => ((v, os) :: p.1, p.2)

/-- The tail `(';' (verb objectList)?)*` of `[7]`. -/
def pPOLTail : Nat → List Tok → Option (List (Verb × List Obj) × List Tok)
  | 0, ts => some ([], ts)
  | n + 1, .semi :: ts => if startsVerb ts then pPOL n ts else pPOLTail n ts
  | _ + 1, ts => some ([], ts)
end

/-- Recogniser for `[10] subject`. -/
def pSubject (n : Nat) (ts : List Tok) : Option (Subject × List Tok) :=
  match ts with
  | .lparen :: ts =>
      match pCollection n ts with
      | some (os, ts) => some (.collection os, ts)
      | none => none
  | _ =>
    match pBlankNode ts with
    | some (b, ts) => some (.blank b, ts)
    | none => (pIri ts).map fun p => (.iri p.1, p.2)

/-- Recogniser for `[6] triples`. -/
def pTriples (n : Nat) (ts : List Tok) : Option (Triples × List Tok) :=
  match ts with
  | .lbrack :: ts =>
      match pPOL n ts with
      | some (pl, .rbrack :: ts) =>
          if startsVerb ts then
            (match pPOL n ts with
             | some (pol, ts) => some (.bnpl pl (some pol), ts)
             | none => none)
          else some (.bnpl pl none, ts)
      | _ => none
  | _ =>
    match pSubject n ts with
    | none => none
    | some (s, ts) =>
      match pPOL n ts with
      | some (pol, ts) => some (.subj s pol, ts)
      | none => none

/-- Recogniser for `[2] statement`. -/
def pStatement (n : Nat) (ts : List Tok) : Option (Statement × List Tok) :=
  match ts with
  | .atPrefix :: .pnameNs p :: .iriref i :: .dot :: ts => some (.directive (.prefixID p i), ts)
  | .atBase :: .iriref i :: .dot :: ts => some (.directive (.base i), ts)
  | .sparqlPrefix :: .pnameNs p :: .iriref i :: ts => some (.directive (.sparqlPrefix p i), ts)
  | .sparqlBase :: .iriref i :: ts => some (.directive (.sparqlBase i), ts)
  | _ =>
    match pTriples n ts with
    | some (t, .dot :: ts) => some (.triples t, ts)
    | _ => none

/-- `[1] turtleDoc ::= statement*`. -/
def pDoc (n : Nat) : Nat → List Tok → Option TurtleDoc
  | _, [] => some []
  | 0, _ => none
  | m + 1, ts =>
      match pStatement n ts with
      | some (st, ts) => (pDoc n m ts).map (st :: ·)
      | none => none

/-- Parse a token list as `turtleDoc`. -/
def parseDoc (ts : List Tok) : Option TurtleDoc :=
  pDoc (4 * ts.length + 8) (ts.length + 1) ts

/-- Syntax tree of a Turtle document. -/
def parseSyntax (doc : Text) : Except Err TurtleDoc :=
  match lex false doc with
  | .error e => .error e
  | .ok ts => match parseDoc ts with
      | some d => .ok d
      | none => .error .syntax

/-- §5: the document is in the Turtle language. -/
def conforms (doc : Text) : Bool :=
  match parseSyntax doc with | .ok _ => true | .error _ => false

/-! ## §7 Parsing -/

/-- §7.1 Parser State: "baseURI", "namespaces" (Map[prefix -> IRI]), "bnodeLabels"
(Map[string -> blank node]), "curSubject", "curPredicate"; TriG adds "curGraph" (TriG §5.1).
`next` is the blank node allocator and `out` the emitted triples (graph, triple), newest
first. -/
structure PState where
  baseURI : Text
  namespaces : List (Text × Text)
  bnodeLabels : List (Text × Nat)
  next : Nat
  curSubject : Option Term
  curPredicate : Option Term
  curGraph : Option Term
  /-- labels of the graph statements seen so far (TriG; newest first), so that empty named
  graphs are not lost -/
  graphs : List Term
  out : List Quad

/-- Initial state: the (parameter) initial base IRI, no prefixes, no labels. -/
def PState.init (P : Params) : PState :=
  ⟨P.initialBase, [], [], 0, none, none, none, [], []⟩

/-- Monad of the §7 semantic functions. -/
abbrev M := StateT PState (Except Err)

/-- A novel blank node. -/
def fresh : M Term := fun st => .ok (.bnode st.next, { st with next := st.next + 1 })

/-- §7.2 `BLANK_NODE_LABEL`: "a key in bnodeLabels. If there is no corresponding blank node in
the map, one is allocated." -/
def labelNode (label : Text) : M Term := fun st =>
  match st.bnodeLabels.lookup label with
  | some n => .ok (.bnode n, st)
  | none => .ok (.bnode st.next,
      { st with bnodeLabels := (label, st.next) :: st.bnodeLabels, next := st.next + 1 })

/-- §7.2 `IRIREF`: "The characters between '<' and '>' are taken, with the numeric escape
sequences unescaped, to form the unicode string of the IRI. Relative IRI resolution is
performed per Section 6.3." -/
def iriRef (P : Params) (raw : Text) : M Text := fun st =>
  .ok (P.resolve st.baseURI (unescapeIri raw), st)

/-- Namespace lookup (`namespaces` map). -/
def lookupNs (pfx : Text) : M Text := fun st =>
  match st.namespaces.lookup pfx with
  | some i => .ok (i, st)
  | none => .error (.undefinedPrefix pfx)

/-- §7.2 `iri`: IRIREF, PNAME_LN ("unescaping the reserved characters in the second argument,
PN_LOCAL, and concatenating this onto the namespace"), PNAME_NS (the namespace itself). -/
def evalIri (P : Params) : Iri → M Text
  | .ref raw => iriRef P raw
  | .ln p l => do
      let ns ← lookupNs p
      pure (ns ++ unescapeLocal l)
  | .ns p => lookupNs p

/-- §7.2 `BlankNode`: BLANK_NODE_LABEL via `bnodeLabels`; ANON: "A blank node is generated". -/
def evalBlank : BlankNode → M Term
  | .label l => labelNode l
  | .anon => fresh

/-- §7.2 literals: `RDFLiteral`, `INTEGER`, `DECIMAL`, `DOUBLE`, `BooleanLiteral`. -/
def evalLiteral (P : Params) : Literal → M Term
  | .rdf s suffix => do
      let lexForm := unescapeString s.raw
      match suffix with
      | .none => pure (.lit lexForm xsdString none)
      | .lang t => pure (.lit lexForm rdfLangString (some t))
      | .datatype i => do
          let d ← evalIri P i
          pure (.lit lexForm d none)
  | .numeric (.integer l) => pure (.lit l xsdInteger none)
  | .numeric (.decimal l) => pure (.lit l xsdDecimal none)
  | .numeric (.double l) => pure (.lit l xsdDouble none)
  | .boolean true => pure (.lit (cps "true") xsdBoolean none)
  | .boolean false => pure (.lit (cps "false") xsdBoolean none)

/-- §7.1: the verb production sets curPredicate ("If token matched was "a", curPredicate is bound
to the IRI rdf:type"). -/
def evalVerb (P : Params) : Verb → M Term
  | .a => pure (.iri rdfType)
  | .predicate i => do pure (.iri (← evalIri P i))

def setSubject (t : Term) : M Unit := fun st => .ok ((), { st with curSubject := some t })
def setPredicate (t : Term) : M Unit := fun st => .ok ((), { st with curPredicate := some t })
def getSubject : M (Option Term) := fun st => .ok (st.curSubject, st)
def getPredicate : M (Option Term) := fun st => .ok (st.curPredicate, st)
def setGraph (g : Option Term) : M Unit := fun st => .ok ((), { st with curGraph := g })

/-- Emit a triple into the current graph (`curGraph`; default graph if unset). -/
def emit (t : Triple) : M Unit := fun st =>
  .ok ((), { st with out := ⟨st.curGraph, t⟩ :: st.out })

/-- §7.3: "Each object N in the document produces an RDF triple: curSubject curPredicate N". -/
def emitCur (o : Term) : M Unit := fun st =>
  match st.curSubject, st.curPredicate with
  | some s, some p => .ok ((), { st with out := ⟨st.curGraph, ⟨s, p, o⟩⟩ :: st.out })
  | _, _ => .error .internal

/-- The term an object denotes, without expanding its inner structure (§7.2): iri, labelled
blank node, ANON/blankNodePropertyList "a blank node is generated", non-empty collection "a blank
node is generated" (the head), empty collection `rdf:nil`, literal. -/
def allocObj (P : Params) : Obj → M Term
  | .iri i => do pure (.iri (← evalIri P i))
  | .blank b => evalBlank b
  | .literal l => evalLiteral P l
  | .bnpl _ => fresh
  | .collection [] => pure (.iri rdfNil)
  | .collection (_ :: _) => fresh

mutual
/-- §7.3 Property Lists and Collections.  `expandObj P node o`: the term `node` was allocated for
`o` and the containing triple has been emitted; produce the triples inside `o`. -/
def expandObj (P : Params) (node : Term) : Obj → M Unit
  | .collection items => do
      -- "Beginning the collection production records the curSubject and curPredicate."
      let s ← getSubject
      let p ← getPredicate
      collItems P node items
      -- "... and restores curSubject and curPredicate"
      match s with | some s => setSubject s | none => pure ()
      match p with | some p => setPredicate p | none => pure ()
  | .bnpl pol => do
      -- "Beginning the blankNodePropertyList production records the curSubject and
      -- curPredicate, and sets curSubject to a novel blank node B."
      let s ← getSubject
      let p ← getPredicate
      setSubject node
      expandPOL P pol
      -- "Finishing the blankNodePropertyList production restores curSubject and curPredicate."
      match s with | some s => setSubject s | none => pure ()
      match p with | some p => setPredicate p | none => pure ()
  | _ => pure ()

/-- Objects of one `objectList`: each produces `curSubject curPredicate N`, then its inside. -/
def expandObjs (P : Params) : List Obj → M Unit
  | [] => pure ()
  | o :: os => do
      let n ← allocObj P o
      emitCur n
      expandObj P n o
      expandObjs P os

/-- A `predicateObjectList`: each verb sets curPredicate, then its objects. -/
def expandPOL (P : Params) : List (Verb × List Obj) → M Unit
  | [] => pure ()
  | (v, os) :: rest => do
      setPredicate (← evalVerb P v)
      expandObjs P os
      expandPOL P rest

/-- Items of a collection with head node `b`: "Each object in the collection production has a
curSubject set to a novel blank node B and a curPredicate set to rdf:first.  For each object
after the first produces a triple: (previous B) rdf:rest B.  Finishing the collection production
creates an additional triple curSubject rdf:rest rdf:nil."  (Observation TTL-1: the text says
`objectn-1 rdf:rest objectn`; the blank nodes are meant.) -/
def collItems (P : Params) (b : Term) : List Obj → M Unit
  | [] => pure ()
  | o :: os => do
      setSubject b
      setPredicate (.iri rdfFirst)
      let n ← allocObj P o
      emitCur n
      expandObj P n o
      match os with
      | [] => emit ⟨b, .iri rdfRest, .iri rdfNil⟩
      | _ :: _ => do
          let b' ← fresh
          emit ⟨b, .iri rdfRest, b'⟩
          collItems P b' os
end

/-- §7.1: the subject production sets curSubject.  A collection subject is expanded first (its
node is "the subject or object of the containing triple"). -/
def evalSubject (P : Params) : Subject → M Term
  | .iri i => do pure (.iri (← evalIri P i))
  | .blank b => evalBlank b
  | .collection items => do
      let h ← allocObj P (.collection items)
      expandObj P h (.collection items)
      pure h

/-- §7.3: `triples`. -/
def evalTriples (P : Params) : Triples → M Unit
  | .subj s pol => do
      let t ← evalSubject P s
      setSubject t
      expandPOL P pol
  | .bnpl pl pol => do
      let b ← fresh
      expandObj P b (.bnpl pl)
      setSubject b
      match pol with
      | none => pure ()
      | some pol => expandPOL P pol

/-- §7.1: `@prefix`/`PREFIX` assign the namespace (the IRIREF is resolved against the base:
Example 9 `@prefix p: <path/>`); a later directive re-maps the same prefix. -/
def setPrefix (P : Params) (pfx raw : Text) : M Unit := do
  let i ← iriRef P raw
  fun st => .ok ((), { st with namespaces := (pfx, i) :: st.namespaces.filter fun e => e.1 ≠ pfx })

/-- §7.1: `@base`/`BASE`: "the second rule argument, IRIREF, is the base URI used for relative
IRI resolution"; §6.3 "Each @base or BASE directive sets a new In-Scope Base URI, relative to
the previous one." -/
def setBase (P : Params) (raw : Text) : M Unit := do
  let i ← iriRef P raw
  fun st => .ok ((), { st with baseURI := i })

/-- `[3] directive`. -/
def evalDirective (P : Params) : Directive → M Unit
  | .prefixID p i => setPrefix P p i
  | .base i => setBase P i
  | .sparqlPrefix p i => setPrefix P p i
  | .sparqlBase i => setBase P i

/-- `[2] statement`. -/
def evalStatement (P : Params) : Statement → M Unit
  | .directive d => evalDirective P d
  | .triples t => evalTriples P t

/-- Run a statement list from the initial state. -/
def runDoc (P : Params) (d : TurtleDoc) : Except Err PState :=
  (d.forM (evalStatement P)).run (PState.init P) |>.map Prod.snd

/-- §7: "A Turtle document defines an RDF graph composed of set of RDF triples." -/
def evalDoc (P : Params) (d : TurtleDoc) : Except Err (List Triple) :=
  (runDoc P d).map fun st => st.out.reverse.map Quad.t

/-- Parse a Turtle document to its triples. -/
def parse (P : Params) (doc : Text) : Except Err (List Triple) :=
  match parseSyntax doc with
  | .error e => .error e
  | .ok d => evalDoc P d

/-! ## §5 Conformance and media type (constants) -/

/-- §5: "The IRI that identifies the Turtle language". -/
def languageIri : String := "http://www.w3.org/ns/formats/Turtle"
/-- §5.1: media type. -/
def mediaType : String := "text/turtle"
/-- App. B: recommended file extension. -/
def fileExtension : String := ".ttl"


/-! ## Structural facts about §7 -/

/-- §7.2 `BLANK_NODE_LABEL`: repeated use of the same label identifies the same blank node. -/
theorem labelNode_repeat (label : Text) (st : PState) :
    ∃ b st', labelNode label st = .ok (b, st') ∧ labelNode label st' = .ok (b, st') := by
  unfold labelNode
  cases h : st.bnodeLabels.lookup label with
  | some n => exact ⟨.bnode n, st, by simp [h]⟩
  | none =>
    refine ⟨.bnode st.next, { st with bnodeLabels := (label, st.next) :: st.bnodeLabels, next := st.next + 1 }, by simp, ?_⟩
    simp [List.lookup]

/-- A new label gets a fresh node (the allocator's current value). -/
theorem labelNode_fresh (label : Text) (st : PState) (h : st.bnodeLabels.lookup label = none) :
    labelNode label st = .ok (.bnode st.next,
      { st with bnodeLabels := (label, st.next) :: st.bnodeLabels, next := st.next + 1 }) := by
  simp [labelNode, h]

/-- §7.1: "If token matched was "a", curPredicate is bound to the IRI rdf:type". -/
theorem evalVerb_a (P : Params) (st : PState) : evalVerb P .a st = .ok (.iri rdfType, st) := rfl

/-- §7.2 `collection`: "For empty lists, the resulting IRI is rdf:nil". -/
theorem allocObj_empty_collection (P : Params) (st : PState) :
    allocObj P (.collection []) st = .ok (.iri rdfNil, st) := rfl

/-- §7.2 `collection`: for non-empty lists "a blank node is generated". -/
theorem allocObj_nonempty_collection (P : Params) (o : Obj) (os : List Obj) (st : PState) :
    allocObj P (.collection (o :: os)) st = .ok (.bnode st.next, { st with next := st.next + 1 }) := rfl

/-- §7.2 `blankNodePropertyList` and ANON: "A blank node is generated". -/
theorem allocObj_bnpl (P : Params) (pol : List (Verb × List Obj)) (st : PState) :
    allocObj P (.bnpl pol) st = .ok (.bnode st.next, { st with next := st.next + 1 }) := rfl

theorem evalBlank_anon (st : PState) :
    evalBlank .anon st = .ok (.bnode st.next, { st with next := st.next + 1 }) := rfl

/-- §7.3: "Each object N in the document produces an RDF triple: curSubject curPredicate N". -/
theorem emitCur_triple (o s p : Term) (st : PState) (hs : st.curSubject = some s) (hp : st.curPredicate = some p) :
    emitCur o st = .ok ((), { st with out := ⟨st.curGraph, ⟨s, p, o⟩⟩ :: st.out }) := by
  simp [emitCur, hs, hp]

/-- §7.1: after `@prefix`/`PREFIX` the prefix is bound to the (resolved) IRI, replacing any earlier
binding of the same label. -/
theorem setPrefix_remaps (P : Params) (pfx raw : Text) (st : PState) :
    ∃ st', setPrefix P pfx raw st = .ok ((), st') ∧
      st'.namespaces.lookup pfx = some (P.resolve st.baseURI (unescapeIri raw)) := by
  refine ⟨{ st with namespaces := (pfx, P.resolve st.baseURI (unescapeIri raw)) ::
      st.namespaces.filter fun e => e.1 ≠ pfx }, rfl, ?_⟩
  simp [List.lookup]

/-! ## Validation: the document's own examples -/

section Validation

/-- The `rdf:type` predicate as a term. -/
def tType : Term := .iri rdfType
/-- `rdf:first`, `rdf:rest`, `rdf:nil` as terms. -/
def tFirst : Term := .iri rdfFirst
def tRest : Term := .iri rdfRest
def tNil : Term := .iri rdfNil

/-- Parse with the test parameters. -/
def run (doc : Text) : Option (List Triple) := (parse testParams doc).toOption

/-- Example 1 (§1): `@base`, `@prefix`, `;`, `,`, `a`, language tags. -/
def ex1 : Text := cps! r#"@base <http://example.org/> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix foaf: <http://xmlns.com/foaf/0.1/> .
@prefix rel: <http://www.perceive.net/schemas/relationship/> .

<#green-goblin>
    rel:enemyOf <#spiderman> ;
    a foaf:Person ;    # in the context of the Marvel universe
    foaf:name "Green Goblin" .

<#spiderman>
    rel:enemyOf <#green-goblin> ;
    a foaf:Person ;
    foaf:name "Spiderman", "Человек-паук"@ru ."#

theorem ex1_triples : run ex1 = some
    [spo! "http://example.org/#green-goblin" "http://www.perceive.net/schemas/relationship/enemyOf" "http://example.org/#spiderman",
     spo! "http://example.org/#green-goblin" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://xmlns.com/foaf/0.1/Person",
     ⟨iri! "http://example.org/#green-goblin", iri! "http://xmlns.com/foaf/0.1/name", str! "Green Goblin"⟩,
     spo! "http://example.org/#spiderman" "http://www.perceive.net/schemas/relationship/enemyOf" "http://example.org/#green-goblin",
     spo! "http://example.org/#spiderman" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://xmlns.com/foaf/0.1/Person",
     ⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", str! "Spiderman"⟩,
     ⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", lang! "Человек-паук" "ru"⟩] := by
  decide +kernel

/-- Example 2 (§2.1). -/
def ex2 : Text := cps! r#"<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> .
			"#

theorem ex2_triples : run ex2 = some
    [spo! "http://example.org/#spiderman" "http://www.perceive.net/schemas/relationship/enemyOf" "http://example.org/#green-goblin"] := by
  decide +kernel

/-- Example 3 (§2.2): predicate list. -/
def ex3 : Text := cps! r#"<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> ;
				<http://xmlns.com/foaf/0.1/name> "Spiderman" .
			"#

/-- Example 4 (§2.2): the same as simple triples. -/
def ex4 : Text := cps! r#"<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> .
<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> "Spiderman" .
			"#

/-- Example 5 (§2.3): object list. -/
def ex5 : Text := cps! r#"<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> "Spiderman", "Человек-паук"@ru .
			"#

/-- Example 6 (§2.3): the same as simple triples. -/
def ex6 : Text := cps! r#"<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> "Spiderman" .
<http://example.org/#spiderman> <http://xmlns.com/foaf/0.1/name> "Человек-паук"@ru .
			"#

/-- Examples 3 and 4 (and 5 and 6) are "equivalent ways of writing" the same triples. -/
theorem ex3_eq_ex4 : (match run ex3, run ex4 with | some a, some b => sameSet a b | _, _ => false) = true := by
  decide +kernel

theorem ex4_triples : run ex4 = some
    [spo! "http://example.org/#spiderman" "http://www.perceive.net/schemas/relationship/enemyOf" "http://example.org/#green-goblin",
     ⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", str! "Spiderman"⟩] := by
  decide +kernel

theorem ex5_eq_ex6 : run ex5 = run ex6 ∧ run ex6 = some
    [⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", str! "Spiderman"⟩,
     ⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", lang! "Человек-паук" "ru"⟩] := by
  decide +kernel

/-- Example 7 (§2.4): `@prefix` form. -/
def ex7 : Text := cps! r#"@prefix somePrefix: <http://www.perceive.net/schemas/relationship/> .

<http://example.org/#green-goblin> somePrefix:enemyOf <http://example.org/#spiderman> .
				  "#

/-- Example 8 (§2.4): SPARQL `PREFIX` form. -/
def ex8 : Text := cps! r#"PREFIX somePrefix: <http://www.perceive.net/schemas/relationship/>

<http://example.org/#green-goblin> somePrefix:enemyOf <http://example.org/#spiderman> .
				  "#

theorem ex7_eq_ex8 : run ex7 = run ex8 ∧ run ex8 = some
    [spo! "http://example.org/#green-goblin" "http://www.perceive.net/schemas/relationship/enemyOf" "http://example.org/#spiderman"] := by
  decide +kernel

/-- Example 9 (§2.4): all the ways of writing IRIs. -/
def ex9 : Text := cps! r#"# A triple with all absolute IRIs
<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> .

@base <http://one.example/> .
<subject2> <predicate2> <object2> .     # relative IRIs, e.g. http://one.example/subject2

BASE <http://one.example/>
<subject2> <predicate2> <object2> .     # relative IRIs, e.g. http://one.example/subject2

@prefix p: <http://two.example/> .
p:subject3 p:predicate3 p:object3 .     # prefixed name, e.g. http://two.example/subject3

PREFIX p: <http://two.example/>
p:subject3 p:predicate3 p:object3 .     # prefixed name, e.g. http://two.example/subject3

@prefix p: <path/> .                    # prefix p: now stands for http://one.example/path/
p:subject4 p:predicate4 p:object4 .     # prefixed name, e.g. http://one.example/path/subject4

@prefix : <http://another.example/> .    # empty prefix
:subject5 :predicate5 :object5 .        # prefixed name, e.g. http://another.example/subject5

:subject6 a :subject7 .                 # same as :subject6 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> :subject7 .

<http://伝言.example/?user=أكرم&amp;channel=R%26D> a :subject8 . # a multi-script subject IRI .
"#

theorem ex9_triples : run ex9 = some
    [spo! "http://one.example/subject1" "http://one.example/predicate1" "http://one.example/object1",
     spo! "http://one.example/subject2" "http://one.example/predicate2" "http://one.example/object2",
     spo! "http://one.example/subject2" "http://one.example/predicate2" "http://one.example/object2",
     spo! "http://two.example/subject3" "http://two.example/predicate3" "http://two.example/object3",
     spo! "http://two.example/subject3" "http://two.example/predicate3" "http://two.example/object3",
     spo! "http://one.example/path/subject4" "http://one.example/path/predicate4" "http://one.example/path/object4",
     spo! "http://another.example/subject5" "http://another.example/predicate5" "http://another.example/object5",
     spo! "http://another.example/subject6" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://another.example/subject7",
     spo! "http://伝言.example/?user=أكرم&amp;channel=R%26D" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://another.example/subject8"] := by
  decide +kernel

/-- Example 10 (§2.5). -/
def ex10 : Text := cps! r#"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

<http://example.org/#green-goblin> foaf:name "Green Goblin" .

<http://example.org/#spiderman> foaf:name "Spiderman" ."#

theorem ex10_triples : run ex10 = some
    [⟨iri! "http://example.org/#green-goblin", iri! "http://xmlns.com/foaf/0.1/name", str! "Green Goblin"⟩,
     ⟨iri! "http://example.org/#spiderman", iri! "http://xmlns.com/foaf/0.1/name", str! "Spiderman"⟩] := by
  decide +kernel

/-- Example 11 (§2.5.1): quoted literals in all four delimiter forms. -/
def ex11 : Text := cps! r#"@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix show: <http://example.org/vocab/show/> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

show:218 rdfs:label "That Seventies Show"^^xsd:string .            # literal with XML Schema string datatype
show:218 rdfs:label "That Seventies Show"^^<http://www.w3.org/2001/XMLSchema#string> . # same as above
show:218 rdfs:label "That Seventies Show" .                                            # same again
show:218 show:localName "That Seventies Show"@en .                 # literal with a language tag
show:218 show:localName 'Cette Série des Années Soixante-dix'@fr . # literal delimited by single quote
show:218 show:localName "Cette Série des Années Septante"@fr-be .  # literal with a region subtag
show:218 show:blurb '''This is a multi-line                        # literal with embedded new lines and quotes
literal with many quotes (""""")
and up to two sequential apostrophes ('').''' .
"#

theorem ex11_triples : run ex11 = some
    [⟨iri! "http://example.org/vocab/show/218", iri! "http://www.w3.org/2000/01/rdf-schema#label", str! "That Seventies Show"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://www.w3.org/2000/01/rdf-schema#label", str! "That Seventies Show"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://www.w3.org/2000/01/rdf-schema#label", str! "That Seventies Show"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/localName", lang! "That Seventies Show" "en"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/localName", lang! "Cette Série des Années Soixante-dix" "fr"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/localName", lang! "Cette Série des Années Septante" "fr-be"⟩,
     ⟨iri! "http://example.org/vocab/show/218", iri! "http://example.org/vocab/show/blurb", str! "This is a multi-line                        # literal with embedded new lines and quotes\nliteral with many quotes (\"\"\"\"\")\nand up to two sequential apostrophes ('')."⟩] := by
  decide +kernel

/-- Example 12 (§2.5.2): numbers. -/
def ex12 : Text := cps! r#"@prefix : <http://example.org/elements> .                                                                              
<http://en.wikipedia.org/wiki/Helium>                                                                                  
    :atomicNumber 2 ;               # xsd:integer                                                                      
    :atomicMass 4.002602 ;          # xsd:decimal                                                                      
    :specificGravity 1.663E-4 .     # xsd:double                                                                       
				"#

theorem ex12_triples : run ex12 = some
    [⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elementsatomicNumber", typed! "2" "http://www.w3.org/2001/XMLSchema#integer"⟩,
     ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elementsatomicMass", typed! "4.002602" "http://www.w3.org/2001/XMLSchema#decimal"⟩,
     ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elementsspecificGravity", typed! "1.663E-4" "http://www.w3.org/2001/XMLSchema#double"⟩] := by
  decide +kernel

/-- Example 13 (§2.5.3): booleans. -/
def ex13 : Text := cps! r#"@prefix : <http://example.org/stats> .
<http://somecountry.example/census2007>
    :isLandlocked false .           # xsd:boolean"#

theorem ex13_triples : run ex13 = some
    [⟨iri! "http://somecountry.example/census2007", iri! "http://example.org/statsisLandlocked", typed! "false" "http://www.w3.org/2001/XMLSchema#boolean"⟩] := by
  decide +kernel

/-- Example 14 (§2.6): blank node labels. -/
def ex14 : Text := cps! r#"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:alice foaf:knows _:bob .
_:bob foaf:knows _:alice .
"#

theorem ex14_triples : run ex14 = some
    [⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 1⟩,
     ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 0⟩] := by
  decide +kernel

/-- Example 15 (§2.7): `[]` and a nested blank node property list. -/
def ex15 : Text := cps! r#"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

# Someone knows someone else, who has the name "Bob".
[] foaf:knows [ foaf:name "Bob" ] .
"#

theorem ex15_triples : run ex15 = some
    [⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 1⟩,
     ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/name", str! "Bob"⟩] := by
  decide +kernel

/-- Example 16 (§2.7): abbreviated, nested property lists. -/
def ex16 : Text := cps! r#"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

[ foaf:name "Alice" ] foaf:knows [
    foaf:name "Bob" ;
    foaf:knows [
        foaf:name "Eve" ] ;
    foaf:mbox <bob@example.com> ] .
				"#

/-- Example 17 (§2.7): the corresponding simple triples. -/
def ex17 : Text := cps! r#"
_:a <http://xmlns.com/foaf/0.1/name> "Alice" .
_:a <http://xmlns.com/foaf/0.1/knows> _:b .
_:b <http://xmlns.com/foaf/0.1/name> "Bob" .
_:b <http://xmlns.com/foaf/0.1/knows> _:c .
_:c <http://xmlns.com/foaf/0.1/name> "Eve" .
_:b <http://xmlns.com/foaf/0.1/mbox> <bob@example.com> .
				"#

/-- Examples 16 and 17 denote isomorphic graphs (six triples, three blank nodes). -/
theorem ex16_iso_ex17 : isoTriples ((run ex16).getD []) ((run ex17).getD []) = true ∧
    ((run ex16).map List.length) = some 6 := by
  decide +kernel

/-- Example 18 (§2.8): collections, including the empty one. -/
def ex18 : Text := cps! r#"
@prefix : <http://example.org/foo> .
# the object of this triple is the RDF collection blank node
:subject :predicate ( :a :b :c ) .

# an empty collection value - rdf:nil
:subject :predicate2 () .
				"#

theorem ex18_triples : run ex18 = some
    [⟨iri! "http://example.org/foosubject", iri! "http://example.org/foopredicate", .bnode 0⟩,
     ⟨.bnode 0, tFirst, iri! "http://example.org/fooa"⟩,
     ⟨.bnode 0, tRest, .bnode 1⟩,
     ⟨.bnode 1, tFirst, iri! "http://example.org/foob"⟩,
     ⟨.bnode 1, tRest, .bnode 2⟩,
     ⟨.bnode 2, tFirst, iri! "http://example.org/fooc"⟩,
     ⟨.bnode 2, tRest, tNil⟩,
     ⟨iri! "http://example.org/foosubject", iri! "http://example.org/foopredicate2", tNil⟩] := by
  decide +kernel

/-- Example 19 (§3): translation of RDF/XML Syntax example 7. -/
def ex19 : Text := cps! r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix dc: <http://purl.org/dc/elements/1.1/> .
@prefix ex: <http://example.org/stuff/1.0/> .

<http://www.w3.org/TR/rdf-syntax-grammar>
  dc:title "RDF/XML Syntax Specification (Revised)" ;
  ex:editor [
    ex:fullname "Dave Beckett";
    ex:homePage <http://purl.org/net/dajobe/>
  ] ."#

theorem ex19_triples : run ex19 = some
    [⟨iri! "http://www.w3.org/TR/rdf-syntax-grammar", iri! "http://purl.org/dc/elements/1.1/title", str! "RDF/XML Syntax Specification (Revised)"⟩,
     ⟨iri! "http://www.w3.org/TR/rdf-syntax-grammar", iri! "http://example.org/stuff/1.0/editor", .bnode 0⟩,
     ⟨.bnode 0, iri! "http://example.org/stuff/1.0/fullname", str! "Dave Beckett"⟩,
     ⟨.bnode 0, iri! "http://example.org/stuff/1.0/homePage", iri! "http://purl.org/net/dajobe/"⟩] := by
  decide +kernel

/-- Example 20 (§3): a collection of two literals. -/
def ex20 : Text := cps! r#"
PREFIX : <http://example.org/stuff/1.0/>
:a :b ( "apple" "banana" ) .
          "#

/-- Example 21 (§3): "which is short for" explicit `rdf:first`/`rdf:rest`. -/
def ex21 : Text := cps! r#"@prefix : <http://example.org/stuff/1.0/> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
:a :b
  [ rdf:first "apple";
    rdf:rest [ rdf:first "banana";
               rdf:rest rdf:nil ]
  ] ."#

theorem ex20_iso_ex21 : isoTriples ((run ex20).getD []) ((run ex21).getD []) = true ∧
    (run ex20).map List.length = some 5 := by
  decide +kernel

/-- Example 22 (§3): short and long literal forms with newlines. -/
def ex22 : Text := cps! r#"@prefix : <http://example.org/stuff/1.0/> .

:a :b "The first line\nThe second line\n  more" .

:a :b """The first line
The second line
  more""" ."#

theorem ex22_triples : run ex22 = some
    [⟨iri! "http://example.org/stuff/1.0/a", iri! "http://example.org/stuff/1.0/b", str! "The first line\nThe second line\n  more"⟩,
     ⟨iri! "http://example.org/stuff/1.0/a", iri! "http://example.org/stuff/1.0/b", str! "The first line\nThe second line\n  more"⟩] := by
  decide +kernel

/-- Example 23 (§3): a collection as subject. -/
def ex23 : Text := cps! r#"@prefix : <http://example.org/stuff/1.0/> .
(1 2.0 3E1) :p "w" ."#

/-- Example 24 (§3): the expansion of Example 23, as printed (no `@prefix :`). -/
def ex24 : Text := cps! r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
    _:b0  rdf:first  1 ;
          rdf:rest   _:b1 .
    _:b1  rdf:first  2.0 ;
          rdf:rest   _:b2 .
    _:b2  rdf:first  3E1 ;
          rdf:rest   rdf:nil .
    _:b0  :p         "w" . "#

/-- Example 24 as printed uses `:p` without declaring the empty prefix (RDF 1.1 errata 21):
the parser reports an undefined prefix. -/
theorem ex24_as_printed_undefined_prefix :
    (match parse testParams ex24 with | .error (.undefinedPrefix p) => p.isEmpty | _ => false) = true := by
  decide +kernel

/-- Example 24 with the missing `@prefix :` is isomorphic to Example 23. -/
theorem ex23_iso_ex24_fixed :
    isoTriples ((run ex23).getD [])
      ((parse testParams (cps! "@prefix : <http://example.org/stuff/1.0/> .\n" ++ ex24)).toOption.getD []) = true := by
  decide +kernel

/-- Example 25 (§3): nested collections. -/
def ex25 : Text := cps! r#"PREFIX : <http://example.org/stuff/1.0/>
(1 [:p :q] ( 2 ) ) :p2 :q2 ."#

/-- Example 26 (§3): the expansion of Example 25, as printed. -/
def ex26 : Text := cps! r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
    _:b0  rdf:first  1 ;
          rdf:rest   _:b1 .
    _:b1  rdf:first  _:b2 .
    _:b2  :p         :q .
    _:b1  rdf:rest   _:b3 .
    _:b3  rdf:first  _:b4 .
    _:b4  rdf:first  2 ;
          rdf:rest   rdf:nil .
    _:b3  rdf:rest   rdf:nil ."#

/-- Example 26 as printed lacks the `:p2 :q2` triple of Example 25 (RDF 1.1 errata 4) and the
`@prefix :` declaration (errata 21).  With the prefix it is NOT isomorphic to Example 25; with
the prefix and the missing triple it is. -/
theorem ex25_vs_ex26 :
    isoTriples ((run ex25).getD [])
      ((parse testParams (cps! "@prefix : <http://example.org/stuff/1.0/> .\n" ++ ex26)).toOption.getD []) = false ∧
    isoTriples ((run ex25).getD [])
      ((parse testParams (cps! "@prefix : <http://example.org/stuff/1.0/> .\n_:b0 :p2 :q2 .\n" ++ ex26)).toOption.getD []) = true := by
  decide +kernel

/-- Example 27 (§7.4): the parsing example. -/
def ex27 : Text := cps! r#"
@prefix ericFoaf: <http://www.w3.org/People/Eric/ericP-foaf.rdf#> .
@prefix : <http://xmlns.com/foaf/0.1/> .
ericFoaf:ericP :givenName "Eric" ;
              :knows <http://norman.walsh.name/knows/who/dan-brickley> ,
                      [ :mbox <mailto:timbl@w3.org> ] ,
                      <http://getopenid.com/amyvdh> .
          "#

/-- The emitted triples, in order, are exactly those narrated in §7.4:
"Emit an RDF triple: ...ericP givenName "Eric"", knows dan-brickley, knows _:1, _:1 mbox, knows
amyvdh. -/
theorem ex27_triples : run ex27 = some
    [⟨iri! "http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP", iri! "http://xmlns.com/foaf/0.1/givenName", str! "Eric"⟩,
     spo! "http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP" "http://xmlns.com/foaf/0.1/knows" "http://norman.walsh.name/knows/who/dan-brickley",
     ⟨iri! "http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP", iri! "http://xmlns.com/foaf/0.1/knows", .bnode 0⟩,
     ⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/mbox", iri! "mailto:timbl@w3.org"⟩,
     spo! "http://www.w3.org/People/Eric/ericP-foaf.rdf#ericP" "http://xmlns.com/foaf/0.1/knows" "http://getopenid.com/amyvdh"] := by
  decide +kernel

/-- Example 28 (App. A): Turtle embedded in HTML (content of the script element). -/
def ex28 : Text := cps! r#"@prefix dc: <http://purl.org/dc/terms/> .
@prefix frbr: <http://purl.org/vocab/frbr/core#> .

<http://books.example.com/works/45U8QJGZSQKDH8N> a frbr:Work ;
     dc:creator "Wil Wheaton"@en ;
     dc:title "Just a Geek"@en ;
     frbr:realization <http://books.example.com/products/9780596007683.BOOK>,
         <http://books.example.com/products/9780596802189.EBOOK> .

<http://books.example.com/products/9780596007683.BOOK> a frbr:Expression ;
     dc:type <http://books.example.com/product-types/BOOK> .

<http://books.example.com/products/9780596802189.EBOOK> a frbr:Expression ;
     dc:type <http://books.example.com/product-types/EBOOK> .
"#

theorem ex28_nine_triples : (run ex28).map List.length = some 9 := by decide +kernel

/-- Example 29 (App. A): the same with CDATA markers, which are Turtle comments. -/
def ex29 : Text := cps! r#"# <![CDATA[
@prefix frbr: <http://purl.org/vocab/frbr/core#> .

<http://books.example.com/works/45U8QJGZSQKDH8N> a frbr:Work .
# ]]>
"#

theorem ex29_triples : run ex29 = some
    [spo! "http://books.example.com/works/45U8QJGZSQKDH8N" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://purl.org/vocab/frbr/core#Work"] := by
  decide +kernel


/-! Terminals and edge cases of the grammar. -/

/-- §2.5.2 "Example numeric representations": integers, decimals, doubles. -/
theorem numeric_forms :
    INTEGER.accepts (cps! "-5") = true ∧ INTEGER.accepts (cps! "0") = true ∧
    INTEGER.accepts (cps! "010") = true ∧ INTEGER.accepts (cps! "+10") = true ∧
    DECIMAL.accepts (cps! "-5.0") = true ∧ DECIMAL.accepts (cps! ".0") = true ∧
    DECIMAL.accepts (cps! "1.234567890") = true ∧ DECIMAL.accepts (cps! "010.0") = true ∧
    DECIMAL.accepts (cps! "+10.0") = true ∧
    DOUBLE.accepts (cps! "-.5e1") = true ∧ DOUBLE.accepts (cps! "0E0") = true ∧
    DOUBLE.accepts (cps! "1.234567890E0") = true ∧ DOUBLE.accepts (cps! "01e1") = true ∧
    DOUBLE.accepts (cps! "+10e0") = true ∧
    INTEGER.accepts (cps! "1.5") = false ∧ DECIMAL.accepts (cps! "5") = false ∧
    DOUBLE.accepts (cps! "1.5") = false ∧ DOUBLE.accepts (cps! "1e") = false := by
  decide +kernel

/-- Longest match among INTEGER, DECIMAL, DOUBLE (§6.5 notes); Example 23's `(1 2.0 3E1)`. -/
theorem numeric_tokens :
    (lex false (cps! "1 2.0 3E1 +4 -.5 6.e7")).toOption = some
      [.integer (cps! "1"), .decimal (cps! "2.0"), .double (cps! "3E1"), .integer (cps! "+4"),
       .decimal (cps! "-.5"), .double (cps! "6.e7")] := by
  decide +kernel

/-- Statement-final `.`: "1." is INTEGER then `.`, since DECIMAL needs a digit after the point. -/
theorem integer_then_dot :
    (lex false (cps! "<http://a/s> <http://a/p> 1.")).toOption =
      some [.iriref (cps! "http://a/s"), .iriref (cps! "http://a/p"), .integer (cps! "1"), .dot] ∧
    run (cps! "<http://a/s> <http://a/p> 1.5.") =
      some [⟨iri! "http://a/s", iri! "http://a/p", typed! "1.5" "http://www.w3.org/2001/XMLSchema#decimal"⟩] := by
  decide +kernel

/-- §2.4 Note: local parts may have leading digits, non-leading colons and reserved character
escapes; a local name cannot end with `.`. -/
theorem local_name_forms :
    PNAME_LN.accepts (cps! "leg:3032571") = true ∧
    PNAME_LN.accepts (cps! "isbn13:9780136019701") = true ∧
    PNAME_LN.accepts (cps! "og:video:height") = true ∧
    PNAME_LN.accepts (cps! "wgs:lat\\-long") = true ∧
    PNAME_LN.accepts (cps! "ex:%66oo-bar") = true ∧
    PNAME_LN.accepts (cps! "ex:a.b") = true ∧
    PNAME_LN.accepts (cps! "ex:a.") = false ∧
    PNAME_LN.accepts (cps! "ex:%6") = false ∧
    PNAME_LN.accepts (cps! "ex:a\\b") = false ∧
    PNAME_NS.accepts (cps! ":") = true ∧ PNAME_NS.accepts (cps! "p:") = true ∧
    PNAME_NS.accepts (cps! "p.q:") = true ∧ PNAME_NS.accepts (cps! ".p:") = false := by
  decide +kernel

/-- `ex:a.` is the prefixed name `ex:a` followed by the statement terminator. -/
theorem local_name_then_dot :
    (lex false (cps! "ex:a.b. ")).toOption = some [.pnameLn (cps! "ex") (cps! "a.b"), .dot] := by
  decide +kernel

/-- §6.4 Note: %-encoded sequences are not decoded, in IRIREFs and in local names. -/
theorem percent_not_decoded :
    run (cps! "@prefix ex: <http://a.example/> .\n<http://a.example/%66oo-bar> ex:%66oo-bar ex:p .") =
      some [spo! "http://a.example/%66oo-bar" "http://a.example/%66oo-bar" "http://a.example/p"] := by
  decide +kernel

/-- §6.4: reserved character escapes in local names are removed; numeric escapes are processed
in IRIs; string escapes in strings. -/
theorem escapes :
    run (cps! "@prefix wgs: <http://w/> .\nwgs:lat\\-long <http://a/\\u0041\\U00000042> \"\\t\\u00E9\\\"\" .") =
      some [⟨iri! "http://w/lat-long", iri! "http://a/AB", str! "\té\""⟩] := by
  decide +kernel

/-- §6.5 notes: "Keywords in single quotes ('@base', '@prefix', 'a', 'true', 'false') are
case-sensitive.  Keywords in double quotes ("BASE", "PREFIX") are case-insensitive."
`TrUe` is not a boolean (§4). -/
theorem keyword_case :
    conforms (cps! "prefix : <http://a/> :s :p :o .") = true ∧
    conforms (cps! "Prefix : <http://a/> :s :p :o .") = true ∧
    conforms (cps! "@PREFIX : <http://a/> . :s :p :o .") = false ∧
    conforms (cps! "@Base <http://a/> .") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> true .") = true ∧
    conforms (cps! "<http://a/s> <http://a/p> TrUe .") = false ∧
    conforms (cps! "<http://a/s> A <http://a/o> .") = false := by
  decide +kernel

/-- `a` is only a verb, not an object. -/
theorem a_only_verb :
    conforms (cps! "<http://a/s> a <http://a/o> .") = true ∧
    conforms (cps! "<http://a/s> <http://a/p> a .") = false := by decide +kernel

/-- §2.4 Note: `@prefix`/`@base` need a trailing `.`, `PREFIX`/`BASE` must not have one. -/
theorem directive_dots :
    conforms (cps! "@base <http://a/> ") = false ∧
    conforms (cps! "@base <http://a/> .") = true ∧
    conforms (cps! "BASE <http://a/>") = true ∧
    conforms (cps! "BASE <http://a/> .") = false ∧
    conforms (cps! "PREFIX p: <http://a/> p:s p:p p:o .") = true ∧
    conforms (cps! "@prefix p: <http://a/> p:s p:p p:o .") = false := by decide +kernel

/-- §6.3: "Each @base or BASE directive sets a new In-Scope Base URI, relative to the previous
one." -/
theorem base_relative_to_previous :
    run (cps! "@base <http://a/b/> .\n@base <c/> .\n<d> <e> <f> .") =
      some [spo! "http://a/b/c/d" "http://a/b/c/e" "http://a/b/c/f"] := by
  decide +kernel

/-- A prefix that was never declared is an error ("The namespaces map MUST have a corresponding
namespace"). -/
theorem undefined_prefix :
    (match parse testParams (cps! "x:a x:b x:c .") with
     | .error (.undefinedPrefix p) => decide (p = cps! "x") | _ => false) = true := by
  decide +kernel

/-- §2.4: subsequent directives re-map the same prefix label; `PNAME_NS` alone denotes the
namespace IRI. -/
theorem prefix_remap :
    run (cps! "@prefix p: <http://a/> .\np:x p:y p:z .\n@prefix p: <http://b/> .\np:x p: p:z .") =
      some [spo! "http://a/x" "http://a/y" "http://a/z", spo! "http://b/x" "http://b/" "http://b/z"] := by
  decide +kernel

/-- Predicate lists: empty `;` segments are allowed (`(';' (verb objectList)?)*`). -/
theorem predicate_list_semicolons :
    run (cps! "<http://a/s> <http://a/p> <http://a/o> ; ;\n <http://a/q> <http://a/o2> , <http://a/o3> ; .") =
      some [spo! "http://a/s" "http://a/p" "http://a/o", spo! "http://a/s" "http://a/q" "http://a/o2",
            spo! "http://a/s" "http://a/q" "http://a/o3"] := by
  decide +kernel

/-- `blankNodePropertyList predicateObjectList?`: a bracketed list can be a whole statement or
a subject; `[]` (ANON) needs a predicate list; ANON may contain white space and comments. -/
theorem blank_node_forms :
    run (cps! "[ <http://a/p> <http://a/o> ] .") = some [⟨.bnode 0, iri! "http://a/p", iri! "http://a/o"⟩] ∧
    run (cps! "[ <http://a/p> <http://a/o> ] <http://a/q> <http://a/r> .") =
      some [⟨.bnode 0, iri! "http://a/p", iri! "http://a/o"⟩, ⟨.bnode 0, iri! "http://a/q", iri! "http://a/r"⟩] ∧
    run (cps! "[ # comment\n ] <http://a/p> <http://a/o> .") = some [⟨.bnode 0, iri! "http://a/p", iri! "http://a/o"⟩] ∧
    conforms (cps! "[] .") = false ∧
    conforms (cps! "[ ] <http://a/p> [] .") = true := by
  decide +kernel

/-- Blank node labels: the same label is the same node, labels and anonymous nodes are distinct. -/
theorem blank_labels :
    run (cps! "[] <http://a/p> _:x .\n_:x <http://a/p> [] .") =
      some [⟨.bnode 0, iri! "http://a/p", .bnode 1⟩, ⟨.bnode 1, iri! "http://a/p", .bnode 2⟩] := by
  decide +kernel

/-- Turtle blank node labels cannot contain `:` (PN_CHARS_U of Turtle), unlike N-Triples. -/
theorem blank_label_no_colon :
    BLANK_NODE_LABEL.accepts (cps! "_:a.b") = true ∧ BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false ∧
    BLANK_NODE_LABEL.accepts (cps! "_:1a") = true ∧ BLANK_NODE_LABEL.accepts (cps! "_:a.") = false := by
  decide +kernel

/-- Collections: empty list is `rdf:nil`; a collection of one empty collection. -/
theorem collections_edge :
    run (cps! "() <http://a/p> <http://a/o> .") = some [⟨tNil, iri! "http://a/p", iri! "http://a/o"⟩] ∧
    run (cps! "<http://a/s> <http://a/p> (()) .") =
      some [⟨iri! "http://a/s", iri! "http://a/p", .bnode 0⟩, ⟨.bnode 0, tFirst, tNil⟩, ⟨.bnode 0, tRest, tNil⟩] ∧
    conforms (cps! "() .") = false := by
  decide +kernel

/-- Strings: the four delimiter forms and what each may contain (§2.5.1). -/
theorem string_forms :
    run (cps! "<http://a/s> <http://a/p> '''a''b'c''' , \"\"\"x\"\"y\"z\"\"\" , 'it\\'s' , \"\" , '' .") =
      some [⟨iri! "http://a/s", iri! "http://a/p", str! "a''b'c"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", str! "x\"\"y\"z"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", str! "it's"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", str! ""⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", str! ""⟩] ∧
    conforms (cps! "<http://a/s> <http://a/p> \"a\nb\" .") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> \"\"\"a\nb\"\"\" .") = true ∧
    conforms (cps! "<http://a/s> <http://a/p> 'a\nb' .") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> \"a\\xb\" .") = false := by
  decide +kernel

/-- Language tags keep their case ("The characters following the @"): two different terms
(re-states the earlier audit's RDFMODEL-5 witness for Turtle). -/
theorem lang_case_kept :
    run (cps! "<http://a/s> <http://a/p> \"chat\"@fr , \"chat\"@FR .") =
      some [⟨iri! "http://a/s", iri! "http://a/p", lang! "chat" "fr"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", lang! "chat" "FR"⟩] ∧
    lang! "chat" "fr" ≠ lang! "chat" "FR" := by
  decide +kernel

/-- §6.5 last note: "This specification does not define whether a quoted literal followed by
either of these tokens (e.g. "A"@base) is in the Turtle language."  This translation reads
`"A"@base` as a literal with language tag `base` (Observation TTL-3). -/
theorem string_at_base :
    run (cps! "<http://a/s> <http://a/p> \"A\"@base .") =
      some [⟨iri! "http://a/s", iri! "http://a/p", lang! "A" "base"⟩] := by
  decide +kernel

/-- Datatype IRIs may be relative or prefixed names (§2.5.1); the typed literal keeps the
lexical form. -/
theorem datatype_forms :
    run (cps! "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n<http://a/s> <http://a/p> \"5\"^^xsd:integer , \"x\"^^<http://a/dt> .") =
      some [⟨iri! "http://a/s", iri! "http://a/p", typed! "5" "http://www.w3.org/2001/XMLSchema#integer"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", typed! "x" "http://a/dt"⟩] := by
  decide +kernel

/-- No white space between a sign and the number (§6.5 notes). -/
theorem sign_no_space :
    conforms (cps! "<http://a/s> <http://a/p> + 5 .") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> +5 .") = true := by decide +kernel

/-- Unicode in names: `PN_CHARS_BASE` has explicit ranges (Cyrillic prefix and local name). -/
theorem unicode_names :
    run (cps! "@prefix п: <http://a/> .\nп:человек п:p п:o .") =
      some [spo! "http://a/человек" "http://a/p" "http://a/o"] := by
  decide +kernel

/-- Statements that are not Turtle: missing final dot, literal subject, blank predicate,
IRIREF with a space, `{` (TriG only). -/
theorem nonconforming :
    conforms (cps! "<http://a/s> <http://a/p> <http://a/o>") = false ∧
    conforms (cps! "\"x\" <http://a/p> <http://a/o> .") = false ∧
    conforms (cps! "<http://a/s> _:p <http://a/o> .") = false ∧
    conforms (cps! "<http://a/ s> <http://a/p> <http://a/o> .") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> <http://a/o> . {") = false := by
  decide +kernel

/-- Empty and comment-only documents have no triples. -/
theorem empty_documents :
    run [] = some [] ∧ run (cps! "# nothing\n") = some [] ∧ run (cps! "  \n\t") = some [] := by
  decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily.Turtle
