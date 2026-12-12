import Owl2Verify.SemWeb.Full.Rdf12Syntax.Base

/-!
# RDF 1.2 Turtle and RDF 1.2 TriG: terminals, abstract syntax, recogniser

W3C Working Drafts of 11 November 2026 (Turtle) and 26 November 2026 (TriG).  This file
translates the grammars (Turtle 6.5, TriG 4.5), white space (Turtle 6.1, TriG 4.1), comments
(6.2 / 4.2) and the grammar notes ("the longest match is chosen", case-insensitive keywords in
double quotes, no white space inside signed numbers).  The term and triple constructors are in
`TurtleEval`.

The abstract syntax keeps one constructor per alternative of the productions `object`,
`subject`, `rtSubject`, `rtObject`, `ttSubject`, `ttObject` (all of which are sub-sets of the
alternatives of `object`); which alternatives are allowed where is the function `Pos.allows`,
read off the grammar.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-! ## Terminal productions specific to Turtle and TriG -/

/-- `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS | '.')* PN_CHARS)?` (Turtle [58], TriG [63]). -/
def PN_PREFIX : Re := .seq PN_CHARS_BASE (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS))
/-- `PERCENT ::= '%' HEX HEX` (Turtle [61], TriG [66]). -/
def PERCENT : Re := seqs [.chr 0x25, HEX, HEX]
/-- `PN_LOCAL_ESC ::= '\' ('_' | '~' | '.' | '-' | '!' | '$' | '&' | "'" | '(' | ')' | '*' | '+' |
',' | ';' | '=' | '/' | '?' | '#' | '@' | '%')` (Turtle [63], TriG [68]). -/
def PN_LOCAL_ESC : Re := .seq (.chr 0x5C) (.cls (reservedChars.map fun c => (c, c)))
/-- `PLX ::= PERCENT | PN_LOCAL_ESC` (Turtle [60], TriG [65]). -/
def PLX : Re := .alt PERCENT PN_LOCAL_ESC
/-- `PN_LOCAL ::= (PN_CHARS_U | ':' | [0-9] | PLX) ((PN_CHARS | '.' | ':' | PLX)* (PN_CHARS | ':' |
PLX))?` (Turtle [59], TriG [64]). -/
def PN_LOCAL : Re :=
  .seq (alts [PN_CHARS_U, .chr 0x3A, .cls [rDigit], PLX])
    (.opt (.seq (.star (alts [PN_CHARS, .chr 0x2E, .chr 0x3A, PLX])) (alts [PN_CHARS, .chr 0x3A, PLX])))
/-- `PNAME_NS ::= PN_PREFIX? ':'` (Turtle [39], TriG [44]). -/
def PNAME_NS : Re := .seq (.opt PN_PREFIX) (.chr 0x3A)
/-- `PNAME_LN ::= PNAME_NS PN_LOCAL` (Turtle [40], TriG [45]). -/
def PNAME_LN : Re := .seq PNAME_NS PN_LOCAL
def sign : Re := .opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)])
def digits : Re := .plus (.cls [rDigit])
def digitsStar : Re := .star (.cls [rDigit])
/-- `EXPONENT ::= [eE] [+-]? [0-9]+` (Turtle [46], TriG [51]). -/
def EXPONENT : Re := seqs [.cls [(0x45, 0x45), (0x65, 0x65)], sign, digits]
/-- `INTEGER ::= [+-]? [0-9]+` (Turtle [43], TriG [48]). -/
def INTEGER : Re := .seq sign digits
/-- `DECIMAL ::= [+-]? ([0-9]* '.' [0-9]+)` (Turtle [44], TriG [49]). -/
def DECIMAL : Re := seqs [sign, digitsStar, .chr 0x2E, digits]
/-- Turtle [45] `DOUBLE ::= [+-]? (([0-9]+ ('.' [0-9]*)?) | ('.' [0-9]+)) EXPONENT`. -/
def DOUBLE : Re :=
  seqs [sign, .alt (.seq digits (.opt (.seq (.chr 0x2E) digitsStar))) (.seq (.chr 0x2E) digits), EXPONENT]
/-- TriG [50] (and RDF 1.1 Turtle [21]) `DOUBLE ::= [+-]? (([0-9]+ '.' [0-9]* EXPONENT) | ('.'
[0-9]+ EXPONENT) | ([0-9]+ EXPONENT))`: written differently from Turtle [45]. -/
def DOUBLE_TRIG : Re :=
  .seq sign (alts [seqs [digits, .chr 0x2E, digitsStar, EXPONENT], seqs [.chr 0x2E, digits, EXPONENT],
    .seq digits EXPONENT])
/-- `STRING_LITERAL_SINGLE_QUOTE ::= "'" ([^#x27#x5C#x0A#x0D] | ECHAR | UCHAR)* "'"`
(Turtle [48], TriG [53]). -/
def STRING_LITERAL_SINGLE_QUOTE : Re :=
  seqs [.chr 0x27, .star (alts [.ncls [(0x27, 0x27), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)], ECHAR, UCHAR]),
    .chr 0x27]
/-- `STRING_LITERAL_LONG_SINGLE_QUOTE ::= "'''" (("'" | "''")? ([^'\] | ECHAR | UCHAR))* "'''"`
(Turtle [49], TriG [54]). -/
def STRING_LITERAL_LONG_SINGLE_QUOTE : Re :=
  seqs [.str "'''",
    .star (.seq (.opt (.alt (.str "'") (.str "''"))) (alts [.ncls [(0x27, 0x27), (0x5C, 0x5C)], ECHAR, UCHAR])),
    .str "'''"]
/-- `STRING_LITERAL_LONG_QUOTE ::= '"""' (('"' | '""')? ([^"\] | ECHAR | UCHAR))* '"""'`
(Turtle [50], TriG [55]). -/
def STRING_LITERAL_LONG_QUOTE : Re :=
  seqs [.str "\"\"\"",
    .star (.seq (.opt (.alt (.str "\"") (.str "\"\""))) (alts [.ncls [(0x22, 0x22), (0x5C, 0x5C)], ECHAR, UCHAR])),
    .str "\"\"\""]
/-- `ANON ::= '[' WS* ']'` (Turtle [54], TriG [59]). -/
def ANON : Re := seqs [.chr 0x5B, .star WS, .chr 0x5D]

/-! ## Tokens and lexer -/

/-- The four `String` terminals. -/
inductive StrKind where
  | quote | single | longQuote | longSingle
  deriving DecidableEq, Repr

/-- Terminals of the Turtle and TriG grammars (with their text, delimiters removed). -/
inductive Tok where
  | iriref (raw : Text)
  | pnameNS (pfx : Text)
  | pnameLN (pfx loc : Text)
  | bnodeLabel (label : Text)
  | langDir (raw : Text)
  | integer (t : Text) | decimal (t : Text) | double (t : Text)
  | str (k : StrKind) (raw : Text)
  | anon
  | kwA | kwTrue | kwFalse
  | atPrefix | atBase | atVersion | kwPrefix | kwBase | kwVersion | kwGraph
  | dot | semi | comma | lbrack | rbrack | lparen | rparen | hats
  | lbrace | rbrace | ltlt | gtgt | ttOpen | ttClose | tilde | annOpen | annClose
  deriving DecidableEq, Repr

def beforeColon (t : Text) : Text := t.takeWhile fun c => c ≠ 0x3A
def afterColon (t : Text) : Text := (t.dropWhile fun c => c ≠ 0x3A).drop 1

/-- Candidate terminals.  Keywords come before `LANG_DIR`, so `@prefix`, `@base`, `@version`
win the tie with `LANG_DIR` (Turtle grammar note 7 leaves `"A"@base` undefined; the change log
says "@version does not match LANG_DIR").  `trig` adds `"GRAPH"`, `{` and `}`. -/
def candidates (trig : Bool) : List (Re × (Text → Tok)) :=
  [(IRIREF, fun t => .iriref ((t.drop 1).dropLast)),
   (PNAME_LN, fun t => .pnameLN (beforeColon t) (afterColon t)),
   (PNAME_NS, fun t => .pnameNS (beforeColon t)),
   (BLANK_NODE_LABEL, fun t => .bnodeLabel (t.drop 2)),
   (.str "@prefix", fun _ => .atPrefix),
   (.str "@base", fun _ => .atBase),
   (.str "@version", fun _ => .atVersion),
   (LANG_DIR, fun t => .langDir (t.drop 1)),
   (INTEGER, fun t => .integer t),
   (DECIMAL, fun t => .decimal t),
   (if trig then DOUBLE_TRIG else DOUBLE, fun t => .double t),
   (STRING_LITERAL_QUOTE, fun t => .str .quote ((t.drop 1).dropLast)),
   (STRING_LITERAL_SINGLE_QUOTE, fun t => .str .single ((t.drop 1).dropLast)),
   (STRING_LITERAL_LONG_QUOTE, fun t => .str .longQuote (((t.drop 3).reverse.drop 3).reverse)),
   (STRING_LITERAL_LONG_SINGLE_QUOTE, fun t => .str .longSingle (((t.drop 3).reverse.drop 3).reverse)),
   (ANON, fun _ => .anon),
   (.str "a", fun _ => .kwA),
   (.str "true", fun _ => .kwTrue),
   (.str "false", fun _ => .kwFalse),
   (Re.ci "PREFIX", fun _ => .kwPrefix),
   (Re.ci "BASE", fun _ => .kwBase),
   (Re.ci "VERSION", fun _ => .kwVersion),
   (.chr 0x2E, fun _ => .dot),
   (.chr 0x3B, fun _ => .semi),
   (.chr 0x2C, fun _ => .comma),
   (.chr 0x5B, fun _ => .lbrack),
   (.chr 0x5D, fun _ => .rbrack),
   (.chr 0x28, fun _ => .lparen),
   (.chr 0x29, fun _ => .rparen),
   (.str "^^", fun _ => .hats),
   (.str "<<", fun _ => .ltlt),
   (.str ">>", fun _ => .gtgt),
   (.str "<<(", fun _ => .ttOpen),
   (.str ")>>", fun _ => .ttClose),
   (.chr 0x7E, fun _ => .tilde),
   (.str "{|", fun _ => .annOpen),
   (.str "|}", fun _ => .annClose)] ++
  (if trig then [(Re.ci "GRAPH", fun _ => .kwGraph), (.chr 0x7B, fun _ => .lbrace),
     (.chr 0x7D, fun _ => .rbrace)] else [])

def isWS (c : Nat) : Bool := c == 0x20 || c == 0x09 || c == 0x0D || c == 0x0A

/-- White space (`WS`) and comments ("start with a # outside an IRIREF, ... and continue to the
end of line (marked by LF, or CR), or end of file"), which "are treated as white space". -/
def skipWsAux (inComment : Bool) : Text → Text
  | [] => []
  | c :: r =>
      if inComment then (if c == 0x0A || c == 0x0D then skipWsAux false r else skipWsAux true r)
      else if isWS c then skipWsAux false r
      else if c = 0x23 then skipWsAux true r
      else c :: r

def lexAux (trig : Bool) : Nat → Text → Except Err (List Tok)
  | 0, _ => .error .internal
  | n + 1, s =>
      match skipWsAux false s with
      | [] => .ok []
      | s' => match pickLongest (candidates trig) s' with
        | none => .error (.lexical s')
        | some (t, rest) => (lexAux trig n rest).map (t :: ·)

/-- Lex after checking that the document contains only Unicode scalar values (Turtle 6,
TriG 4). -/
def lex (trig : Bool) (d : Text) : Except Err (List Tok) :=
  if allScalar d then lexAux trig (d.length + 1) d else .error .notScalar

/-! ## Abstract syntax -/

/-- `iri ::= IRIREF | PrefixedName`; `PrefixedName ::= PNAME_LN | PNAME_NS`
(Turtle [25]-[26], TriG [30]-[31]); a `PNAME_NS` has an empty local part. -/
inductive Iri where
  | ref (raw : Text)
  | pname (pfx loc : Text)
  deriving DecidableEq, Repr

/-- `BlankNode ::= BLANK_NODE_LABEL | ANON` (Turtle [27], TriG [32]). -/
inductive BNode where
  | label (l : Text)
  | anon
  deriving DecidableEq, Repr

/-- `verb ::= predicate | 'a'`; `predicate ::= iri` (Turtle [14], [16]; TriG [19], [21]). -/
inductive Verb where
  | iri (i : Iri)
  | a
  deriving DecidableEq, Repr

/-- `RDFLiteral ::= String (LANG_DIR | ('^^' iri))?` suffix (Turtle [22], TriG [27]). -/
inductive LitSfx where
  | none
  | langDir (raw : Text)
  | dt (i : Iri)
  deriving DecidableEq, Repr

/-- `literal ::= RDFLiteral | NumericLiteral | BooleanLiteral`;
`NumericLiteral ::= INTEGER | DECIMAL | DOUBLE`; `BooleanLiteral ::= 'true' | 'false'`
(Turtle [18], [21]-[24]; TriG [23], [26]-[29]). -/
inductive Literal where
  | rdf (k : StrKind) (raw : Text) (sfx : LitSfx)
  | integer (t : Text)
  | decimal (t : Text)
  | double (t : Text)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

/-- The optional identifier of `reifier ::= '~' (iri | BlankNode)?` (Turtle [28], TriG [33]). -/
inductive RId where
  | iri (i : Iri)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

mutual
/-- Alternatives of `object` (Turtle [17]): `iri | BlankNode | collection |
blankNodePropertyList | literal | tripleTerm | reifiedTriple`.
* `collection ::= '(' object* ')'` (Turtle [20]);
* `blankNodePropertyList ::= '[' predicateObjectList ']'` (Turtle [19]);
* `tripleTerm ::= '<<(' ttSubject verb ttObject ')>>'` (Turtle [32]);
* `reifiedTriple ::= '<<' rtSubject verb rtObject reifier? '>>'` (Turtle [29]); the last field
  is `none` without reifier, `some none` for a bare `~`, `some (some id)` for `~ id`. -/
inductive Obj where
  | iri (i : Iri)
  | bnode (b : BNode)
  | coll (items : List Obj)
  | bnpl (pol : List PO)
  | lit (l : Literal)
  | tt (s : Obj) (p : Verb) (o : Obj)
  | rt (s : Obj) (p : Verb) (o : Obj) (r : Option (Option RId))
/-- One `verb objectList` of `predicateObjectList ::= verb objectList (';' (verb objectList)?)*`
(Turtle [12]). -/
inductive PO where
  | mk (v : Verb) (objs : List AnnObj)
/-- One `object annotation` of `objectList ::= object annotation (',' object annotation)*`
(Turtle [13]). -/
inductive AnnObj where
  | mk (o : Obj) (ann : List AnnItem)
/-- `annotation ::= (reifier | annotationBlock)*` (Turtle [35]);
`annotationBlock ::= '{|' predicateObjectList '|}'` (Turtle [36]). -/
inductive AnnItem where
  | reifier (r : Option RId)
  | block (pol : List PO)
end

/-- `triples ::= (subject predicateObjectList) | (blankNodePropertyList predicateObjectList?) |
(reifiedTriple predicateObjectList?)` (Turtle [11], TriG [16]): the subject node and the
(possibly empty, in the last two alternatives) predicate-object list. -/
structure Triples where
  subj : Obj
  pol : List PO

/-- `directive ::= prefixID | base | version | sparqlPrefix | sparqlBase | sparqlVersion`
(Turtle [3]-[10], TriG [8]-[15]); `sparql` records the SPARQL-style (keyword) form. -/
inductive Directive where
  | pfx (sparql : Bool) (p : Text) (iriRaw : Text)
  | base (sparql : Bool) (iriRaw : Text)
  | version (sparql : Bool) (k : StrKind) (raw : Text)
  deriving DecidableEq, Repr

/-- `statement ::= directive | (triples '.')` (Turtle [2]). -/
inductive Statement where
  | dir (d : Directive)
  | triples (t : Triples)

/-- TriG `directive | block` (TriG [1]-[4]): a block is a triple statement in the default graph
(`triplesOrGraph` without graph, `triples2`) or a graph statement (`wrappedGraph`, labelled or
not, with or without `GRAPH`). -/
inductive TrigStatement where
  | dir (d : Directive)
  | triples (t : Triples)
  | graph (label : Option Obj) (body : List Triples)

/-! ## Recogniser -/

/-- Positions in which a node may occur, and the alternatives allowed there:
`subject ::= iri | BlankNode | collection` [15]; `object` [17] (all);
`rtSubject ::= iri | BlankNode | reifiedTriple` [30];
`rtObject ::= iri | BlankNode | literal | tripleTerm | reifiedTriple` [31];
`ttSubject ::= iri | BlankNode` [33]; `ttObject ::= iri | BlankNode | literal | tripleTerm` [34]. -/
inductive Pos where
  | subject | object | rtSubject | rtObject | ttSubject | ttObject
  deriving DecidableEq, Repr

/-- The non-terminal alternatives beyond `iri | BlankNode`. -/
inductive Alt where
  | coll | bnpl | lit | tt | rt
  deriving DecidableEq, Repr

def Pos.allows : Pos → Alt → Bool
  | .subject, .coll => true
  | .object, _ => true
  | .rtSubject, .rt => true
  | .rtObject, .lit => true
  | .rtObject, .tt => true
  | .rtObject, .rt => true
  | .ttObject, .lit => true
  | .ttObject, .tt => true
  | _, _ => false

def tokIri : Tok → Option Iri
  | .iriref r => some (.ref r)
  | .pnameLN p l => some (.pname p l)
  | .pnameNS p => some (.pname p [])
  | _ => none

/-- `verb`. -/
def pVerb : List Tok → Option (Verb × List Tok)
  | .kwA :: ts => some (.a, ts)
  | t :: ts => (tokIri t).map fun i => (.iri i, ts)
  | [] => none

def startsVerb : List Tok → Bool
  | t :: _ => t == .kwA || (tokIri t).isSome
  | [] => false

/-- `iri | BlankNode` for a reifier identifier and for `labelOrSubject` (TriG [7]). -/
def pRId : List Tok → Option (RId × List Tok)
  | .bnodeLabel l :: ts => some (.bnode (.label l), ts)
  | .anon :: ts => some (.bnode .anon, ts)
  | t :: ts => (tokIri t).map fun i => (.iri i, ts)
  | [] => none

/-- `literal` (all three kinds). -/
def pLiteral : List Tok → Option (Literal × List Tok)
  | .str k raw :: .langDir t :: ts => some (.rdf k raw (.langDir t), ts)
  | .str k raw :: .hats :: t :: ts => (tokIri t).map fun i => (.rdf k raw (.dt i), ts)
  | .str _ _ :: .hats :: _ => none
  | .str k raw :: ts => some (.rdf k raw .none, ts)
  | .integer t :: ts => some (.integer t, ts)
  | .decimal t :: ts => some (.decimal t, ts)
  | .double t :: ts => some (.double t, ts)
  | .kwTrue :: ts => some (.boolean true, ts)
  | .kwFalse :: ts => some (.boolean false, ts)
  | _ => none

mutual
/-- A node in position `pos`.  Fuel bounds the nesting depth. -/
def pNode : Nat → Pos → List Tok → Option (Obj × List Tok)
  | 0, _, _ => none
  | n + 1, pos, ts =>
    match ts with
    | [] => none
    | t :: rest =>
      match tokIri t with
      | some i => some (.iri i, rest)
      | none =>
        match t with
        | .bnodeLabel l => some (.bnode (.label l), rest)
        | .anon => some (.bnode .anon, rest)
        | .lparen =>
            if pos.allows .coll then
              match pItems n rest with
              | some (os, r) => some (.coll os, r)
              | none => none
            else none
        | .lbrack =>
            if pos.allows .bnpl then
              match pPOL n rest with
              | some (pol, .rbrack :: r) => some (.bnpl pol, r)
              | _ => none
            else none
        | .ltlt => if pos.allows .rt then pRT n rest else none
        | .ttOpen => if pos.allows .tt then pTT n rest else none
        | _ =>
            if pos.allows .lit then
              match pLiteral ts with
              | some (l, r) => some (.lit l, r)
              | none => none
            else none

/-- `object*` up to `')'`. -/
def pItems : Nat → List Tok → Option (List Obj × List Tok)
  | 0, _ => none
  | _ + 1, .rparen :: r => some ([], r)
  | n + 1, ts =>
      match pNode n .object ts with
      | none => none
      | some (o, r) => match pItems n r with
        | some (os, r') => some (o :: os, r')
        | none => none

/-- After `'<<'`: `rtSubject verb rtObject reifier? '>>'`. -/
def pRT : Nat → List Tok → Option (Obj × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pNode n .rtSubject ts with
    | none => none
    | some (s, ts) => match pVerb ts with
      | none => none
      | some (v, ts) => match pNode n .rtObject ts with
        | none => none
        | some (o, ts) => match ts with
          | .gtgt :: r => some (.rt s v o none, r)
          | .tilde :: r =>
              match pRId r with
              | some (i, .gtgt :: r') => some (.rt s v o (some (some i)), r')
              | _ => match r with
                | .gtgt :: r' => some (.rt s v o (some none), r')
                | _ => none
          | _ => none

/-- After `'<<('`: `ttSubject verb ttObject ')>>'`. -/
def pTT : Nat → List Tok → Option (Obj × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pNode n .ttSubject ts with
    | none => none
    | some (s, ts) => match pVerb ts with
      | none => none
      | some (v, ts) => match pNode n .ttObject ts with
        | some (o, .ttClose :: r) => some (.tt s v o, r)
        | _ => none

/-- `predicateObjectList ::= verb objectList (';' (verb objectList)?)*`. -/
def pPOL : Nat → List Tok → Option (List PO × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pVerb ts with
    | none => none
    | some (v, ts) => match pObjectList n ts with
      | none => none
      | some (os, ts) => match pPOLTail n ts with
        | some (rest, r) => some (.mk v os :: rest, r)
        | none => none

/-- `(';' (verb objectList)?)*`. -/
def pPOLTail : Nat → List Tok → Option (List PO × List Tok)
  | 0, _ => none
  | n + 1, .semi :: ts =>
      if startsVerb ts then
        match pVerb ts with
        | none => none
        | some (v, ts) => match pObjectList n ts with
          | none => none
          | some (os, ts) => match pPOLTail n ts with
            | some (rest, r) => some (.mk v os :: rest, r)
            | none => none
      else pPOLTail n ts
  | _ + 1, ts => some ([], ts)

/-- `objectList ::= object annotation (',' object annotation)*`. -/
def pObjectList : Nat → List Tok → Option (List AnnObj × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pNode n .object ts with
    | none => none
    | some (o, ts) => match pAnnotation n ts with
      | none => none
      | some (ann, .comma :: r) => match pObjectList n r with
        | some (rest, r') => some (.mk o ann :: rest, r')
        | none => none
      | some (ann, r) => some ([.mk o ann], r)

/-- `annotation ::= (reifier | annotationBlock)*`. -/
def pAnnotation : Nat → List Tok → Option (List AnnItem × List Tok)
  | 0, _ => none
  | n + 1, .tilde :: r =>
      let (i, r') := match pRId r with
        | some (i, r') => (some i, r')
        | none => (none, r)
      match pAnnotation n r' with
      | some (rest, r'') => some (.reifier i :: rest, r'')
      | none => none
  | n + 1, .annOpen :: r =>
      match pPOL n r with
      | some (pol, .annClose :: r') => match pAnnotation n r' with
        | some (rest, r'') => some (.block pol :: rest, r'')
        | none => none
      | _ => none
  | _ + 1, ts => some ([], ts)
end

/-- `triples` (Turtle [11], TriG [16]). -/
def pTriples (n : Nat) (ts : List Tok) : Option (Triples × List Tok) :=
  match ts with
  | .lbrack :: _ | .ltlt :: _ =>
      match pNode n .object ts with
      | none => none
      | some (s, r) =>
          if startsVerb r then (pPOL n r).map fun (pol, r') => (⟨s, pol⟩, r')
          else some (⟨s, []⟩, r)
  | _ =>
      match pNode n .subject ts with
      | none => none
      | some (s, r) => (pPOL n r).map fun (pol, r') => (⟨s, pol⟩, r')

/-- `VersionSpecifier ::= STRING_LITERAL_QUOTE | STRING_LITERAL_SINGLE_QUOTE` (Turtle [10]). -/
def isVersionSpec : StrKind → Bool
  | .quote => true
  | .single => true
  | _ => false

/-- `directive` (Turtle [3]-[9]). -/
def pDirective : List Tok → Option (Directive × List Tok)
  | .atPrefix :: .pnameNS p :: .iriref i :: .dot :: r => some (.pfx false p i, r)
  | .atBase :: .iriref i :: .dot :: r => some (.base false i, r)
  | .atVersion :: .str k raw :: .dot :: r =>
      if isVersionSpec k then some (.version false k raw, r) else none
  | .kwPrefix :: .pnameNS p :: .iriref i :: r => some (.pfx true p i, r)
  | .kwBase :: .iriref i :: r => some (.base true i, r)
  | .kwVersion :: .str k raw :: r =>
      if isVersionSpec k then some (.version true k raw, r) else none
  | _ => none

def startsDirective : List Tok → Bool
  | .atPrefix :: _ | .atBase :: _ | .atVersion :: _ | .kwPrefix :: _ | .kwBase :: _
  | .kwVersion :: _ => true
  | _ => false

/-- `statement ::= directive | (triples '.')` (Turtle [2]). -/
def pStatement (n : Nat) (ts : List Tok) : Option (Statement × List Tok) :=
  if startsDirective ts then (pDirective ts).map fun (d, r) => (.dir d, r)
  else match pTriples n ts with
    | some (t, .dot :: r) => some (.triples t, r)
    | _ => none

/-- `turtleDoc ::= statement*` (Turtle [1]). -/
def pDoc (n : Nat) : Nat → List Tok → Option (List Statement)
  | 0, _ => none
  | _, [] => some []
  | k + 1, ts => match pStatement n ts with
    | some (s, r) => (pDoc n k r).map (s :: ·)
    | none => none

/-- Turtle syntax: lex and parse from `turtleDoc`. -/
def parseTurtle (d : Text) : Except Err (List Statement) :=
  match lex false d with
  | .error e => .error e
  | .ok ts => match pDoc (ts.length + 1) (ts.length + 1) ts with
    | some ss => .ok ss
    | none => .error .syntax

/-! ### TriG (TriG 4.5) -/

/-- `triplesBlock ::= triples ('.' triplesBlock?)?` (TriG [6]). -/
def pTriplesBlock (n : Nat) : Nat → List Tok → Option (List Triples × List Tok)
  | 0, _ => none
  | k + 1, ts =>
      match pTriples n ts with
      | none => none
      | some (t, .dot :: r) =>
          match r with
          | .rbrace :: _ => some ([t], r)
          | _ => (pTriplesBlock n k r).map fun (rest, r') => (t :: rest, r')
      | some (t, r) => some ([t], r)

/-- `wrappedGraph ::= '{' triplesBlock? '}'` (TriG [5]). -/
def pWrappedGraph (n : Nat) : List Tok → Option (List Triples × List Tok)
  | .lbrace :: .rbrace :: r => some ([], r)
  | .lbrace :: ts => match pTriplesBlock n (ts.length + 1) ts with
    | some (tb, .rbrace :: r) => some (tb, r)
    | _ => none
  | _ => none

/-- `labelOrSubject ::= iri | BlankNode` (TriG [7]). -/
def ridObj : RId → Obj
  | .iri i => .iri i
  | .bnode b => .bnode b

/-- `block ::= triplesOrGraph | wrappedGraph | triples2 | ("GRAPH" labelOrSubject wrappedGraph)`
(TriG [2]); `triplesOrGraph ::= (labelOrSubject (wrappedGraph | (predicateObjectList '.'))) |
(reifiedTriple predicateObjectList? '.')` [3]; `triples2 ::= (blankNodePropertyList
predicateObjectList? '.') | (collection predicateObjectList '.')` [4]. -/
def pBlock (n : Nat) (ts : List Tok) : Option (TrigStatement × List Tok) :=
  match ts with
  | .kwGraph :: r =>
      match pRId r with
      | none => none
      | some (l, r) => (pWrappedGraph n r).map fun (b, r') => (.graph (some (ridObj l)) b, r')
  | .lbrace :: _ => (pWrappedGraph n ts).map fun (b, r') => (.graph none b, r')
  | .ltlt :: _ | .lbrack :: _ =>
      match pTriples n ts with
      | some (t, .dot :: r) => some (.triples t, r)
      | _ => none
  | .lparen :: _ =>
      match pNode n .subject ts with
      | none => none
      | some (s, r) => match pPOL n r with
        | some (pol, .dot :: r') => some (.triples ⟨s, pol⟩, r')
        | _ => none
  | _ =>
      match pRId ts with
      | none => none
      | some (l, r) =>
          match r with
          | .lbrace :: _ => (pWrappedGraph n r).map fun (b, r') => (.graph (some (ridObj l)) b, r')
          | _ => match pPOL n r with
            | some (pol, .dot :: r') => some (.triples ⟨ridObj l, pol⟩, r')
            | _ => none

/-- `trigDoc ::= (directive | block)*` (TriG [1]). -/
def pTrigDoc (n : Nat) : Nat → List Tok → Option (List TrigStatement)
  | 0, _ => none
  | _, [] => some []
  | k + 1, ts =>
      if startsDirective ts then
        match pDirective ts with
        | some (d, r) => (pTrigDoc n k r).map (.dir d :: ·)
        | none => none
      else match pBlock n ts with
        | some (b, r) => (pTrigDoc n k r).map (b :: ·)
        | none => none

/-- TriG syntax: lex and parse from `trigDoc`. -/
def parseTrig (d : Text) : Except Err (List TrigStatement) :=
  match lex true d with
  | .error e => .error e
  | .ok ts => match pTrigDoc (ts.length + 1) (ts.length + 1) ts with
    | some ss => .ok ss
    | none => .error .syntax

end Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax
