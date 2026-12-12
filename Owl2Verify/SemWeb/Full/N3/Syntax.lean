import Owl2Verify.SemWeb.Full.N3.Base

/-!
# Notation3 Language (W3C N3 CG): tokeniser, syntax trees, recursive-descent parser

Section "EBNF Grammar" of https://w3c.github.io/N3/spec/ (grammar page `grammar/n3.html`
included by the specification; saved copies `src/spec-cg.html`, `src/grammar-n3.html`).
Productions [1]-[30] become the syntax tree types below and the parser functions `p*`.

Modelling notes:
* Tokenisation: white space (`WS`) and comments (`COMMENT`) are skipped ("@pass"); at every
  position the longest match among the terminals is taken, ties going to the earlier candidate
  (keywords before `LANGTAG`).  The grammar page does not state a tokenisation rule; this is the
  Turtle rule (Observation 5 for the consequence with `IPLSTART`).
* The parser is recursive descent with fuel `4 * (tokens) + 8`; each call consumes a token or
  passes through a bounded number of non-consuming layers.
* `path ::= pathItem ( ("!" path) | ("^" path) )?` is stored flat, as the head item followed by
  the (direction, item) steps; both resolution algorithms of the specification work on that
  sequence.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- String delimiter forms (`[32] STRING`). -/
inductive StrKind where
  | quote | single | longSingle | longQuote
  deriving DecidableEq, Repr

/-- Terminal symbols, with the text the later stages need. -/
inductive Tok where
  | iriref (raw : Text)
  | pnameNs (pfx : Text)
  | pnameLn (pfx loc : Text)
  | blankLabel (label : Text)
  | langtag (tag : Text)
  | integer (lex : Text) | decimal (lex : Text) | double (lex : Text)
  | str (kind : StrKind) (raw : Text)
  | anon | iplStart
  | qvar (name : Text)
  | kwTrue | kwFalse
  | atPrefix | atBase | sparqlPrefix | sparqlBase
  | kwA | kwHas | kwIs | kwOf
  | eq | impliedBy | implies | inverse
  | dot | semi | comma | lbrack | rbrack | lparen | rparen | lbrace | rbrace
  | bang | hat | hathat
  deriving DecidableEq, Repr

def beforeColon (t : Text) : Text := t.takeWhile fun c => c ≠ 0x3A

/-- Candidate terminals, in tie-breaking order. -/
def candidates : List (Re × (Text → Tok)) :=
  [ (Re.str "@prefix", fun _ => .atPrefix),
    (Re.str "@base", fun _ => .atBase),
    (IRIREF, fun t => .iriref ((t.drop 1).dropLast)),
    (PNAME_LN, fun t => let p := beforeColon t; .pnameLn p (t.drop (p.length + 1))),
    (PNAME_NS, fun t => .pnameNs (t.dropLast)),
    (BLANK_NODE_LABEL, fun t => .blankLabel (t.drop 2)),
    (LANGTAG, fun t => .langtag (t.drop 1)),
    (QUICK_VAR_NAME, fun t => .qvar (t.drop 1)),
    (DOUBLE, .double), (DECIMAL, .decimal), (INTEGER, .integer),
    (STRING_LITERAL_LONG_QUOTE, fun t => .str .longQuote ((t.drop 3).dropLast.dropLast.dropLast)),
    (STRING_LITERAL_LONG_SINGLE_QUOTE, fun t => .str .longSingle ((t.drop 3).dropLast.dropLast.dropLast)),
    (STRING_LITERAL_QUOTE, fun t => .str .quote ((t.drop 1).dropLast)),
    (STRING_LITERAL_SINGLE_QUOTE, fun t => .str .single ((t.drop 1).dropLast)),
    (ANON, fun _ => .anon), (IPLSTART, fun _ => .iplStart),
    (Re.str "true", fun _ => .kwTrue), (Re.str "false", fun _ => .kwFalse),
    (Re.str "a", fun _ => .kwA), (Re.str "has", fun _ => .kwHas),
    (Re.str "is", fun _ => .kwIs), (Re.str "of", fun _ => .kwOf),
    (BASE, fun _ => .sparqlBase), (PREFIX, fun _ => .sparqlPrefix),
    (Re.str "=>", fun _ => .implies), (Re.str "<=", fun _ => .impliedBy),
    (Re.str "<-", fun _ => .inverse), (Re.str "=", fun _ => .eq),
    (Re.str ".", fun _ => .dot), (Re.str ";", fun _ => .semi), (Re.str ",", fun _ => .comma),
    (Re.str "[", fun _ => .lbrack), (Re.str "]", fun _ => .rbrack),
    (Re.str "(", fun _ => .lparen), (Re.str ")", fun _ => .rparen),
    (Re.str "{", fun _ => .lbrace), (Re.str "}", fun _ => .rbrace),
    (Re.str "!", fun _ => .bang), (Re.str "^^", fun _ => .hathat), (Re.str "^", fun _ => .hat) ]

/-- "@pass ( WS | COMMENT )*": skip white space and comments ("Comments ... continue until the
end of the line (indicated by \r, \n or \f) or end of file"). -/
def skipWs (inComment : Bool) : Text → Text
  | [] => []
  | c :: s =>
      if inComment then (if c = 0xA ∨ c = 0xD ∨ c = 0xC then skipWs false s else skipWs true s)
      else if c = 0x20 ∨ c = 0x9 ∨ c = 0xA ∨ c = 0xD then skipWs false s
      else if c = 0x23 then skipWs true s
      else c :: s

/-- Tokeniser errors. -/
inductive LexErr where
  | noToken (rest : Text)
  deriving Repr

/-- Tokeniser; fuel: one unit per token. -/
def lexAux : Nat → Text → Except LexErr (List Tok)
  | 0, s => if (skipWs false s).isEmpty then .ok [] else .error (.noToken s)
  | n + 1, s =>
      match skipWs false s with
      | [] => .ok []
      | s' =>
        match pickLongest candidates s' with
        | none => .error (.noToken s')
        | some (tok, rem) => (lexAux n rem).map (tok :: ·)

def lex (doc : Text) : Except LexErr (List Tok) := lexAux (doc.length + 1) doc

/-! ## Syntax trees (productions [1]-[30]) -/

/-- `[27] iri ::= IRIREF | prefixedName`, `[28] prefixedName ::= PNAME_LN | PNAME_NS`. -/
inductive IriTok where
  | ref (raw : Text)
  | pname (pfx loc : Text)
  deriving DecidableEq, Repr

/-- `[29] blankNode ::= BLANK_NODE_LABEL | ANON`. -/
inductive BNodeTok where
  | label (l : Text)
  | anon
  deriving DecidableEq, Repr

/-- The optional part of `[26] rdfLiteral ::= STRING ( LANGTAG | ( "^^" iri ) )?`. -/
inductive LitSuffix where
  | none
  | lang (tag : Text)
  | dt (i : IriTok)
  deriving DecidableEq, Repr

/-- `[19] literal ::= rdfLiteral | numericLiteral | BOOLEAN_LITERAL`,
`[25] numericLiteral ::= DOUBLE | DECIMAL | INTEGER`. -/
inductive LitTok where
  | rdf (kind : StrKind) (raw : Text) (sfx : LitSuffix)
  | integer (lex : Text) | decimal (lex : Text) | double (lex : Text)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

mutual
/-- `[18] pathItem ::= iri | blankNode | quickVar | collection | blankNodePropertyList |
iriPropertyList | literal | formula`, with `[20]`-`[23]` inlined. -/
inductive PathItem where
  | iri (i : IriTok)
  | blank (b : BNodeTok)
  | qvar (name : Text)
  | coll (xs : List Path)
  | bnpl (pol : List POItem)
  | ipl (i : IriTok) (pol : List POItem)
  | lit (l : LitTok)
  | formula (content : List Stmt)
/-- `[16] expression ::= path`, `[17] path ::= pathItem ( ("!" path) | ("^" path) )?`, stored
as head and steps (`true` = `!`, `false` = `^`). -/
inductive Path where
  | mk (head : PathItem) (steps : List PathStep)
/-- One `!`/`^` step of a path. -/
inductive PathStep where
  | mk (fwd : Bool) (item : PathItem)
/-- `[12] verb ::= predicate | "a" | ( "has" expression ) | ( "is" expression "of" ) | "=" | "<="
| "=>"` and `[14] predicate ::= expression | ( "<-" expression )`. -/
inductive Verb where
  | pred (e : Path)
  | inv (e : Path)
  | a
  | has (e : Path)
  | isOf (e : Path)
  | eq
  | impliedBy
  | implies
/-- One `verb objectList` of `[10] predicateObjectList`; `[11] objectList ::= object ( ","
object )*`, `[15] object ::= expression`. -/
inductive POItem where
  | mk (v : Verb) (objs : List Path)
/-- `[2] n3Statement ::= n3Directive | triples`, `[3]`-`[8]` directives (`sparql = true` for
`[5] sparqlBase`, `[6] sparqlPrefix`), `[9] triples ::= subject predicateObjectList?`. -/
inductive Stmt where
  | prefixID (sparql : Bool) (pfx : Text) (iri : Text)
  | base (sparql : Bool) (iri : Text)
  | triples (subj : Path) (pol : List POItem)
end

/-- `[1] n3Doc ::= ( ( n3Statement "." ) | sparqlDirective )*`. -/
abbrev N3Doc := List Stmt

/-! ## Parser -/

def pIri : List Tok → Option (IriTok × List Tok)
  | .iriref r :: ts => some (.ref r, ts)
  | .pnameLn p l :: ts => some (.pname p l, ts)
  | .pnameNs p :: ts => some (.pname p [], ts)
  | _ => none

def pLiteral : List Tok → Option (LitTok × List Tok)
  | .str k r :: .langtag t :: ts => some (.rdf k r (.lang t), ts)
  | .str k r :: .hathat :: ts =>
      match pIri ts with
      | some (i, ts') => some (.rdf k r (.dt i), ts')
      | none => none
  | .str k r :: ts => some (.rdf k r .none, ts)
  | .integer l :: ts => some (.integer l, ts)
  | .decimal l :: ts => some (.decimal l, ts)
  | .double l :: ts => some (.double l, ts)
  | .kwTrue :: ts => some (.boolean true, ts)
  | .kwFalse :: ts => some (.boolean false, ts)
  | _ => none

/-- Tokens that can start a `pathItem`. -/
def startsPathItem : List Tok → Bool
  | t :: _ => match t with
    | .iriref _ | .pnameLn .. | .pnameNs _ | .blankLabel _ | .anon | .qvar _ | .lparen | .lbrack
    | .iplStart | .str .. | .integer _ | .decimal _ | .double _ | .kwTrue | .kwFalse | .lbrace => true
    | _ => false
  | [] => false

/-- Tokens that can start a `verb`. -/
def startsVerb (ts : List Tok) : Bool :=
  match ts with
  | .kwA :: _ | .kwHas :: _ | .kwIs :: _ | .eq :: _ | .impliedBy :: _ | .implies :: _ | .inverse :: _ => true
  | _ => startsPathItem ts

/-- `[4] sparqlDirective`, `[5] sparqlBase ::= BASE IRIREF`, `[6] sparqlPrefix ::= PREFIX
PNAME_NS IRIREF`. -/
def pSparqlDirective : List Tok → Option (Stmt × List Tok)
  | .sparqlBase :: .iriref r :: ts => some (.base true r, ts)
  | .sparqlPrefix :: .pnameNs p :: .iriref r :: ts => some (.prefixID true p r, ts)
  | _ => none

mutual
def pPathItem : Nat → List Tok → Option (PathItem × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .blankLabel l :: ts' => some (.blank (.label l), ts')
    | .anon :: ts' => some (.blank .anon, ts')
    | .qvar v :: ts' => some (.qvar v, ts')
    | .lparen :: ts' =>
        match pColl n ts' with
        | some (xs, ts'') => some (.coll xs, ts'')
        | none => none
    | .lbrack :: ts' =>
        match pPOL n ts' with
        | some (pol, .rbrack :: ts'') => some (.bnpl pol, ts'')
        | _ => none
    | .iplStart :: ts' =>
        match pIri ts' with
        | some (i, ts'') =>
            match pPOL n ts'' with
            | some (pol, .rbrack :: r) => some (.ipl i pol, r)
            | _ => none
        | none => none
    | .lbrace :: ts' =>
        match pFormula n ts' with
        | some (c, ts'') => some (.formula c, ts'')
        | none => none
    | _ =>
      match pIri ts with
      | some (i, ts') => some (.iri i, ts')
      | none =>
        match pLiteral ts with
        | some (l, ts') => some (.lit l, ts')
        | none => none
/-- `[17] path`, collecting the steps. -/
def pPath : Nat → List Tok → Option (Path × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pPathItem n ts with
    | some (h, ts') =>
        match pSteps n ts' with
        | some (st, ts'') => some (.mk h st, ts'')
        | none => none
    | none => none
def pSteps : Nat → List Tok → Option (List PathStep × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .bang :: ts' =>
        match pPathItem n ts' with
        | some (i, ts'') =>
            match pSteps n ts'' with
            | some (st, r) => some (.mk true i :: st, r)
            | none => none
        | none => none
    | .hat :: ts' =>
        match pPathItem n ts' with
        | some (i, ts'') =>
            match pSteps n ts'' with
            | some (st, r) => some (.mk false i :: st, r)
            | none => none
        | none => none
    | _ => some ([], ts)
/-- `[22] collection ::= "(" object* ")"` (after the opening parenthesis). -/
def pColl : Nat → List Tok → Option (List Path × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rparen :: ts' => some ([], ts')
    | _ =>
      match pPath n ts with
      | some (x, ts') =>
          match pColl n ts' with
          | some (xs, r) => some (x :: xs, r)
          | none => none
      | none => none
def pVerb : Nat → List Tok → Option (Verb × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .kwA :: ts' => some (.a, ts')
    | .eq :: ts' => some (.eq, ts')
    | .impliedBy :: ts' => some (.impliedBy, ts')
    | .implies :: ts' => some (.implies, ts')
    | .kwHas :: ts' =>
        match pPath n ts' with
        | some (e, r) => some (.has e, r)
        | none => none
    | .kwIs :: ts' =>
        match pPath n ts' with
        | some (e, .kwOf :: r) => some (.isOf e, r)
        | _ => none
    | .inverse :: ts' =>
        match pPath n ts' with
        | some (e, r) => some (.inv e, r)
        | none => none
    | _ =>
        match pPath n ts with
        | some (e, r) => some (.pred e, r)
        | none => none
/-- `[11] objectList`. -/
def pObjects : Nat → List Tok → Option (List Path × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pPath n ts with
    | some (o, .comma :: ts') =>
        match pObjects n ts' with
        | some (os, r) => some (o :: os, r)
        | none => none
    | some (o, ts') => some ([o], ts')
    | none => none
/-- `[10] predicateObjectList ::= verb objectList ( ";" ( verb objectList )? )*`. -/
def pPOL : Nat → List Tok → Option (List POItem × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pVerb n ts with
    | some (v, ts') =>
        match pObjects n ts' with
        | some (os, ts'') =>
            match pPOLTail n ts'' with
            | some (rest, r) => some (.mk v os :: rest, r)
            | none => none
        | none => none
    | none => none
def pPOLTail : Nat → List Tok → Option (List POItem × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .semi :: ts' =>
        if startsVerb ts' then
          match pVerb n ts' with
          | some (v, ts'') =>
              match pObjects n ts'' with
              | some (os, r) =>
                  match pPOLTail n r with
                  | some (rest, r') => some (.mk v os :: rest, r')
                  | none => none
              | none => none
          | none => none
        else pPOLTail n ts'
    | _ => some ([], ts)
/-- `[2] n3Statement` (directives `[7] prefixID`, `[8] base`, or `[9] triples`). -/
def pN3Statement : Nat → List Tok → Option (Stmt × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .atPrefix :: .pnameNs p :: .iriref r :: ts' => some (.prefixID false p r, ts')
    | .atBase :: .iriref r :: ts' => some (.base false r, ts')
    | _ =>
      match pPath n ts with
      | some (s, ts') =>
          if startsVerb ts' then
            match pPOL n ts' with
            | some (pol, r) => some (.triples s pol, r)
            | none => none
          else some (.triples s [], ts')
      | none => none
/-- `[23] formula ::= "{" formulaContent? "}"`, `[24] formulaContent ::= ( n3Statement ( "."
formulaContent? )? ) | ( sparqlDirective formulaContent? )` (after the opening brace). -/
def pFormula : Nat → List Tok → Option (List Stmt × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rbrace :: ts' => some ([], ts')
    | _ =>
      match pSparqlDirective ts with
      | some (d, ts') =>
          match pFormula n ts' with
          | some (rest, r) => some (d :: rest, r)
          | none => none
      | none =>
        match pN3Statement n ts with
        | some (s, .dot :: ts') =>
            match pFormula n ts' with
            | some (rest, r) => some (s :: rest, r)
            | none => none
        | some (s, .rbrace :: ts') => some ([s], ts')
        | _ => none
end

/-- `[1] n3Doc`. -/
def pDoc (n : Nat) : Nat → List Tok → Option N3Doc
  | 0, ts => if ts.isEmpty then some [] else none
  | k + 1, ts =>
    match ts with
    | [] => some []
    | _ =>
      match pSparqlDirective ts with
      | some (d, ts') => (pDoc n k ts').map (d :: ·)
      | none =>
        match pN3Statement n ts with
        | some (s, .dot :: ts') => (pDoc n k ts').map (s :: ·)
        | _ => none

/-- Parse a token list as an `n3Doc`. -/
def parseTokens (ts : List Tok) : Option N3Doc := pDoc (4 * ts.length + 8) (ts.length + 1) ts

/-- Syntax errors. -/
inductive SynErr where
  | lexical (rest : Text)
  | syntax
  deriving Repr

/-- Text to syntax tree. -/
def parseSyntax (doc : Text) : Except SynErr N3Doc :=
  match lex doc with
  | .error (.noToken r) => .error (.lexical r)
  | .ok ts =>
      match parseTokens ts with
      | some d => .ok d
      | none => .error .syntax

/-- The document is in the language of the grammar. -/
def wellFormed (doc : Text) : Bool :=
  match parseSyntax doc with
  | .ok _ => true
  | .error _ => false

/-! ## Checks -/

example : (lex (cps! ":a :b :c .")).toOption =
    some [.pnameLn [] (cps! "a"), .pnameLn [] (cps! "b"), .pnameLn [] (cps! "c"), .dot] := by
  decide +kernel

example : (lex (cps! "{ ?x a :Human } => { ?x a :Mortal } .")).toOption =
    some [.lbrace, .qvar (cps! "x"), .kwA, .pnameLn [] (cps! "Human"), .rbrace, .implies,
         .lbrace, .qvar (cps! "x"), .kwA, .pnameLn [] (cps! "Mortal"), .rbrace, .dot] := by
  decide +kernel

example : (lex (cps! ":joe!:hasMother^:hasMother a :Person .")).toOption =
    some [.pnameLn [] (cps! "joe"), .bang, .pnameLn [] (cps! "hasMother"), .hat,
         .pnameLn [] (cps! "hasMother"), .kwA, .pnameLn [] (cps! "Person"), .dot] := by
  decide +kernel

/-- Keywords `a`, `has`, `is ... of`, `<-`, `=`, `=>`, `<=` all parse in verb position. -/
example : [ ":x has :p :y .", ":x is :p of :y .", ":x <- :p :y .", ":x = :y .", ":x => :y .",
    ":x <= :y .", ":x a :y ." ].all (fun s => wellFormed (cps s)) = true := by
  decide +kernel

/-- Observation 1: the language section says the verb keywords are supported "both with and
without "@" prefix", but the grammar has no `@has`, `@is`, `@of`, `@a`: `@has` is read as a
language tag and the statement is not in the language. -/
theorem at_keywords_rejected :
    wellFormed (cps! ":x @has :p :y .") = false ∧ wellFormed (cps! ":x @a :C .") = false ∧
    wellFormed (cps! ":x has :p :y .") = true := by
  decide +kernel

/-- `triples ::= subject predicateObjectList?`: a bare subject is a statement (unlike Turtle). -/
theorem bare_subject_statement : wellFormed (cps! ":a .") = true := by decide +kernel

/-- Observation 2 again, at document level: `:Let :param -2 .` (builtins report, example of
`math:absoluteValue`) is not in the language of the printed grammar. -/
theorem negative_number_rejected : wellFormed (cps! ":Let :param -2 .") = false := by
  decide +kernel

/-- Observation 5: `[ id:x :p :o ]`, a blank node property list whose first predicate is the
prefixed name `id:x`, is tokenised with `IPLSTART` under the longest-match rule, so it is read
as an IRI property list about `:x` with the single predicate `:p`... and then fails. -/
theorem iplstart_shadows_prefix :
    (lex (cps! "[ id:x :p :o ]")).toOption =
      some [.iplStart, .pnameLn [] (cps! "x"), .pnameLn [] (cps! "p"), .pnameLn [] (cps! "o"), .rbrack] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
