import Owl2Verify.SemWeb.Full.SparqlUpdate.Model

/-!
# SPARQL 1.1 Update: the update grammar as a token-level parser

Productions [4]-[6] (Prologue), [29]-[52] (Update ... TriplesTemplate), [75]-[80], [98]-[109]
(the triples-template chain `TriplesSameSubject` ... `GraphTerm`) and [136]-[138] (`iri`, `BlankNode`)
of SPARQL 1.1 Query, Section 19.8, which Update's Appendix C refers to, as a recursive-descent
parser over a token list.  The grammar is LL(1) "when the rules with uppercased names are used as
terminals" (Section 19.8 note), so every decision looks at one token.

What is a parameter: the lexical layer (terminals [139]-[170]: IRIREF, PNAME, VAR, string and number
syntax, Unicode name characters, escape sequences) is not transcribed: the parser reads tokens.  A
token carries the natural-number code the rest of the translation uses for the IRI, literal or
label.  `Lex` collects the operations the grammar needs on those codes (prefix expansion, relative
IRI resolution, forming a literal from string, language tag and datatype, the four `rdf:` IRIs used by
`a` and by collections).  `GroupGraphPattern` ([53] ff.) belongs to SPARQL Query: the parser takes
a pattern parser as a parameter (`Grammar`).

The semantic actions of the grammar notes are enforced by the parser: `QuadData` of INSERT DATA /
DELETE DATA has no variables, DELETE DATA / DELETE WHERE / the DeleteClause have no blank node
syntax (`Update1.WF`), and a request that reuses a blank node label as forbidden by Section 19.6
is rejected (`labelsOKB`).  Anonymous blank nodes `[]`, `[ ... ]` and collections `( ... )` are
expanded as in Turtle, with fresh labels `Lex.anonBase + n`.

Modelling notes: the parser is fuel-bounded (fuel `4 * length + 8`, enough because every
level of nesting consumes a token); keywords are the case-folded `Kw` tokens; `INSERT DATA`,
`DELETE DATA`, `DELETE WHERE` are two tokens (the grammar allows any white space between the words).
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-- The keywords of the update grammar ([29]-[47]), plus the ones the prologue uses. -/
inductive Kw where
  | base | prefix
  | load | clear | drop | create | add | move | copy
  | insert | delete | data | where_ | with_ | using | named | graph
  | default | all | silent | into | to
  deriving DecidableEq, Repr

/-- Tokens (terminals).  `iriref n` is IRIREF [139]; `pnameNs ns` is PNAME_NS [140]; `pnameLn ns loc`
is PNAME_LN [141]; `var` is VAR1 / VAR2; `bnodeLabel` is BLANK_NODE_LABEL; `anon` is ANON (`[` WS* `]`);
`nil` is NIL (`(` WS* `)`); `str` is a `String` [135] (code of the lexical form); `langtag` is LANGTAG;
`hathat` is `^^`; `num` is a NumericLiteral [130] or BooleanLiteral [134] (its code is the literal's);
`a_` is the keyword `a`; `other n` is any token the update grammar does not use (for the pattern
parser). -/
inductive Tok where
  | kw (k : Kw)
  | iriref (n : Nat)
  | pnameNs (ns : Nat)
  | pnameLn (ns loc : Nat)
  | var (n : Nat)
  | bnodeLabel (n : Nat)
  | anon
  | nil
  | str (n : Nat)
  | langtag (n : Nat)
  | hathat
  | num (n : Nat)
  | a_
  | lbrace | rbrace | lbrack | rbrack | lpar | rpar | dot | semi | comma
  | other (n : Nat)
  deriving DecidableEq, Repr

/-- The operations on codes that the grammar needs but the document does not define. -/
structure Lex where
  /-- `PNAME_LN` expansion: the IRI code of the prefix and the local name give an IRI code. -/
  pnExpand : Nat → Nat → Nat
  /-- Resolution of an IRIREF against the current `BASE` (RFC 3986 resolution is out of scope). -/
  resolve : Option Nat → Nat → Nat
  /-- A plain string literal, a language-tagged literal, a datatyped literal. -/
  plainLit : Nat → Nat
  langLit : Nat → Nat → Nat
  typedLit : Nat → Nat → Nat
  /-- First label of the blank nodes the parser generates for `[]`, `[ ... ]` and collections. -/
  anonBase : Nat
  /-- `rdf:type` (for `a`), `rdf:first`, `rdf:rest`, `rdf:nil` (collections, NIL). -/
  rdfType : Nat
  rdfFirst : Nat
  rdfRest : Nat
  rdfNil : Nat

/-- Parser state: remaining tokens, counter for generated blank nodes, the triples emitted so far
(reversed order is not used; they are appended), prefix declarations and the base IRI. -/
structure PState where
  toks : List Tok
  cnt : Nat := 0
  acc : List TP := []
  pfx : List (Nat × Nat) := []
  base : Option Nat := none

/-- The parser monad: state and failure. -/
abbrev P (α : Type) := StateT PState Option α

/-- A parser for `GroupGraphPattern` ([53]), supplied by the pattern grammar of SPARQL Query. -/
abbrev Grammar (Pat : Type) := PState → Option (Pat × PState)

def pFail {α : Type} : P α := fun _ => none

def peek : P (Option Tok) := fun s => some (s.toks.head?, s)

def peek2 : P (Option Tok) := fun s => some ((s.toks.drop 1).head?, s)

def advance : P Unit := fun s => some ((), { s with toks := s.toks.tail })

def expect (t : Tok) : P Unit := do
  match ← peek with
  | some u => if u = t then advance else pFail
  | none => pFail

def emit (tp : TP) : P Unit := fun s => some ((), { s with acc := s.acc ++ [tp] })

def freshLabel (L : Lex) : P Nat := fun s => some (L.anonBase + s.cnt, { s with cnt := s.cnt + 1 })

/-- Tokens that can start a `TriplesSameSubject` ([75]): `VarOrTerm` or `TriplesNode`. -/
def startsTriples : Option Tok → Bool
  | some (.var _) | some (.iriref _) | some (.pnameNs _) | some (.pnameLn _ _) | some (.str _)
  | some (.num _) | some (.bnodeLabel _) | some .anon | some .nil | some .lbrack | some .lpar => true
  | _ => false

/-- Tokens that can start a `Verb` ([78]). -/
def startsVerb : Option Tok → Bool
  | some (.var _) | some (.iriref _) | some (.pnameNs _) | some (.pnameLn _ _) | some .a_ => true
  | _ => false

/-- [136] `iri ::= IRIREF | PrefixedName`, [137] `PrefixedName ::= PNAME_LN | PNAME_NS`. -/
def parseIri (L : Lex) : P Nat := fun s =>
  match s.toks with
  | .iriref n :: r => some (L.resolve s.base n, { s with toks := r })
  | .pnameLn ns loc :: r =>
      match s.pfx.lookup ns with
      | some p => some (L.pnExpand p loc, { s with toks := r })
      | none => none
  | .pnameNs ns :: r =>
      match s.pfx.lookup ns with
      | some p => some (p, { s with toks := r })
      | none => none
  | _ => none

/-- [107] `VarOrIri ::= Var | iri`. -/
def parseVarOrIri (L : Lex) : P VarOrIri := do
  match ← peek with
  | some (.var n) => advance; pure (.var n)
  | _ => do let i ← parseIri L; pure (.iri i)

/-- [78] `Verb ::= VarOrIri | 'a'`. -/
def parseVerb (L : Lex) : P VT := do
  match ← peek with
  | some .a_ => advance; pure (.term (.iri L.rdfType))
  | _ => do
    let v ← parseVarOrIri L
    pure (match v with | .var n => .var n | .iri i => .term (.iri i))

/-- [129] `RDFLiteral ::= String ( LANGTAG | ( '^^' iri ) )?`; the datatype IRI is read after `^^`. -/
def parseRDFLiteral (L : Lex) (n : Nat) : P Nat := do
  match ← peek with
  | some (.langtag l) => advance; pure (L.langLit n l)
  | some .hathat => do advance; let d ← parseIri L; pure (L.typedLit n d)
  | _ => pure (L.plainLit n)

/-- [106] `VarOrTerm ::= Var | GraphTerm`, [109] `GraphTerm ::= iri | RDFLiteral | NumericLiteral |
BooleanLiteral | BlankNode | NIL`, [138] `BlankNode ::= BLANK_NODE_LABEL | ANON`. -/
def parseVarOrTerm (L : Lex) : P VT := do
  match ← peek with
  | some (.var n) => advance; pure (.var n)
  | some (.str n) => do advance; let c ← parseRDFLiteral L n; pure (.term (.lit c))
  | some (.num n) => advance; pure (.term (.lit n))
  | some (.bnodeLabel b) => advance; pure (.term (.bnode b))
  | some .anon => do advance; let b ← freshLabel L; pure (.term (.bnode b))
  | some .nil => advance; pure (.term (.iri L.rdfNil))
  | _ => do let i ← parseIri L; pure (.term (.iri i))

/-- Build the RDF list of a collection (Turtle expansion): cells `c1 ... ck`, `ci rdf:first ni`,
`ci rdf:rest c(i+1)`, the last `rdf:rest rdf:nil`; the value is `c1`. -/
def mkList (L : Lex) (nodes : List VT) : P VT := do
  let cells ← nodes.mapM (fun _ => freshLabel L)
  let nexts : List VT := (cells.drop 1).map (fun c => VT.term (.bnode c)) ++ [VT.term (.iri L.rdfNil)]
  for ((c, n), nx) in (cells.zip nodes).zip nexts do
    emit (.term (.bnode c), .term (.iri L.rdfFirst), n)
    emit (.term (.bnode c), .term (.iri L.rdfRest), nx)
  match cells with
  | c :: _ => pure (.term (.bnode c))
  | [] => pure (.term (.iri L.rdfNil))

mutual
/-- [104] `GraphNode ::= VarOrTerm | TriplesNode`, [98] `TriplesNode ::= Collection |
BlankNodePropertyList`, [99] `BlankNodePropertyList ::= '[' PropertyListNotEmpty ']'`,
[102] `Collection ::= '(' GraphNode+ ')'`.  Returns the node; generated triples go to `acc`. -/
def graphNode (L : Lex) : Nat → P VT
  | 0 => pFail
  | f + 1 => do
    match ← peek with
    | some .lbrack => do
        advance
        let b ← freshLabel L
        propertyListNotEmpty L f (.term (.bnode b))
        expect .rbrack
        pure (.term (.bnode b))
    | some .lpar => do
        advance
        let nodes ← collection L f []
        expect .rpar
        mkList L nodes
    | _ => parseVarOrTerm L

/-- `GraphNode+` of a collection. -/
def collection (L : Lex) : Nat → List VT → P (List VT)
  | 0, _ => pFail
  | f + 1, acc => do
    let n ← graphNode L f
    match ← peek with
    | some .rpar => pure (acc ++ [n])
    | _ => collection L f (acc ++ [n])

/-- [77] `PropertyListNotEmpty ::= Verb ObjectList ( ';' ( Verb ObjectList )? )*`. -/
def propertyListNotEmpty (L : Lex) : Nat → VT → P Unit
  | 0, _ => pFail
  | f + 1, s => do
    let v ← parseVerb L
    objectList L f s v
    propertyListMore L f s

/-- The loop `( ';' ( Verb ObjectList )? )*`. -/
def propertyListMore (L : Lex) : Nat → VT → P Unit
  | 0, _ => pFail
  | f + 1, s => do
    match ← peek with
    | some .semi => do
        advance
        if startsVerb (← peek) then
          let v ← parseVerb L
          objectList L f s v
        propertyListMore L f s
    | _ => pure ()

/-- [79] `ObjectList ::= Object ( ',' Object )*`, [80] `Object ::= GraphNode`. -/
def objectList (L : Lex) : Nat → VT → VT → P Unit
  | 0, _, _ => pFail
  | f + 1, s, v => do
    let o ← graphNode L f
    emit (s, v, o)
    match ← peek with
    | some .comma => do advance; objectList L f s v
    | _ => pure ()
end

/-- [75] `TriplesSameSubject ::= VarOrTerm PropertyListNotEmpty | TriplesNode PropertyList`,
[76] `PropertyList ::= PropertyListNotEmpty?`. -/
def triplesSameSubject (L : Lex) : Nat → P Unit
  | 0 => pFail
  | f + 1 => do
    match ← peek with
    | some .lbrack | some .lpar => do
        let s ← graphNode L f
        if startsVerb (← peek) then propertyListNotEmpty L f s
    | _ => do
        let s ← parseVarOrTerm L
        propertyListNotEmpty L f s

/-- [52] `TriplesTemplate ::= TriplesSameSubject ( '.' TriplesTemplate? )?`. -/
def triplesTemplate (L : Lex) : Nat → P Unit
  | 0 => pFail
  | f + 1 => do
    triplesSameSubject L f
    match ← peek with
    | some .dot => do
        advance
        if startsTriples (← peek) then triplesTemplate L f
    | _ => pure ()

/-- Run a parser and return the triples it emitted (leaving `acc` as before). -/
def collectTP (p : P Unit) : P (List TP) := fun s =>
  match p { s with acc := [] } with
  | some ((), s') => some (s'.acc, { s' with acc := s.acc })
  | none => none

/-- `TriplesTemplate?`. -/
def optTriples (L : Lex) (f : Nat) : P (List TP) := do
  if startsTriples (← peek) then collectTP (triplesTemplate L f) else pure []

def pushTriples (ts : List TP) (es : List QuadElem) : List QuadElem :=
  if ts.isEmpty then es else es ++ [.triples ts]

/-- The loop `( QuadsNotTriples '.'? TriplesTemplate? )*` of [50], with [51]
`QuadsNotTriples ::= 'GRAPH' VarOrIri '{' TriplesTemplate? '}'`. -/
def quadsLoop (L : Lex) : Nat → List QuadElem → P (List QuadElem)
  | 0, _ => pFail
  | f + 1, es => do
    match ← peek with
    | some (.kw .graph) => do
        advance
        let g ← parseVarOrIri L
        expect .lbrace
        let ts ← optTriples L f
        expect .rbrace
        if (← peek) = some .dot then advance
        let ts2 ← optTriples L f
        quadsLoop L f (pushTriples ts2 (es ++ [.graph g ts]))
    | _ => pure es

/-- [50] `Quads ::= TriplesTemplate? ( QuadsNotTriples '.'? TriplesTemplate? )*`. -/
def parseQuads (L : Lex) (f : Nat) : P (List QuadElem) := do
  let ts ← optTriples L f
  quadsLoop L f (pushTriples ts [])

/-- [48] `QuadPattern ::= '{' Quads '}'` and [49] `QuadData ::= '{' Quads '}'` (variables in
QuadData are rejected where the operation is built, by `Update1.WF`). -/
def parseQuadPattern (L : Lex) (f : Nat) : P QuadPattern := do
  expect .lbrace
  let es ← parseQuads L f
  expect .rbrace
  pure (Quads.toPattern es)

/-- [4]-[6] `Prologue ::= ( BaseDecl | PrefixDecl )*`, `BaseDecl ::= 'BASE' IRIREF`,
`PrefixDecl ::= 'PREFIX' PNAME_NS IRIREF`. -/
def parsePrologue (L : Lex) : Nat → P Unit
  | 0 => pFail
  | f + 1 => do
    match ← peek with
    | some (.kw .base) => do
        advance
        match ← peek with
        | some (.iriref n) => do
            advance
            modify fun s => { s with base := some (L.resolve s.base n) }
            parsePrologue L f
        | _ => pFail
    | some (.kw .prefix) => do
        advance
        match ← peek with
        | some (.pnameNs ns) => do
            advance
            match ← peek with
            | some (.iriref n) => do
                advance
                modify fun s => { s with pfx := (ns, L.resolve s.base n) :: s.pfx }
                parsePrologue L f
            | _ => pFail
        | _ => pFail
    | _ => pure ()

/-- [45] `GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri`. -/
def parseGraphOrDefault (L : Lex) : P GraphOrDefault := do
  match ← peek with
  | some (.kw .default) => advance; pure .default
  | some (.kw .graph) => do advance; let i ← parseIri L; pure (.graph i)
  | _ => do let i ← parseIri L; pure (.graph i)

/-- [46] `GraphRef ::= 'GRAPH' iri`. -/
def parseGraphRef (L : Lex) : P Nat := do
  expect (.kw .graph)
  parseIri L

/-- [47] `GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL'`. -/
def parseGraphRefAll (L : Lex) : P GraphRefAll := do
  match ← peek with
  | some (.kw .default) => advance; pure .default
  | some (.kw .named) => advance; pure .named
  | some (.kw .all) => advance; pure .all
  | _ => do let i ← parseGraphRef L; pure (.graph i)

/-- `'SILENT'?`. -/
def parseSilent : P Bool := do
  match ← peek with
  | some (.kw .silent) => advance; pure true
  | _ => pure false

/-- [44] `UsingClause* ` where `UsingClause ::= 'USING' ( iri | 'NAMED' iri )`. -/
def parseUsings (L : Lex) : Nat → List UsingClause → P (List UsingClause)
  | 0, _ => pFail
  | f + 1, acc => do
    match ← peek with
    | some (.kw .using) => do
        advance
        match ← peek with
        | some (.kw .named) => do
            advance
            let i ← parseIri L
            parseUsings L f (acc ++ [.usingNamed i])
        | _ => do
            let i ← parseIri L
            parseUsings L f (acc ++ [.using i])
    | _ => pure acc

/-- The part of [41] `Modify` after the optional `WITH iri`:
`( DeleteClause InsertClause? | InsertClause ) UsingClause* 'WHERE' GroupGraphPattern`;
[42] `DeleteClause ::= 'DELETE' QuadPattern`, [43] `InsertClause ::= 'INSERT' QuadPattern`. -/
def parseModifyBody {Pat : Type} (L : Lex) (G : Grammar Pat) (f : Nat) (w : Option Nat) :
    P (Update1 Pat) := do
  let cl ← (do
    match ← peek with
    | some (.kw .delete) => do
        advance
        let d ← parseQuadPattern L f
        match ← peek with
        | some (.kw .insert) => do advance; let i ← parseQuadPattern L f; pure (ModifyClauses.delIns d i)
        | _ => pure (ModifyClauses.delOnly d)
    | some (.kw .insert) => do advance; let i ← parseQuadPattern L f; pure (ModifyClauses.insOnly i)
    | _ => pFail : P ModifyClauses)
  let us ← parseUsings L f []
  expect (.kw .where_)
  let pat ← (show P Pat from G)
  pure (.modify w cl us pat)

/-- [30] `Update1`, productions [31]-[43]. -/
def parseUpdate1 {Pat : Type} (L : Lex) (G : Grammar Pat) (f : Nat) : P (Update1 Pat) := do
  match ← peek with
  | some (.kw .load) => do
      advance
      let s ← parseSilent
      let src ← parseIri L
      match ← peek with
      | some (.kw .into) => do advance; let g ← parseGraphRef L; pure (.load s src (some g))
      | _ => pure (.load s src none)
  | some (.kw .clear) => do advance; let s ← parseSilent; let g ← parseGraphRefAll L; pure (.clear s g)
  | some (.kw .drop) => do advance; let s ← parseSilent; let g ← parseGraphRefAll L; pure (.drop s g)
  | some (.kw .create) => do advance; let s ← parseSilent; let g ← parseGraphRef L; pure (.create s g)
  | some (.kw .add) => do
      advance; let s ← parseSilent; let a ← parseGraphOrDefault L; expect (.kw .to)
      let b ← parseGraphOrDefault L; pure (.add s a b)
  | some (.kw .move) => do
      advance; let s ← parseSilent; let a ← parseGraphOrDefault L; expect (.kw .to)
      let b ← parseGraphOrDefault L; pure (.move s a b)
  | some (.kw .copy) => do
      advance; let s ← parseSilent; let a ← parseGraphOrDefault L; expect (.kw .to)
      let b ← parseGraphOrDefault L; pure (.copy s a b)
  | some (.kw .insert) => do
      match (← peek2) with
      | some (.kw .data) => do
          advance; advance
          let q ← parseQuadPattern L f
          pure (.insertData q)
      | _ => parseModifyBody L G f none
  | some (.kw .delete) => do
      match (← peek2) with
      | some (.kw .data) => do
          advance; advance
          let q ← parseQuadPattern L f
          pure (.deleteData q)
      | some (.kw .where_) => do
          advance; advance
          let q ← parseQuadPattern L f
          pure (.deleteWhere q)
      | _ => parseModifyBody L G f none
  | some (.kw .with_) => do
      advance
      let w ← parseIri L
      parseModifyBody L G f (some w)
  | _ => pFail

/-- Tokens that can start an `Update1`. -/
def startsUpdate1 : Option Tok → Bool
  | some (.kw .load) | some (.kw .clear) | some (.kw .drop) | some (.kw .create) | some (.kw .add)
  | some (.kw .move) | some (.kw .copy) | some (.kw .insert) | some (.kw .delete)
  | some (.kw .with_) => true
  | _ => false

/-- [29] `Update ::= Prologue ( Update1 ( ';' Update )? )?` (a request: zero or more operations;
a trailing `;` is allowed).  Operations that violate a grammar note are rejected. -/
def parseUpdateSeq {Pat : Type} (L : Lex) (G : Grammar Pat) (f0 : Nat) : Nat → P (List (Update1 Pat))
  | 0 => pFail
  | f + 1 => do
    parsePrologue L f0
    if startsUpdate1 (← peek) then
      let o ← parseUpdate1 L G f0
      if !o.WF then pFail
      else
        match ← peek with
        | some .semi => do advance; let r ← parseUpdateSeq L G f0 f; pure (o :: r)
        | _ => pure [o]
    else pure []

/-- Pairwise disjointness of a list of label lists. -/
def disjointB : List (List Nat) → Bool
  | [] => true
  | a :: r => a.all (fun x => r.all (fun b => !b.contains x)) && disjointB r

/-- The rule of Section 19.6 (`labelsOK`) as a Boolean check: blank node labels of two INSERT DATA
operations, and of two WHERE patterns, of one request are disjoint. -/
def labelsOKB {Pat : Type} (E : Params Pat) (req : UpdateRequest Pat) : Bool :=
  disjointB (req.filterMap (fun | .insertData q => some q.bnodeLabels | _ => none)) &&
  disjointB (req.filterMap (fun | .modify _ _ _ w => some (E.patLabels w) | _ => none))

theorem disjointB_iff (l : List (List Nat)) :
    disjointB l = true ↔ l.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) := by
  induction l with
  | nil => simp [disjointB]
  | cons a r ih =>
    simp only [disjointB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.pairwise_cons, ih,
      List.contains_eq_any_beq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun b hb x hx hxb => ?_, h2⟩
      have := h1 x hx b hb
      simp at this
      exact this x hxb rfl
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx b hb => ?_, h2⟩
      simp only [List.any_eq_false]
      intro y hy
      simp only [beq_iff_eq]
      intro e; subst e
      exact h1 b hb x hx hy

/-- The Boolean check implies and is implied by the Prop `labelsOK`. -/
theorem labelsOKB_iff {Pat : Type} (E : Params Pat) (req : UpdateRequest Pat) :
    labelsOKB E req = true ↔ labelsOK E req := by
  unfold labelsOKB labelsOK
  simp only [Bool.and_eq_true, disjointB_iff]
  exact Iff.rfl

/-- [3] `UpdateUnit ::= Update`: parse a whole token list (terminated by EOF).  `none` if the
tokens are not a sentence of the grammar, violate a grammar note, or violate the label rule of
Section 19.6 (`labelsOKB`, with `E.patLabels` for the WHERE patterns). -/
def parseUpdate {Pat : Type} (L : Lex) (G : Grammar Pat) (E : Params Pat) (toks : List Tok) :
    Option (UpdateRequest Pat) :=
  match (parseUpdateSeq L G (4 * toks.length + 8) (4 * toks.length + 8)).run { toks := toks } with
  | some (req, s) => if s.toks.isEmpty && labelsOKB E req then some req else none
  | none => none

end Owl2Verify.SemWeb.Full.SparqlUpdate
