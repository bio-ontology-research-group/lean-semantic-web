import Owl2Verify.SemWeb.Full.SparqlFederated.Examples

/-!
# SPARQL 1.1 Federated Query: the grammar of group graph patterns with SERVICE

Section 5 of the Recommendation sends the reader to "SPARQL 1.1 Federated Query Grammar"; the
productions are those of SPARQL 1.1 Query, rules [53]-[68] (saved copy
`src/sparql11-query-grammar-source.html`), with [59]
`ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern` as the federated
extension.

This file is a recursive-descent parser for those productions, over a token stream.  The
productions [53]-[68] are transcribed one by one.  Their sub-nonterminals that belong to the rest
of the SPARQL 1.1 Query grammar arrive as single, already-parsed tokens (a parameter: the lexer
and the rest of the query grammar are another specification):

* `TriplesSameSubjectPath` [81] as `Tok.triples ts` (its triple patterns, property lists expanded);
* `Expression` [110] and `Constraint` [69] as `Tok.expr e`;
* `Var` [108] as `Tok.var`, `iri` [136] as `Tok.iri` (prefixed names already expanded),
  `RDFLiteral | NumericLiteral | BooleanLiteral` as `Tok.lit`, `NIL` [161] as `Tok.nil`.

`SubSelect` [8] is reduced to `SELECT ( '*' | Var+ ) 'WHERE'? GroupGraphPattern`.

Modelling note: the parser runs on fuel; `parseGGP` gives fuel `2 * length + 2`, which every
call chain consumes at most one unit per token read or per nesting level.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated
namespace Grammar

/-- Keywords of rules [53]-[68] and the reduced sub-select (SPARQL keywords are
case-insensitive; the lexer, a parameter, normalises them). -/
inductive Kw
  | OPTIONAL | GRAPH | SERVICE | SILENT | BIND | AS | VALUES | UNDEF | MINUS | UNION | FILTER
  | SELECT | WHERE
  deriving DecidableEq, Repr

/-- Tokens.  See the module comment for the tokens standing for delegated nonterminals. -/
inductive Tok
  | lbrace | rbrace | lparen | rparen | dot | star | nil
  | kw (k : Kw)
  | var (x : Var)
  | iri (c : IRI)
  | lit (t : Term)
  | triples (ts : List TP)
  | expr (e : Expr)

/-- Build a group from its list of elements. -/
def ofList : List Elem → Grp
  | [] => .nil
  | e :: r => .cons e (ofList r)

/-- [107] `VarOrIri ::= Var | iri`. -/
def pVarOrIri : List Tok → Option (VarOrIri × List Tok)
  | .var x :: r => some (.var x, r)
  | .iri c :: r => some (.iri c, r)
  | _ => none

/-- [55] `TriplesBlock ::= TriplesSameSubjectPath ( '.' TriplesBlock? )?` -/
def pTriplesBlock : List Tok → Option (List TP × List Tok)
  | .triples ts :: .dot :: r =>
      match pTriplesBlock r with
      | some (ts', r') => some (ts ++ ts', r')
      | none => some (ts, r)
  | .triples ts :: r => some (ts, r)
  | _ => none

/-- `TriplesBlock?` -/
def pTriplesOpt (toks : List Tok) : List Elem × List Tok :=
  match pTriplesBlock toks with
  | some (ts, r) => ([.other (.triples ts)], r)
  | none => ([], toks)

/-- [65] `DataBlockValue ::= iri | RDFLiteral | NumericLiteral | BooleanLiteral | 'UNDEF'`,
repeated (`DataBlockValue*`). -/
def pValues : List Tok → List (Option Term) × List Tok
  | .iri c :: r => let (vs, r') := pValues r; (some (.iri c) :: vs, r')
  | .lit t :: r => let (vs, r') := pValues r; (some t :: vs, r')
  | .kw .UNDEF :: r => let (vs, r') := pValues r; (none :: vs, r')
  | r => ([], r)

/-- `Var*` -/
def pVars : List Tok → List Var × List Tok
  | .var x :: r => let (vs, r') := pVars r; (x :: vs, r')
  | r => ([], r)

/-- `Var+` -/
def pVars1 (toks : List Tok) : Option (List Var × List Tok) :=
  match pVars toks with
  | ([], _) => none
  | p => some p

/-- [64] rows of `InlineDataFull`: `( '(' DataBlockValue* ')' | NIL )* '}'`. -/
def pRows : Nat → List Tok → Option (List (List (Option Term)) × List Tok)
  | 0, _ => none
  | _ + 1, .rbrace :: r => some ([], r)
  | n + 1, .nil :: r => (pRows n r).map fun (rows, r') => ([] :: rows, r')
  | n + 1, .lparen :: r =>
      match pValues r with
      | (vs, .rparen :: r') => (pRows n r').map fun (rows, r'') => (vs :: rows, r'')
      | _ => none
  | _, _ => none

/-- [62] `DataBlock ::= InlineDataOneVar | InlineDataFull`, with
[63] `InlineDataOneVar ::= Var '{' DataBlockValue* '}'` and
[64] `InlineDataFull ::= ( NIL | '(' Var* ')' ) '{' ( '(' DataBlockValue* ')' | NIL )* '}'`. -/
def pDataBlock (n : Nat) : List Tok → Option (Other × List Tok)
  | .var x :: .lbrace :: r =>
      match pValues r with
      | (vs, .rbrace :: r') => some (.values [x] (vs.map fun v => [v]), r')
      | _ => none
  | .nil :: .lbrace :: r => (pRows n r).map fun (rows, r') => (.values [] rows, r')
  | .lparen :: r =>
      match pVars r with
      | (xs, .rparen :: .lbrace :: r') => (pRows n r').map fun (rows, r'') => (.values xs rows, r'')
      | _ => none
  | _ => none

mutual
/-- [53] `GroupGraphPattern ::= '{' ( SubSelect | GroupGraphPatternSub ) '}'`. -/
def pGroup : Nat → List Tok → Option (Grp × List Tok)
  | 0, _ => none
  | n + 1, .lbrace :: .kw .SELECT :: r =>
      -- [8]/[9]/[17], reduced: SELECT ( '*' | Var+ ) 'WHERE'? GroupGraphPattern
      let sel : Option (Option (List Var) × List Tok) := match r with
        | .star :: r' => some (none, r')
        | _ => (pVars1 r).map fun (xs, r') => (some xs, r')
      match sel with
      | some (W, r1) =>
          let r2 := match r1 with | .kw .WHERE :: r' => r' | _ => r1
          match pGroup n r2 with
          | some (g, .rbrace :: r3) => some (.cons (.other (.subSelect W g)) .nil, r3)
          | _ => none
      | none => none
  | n + 1, .lbrace :: r =>
      -- [54] GroupGraphPatternSub ::= TriplesBlock? ( GraphPatternNotTriples '.'? TriplesBlock? )*
      let (t0, r1) := pTriplesOpt r
      match pSubLoop n r1 with
      | some (es, .rbrace :: r') => some (ofList (t0 ++ es), r')
      | _ => none
  | _, _ => none
termination_by structural n _ => n

/-- The starred part of [54]: `( GraphPatternNotTriples '.'? TriplesBlock? )*`; the loop stops at
the first token that cannot start a `GraphPatternNotTriples`. -/
def pSubLoop : Nat → List Tok → Option (List Elem × List Tok)
  | 0, _ => none
  | n + 1, toks =>
      match pGPNT n toks with
      | none => some ([], toks)
      | some (e, r) =>
          let r1 := match r with | .dot :: r' => r' | _ => r
          let (t, r2) := pTriplesOpt r1
          (pSubLoop n r2).map fun (es, r3) => (e :: t ++ es, r3)
termination_by structural n _ => n

/-- [56] `GraphPatternNotTriples ::= GroupOrUnionGraphPattern | OptionalGraphPattern |
MinusGraphPattern | GraphGraphPattern | ServiceGraphPattern | Filter | Bind | InlineData`. -/
def pGPNT : Nat → List Tok → Option (Elem × List Tok)
  | 0, _ => none
  -- [67] GroupOrUnionGraphPattern ::= GroupGraphPattern ( 'UNION' GroupGraphPattern )*
  | n + 1, toks@(.lbrace :: _) =>
      match pGroup n toks with
      | some (g, r) =>
          match r with
          | .kw .UNION :: r' =>
              match pGroup n r' with
              | some (g2, r'') => (pUnionTail n (.union g g2) r'').map fun (o, r3) => (.other o, r3)
              | none => none
          | _ => some (.other (.group g), r)
      | none => none
  -- [57] OptionalGraphPattern ::= 'OPTIONAL' GroupGraphPattern
  | n + 1, .kw .OPTIONAL :: r => (pGroup n r).map fun (g, r') => (.optional g, r')
  -- [66] MinusGraphPattern ::= 'MINUS' GroupGraphPattern
  | n + 1, .kw .MINUS :: r => (pGroup n r).map fun (g, r') => (.minus g, r')
  -- [58] GraphGraphPattern ::= 'GRAPH' VarOrIri GroupGraphPattern
  | n + 1, .kw .GRAPH :: r =>
      match pVarOrIri r with
      | some (c, r') => (pGroup n r').map fun (g, r'') => (.other (.graph c g), r'')
      | none => none
  -- [59] ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern
  | n + 1, .kw .SERVICE :: r =>
      let (s, r1) := match r with | .kw .SILENT :: r' => (true, r') | _ => (false, r)
      match pVarOrIri r1 with
      | some (c, r') => (pGroup n r').map fun (g, r'') => (.service s c g, r'')
      | none => none
  -- [68] Filter ::= 'FILTER' Constraint
  | _ + 1, .kw .FILTER :: .expr e :: r => some (.filter e, r)
  -- [60] Bind ::= 'BIND' '(' Expression 'AS' Var ')'
  | _ + 1, .kw .BIND :: .lparen :: .expr e :: .kw .AS :: .var v :: .rparen :: r => some (.bind e v, r)
  -- [61] InlineData ::= 'VALUES' DataBlock
  | n + 1, .kw .VALUES :: r => (pDataBlock n r).map fun (o, r') => (.other o, r')
  | _, _ => none
termination_by structural n _ => n

/-- Further `'UNION' GroupGraphPattern` alternatives of [67]. -/
def pUnionTail : Nat → Other → List Tok → Option (Other × List Tok)
  | 0, _, _ => none
  | n + 1, u, .kw .UNION :: r =>
      match pGroup n r with
      | some (g, r') => pUnionTail n (.unionMore u g) r'
      | none => none
  | _ + 1, u, r => some (u, r)
termination_by structural n _ _ => n
end

/-- A complete `GroupGraphPattern`: the whole token list must be consumed. -/
def parseGGP (toks : List Tok) : Option Grp :=
  match pGroup (2 * toks.length + 2) toks with
  | some (g, []) => some g
  | _ => none

/-- Section 5 (conformance of query strings, read at the token level): a token sequence is a
conforming group graph pattern of the federated extension when it parses. -/
def ConformsGGP (toks : List Tok) : Prop := (parseGGP toks).isSome = true

/-! ## Checks against the document's queries -/

open Examples

/-- Token form of a single triple pattern followed by nothing. -/
def t1 (a : TP) : Tok := .triples [a]

/-- Section 3.2.1: `{ { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } }`. -/
def toks321 (silent : Bool) : List Tok :=
  [.lbrace,
    .lbrace, t1 (tp (vv "s") (cc (pp "p1")) (vv "v1")), .rbrace,
    .kw .SERVICE] ++ (if silent then [.kw .SILENT] else []) ++
  [.iri srvc, .lbrace, t1 (tp (vv "s") (cc (pp "p2")) (vv "v2")), .rbrace,
    .lbrace, t1 (tp (vv "s") (cc (pp "p3")) (vv "v2")), .rbrace,
  .rbrace]

/-- The parser yields the abstract syntax used in `Examples.g321`, for both examples. -/
theorem parse_321 (silent : Bool) : parseGGP (toks321 silent) = some (g321 silent) := by
  cases silent <;> rfl

/-- Section 2.1: `{ <.../myfoaf/I> foaf:knows ?person . SERVICE <http://people.example.org/sparql>
{ ?person foaf:name ?name . } }`, and its translation is the pattern of `Examples.q21`. -/
def toks21 : List Tok :=
  [.lbrace, t1 (tp (cc (ex "myfoaf/I")) (cc (foaf "knows")) (vv "person")), .dot,
    .kw .SERVICE, .iri peopleEP, .lbrace, t1 (tp (vv "person") (cc (foaf "name")) (vv "name")), .dot, .rbrace,
  .rbrace]

theorem parse_21 : (parseGGP toks21).map (fun g => Pattern.project ["name"] (transformGrp g)) = some q21 := rfl

/-- Section 2.2: SERVICE with a nested OPTIONAL holding a second SERVICE. -/
def toks22 : List Tok :=
  [.lbrace, .kw .SERVICE, .iri peopleEP, .lbrace,
      t1 (tp (vv "person") (cc (foaf "name")) (vv "name")), .dot,
      .kw .OPTIONAL, .lbrace,
        t1 (tp (vv "person") (cc (foaf "interest")) (vv "interest")), .dot,
        .kw .SERVICE, .iri people2EP, .lbrace, t1 (tp (vv "person") (cc (foaf "knows")) (vv "known")), .dot, .rbrace,
      .rbrace,
    .rbrace,
  .rbrace]

theorem parse_22 :
    (parseGGP toks22).map (fun g => Pattern.project ["person", "interest", "known"] (transformGrp g)) = some q22 := rfl

/-- Section 2.3: `SERVICE SILENT`. -/
def toks23 : List Tok :=
  [.lbrace, .kw .SERVICE, .kw .SILENT, .iri peopleEP, .lbrace,
    t1 (tp (cc (ex "people15")) (cc (foaf "name")) (vv "name")), .dot, .rbrace, .rbrace]

theorem parse_23 : (parseGGP toks23).map (fun g => Pattern.project ["name"] (transformGrp g)) = some (q23 true) := rfl

/-- Section 2.4: `{?s foaf:knows ?o } VALUES (?s) { (:a) (:b) }`, the VALUES clause written
inside the group (InlineData [61]). -/
def toks24remote : List Tok :=
  [.lbrace, t1 (tp (vv "s") (cc (foaf "knows")) (vv "o")),
    .kw .VALUES, .lparen, .var "s", .rparen, .lbrace,
      .lparen, .iri "http://example.org/a", .rparen, .lparen, .iri "http://example.org/b", .rparen, .rbrace,
  .rbrace]

theorem parse_24remote : (parseGGP toks24remote).map transformGrp = some q24remote := rfl

/-- [63] `InlineDataOneVar`: `VALUES ?s { :a :b }` gives the same table. -/
theorem parse_values_onevar :
    (parseGGP [.lbrace, t1 (tp (vv "s") (cc (foaf "knows")) (vv "o")),
      .kw .VALUES, .var "s", .lbrace, .iri "http://example.org/a", .iri "http://example.org/b", .rbrace,
      .rbrace]).map transformGrp = some q24remote := rfl

/-- Section 4: triples block, FILTER and `SERVICE ?service`. -/
def toks4 : List Tok :=
  [.lbrace,
    .triples [tp (vv "p") (cc dcSubject) (vv "projectSubject"), tp (vv "p") (cc voidEP) (vv "service")], .dot,
    .kw .FILTER, .expr (.regex (.var "projectSubject") "remote"),
    .kw .SERVICE, .var "service", .lbrace, t1 (tp (vv "project") (cc doapName) (vv "projectName")), .dot, .rbrace,
  .rbrace]

theorem parse_4 :
    (parseGGP toks4).map (fun g => Pattern.project ["service", "projectName"] (transformGrp g)) = some q4 := rfl

/-- [67] with three alternatives translates left to right: `Union(Union(A, B), C)`. -/
theorem parse_union3 (a b c : TP) :
    (parseGGP [.lbrace, .lbrace, t1 a, .rbrace, .kw .UNION, .lbrace, t1 b, .rbrace,
      .kw .UNION, .lbrace, t1 c, .rbrace, .rbrace]).map transformGrp =
    some (.join (.bgp []) (.union (.union (.join (.bgp []) (.bgp [a])) (.join (.bgp []) (.bgp [b])))
      (.join (.bgp []) (.bgp [c])))) := rfl

/-- [60] BIND, [57] OPTIONAL, [66] MINUS, [58] GRAPH. -/
theorem parse_bind_optional_minus_graph (a b c d : TP) (e : Expr) :
    parseGGP [.lbrace, t1 a, .kw .BIND, .lparen, .expr e, .kw .AS, .var "v", .rparen,
      .kw .OPTIONAL, .lbrace, t1 b, .rbrace, .kw .MINUS, .lbrace, t1 c, .rbrace, .dot,
      .kw .GRAPH, .var "g", .lbrace, t1 d, .rbrace, .rbrace] =
    some (ofList [.other (.triples [a]), .bind e "v", .optional (ofList [.other (.triples [b])]),
      .minus (ofList [.other (.triples [c])]), .other (.graph (.var "g") (ofList [.other (.triples [d])]))]) := rfl

/-- Reduced [8] SubSelect: `{ SELECT ?x WHERE { ?x :p ?y } }`. -/
theorem parse_subselect (a : TP) :
    (parseGGP [.lbrace, .kw .SELECT, .var "x", .kw .WHERE, .lbrace, t1 a, .rbrace, .rbrace]).map transformGrp =
      some (.join (.bgp []) (.project ["x"] (.join (.bgp []) (.bgp [a])))) := rfl

/-- Rejections: SERVICE needs a `VarOrIri` ([59]), FILTER needs a constraint ([68]), and a
group must be closed ([53]). -/
theorem reject_examples (a : TP) :
    parseGGP [.lbrace, .kw .SERVICE, .lbrace, t1 a, .rbrace, .rbrace] = none ∧
    parseGGP [.lbrace, .kw .FILTER, .rbrace] = none ∧
    parseGGP [.lbrace, t1 a] = none ∧
    parseGGP [.lbrace, .kw .SILENT, .iri "x", .lbrace, .rbrace, .rbrace] = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Grammar
end Owl2Verify.SemWeb.Full.SparqlFederated
