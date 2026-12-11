import Owl2Verify.SemWeb.Full.SparqlUpdate.Validation

/-!
# SPARQL 1.1 Update: the document's examples as text, parsed and run

Each example of Section 3 is written as the token list of its request (what a lexer would produce:
`Tok`), parsed with the update grammar of `Syntax.lean`, and run on the "Data before" store; the result
is compared with the "Data after" store.  The checks have the shape of the document: graph store
before, request, graph store after.

The WHERE patterns are parsed by `miniGroup`, a small recogniser of `GroupGraphPattern` that is NOT
part of the specification (SPARQL Query owns that grammar): triples blocks, `GRAPH`, `OPTIONAL`,
`UNION`, nested groups, and `FILTER` with `isBlank(?v)`, `?v < n`, `?v > n`.  Codes: the prefixes
`dc:`, `ns:`, `foaf:`, `xsd:`, `rdf:`, `dcmitype:` are 1-6 and all denote the namespace code 0, so
`dc:title` is the IRI code of its local part; dates are encoded by their year (so
`"1970-01-01T00:00:00-02:00"^^xsd:dateTime` is the literal 1970).
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-! ## The lexical layer for the examples and a small pattern recogniser -/

/-- Operations on codes for the examples. -/
def lexT : Lex where
  pnExpand := fun p l => p + l
  resolve := fun _ n => n
  plainLit := fun n => n
  langLit := fun n l => n + 100000 * (l + 1)
  typedLit := fun n _ => n
  anonBase := 500000
  rdfType := 16
  rdfFirst := 20
  rdfRest := 21
  rdfNil := 22

/-- `FILTER` constraint of the small recogniser: `isBlank(?v)`, `?v < lit`, `?v > lit`
(`other 6` is `isBlank`, `other 4` is `<`, `other 5` is `>`). -/
def condAtom : P FCond := do
  match ← peek with
  | some (.other 6) => do
      advance; expect .lpar
      match ← peek with
      | some (.var v) => do advance; expect .rpar; pure (.isBlank v)
      | _ => pFail
  | some (.var v) => do
      advance
      let op ← peek
      advance
      match ← parseVarOrTerm lexT with
      | .term (.lit n) =>
          match op with
          | some (.other 4) => pure (.ltConst v n)
          | some (.other 5) => pure (.gtConst v n)
          | _ => pFail
      | _ => pFail
  | _ => pFail

/-- `Constraint ::= BrackettedExpression | BuiltInCall` for the small recogniser. -/
def parseFilterC : P FCond := do
  match ← peek with
  | some .lpar => do advance; let c ← condAtom; expect .rpar; pure c
  | _ => condAtom

mutual
/-- `GroupGraphPattern ::= '{' GroupGraphPatternSub '}'` of the small recogniser. -/
def miniGroup : Nat → P SPat
  | 0 => pFail
  | f + 1 => do
    expect .lbrace
    miniItems f (.bgp []) []

/-- `GroupGraphPatternSub ::= TriplesBlock? ( GraphPatternNotTriples '.'? TriplesBlock? )*`; the
filters of a group apply to the whole group (`other 1` is `FILTER`, `other 2` `OPTIONAL`, `other 3`
`UNION`). -/
def miniItems : Nat → SPat → List FCond → P SPat
  | 0, _, _ => pFail
  | f + 1, cur, fs => do
    match ← peek with
    | some .rbrace => do advance; pure (fs.foldl (fun p c => .filter c p) cur)
    | some .dot => do advance; miniItems f cur fs
    | some (.kw .graph) => do
        advance
        let g ← parseVarOrIri lexT
        let p ← miniGroup f
        miniItems f (.join cur (.graph g p)) fs
    | some (.other 2) => do
        advance
        let p ← miniGroup f
        miniItems f (.opt cur p) fs
    | some (.other 1) => do
        advance
        let c ← parseFilterC
        miniItems f cur (fs ++ [c])
    | some .lbrace => do
        let p ← miniGroup f
        let p' ← miniUnions f p
        miniItems f (.join cur p') fs
    | t =>
        if startsTriples t then do
          let ts ← collectTP (triplesTemplate lexT f)
          miniItems f (.join cur (.bgp ts)) fs
        else pFail

/-- `( 'UNION' GroupGraphPattern )*`. -/
def miniUnions : Nat → SPat → P SPat
  | 0, _ => pFail
  | f + 1, p => do
    match ← peek with
    | some (.other 3) => do advance; let q ← miniGroup f; miniUnions f (.union p q)
    | _ => pure p
end

/-- The pattern parser as a `Grammar`. -/
def miniGrammar : Grammar SPat := fun s => miniGroup (4 * s.toks.length + 8) s

/-- Parse a token list with the update grammar. -/
def parseT (toks : List Tok) : Option (UpdateRequest SPat) := parseUpdate lexT miniGrammar miniE toks

/-- Run a token-level request on a store (literal formal policy) and compare with the expected store. -/
def runText (before : GraphStore) (toks : List Tok) (after : GraphStore) : Bool :=
  match parseT toks with
  | some req => runEq before req after
  | none => false

/-! ## Tokens -/

def pfx (k : Nat) : List Tok := [.kw .prefix, .pnameNs k, .iriref 0]
def pq (k loc : Nat) : Tok := .pnameLn k loc
def iT (n : Nat) : Tok := .iriref n

/-- prefix numbers -/
def pDc : Nat := 1
def pNs : Nat := 2
def pFoaf : Nat := 3
def pXsd : Nat := 4
def pRdf : Nat := 5
def pDcm : Nat := 6

def dcTitleT : Tok := pq pDc 10
def dcCreatorT : Tok := pq pDc 11
def dcDateT : Tok := pq pDc 12
def nsPriceT : Tok := pq pNs 13
def givenNameT : Tok := pq pFoaf 14
def foafMboxT : Tok := pq pFoaf 18
def foafNameT : Tok := pq pFoaf 19
def xsdDateTimeT : Tok := pq pXsd 77

/-- `"year-01-01T00:00:00-02:00"^^xsd:dateTime` (a date, encoded by its year). -/
def dateT (y : Nat) : List Tok := [.str y, .hathat, xsdDateTimeT]

/-! ## The examples of Section 3: text, store before, store after -/

/-- Example 1. -/
example : runText ⟨[tr book1 nsPrice (L 42)], []⟩
    (pfx pDc ++ [.kw .insert, .kw .data, .lbrace, iT 1, dcTitleT, .str 101, .semi, dcCreatorT, .str 102,
      .dot, .rbrace])
    ⟨[tr book1 nsPrice (L 42), tr book1 dcTitle (L 101), tr book1 dcCreator (L 102)], []⟩ = true := by
  decide +kernel

/-- Example 2. -/
example : runText ⟨[], [(bookStore, [tr book1 dcTitle (L 103)])]⟩
    (pfx pDc ++ pfx pNs ++ [.kw .insert, .kw .data, .lbrace, .kw .graph, iT bookStore, .lbrace, iT 1,
      nsPriceT, .num 42, .rbrace, .rbrace])
    ⟨[], [(bookStore, [tr book1 dcTitle (L 103), tr book1 nsPrice (L 42)])]⟩ = true := by
  decide +kernel

/-- Example 3. -/
example : runText ⟨[tr book2 nsPrice (L 42), tr book2 dcTitle (L 104), tr book2 dcCreator (L 105)], []⟩
    (pfx pDc ++ [.kw .delete, .kw .data, .lbrace, iT 2, dcTitleT, .str 104, .semi, dcCreatorT, .str 105,
      .dot, .rbrace])
    ⟨[tr book2 nsPrice (L 42)], []⟩ = true := by
  decide +kernel

/-- Example 4: two operations, each with its own prologue, separated by `;`. -/
example : runText ⟨[], [(bookStore, [tr book1 dcTitle (L 106)])]⟩
    (pfx pDc ++ [.kw .delete, .kw .data, .lbrace, .kw .graph, iT bookStore, .lbrace, iT 1, dcTitleT,
      .str 106, .rbrace, .rbrace, .semi] ++
     pfx pDc ++ [.kw .insert, .kw .data, .lbrace, .kw .graph, iT bookStore, .lbrace, iT 1, dcTitleT,
      .str 107, .rbrace, .rbrace])
    ⟨[], [(bookStore, [tr book1 dcTitle (L 107)])]⟩ = true := by
  decide +kernel

/-- Example 5. -/
example : runText
    ⟨[], [(addresses, [tr (I 42) givenName (L 110), tr (I 42) familyName (L 111),
                        tr (I 43) givenName (L 110), tr (I 43) familyName (L 112)])]⟩
    (pfx pFoaf ++ [.kw .with_, iT addresses, .kw .delete, .lbrace, .var 0, givenNameT, .str 110, .rbrace,
      .kw .insert, .lbrace, .var 0, givenNameT, .str 113, .rbrace, .kw .where_, .lbrace, .var 0,
      givenNameT, .str 110, .rbrace])
    ⟨[], [(addresses, [tr (I 42) givenName (L 113), tr (I 42) familyName (L 111),
                        tr (I 43) givenName (L 113), tr (I 43) familyName (L 112)])]⟩ = true := by
  decide +kernel

/-- Example 6 as printed (`FILTER ( ?date > ... )`). -/
def ex6Tokens (op : Nat) : List Tok :=
  pfx pDc ++ pfx pXsd ++ [.kw .delete, .lbrace, .var 0, .var 1, .var 2, .rbrace, .kw .where_, .lbrace,
    .var 0, dcDateT, .var 3, .dot, .other 1, .lpar, .var 3, .other op] ++ dateT 1970 ++
    [.rpar, .var 0, .var 1, .var 2, .rbrace]

example : runText ex6before (ex6Tokens 5) ex6after = true := by decide +kernel

/-- Example 6 with the filter corrected by errata-update-1 (`<`): not the printed data (OBS-6). -/
example : runText ex6before (ex6Tokens 4) ex6after = false := by decide +kernel

/-- Example 7. -/
example : runText
    ⟨[], [(addresses, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130),
                        tr (I 51) rdfType foafPerson, tr (I 51) givenName (L 131)])]⟩
    (pfx pFoaf ++ [.kw .with_, iT addresses, .kw .delete, .lbrace, .var 0, .var 1, .var 2, .rbrace,
      .kw .where_, .lbrace, .var 0, .var 1, .var 2, .semi, givenNameT, .str 131, .rbrace])
    ⟨[], [(addresses, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)])]⟩ = true := by
  decide +kernel

/-- Data of Examples 8 and 10. -/
def ex8before : GraphStore :=
  ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1977), tr book2 dcDate (L 1948),
                     tr book2 dcTitle (L 121)]),
        (bookStore2, [tr book4 dcTitle (L 124)])]⟩

/-- Example 8. -/
example : runText ex8before
    (pfx pDc ++ pfx pXsd ++ [.kw .insert, .lbrace, .kw .graph, iT bookStore2, .lbrace, .var 0, .var 1,
      .var 2, .rbrace, .rbrace, .kw .where_, .lbrace, .kw .graph, iT bookStore, .lbrace, .var 0, dcDateT,
      .var 3, .dot, .other 1, .lpar, .var 3, .other 5] ++ dateT 1970 ++
      [.rpar, .var 0, .var 1, .var 2, .rbrace, .rbrace])
    ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1977), tr book2 dcDate (L 1948),
                       tr book2 dcTitle (L 121)]),
          (bookStore2, [tr book4 dcTitle (L 124), tr book1 dcTitle (L 120), tr book1 dcDate (L 1977)])]⟩
    = true := by
  decide +kernel

/-- Example 9 (OPTIONAL; stored blank nodes are matched). -/
example : runText
    ⟨[], [(people, [tr (.bnode 1) rdfType foafPerson, tr (.bnode 1) foafName (L 140),
                    tr (.bnode 1) foafMbox (I 60), tr (.bnode 2) rdfType foafPerson,
                    tr (.bnode 2) foafName (L 141)])]⟩
    (pfx pFoaf ++ pfx pRdf ++ [.kw .insert, .lbrace, .kw .graph, iT addresses, .lbrace, .var 0, foafNameT,
      .var 1, .dot, .var 0, foafMboxT, .var 2, .rbrace, .rbrace, .kw .where_, .lbrace, .kw .graph,
      iT people, .lbrace, .var 0, foafNameT, .var 1, .dot, .other 2, .lbrace, .var 0, foafMboxT, .var 2,
      .rbrace, .rbrace, .rbrace])
    ⟨[], [(people, [tr (.bnode 1) rdfType foafPerson, tr (.bnode 1) foafName (L 140),
                    tr (.bnode 1) foafMbox (I 60), tr (.bnode 2) rdfType foafPerson,
                    tr (.bnode 2) foafName (L 141)]),
          (addresses, [tr (.bnode 1) foafName (L 140), tr (.bnode 1) foafMbox (I 60),
                       tr (.bnode 2) foafName (L 141)])]⟩ = true := by
  decide +kernel

/-- Data of Example 10. -/
def ex10before : GraphStore :=
  ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1996), tr book1 rdfType (I 70),
                     tr book3 dcTitle (L 123)]),
        (bookStore2, [tr book4 dcTitle (L 124)])]⟩

/-- The "Data after" of Example 10 as printed. -/
def ex10after : GraphStore :=
  ⟨[], [(bookStore, [tr book3 dcTitle (L 123)]),
        (bookStore2, [tr book4 dcTitle (L 124), tr book1 dcTitle (L 120), tr book1 dcDate (L 1996),
                      tr book1 rdfType (I 70)])]⟩

/-- Example 10 with the second operation's pattern `?book dc:date ?date ; <verb> dcmitype:PhysicalObject`
where `verb` is the given token: the document writes `dc:type`, the data says `a`. -/
def ex10Tokens (verb : Tok) : List Tok :=
  pfx pDc ++ pfx pDcm ++ pfx pXsd ++
  [.kw .insert, .lbrace, .kw .graph, iT bookStore2, .lbrace, .var 0, .var 1, .var 2, .rbrace, .rbrace,
   .kw .where_, .lbrace, .kw .graph, iT bookStore, .lbrace, .var 0, dcDateT, .var 3, .dot, .other 1,
   .lpar, .var 3, .other 4] ++ dateT 2000 ++ [.rpar, .var 0, .var 1, .var 2, .rbrace, .rbrace, .semi,
   .kw .with_, iT bookStore, .kw .delete, .lbrace, .var 0, .var 1, .var 2, .rbrace, .kw .where_, .lbrace,
   .var 0, dcDateT, .var 3, .semi, verb, pq pDcm 70, .dot, .other 1, .lpar, .var 3, .other 4] ++
   dateT 2000 ++ [.rpar, .var 0, .var 1, .var 2, .rbrace]

/-- Example 10 with `a` (rdf:type) in the second pattern gives the printed "Data after". -/
example : runText ex10before (ex10Tokens .a_) ex10after = true := by decide +kernel

/-- Example 10 as printed, with `dc:type` (a different IRI from `rdf:type`): the DELETE matches
nothing, and the data after is NOT the printed one (observation OBS-11). -/
example : runText ex10before (ex10Tokens (pq pDc 25)) ex10after = false := by decide +kernel

/-- Example 11. -/
example : runText
    ⟨[tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130), tr (I 51) rdfType foafPerson,
      tr (I 51) givenName (L 131), tr (I 51) foafMbox (I 61)], []⟩
    (pfx pFoaf ++ [.kw .delete, .kw .where_, .lbrace, .var 0, givenNameT, .str 131, .semi, .var 1, .var 2,
      .rbrace])
    ⟨[tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)], []⟩ = true := by
  decide +kernel

/-- Example 12. -/
example : runText
    ⟨[], [(names, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130),
                   tr (I 51) rdfType foafPerson, tr (I 51) givenName (L 131)]),
          (addresses, [tr (I 50) foafMbox (I 61), tr (I 51) foafMbox (I 62)])]⟩
    (pfx pFoaf ++ [.kw .delete, .kw .where_, .lbrace, .kw .graph, iT names, .lbrace, .var 0, givenNameT,
      .str 131, .semi, .var 1, .var 2, .rbrace, .kw .graph, iT addresses, .lbrace, .var 0, .var 3, .var 4,
      .rbrace, .rbrace])
    ⟨[], [(names, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)]),
          (addresses, [tr (I 50) foafMbox (I 61)])]⟩ = true := by
  decide +kernel

/-- Examples 13-15 on the document's data (william in the default graph, fred in `<named>`). -/
def ex13dg : Graph := [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130), tr (I 50) foafMbox (I 61)]
def ex13fred : Graph := [tr (I 51) rdfType foafPerson, tr (I 51) givenName (L 131)]

/-- Example 13: `COPY DEFAULT TO <named>`. -/
example : runText ⟨ex13dg, [(named, ex13fred)]⟩ [.kw .copy, .kw .default, .kw .to, iT named]
    ⟨ex13dg, [(named, ex13dg)]⟩ = true := by decide +kernel

/-- Example 14: `MOVE DEFAULT TO <named>`. -/
example : runText ⟨ex13dg, [(named, ex13fred)]⟩ [.kw .move, .kw .default, .kw .to, iT named]
    ⟨[], [(named, ex13dg)]⟩ = true := by decide +kernel

/-- Example 15: `ADD DEFAULT TO <named>` (fred keeps only his type triple here, as in the document). -/
example : runText ⟨ex13dg, [(named, [tr (I 51) rdfType foafPerson])]⟩
    [.kw .add, .kw .default, .kw .to, iT named]
    ⟨ex13dg, [(named, tr (I 51) rdfType foafPerson :: ex13dg)]⟩ = true := by decide +kernel

/-- The example of 4.2.4: `DELETE { ?S ?P ?O } WHERE { ?S ?P ?O . FILTER ( isBlank(?S)) }`. -/
example : runText ⟨[tr (.bnode 7) rdfType foafPerson, tr (I 80) rdfType foafPerson], []⟩
    [.kw .delete, .lbrace, .var 0, .var 1, .var 2, .rbrace, .kw .where_, .lbrace, .var 0, .var 1, .var 2,
     .dot, .other 1, .lpar, .other 6, .lpar, .var 0, .rpar, .rpar, .rbrace]
    ⟨[tr (I 80) rdfType foafPerson], []⟩ = true := by decide +kernel

/-! ## The grammar: every production of [29]-[52] on a sentence, and the notes -/

/-- Empty request ([29]: `Update ::= Prologue ( Update1 ( ';' Update )? )?`) and a prologue alone. -/
example : parseT [] = some [] := by decide +kernel
example : parseT (pfx pDc) = some [] := by decide +kernel

/-- A trailing `;` is optional ([29], Section 3). -/
example : parseT [.kw .clear, .kw .all] = some [.clear false .all] := by decide +kernel
example : parseT [.kw .clear, .kw .all, .semi] = some [.clear false .all] := by decide +kernel
example : parseT [.kw .clear, .kw .all, .semi, .kw .drop, .kw .named] =
    some [.clear false .all, .drop false .named] := by decide +kernel

/-- [31] LOAD, with SILENT and INTO. -/
example : parseT [.kw .load, iT 900] = some [.load false 900 none] := by decide +kernel
example : parseT [.kw .load, .kw .silent, iT 900, .kw .into, .kw .graph, iT 30] =
    some [.load true 900 (some 30)] := by decide +kernel
/-- LOAD ... INTO needs `GRAPH` ([46]). -/
example : parseT [.kw .load, iT 900, .kw .into, iT 30] = none := by decide +kernel

/-- [32] CLEAR and [33] DROP: all four forms of [47], each with and without SILENT. -/
example : parseT [.kw .clear, .kw .graph, iT 30] = some [.clear false (.graph 30)] := by decide +kernel
example : parseT [.kw .clear, .kw .silent, .kw .default] = some [.clear true .default] := by decide +kernel
example : parseT [.kw .clear, .kw .named] = some [.clear false .named] := by decide +kernel
example : parseT [.kw .clear, .kw .silent, .kw .all] = some [.clear true .all] := by decide +kernel
example : parseT [.kw .drop, .kw .graph, iT 30] = some [.drop false (.graph 30)] := by decide +kernel
example : parseT [.kw .drop, .kw .silent, .kw .default] = some [.drop true .default] := by decide +kernel
example : parseT [.kw .drop, .kw .named] = some [.drop false .named] := by decide +kernel
example : parseT [.kw .drop, .kw .silent, .kw .all] = some [.drop true .all] := by decide +kernel
/-- CLEAR / DROP need `GRAPH` before the IRI ([46]). -/
example : parseT [.kw .clear, iT 30] = none := by decide +kernel

/-- [34] CREATE. -/
example : parseT [.kw .create, .kw .graph, iT 40] = some [.create false 40] := by decide +kernel
example : parseT [.kw .create, .kw .silent, .kw .graph, iT 40] = some [.create true 40] := by decide +kernel
example : parseT [.kw .create, iT 40] = none := by decide +kernel

/-- [35]-[37] ADD, MOVE, COPY with [45] `GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri`. -/
example : parseT [.kw .add, .kw .graph, iT 30, .kw .to, .kw .default] =
    some [.add false (.graph 30) .default] := by decide +kernel
example : parseT [.kw .add, .kw .silent, iT 30, .kw .to, iT 31] =
    some [.add true (.graph 30) (.graph 31)] := by decide +kernel
example : parseT [.kw .move, .kw .default, .kw .to, .kw .graph, iT 31] =
    some [.move false .default (.graph 31)] := by decide +kernel
example : parseT [.kw .move, .kw .silent, iT 30, .kw .to, .kw .default] =
    some [.move true (.graph 30) .default] := by decide +kernel
example : parseT [.kw .copy, iT 30, .kw .to, iT 31] = some [.copy false (.graph 30) (.graph 31)] := by decide +kernel
example : parseT [.kw .copy, .kw .silent, .kw .default, .kw .to, .kw .default] =
    some [.copy true .default .default] := by decide +kernel
example : parseT [.kw .copy, iT 30, iT 31] = none := by decide +kernel

/-- [38] INSERT DATA, [39] DELETE DATA: ground quads, with and without GRAPH blocks ([50], [51]). -/
example : parseT [.kw .insert, .kw .data, .lbrace, .rbrace] = some [.insertData .empty] := by decide +kernel
example : parseT [.kw .insert, .kw .data, .lbrace, iT 1, iT 2, iT 3, .rbrace] =
    some [.insertData (.seq (.triples [T (I 1) (I 2) (I 3)]) .empty)] := by decide +kernel
example : parseT [.kw .insert, .kw .data, .lbrace, .kw .graph, iT 30, .lbrace, .rbrace, .rbrace] =
    some [.insertData (.seq (.graph (.iri 30) []) .empty)] := by decide +kernel
/-- Triples, GRAPH block, `.`, triples again ([50]). -/
example : parseT [.kw .insert, .kw .data, .lbrace, iT 1, iT 2, iT 3, .dot, .kw .graph, iT 30, .lbrace,
      iT 4, iT 5, iT 6, .rbrace, .dot, iT 7, iT 8, iT 9, .rbrace] =
    some [.insertData (.seq (.triples [T (I 1) (I 2) (I 3)]) (.seq (.graph (.iri 30) [T (I 4) (I 5) (I 6)])
      (.seq (.triples [T (I 7) (I 8) (I 9)]) .empty)))] := by decide +kernel
/-- Note 8: no variables in QuadData (also not as graph name). -/
example : parseT [.kw .insert, .kw .data, .lbrace, .var 0, iT 2, iT 3, .rbrace] = none := by decide +kernel
example : parseT [.kw .insert, .kw .data, .lbrace, .kw .graph, .var 0, .lbrace, iT 1, iT 2, iT 3, .rbrace,
    .rbrace] = none := by decide +kernel
example : parseT [.kw .delete, .kw .data, .lbrace, iT 1, .var 1, iT 3, .rbrace] = none := by decide +kernel
/-- Note 9: no blank node syntax in DELETE DATA, DELETE WHERE, DeleteClause (labels, `[]`, `[...]`,
collections); allowed in INSERT DATA and InsertClause. -/
example : parseT [.kw .delete, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .rbrace] = none := by decide +kernel
example : parseT [.kw .delete, .kw .data, .lbrace, .anon, iT 2, iT 3, .rbrace] = none := by decide +kernel
example : parseT [.kw .delete, .kw .where_, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace] = none := by decide +kernel
example : parseT [.kw .delete, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace, .kw .where_, .lbrace,
    .rbrace] = none := by decide +kernel
example : (parseT [.kw .insert, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .rbrace]).isSome = true := by
  decide +kernel
example : (parseT [.kw .insert, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace, .kw .where_, .lbrace,
    .var 0, .var 1, .var 2, .rbrace]).isSome = true := by decide +kernel

/-- [40] DELETE WHERE. -/
example : parseT [.kw .delete, .kw .where_, .lbrace, .var 0, iT 2, .var 1, .rbrace] =
    some [.deleteWhere (.seq (.triples [(.var 0, Tm (I 2), .var 1)]) .empty)] := by decide +kernel

/-- [41]-[44] Modify: every combination of WITH, DELETE, INSERT, USING, USING NAMED. -/
def mw : List Tok := [.kw .where_, .lbrace, .rbrace]

example : parseT ([.kw .delete, .lbrace, .rbrace] ++ mw) =
    some [.modify none (.delOnly .empty) [] (.bgp [])] := by decide +kernel
example : parseT ([.kw .insert, .lbrace, .rbrace] ++ mw) =
    some [.modify none (.insOnly .empty) [] (.bgp [])] := by decide +kernel
example : parseT ([.kw .delete, .lbrace, .rbrace, .kw .insert, .lbrace, .rbrace] ++ mw) =
    some [.modify none (.delIns .empty .empty) [] (.bgp [])] := by decide +kernel
example : parseT ([.kw .with_, iT 30, .kw .delete, .lbrace, .rbrace] ++ mw) =
    some [.modify (some 30) (.delOnly .empty) [] (.bgp [])] := by decide +kernel
example : parseT ([.kw .insert, .lbrace, .rbrace, .kw .using, iT 30, .kw .using, .kw .named, iT 31] ++ mw) =
    some [.modify none (.insOnly .empty) [.using 30, .usingNamed 31] (.bgp [])] := by decide +kernel
/-- The grammar does not permit both clauses to be omitted, nor a Modify without WHERE. -/
example : parseT ([.kw .with_, iT 30] ++ mw) = none := by decide +kernel
example : parseT [.kw .delete, .lbrace, .rbrace] = none := by decide +kernel
example : parseT [.kw .insert, .lbrace, .rbrace, .kw .delete, .lbrace, .rbrace, .kw .where_, .lbrace, .rbrace] =
    none := by decide +kernel

/-! ### The triples-template productions [52], [75]-[80], [98]-[109]

Property lists with `;`, object lists with `,`, `a`, `[]`, `[ ... ]`, collections, NIL, literals with
language tag and datatype, prefixed names. -/

/-- Parse a template, returning its triples: `INSERT DATA { ... }` with the given tokens inside. -/
def tmpl (toks : List Tok) : Option (List TP) :=
  match parseT ([.kw .insert, .kw .data, .lbrace] ++ toks ++ [.rbrace]) with
  | some [.insertData (.seq (.triples ts) .empty)] => some ts
  | _ => none

/-- Object list. -/
example : tmpl [iT 1, iT 2, iT 3, .comma, iT 4] =
    some [T (I 1) (I 2) (I 3), T (I 1) (I 2) (I 4)] := by decide +kernel
/-- Predicate-object list with `;`, repeated `;`, trailing `;`. -/
example : tmpl [iT 1, iT 2, iT 3, .semi, iT 5, iT 6] =
    some [T (I 1) (I 2) (I 3), T (I 1) (I 5) (I 6)] := by decide +kernel
example : tmpl [iT 1, iT 2, iT 3, .semi, .semi, iT 5, iT 6, .semi] =
    some [T (I 1) (I 2) (I 3), T (I 1) (I 5) (I 6)] := by decide +kernel
/-- `a` is rdf:type. -/
example : tmpl [iT 1, .a_, iT 3] = some [T (I 1) (I 16) (I 3)] := by decide +kernel
/-- Several triples separated by `.`, optional final `.`. -/
example : tmpl [iT 1, iT 2, iT 3, .dot, iT 4, iT 5, iT 6, .dot] =
    some [T (I 1) (I 2) (I 3), T (I 4) (I 5) (I 6)] := by decide +kernel
/-- Literals: plain, language tag, datatype, number; NIL is `rdf:nil`. -/
example : tmpl [iT 1, iT 2, .str 7] = some [T (I 1) (I 2) (L 7)] := by decide +kernel
example : tmpl [iT 1, iT 2, .str 7, .langtag 1] = some [T (I 1) (I 2) (L 200007)] := by decide +kernel
example : tmpl [iT 1, iT 2, .str 7, .hathat, iT 9] = some [T (I 1) (I 2) (L 7)] := by decide +kernel
example : tmpl [iT 1, iT 2, .num 5] = some [T (I 1) (I 2) (L 5)] := by decide +kernel
example : tmpl [iT 1, iT 2, .nil] = some [T (I 1) (I 2) (I 22)] := by decide +kernel
/-- Blank node labels and `[]` (a fresh label from `anonBase`). -/
example : tmpl [.bnodeLabel 3, iT 2, .anon] = some [T (.bnode 3) (I 2) (.bnode 500000)] := by decide +kernel
/-- `[ p o ]` as object: nested triples first, then the triple with the fresh node. -/
example : tmpl [iT 1, iT 2, .lbrack, iT 5, iT 6, .rbrack] =
    some [T (.bnode 500000) (I 5) (I 6), T (I 1) (I 2) (.bnode 500000)] := by decide +kernel
/-- `[ p o ]` as subject with and without a following property list. -/
example : tmpl [.lbrack, iT 5, iT 6, .rbrack] = some [T (.bnode 500000) (I 5) (I 6)] := by decide +kernel
example : tmpl [.lbrack, iT 5, iT 6, .rbrack, iT 7, iT 8] =
    some [T (.bnode 500000) (I 5) (I 6), T (.bnode 500000) (I 7) (I 8)] := by decide +kernel
/-- A collection as object: `( 10 11 )` becomes two list cells. -/
example : tmpl [iT 1, iT 2, .lpar, iT 10, iT 11, .rpar] =
    some [T (.bnode 500000) (I 20) (I 10), T (.bnode 500000) (I 21) (.bnode 500001),
          T (.bnode 500001) (I 20) (I 11), T (.bnode 500001) (I 21) (I 22),
          T (I 1) (I 2) (.bnode 500000)] := by decide +kernel
/-- Variables are allowed in a template for INSERT (not in INSERT DATA). -/
example : (parseT [.kw .insert, .lbrace, .var 0, .var 1, .var 2, .rbrace, .kw .where_, .lbrace, .rbrace]).isSome
    = true := by decide +kernel
/-- Syntax errors: missing object, unbalanced braces, junk after the request. -/
example : parseT [.kw .insert, .kw .data, .lbrace, iT 1, iT 2, .rbrace] = none := by decide +kernel
example : parseT [.kw .insert, .kw .data, .lbrace, iT 1, iT 2, iT 3] = none := by decide +kernel
example : parseT [.kw .clear, .kw .all, .kw .all] = none := by decide +kernel
/-- An undeclared prefix is an error; a declared one expands. -/
example : parseT [.kw .insert, .kw .data, .lbrace, .pnameLn 9 1, iT 2, iT 3, .rbrace] = none := by decide +kernel
example : parseT [.kw .prefix, .pnameNs 9, .iriref 100, .kw .insert, .kw .data, .lbrace, .pnameLn 9 1, iT 2,
    iT 3, .rbrace] =
    some [.insertData (.seq (.triples [T (I 101) (I 2) (I 3)]) .empty)] := by decide +kernel
/-- The empty-prefix and `BASE` declarations are accepted ([4]-[6]); the expansion of the base is a parameter. -/
example : parseT [.kw .base, .iriref 100, .kw .clear, .kw .all] = some [.clear false .all] := by decide +kernel

/-! ### Section 19.6: blank node labels -/

/-- The same label in two INSERT DATA operations of one request is rejected; in one operation, or in
two different QuadPattern clauses (INSERT templates), it is fine. -/
example : parseT [.kw .insert, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .rbrace, .semi, .kw .insert,
    .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 4, .rbrace] = none := by decide +kernel
example : (parseT [.kw .insert, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .rbrace, .semi, .kw .insert,
    .kw .data, .lbrace, .bnodeLabel 2, iT 2, iT 4, .rbrace]).isSome = true := by decide +kernel
example : (parseT [.kw .insert, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .dot, .bnodeLabel 1, iT 2,
    iT 4, .rbrace]).isSome = true := by decide +kernel
/-- Two WHERE clauses of one request must not share a blank node label. -/
example : parseT [.kw .insert, .lbrace, .rbrace, .kw .where_, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace,
    .semi, .kw .insert, .lbrace, .rbrace, .kw .where_, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace] =
    none := by decide +kernel
example : (parseT [.kw .insert, .lbrace, .rbrace, .kw .where_, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace,
    .semi, .kw .insert, .lbrace, .rbrace, .kw .where_, .lbrace, .bnodeLabel 2, iT 2, .var 0, .rbrace]).isSome
    = true := by decide +kernel
/-- The same label in an INSERT DATA and in a WHERE clause of one request is allowed (no rule forbids it). -/
example : (parseT [.kw .insert, .kw .data, .lbrace, .bnodeLabel 1, iT 2, iT 3, .rbrace, .semi, .kw .insert,
    .lbrace, .rbrace, .kw .where_, .lbrace, .bnodeLabel 1, iT 2, .var 0, .rbrace]).isSome = true := by decide +kernel

/-- A blank node in a WHERE pattern acts as a variable: `DELETE { ?x p ?y } WHERE { ?x p _:b }` matches
every triple with predicate p (4.2.4 / Query 4.1.4), and the label does not appear in the solution used
by the template. -/
example : runText ⟨[tr (I 1) (I 2) (I 3), tr (I 4) (I 2) (I 5)], []⟩
    [.kw .delete, .lbrace, .var 0, iT 2, .var 1, .rbrace, .kw .where_, .lbrace, .var 0, iT 2, .var 1, .rbrace]
    ⟨[], []⟩ = true := by decide +kernel

example : runText ⟨[tr (I 1) (I 2) (I 3), tr (I 4) (I 2) (I 5)], []⟩
    [.kw .delete, .lbrace, .var 0, iT 2, iT 3, .rbrace, .kw .where_, .lbrace, .var 0, iT 2, .bnodeLabel 1,
     .rbrace]
    ⟨[tr (I 4) (I 2) (I 5)], []⟩ = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlUpdate
