import Owl2Verify.SemWeb.Full.SparqlQueryForms.Rules

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Update

  The second entry point of the grammar of SPARQL 1.1 Query section 19.8 (note 5: "There are
  two entry points into the grammar: QueryUnit for SPARQL queries, and UpdateUnit for SPARQL
  Update requests"): the update productions [3] and [29]-[52], parsed into an abstract
  syntax, and the restrictions on update requests stated in section 19 (19.6 blank nodes and
  blank node labels; 19.8 notes 8, 9 and 10).

  Added in the completion pass (December 2026). Only the syntax is translated here: what an
  update operation does belongs to SPARQL 1.1 Update, a different document. The productions
  shared with queries (Prologue, iri, VarOrIri, GroupGraphPattern, TriplesSameSubject) are
  those of `Parser.lean`; blank nodes are read as pattern blank nodes (labels ".l<label>",
  allocated ".b<n>") so that 19.6 can be checked on labels.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## Abstract syntax of [29]-[52] -/

/-- [47] GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL' -/
inductive GraphRefAll where
  | graph (i : IRI)
  | default
  | named
  | all
  deriving DecidableEq, Repr

/-- [45] GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri -/
inductive GraphOrDefault where
  | default
  | graph (i : IRI)
  deriving DecidableEq, Repr

/-- [50] Quads: blocks of triples, each in the default graph (`none`, a TriplesTemplate) or
in a graph ([51] QuadsNotTriples ::= 'GRAPH' VarOrIri '{' TriplesTemplate? '}'). -/
abbrev Quads := List (Option TV × List PTriple)

/-- [30] Update1 ::= Load | Clear | Drop | Add | Move | Copy | Create | InsertData |
DeleteData | DeleteWhere | Modify. The Boolean of the graph management operations is
'SILENT'. -/
inductive Update1 where
  /-- [31] Load ::= 'LOAD' 'SILENT'? iri ( 'INTO' GraphRef )? -/
  | load (silent : Bool) (src : IRI) (into : Option IRI)
  /-- [32] Clear ::= 'CLEAR' 'SILENT'? GraphRefAll -/
  | clear (silent : Bool) (g : GraphRefAll)
  /-- [33] Drop ::= 'DROP' 'SILENT'? GraphRefAll -/
  | drop (silent : Bool) (g : GraphRefAll)
  /-- [34] Create ::= 'CREATE' 'SILENT'? GraphRef -/
  | create (silent : Bool) (g : IRI)
  /-- [35] Add ::= 'ADD' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  | add (silent : Bool) (src dst : GraphOrDefault)
  /-- [36] Move ::= 'MOVE' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  | move (silent : Bool) (src dst : GraphOrDefault)
  /-- [37] Copy ::= 'COPY' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  | copy (silent : Bool) (src dst : GraphOrDefault)
  /-- [38] InsertData ::= 'INSERT DATA' QuadData -/
  | insertData (q : Quads)
  /-- [39] DeleteData ::= 'DELETE DATA' QuadData -/
  | deleteData (q : Quads)
  /-- [40] DeleteWhere ::= 'DELETE WHERE' QuadPattern -/
  | deleteWhere (q : Quads)
  /-- [41] Modify ::= ( 'WITH' iri )? ( DeleteClause InsertClause? | InsertClause )
  UsingClause* 'WHERE' GroupGraphPattern, with [42] DeleteClause ::= 'DELETE' QuadPattern,
  [43] InsertClause ::= 'INSERT' QuadPattern, [44] UsingClause ::= 'USING' ( iri | 'NAMED'
  iri ) (the Boolean is NAMED). At least one of `del`, `ins` is present. -/
  | modify (with_ : Option IRI) (del ins : Option Quads) (usings : List (Bool × IRI))
      (wher : GGP)

/-- An update request ([3] UpdateUnit, [29] Update): the operations in order and the
prologue in effect at the end. -/
structure UpdateRequest where
  prologue : Prologue
  ops : List Update1

/-! ## Parser -/

/-- [52] TriplesTemplate ::= TriplesSameSubject ( '.' TriplesTemplate? )?, made optional:
stops before '}' and before 'GRAPH' (the start of [51] QuadsNotTriples). -/
def pTriplesTemplateOpt : Nat → PM (List PTriple)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if (← atP k!"}") || (← atKw k!"GRAPH") then return []
    let ts ← pTriplesSameSubject false n
    if ← optP k!"." then return ts ++ (← pTriplesTemplateOpt n) else return ts

/-- [50] Quads ::= TriplesTemplate? ( QuadsNotTriples '.'? TriplesTemplate? )* and
[51] QuadsNotTriples ::= 'GRAPH' VarOrIri '{' TriplesTemplate? '}'. -/
def pQuads : Nat → PM Quads
  | 0 => throw k!"fuel"
  | n + 1 => do
    let ts ← pTriplesTemplateOpt n
    let first : Quads := if ts.isEmpty then [] else [(none, ts)]
    if ← optKw k!"GRAPH" then
      let g ← pVarOrIri
      expectP k!"{"
      let gts ← pTriplesTemplateOpt n
      expectP k!"}"
      let _ ← optP k!"."
      return first ++ [(some g, gts)] ++ (← pQuads n)
    else return first

/-- [48] QuadPattern ::= '{' Quads '}' and [49] QuadData ::= '{' Quads '}' (the same
syntax; note 8 restricts QuadData, see `quadDataNoVarsOK`). -/
def pQuadBraces (n : Nat) : PM Quads := do
  expectP k!"{"
  let q ← pQuads n
  expectP k!"}"
  return q

/-- 'SILENT'? -/
def pSilent : PM Bool := optKw k!"SILENT"

/-- [46] GraphRef ::= 'GRAPH' iri -/
def pGraphRef : PM IRI := do
  expectKw k!"GRAPH"
  pIri

/-- [47] GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL' -/
def pGraphRefAll : PM GraphRefAll := do
  if ← optKw k!"DEFAULT" then return .default
  else if ← optKw k!"NAMED" then return .named
  else if ← optKw k!"ALL" then return .all
  else return .graph (← pGraphRef)

/-- [45] GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri -/
def pGraphOrDefault : PM GraphOrDefault := do
  if ← optKw k!"DEFAULT" then return .default
  else
    let _ ← optKw k!"GRAPH"
    return .graph (← pIri)

/-- UsingClause* ([44]). -/
def pUsings : Nat → PM (List (Bool × IRI))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optKw k!"USING" then
      let named ← optKw k!"NAMED"
      let i ← pIri
      return (named, i) :: (← pUsings n)
    else return []

/-- Keywords that start an [30] Update1. -/
def update1Starts : List Str :=
  [k!"LOAD", k!"CLEAR", k!"DROP", k!"ADD", k!"MOVE", k!"COPY", k!"CREATE", k!"INSERT DATA",
   k!"DELETE DATA", k!"DELETE WHERE", k!"WITH", k!"DELETE", k!"INSERT"]

/-- [30] Update1 (the next token is one of `update1Starts`). -/
def pUpdate1 (n : Nat) : PM Update1 := do
  let t ← nextTok
  match t.kind with
  | .kw k =>
    if k == k!"LOAD" then
      let s ← pSilent
      let src ← pIri
      let into ← if ← optKw k!"INTO" then some <$> pGraphRef else pure none
      return .load s src into
    else if k == k!"CLEAR" then let s ← pSilent; return .clear s (← pGraphRefAll)
    else if k == k!"DROP" then let s ← pSilent; return .drop s (← pGraphRefAll)
    else if k == k!"CREATE" then let s ← pSilent; return .create s (← pGraphRef)
    else if k == k!"ADD" || k == k!"MOVE" || k == k!"COPY" then
      let s ← pSilent
      let a ← pGraphOrDefault
      expectKw k!"TO"
      let b ← pGraphOrDefault
      return if k == k!"ADD" then .add s a b else if k == k!"MOVE" then .move s a b
             else .copy s a b
    else if k == k!"INSERT DATA" then return .insertData (← pQuadBraces n)
    else if k == k!"DELETE DATA" then return .deleteData (← pQuadBraces n)
    else if k == k!"DELETE WHERE" then return .deleteWhere (← pQuadBraces n)
    else if k == k!"WITH" || k == k!"DELETE" || k == k!"INSERT" then
      -- [41] Modify
      let (w, k') ← if k == k!"WITH" then do
          let i ← pIri
          let t' ← nextTok
          match t'.kind with
          | .kw k2 => pure (some i, k2)
          | _ => throw k!"expected DELETE or INSERT after WITH"
        else pure (none, k)
      let (del, ins) ←
        if k' == k!"DELETE" then do
          let d ← pQuadBraces n
          let i ← if ← optKw k!"INSERT" then some <$> pQuadBraces n else pure none
          pure (some d, i)
        else if k' == k!"INSERT" then do
          let i ← pQuadBraces n
          pure (none, some i)
        else throw k!"expected DELETE or INSERT"
      let us ← pUsings n
      expectKw k!"WHERE"
      let g ← pGroupGraphPattern n
      return .modify w del ins us g
    else throw (k!"not an update operation: " ++ t.text)
  | _ => throw (k!"not an update operation: " ++ t.text)

/-- Does the next token start an Update1? -/
def atUpdate1 : PM Bool := do
  return match (← peekTok) with
    | some t => match t.kind with
      | .kw k => update1Starts.contains k
      | _ => false
    | none => false

/-- [29] Update ::= Prologue ( Update1 ( ';' Update )? )? -/
def pUpdate : Nat → PM (List Update1)
  | 0 => throw k!"fuel"
  | n + 1 => do
    pPrologue n
    if ← atUpdate1 then
      let op ← pUpdate1 n
      if ← optP k!";" then return op :: (← pUpdate n) else return [op]
    else return []

/-- [3] UpdateUnit ::= Update. 19.1 "A SPARQL Update String start at the UpdateUnit
production." Codepoint escapes, white space and comments as for queries (19.2-19.4);
`base` is the externally supplied base IRI (4.1.1.2). Fuel as for `parseQueryWith`. -/
def parseUpdateWith (base : Option IRI) (s : Str) : Except Str UpdateRequest := do
  let toks ← tokenize s
  let st : PState := ⟨toks, { base := base }, 0, queryBNodes⟩
  let (ops, st') ← (pUpdate 2000).run st
  if !st'.toks.isEmpty then
    throw (k!"unexpected trailing input at " ++ (st'.toks.head?.map Token.text).getD [])
  return ⟨st'.pr, ops⟩

/-- Parse an update string with no external base IRI. -/
def parseUpdate (s : Str) : Except Str UpdateRequest := parseUpdateWith none s

/-! ## Restrictions of 19.6 and 19.8 notes 8-10 -/

/-- Terms and variables of a quads block (graph name included). -/
def Quads.tvs (q : Quads) : List TV :=
  q.flatMap fun (g, ts) => g.toList ++ ts.flatMap fun (s, _, o) => [s, o]

/-- Is any predicate of the quads a variable? -/
def Quads.hasVarPred (q : Quads) : Bool :=
  q.any fun (_, ts) => ts.any fun (_, p, _) => match p with | .var _ => true | _ => false

/-- 19.8 note 8 "The rule QuadData, used in INSERT DATA and DELETE DATA, must not allow
variables in the quad patterns." -/
def quadDataNoVarsOK (r : UpdateRequest) : Bool :=
  r.ops.all fun
    | .insertData q | .deleteData q =>
      !q.hasVarPred && q.tvs.all fun | .var _ => false | _ => true
    | _ => true

/-- Does a quads block contain blank node syntax (a labelled or allocated blank node)? -/
def Quads.hasBNode (q : Quads) : Bool :=
  q.tvs.any fun | .term (.bnode _) => true | _ => false

/-- 19.6 "Blank nodes can not be used in: DELETE WHERE, DELETE DATA, a DeleteClause in a
SPARQL Update request." and 19.8 note 9 "Blank node syntax is not allowed in DELETE WHERE,
the DeleteClause for DELETE, nor in DELETE DATA." -/
def deleteNoBNodesOK (r : UpdateRequest) : Bool :=
  r.ops.all fun
    | .deleteWhere q | .deleteData q => !q.hasBNode
    | .modify _ (some d) _ _ _ => !d.hasBNode
    | _ => true

/-- Blank node labels written in a group graph pattern (all its basic graph patterns,
nested groups and subqueries included). -/
def ggpLabels (g : GGP) : List Str :=
  ((allGroups 1000 g).flatMap groupBGPs |>.flatMap bgpLabels).eraseDups

/-- Blank node labels written in quads. -/
def quadsLabels (q : Quads) : List Str := (q.flatMap fun (_, ts) => bgpLabels ts).eraseDups

/-- 19.6 "The same blank node label can not be used in: ... two WHERE clauses within a
single SPARQL Update request; two INSERT DATA operations within a single SPARQL Update
request. Note that the same blank node label can occur in different QuadPattern clauses in
a SPARQL Update request." (19.8 note 10 points here.) The two conditions are checked
separately, as written: a label shared by a WHERE clause and an INSERT DATA operation is
not excluded by the text. -/
def updateLabelsOK (r : UpdateRequest) : Bool :=
  pairwiseDisjoint (r.ops.filterMap fun | .modify _ _ _ _ w => some (ggpLabels w) | _ => none) &&
  pairwiseDisjoint (r.ops.filterMap fun | .insertData q => some (quadsLabels q) | _ => none)

/-- All restrictions of section 19 on an update request. -/
def UpdateRequest.wf (r : UpdateRequest) : Bool :=
  quadDataNoVarsOK r && deleteNoBNodesOK r && updateLabelsOK r

/-- Parse an update request and apply the restrictions of 19.6 and notes 8-10 (the W3C
syntax tests treat a violation as a syntax error). -/
def parseUpdateChecked (base : Option IRI) (s : Str) : Except Str UpdateRequest := do
  let r ← parseUpdateWith base s
  if r.wf then return r else throw k!"violates 19.6 / 19.8 notes 8-10"

end Owl2Verify.SemWeb.Full.SparqlQueryForms
