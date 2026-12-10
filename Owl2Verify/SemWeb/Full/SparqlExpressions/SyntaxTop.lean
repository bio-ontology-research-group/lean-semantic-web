import Owl2Verify.SemWeb.Full.SparqlExpressions.Syntax
/-
  SPARQL 1.1 Query Language, section 19.8 (continued): the prologue, the four query forms,
  dataset clauses, and SPARQL Update ([1]-[7], [10]-[16], [29]-[51]).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-- [5] BaseDecl ::= 'BASE' IRIREF -/
structure BaseDecl where
  iri : Token .IRIREF

/-- [6] PrefixDecl ::= 'PREFIX' PNAME_NS IRIREF -/
structure PrefixDecl where
  ns : Token .PNAME_NS
  iri : Token .IRIREF

/-- `BaseDecl | PrefixDecl` of [4]. -/
inductive PrologueDecl where
  | base (b : BaseDecl)
  | prefix (p : PrefixDecl)

/-- [4] Prologue ::= ( BaseDecl | PrefixDecl )* -/
structure Prologue where
  decls : List PrologueDecl

/-- [16] SourceSelector ::= iri -/
structure SourceSelector where
  iri : Iri
/-- [14] DefaultGraphClause ::= SourceSelector -/
structure DefaultGraphClause where
  source : SourceSelector
/-- [15] NamedGraphClause ::= 'NAMED' SourceSelector -/
structure NamedGraphClause where
  source : SourceSelector
/-- [13] DatasetClause ::= 'FROM' ( DefaultGraphClause | NamedGraphClause ) -/
inductive DatasetClause where
  | default (d : DefaultGraphClause)
  | named (n : NamedGraphClause)

/-- [7] SelectQuery ::= SelectClause DatasetClause* WhereClause SolutionModifier -/
structure SelectQuery where
  select : SelectClause
  datasets : List DatasetClause
  where_ : WhereClause
  modifier : SolutionModifier

/-- [10] ConstructQuery ::= 'CONSTRUCT' ( ConstructTemplate DatasetClause* WhereClause SolutionModifier | DatasetClause* 'WHERE' '{' TriplesTemplate? '}' SolutionModifier ) -/
inductive ConstructQuery where
  | template (t : ConstructTemplate) (datasets : List DatasetClause) (where_ : WhereClause)
      (modifier : SolutionModifier)
  | short (datasets : List DatasetClause) (triples : Option TriplesTemplate) (modifier : SolutionModifier)

/-- `VarOrIri+ | '*'` of [11]. -/
inductive DescribeTarget where
  | resources (l : NEList VarOrIri)
  | star

/-- [11] DescribeQuery ::= 'DESCRIBE' ( VarOrIri+ | '*' ) DatasetClause* WhereClause? SolutionModifier -/
structure DescribeQuery where
  target : DescribeTarget
  datasets : List DatasetClause
  where_ : Option WhereClause
  modifier : SolutionModifier

/-- [12] AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier -/
structure AskQuery where
  datasets : List DatasetClause
  where_ : WhereClause
  modifier : SolutionModifier

/-- The choice `SelectQuery | ConstructQuery | DescribeQuery | AskQuery` of [2]. -/
inductive QueryBody where
  | select (q : SelectQuery)
  | construct (q : ConstructQuery)
  | describe (q : DescribeQuery)
  | ask (q : AskQuery)

/-- [2] Query ::= Prologue ( SelectQuery | ConstructQuery | DescribeQuery | AskQuery ) ValuesClause -/
structure Query where
  prologue : Prologue
  body : QueryBody
  values : ValuesClause

/-- [1] QueryUnit ::= Query -/
structure QueryUnit where
  query : Query

/-! ## SPARQL Update -/

/-- [46] GraphRef ::= 'GRAPH' iri -/
structure GraphRef where
  iri : Iri
/-- [47] GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL' -/
inductive GraphRefAll where
  | graph (r : GraphRef)
  | default
  | named
  | all
/-- [45] GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri -/
inductive GraphOrDefault where
  | default
  | graph (graphKeyword : Bool) (iri : Iri)

/-- [31] Load ::= 'LOAD' 'SILENT'? iri ( 'INTO' GraphRef )? -/
structure LoadStmt where
  silent : Bool
  source : Iri
  into : Option GraphRef
/-- [32] Clear ::= 'CLEAR' 'SILENT'? GraphRefAll -/
structure ClearStmt where
  silent : Bool
  target : GraphRefAll
/-- [33] Drop ::= 'DROP' 'SILENT'? GraphRefAll -/
structure DropStmt where
  silent : Bool
  target : GraphRefAll
/-- [34] Create ::= 'CREATE' 'SILENT'? GraphRef -/
structure CreateStmt where
  silent : Bool
  graph : GraphRef
/-- [35] Add ::= 'ADD' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
structure AddStmt where
  silent : Bool
  src : GraphOrDefault
  dst : GraphOrDefault
/-- [36] Move ::= 'MOVE' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
structure MoveStmt where
  silent : Bool
  src : GraphOrDefault
  dst : GraphOrDefault
/-- [37] Copy ::= 'COPY' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
structure CopyStmt where
  silent : Bool
  src : GraphOrDefault
  dst : GraphOrDefault

/-- [51] QuadsNotTriples ::= 'GRAPH' VarOrIri '{' TriplesTemplate? '}' -/
structure QuadsNotTriples where
  graph : VarOrIri
  triples : Option TriplesTemplate
/-- An iteration of the star in [50]: `QuadsNotTriples '.'? TriplesTemplate?`. -/
structure QuadsTail where
  quads : QuadsNotTriples
  dot : Bool
  triples : Option TriplesTemplate
/-- [50] Quads ::= TriplesTemplate? ( QuadsNotTriples '.'? TriplesTemplate? )* -/
structure Quads where
  first : Option TriplesTemplate
  rest : List QuadsTail
/-- [48] QuadPattern ::= '{' Quads '}' -/
structure QuadPattern where
  quads : Quads
/-- [49] QuadData ::= '{' Quads '}' -/
structure QuadData where
  quads : Quads

/-- [38] InsertData ::= 'INSERT DATA' QuadData -/
structure InsertDataStmt where
  data : QuadData
/-- [39] DeleteData ::= 'DELETE DATA' QuadData -/
structure DeleteDataStmt where
  data : QuadData
/-- [40] DeleteWhere ::= 'DELETE WHERE' QuadPattern -/
structure DeleteWhereStmt where
  pattern : QuadPattern
/-- [42] DeleteClause ::= 'DELETE' QuadPattern -/
structure DeleteClause where
  pattern : QuadPattern
/-- [43] InsertClause ::= 'INSERT' QuadPattern -/
structure InsertClause where
  pattern : QuadPattern
/-- [44] UsingClause ::= 'USING' ( iri | 'NAMED' iri ) -/
inductive UsingClause where
  | default (i : Iri)
  | named (i : Iri)
/-- `DeleteClause InsertClause? | InsertClause` of [41]. -/
inductive ModifyClauses where
  | deleteFirst (d : DeleteClause) (i : Option InsertClause)
  | insertOnly (i : InsertClause)
/-- [41] Modify ::= ( 'WITH' iri )? ( DeleteClause InsertClause? | InsertClause ) UsingClause* 'WHERE' GroupGraphPattern -/
structure Modify where
  with_ : Option Iri
  clauses : ModifyClauses
  using_ : List UsingClause
  where_ : GroupGraphPattern

/-- [30] Update1 ::= Load | Clear | Drop | Add | Move | Copy | Create | InsertData | DeleteData | DeleteWhere | Modify -/
inductive Update1 where
  | load (s : LoadStmt)
  | clear (s : ClearStmt)
  | drop (s : DropStmt)
  | add (s : AddStmt)
  | move (s : MoveStmt)
  | copy (s : CopyStmt)
  | create (s : CreateStmt)
  | insertData (s : InsertDataStmt)
  | deleteData (s : DeleteDataStmt)
  | deleteWhere (s : DeleteWhereStmt)
  | modify (s : Modify)

mutual
/-- [29] Update ::= Prologue ( Update1 ( ';' Update )? )? -/
inductive Update where
  | mk (prologue : Prologue) (rest : Option UpdateRest)
/-- The optional part `Update1 ( ';' Update )?` of [29]. -/
inductive UpdateRest where
  | mk (u : Update1) (next : Option Update)
end

/-- [3] UpdateUnit ::= Update -/
structure UpdateUnit where
  update : Update

end Owl2Verify.SemWeb.Full.SparqlExpressions
