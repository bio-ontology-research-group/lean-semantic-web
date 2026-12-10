import Owl2Verify.SemWeb.Full.SparqlExpressions.Lexical
/-
  SPARQL 1.1 Query Language, section 19.8: the grammar as abstract syntax types.
  One inductive type per nonterminal, one constructor per production alternative (numbers in
  brackets are those of the Recommendation); terminals are `Token`s; keywords are implicit in the
  constructors.  `X*` is `List X`, `X+` is `NEList X`, `X?` is `Option X`, `'k'?` is `Bool`.
  Productions [97] Integer ... are as in the document.  Production [83] follows errata-query-3
  (the second object list is an ObjectListPath).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-- `X+`: a non-empty list. -/
structure NEList (α : Type) where
  head : α
  tail : List α

/-! ## Terms, IRIs, literals (productions [108]-[138]) -/

/-- [137] PrefixedName ::= PNAME_LN | PNAME_NS -/
inductive PrefixedName where
  | ln (t : Token .PNAME_LN)
  | ns (t : Token .PNAME_NS)

/-- [136] iri ::= IRIREF | PrefixedName -/
inductive Iri where
  | ref (t : Token .IRIREF)
  | prefixed (p : PrefixedName)

/-- [135] String ::= STRING_LITERAL1 | STRING_LITERAL2 | STRING_LITERAL_LONG1 | STRING_LITERAL_LONG2 -/
inductive StringLit where
  | short1 (t : Token .STRING_LITERAL1)
  | short2 (t : Token .STRING_LITERAL2)
  | long1 (t : Token .STRING_LITERAL_LONG1)
  | long2 (t : Token .STRING_LITERAL_LONG2)

/-- [129] RDFLiteral ::= String ( LANGTAG | ( '^^' iri ) )? -/
inductive RDFLiteral where
  | plain (s : StringLit)
  | lang (s : StringLit) (l : Token .LANGTAG)
  | typed (s : StringLit) (dt : Iri)

/-- [131] NumericLiteralUnsigned ::= INTEGER | DECIMAL | DOUBLE -/
inductive NumericLiteralUnsigned where
  | integer (t : Token .INTEGER)
  | decimal (t : Token .DECIMAL)
  | double (t : Token .DOUBLE)

/-- [132] NumericLiteralPositive ::= INTEGER_POSITIVE | DECIMAL_POSITIVE | DOUBLE_POSITIVE -/
inductive NumericLiteralPositive where
  | integer (t : Token .INTEGER_POSITIVE)
  | decimal (t : Token .DECIMAL_POSITIVE)
  | double (t : Token .DOUBLE_POSITIVE)

/-- [133] NumericLiteralNegative ::= INTEGER_NEGATIVE | DECIMAL_NEGATIVE | DOUBLE_NEGATIVE -/
inductive NumericLiteralNegative where
  | integer (t : Token .INTEGER_NEGATIVE)
  | decimal (t : Token .DECIMAL_NEGATIVE)
  | double (t : Token .DOUBLE_NEGATIVE)

/-- [130] NumericLiteral ::= NumericLiteralUnsigned | NumericLiteralPositive | NumericLiteralNegative -/
inductive NumericLiteral where
  | unsigned (n : NumericLiteralUnsigned)
  | positive (n : NumericLiteralPositive)
  | negative (n : NumericLiteralNegative)

/-- [134] BooleanLiteral ::= 'true' | 'false' -/
inductive BooleanLiteral where
  | kwTrue
  | kwFalse

/-- [138] BlankNode ::= BLANK_NODE_LABEL | ANON -/
inductive BlankNode where
  | label (t : Token .BLANK_NODE_LABEL)
  | anon (t : Token .ANON)

/-- [108] Var ::= VAR1 | VAR2 -/
inductive Var where
  | var1 (t : Token .VAR1)
  | var2 (t : Token .VAR2)

/-- [109] GraphTerm ::= iri | RDFLiteral | NumericLiteral | BooleanLiteral | BlankNode | NIL -/
inductive GraphTerm where
  | iri (i : Iri)
  | rdfLiteral (l : RDFLiteral)
  | numericLiteral (n : NumericLiteral)
  | booleanLiteral (b : BooleanLiteral)
  | blankNode (b : BlankNode)
  | nil (t : Token .NIL)

/-- [106] VarOrTerm ::= Var | GraphTerm -/
inductive VarOrTerm where
  | var (v : Var)
  | graphTerm (g : GraphTerm)

/-- [107] VarOrIri ::= Var | iri -/
inductive VarOrIri where
  | var (v : Var)
  | iri (i : Iri)

/-- [78] Verb ::= VarOrIri | 'a' -/
inductive Verb where
  | varOrIri (v : VarOrIri)
  | a

/-- [97] Integer ::= INTEGER -/
structure IntegerProd where
  t : Token .INTEGER

/-! ## Property paths ([88]-[96]) -/

/-- [93] PathMod ::= '?' | '*' | '+' -/
inductive PathMod where
  | opt | star | plus

/-- [96] PathOneInPropertySet ::= iri | 'a' | '^' ( iri | 'a' ) -/
inductive PathOneInPropertySet where
  | iri (i : Iri)
  | a
  | inverseIri (i : Iri)
  | inverseA

/-- [95] PathNegatedPropertySet ::= PathOneInPropertySet | '(' ( PathOneInPropertySet ( '|' PathOneInPropertySet )* )? ')' -/
inductive PathNegatedPropertySet where
  | one (p : PathOneInPropertySet)
  | group (ps : List PathOneInPropertySet)

mutual
/-- [88] Path ::= PathAlternative -/
inductive Path where
  | alternative (p : PathAlternative)
/-- [89] PathAlternative ::= PathSequence ( '|' PathSequence )* -/
inductive PathAlternative where
  | mk (first : PathSequence) (rest : List PathSequence)
/-- [90] PathSequence ::= PathEltOrInverse ( '/' PathEltOrInverse )* -/
inductive PathSequence where
  | mk (first : PathEltOrInverse) (rest : List PathEltOrInverse)
/-- [91] PathElt ::= PathPrimary PathMod? -/
inductive PathElt where
  | mk (p : PathPrimary) (m : Option PathMod)
/-- [92] PathEltOrInverse ::= PathElt | '^' PathElt -/
inductive PathEltOrInverse where
  | elt (e : PathElt)
  | inverse (e : PathElt)
/-- [94] PathPrimary ::= iri | 'a' | '!' PathNegatedPropertySet | '(' Path ')' -/
inductive PathPrimary where
  | iri (i : Iri)
  | a
  | negated (n : PathNegatedPropertySet)
  | paren (p : Path)
end

/-! ## Triples with variables and without property paths: templates ([73]-[80], [98]-[105]) -/

mutual
/-- [75] TriplesSameSubject ::= VarOrTerm PropertyListNotEmpty | TriplesNode PropertyList -/
inductive TriplesSameSubject where
  | varOrTerm (s : VarOrTerm) (p : PropertyListNotEmpty)
  | triplesNode (n : TriplesNode) (p : PropertyList)
/-- [76] PropertyList ::= PropertyListNotEmpty? -/
inductive PropertyList where
  | mk (p : Option PropertyListNotEmpty)
/-- [77] PropertyListNotEmpty ::= Verb ObjectList ( ';' ( Verb ObjectList )? )* -/
inductive PropertyListNotEmpty where
  | mk (v : Verb) (o : ObjectList) (more : List (Option (Verb × ObjectList)))
/-- [79] ObjectList ::= Object ( ',' Object )* -/
inductive ObjectList where
  | mk (first : Object) (rest : List Object)
/-- [80] Object ::= GraphNode -/
inductive Object where
  | mk (g : GraphNode)
/-- [104] GraphNode ::= VarOrTerm | TriplesNode -/
inductive GraphNode where
  | varOrTerm (v : VarOrTerm)
  | triplesNode (t : TriplesNode)
/-- [98] TriplesNode ::= Collection | BlankNodePropertyList -/
inductive TriplesNode where
  | collection (c : Collection)
  | blankNodePropertyList (b : BlankNodePropertyList)
/-- [102] Collection ::= '(' GraphNode+ ')' -/
inductive Collection where
  | mk (nodes : NEList GraphNode)
/-- [99] BlankNodePropertyList ::= '[' PropertyListNotEmpty ']' -/
inductive BlankNodePropertyList where
  | mk (p : PropertyListNotEmpty)
end

/-- [74] ConstructTriples ::= TriplesSameSubject ( '.' ConstructTriples? )? -/
inductive ConstructTriples where
  | mk (t : TriplesSameSubject) (rest : Option (Option ConstructTriples))

/-- [73] ConstructTemplate ::= '{' ConstructTriples? '}' -/
structure ConstructTemplate where
  triples : Option ConstructTriples

/-- [52] TriplesTemplate ::= TriplesSameSubject ( '.' TriplesTemplate? )? -/
inductive TriplesTemplate where
  | mk (t : TriplesSameSubject) (rest : Option (Option TriplesTemplate))

/-! ## Triples with property paths: basic graph patterns ([55], [81]-[87], [100]-[105]) -/

mutual
/-- [81] TriplesSameSubjectPath ::= VarOrTerm PropertyListPathNotEmpty | TriplesNodePath PropertyListPath -/
inductive TriplesSameSubjectPath where
  | varOrTerm (s : VarOrTerm) (p : PropertyListPathNotEmpty)
  | triplesNodePath (n : TriplesNodePath) (p : PropertyListPath)
/-- [82] PropertyListPath ::= PropertyListPathNotEmpty? -/
inductive PropertyListPath where
  | mk (p : Option PropertyListPathNotEmpty)
/-- `VerbPath | VerbSimple` of [83]: [84] VerbPath ::= Path, [85] VerbSimple ::= Var -/
inductive VerbPathOrSimple where
  | verbPath (p : Path)
  | verbSimple (v : Var)
/-- [83] PropertyListPathNotEmpty ::= ( VerbPath | VerbSimple ) ObjectListPath ( ';' ( ( VerbPath | VerbSimple ) ObjectListPath )? )* -/
inductive PropertyListPathNotEmpty where
  | mk (v : VerbPathOrSimple) (o : ObjectListPath) (more : List (Option (VerbPathOrSimple × ObjectListPath)))
/-- [86] ObjectListPath ::= ObjectPath ( ',' ObjectPath )* -/
inductive ObjectListPath where
  | mk (first : ObjectPath) (rest : List ObjectPath)
/-- [87] ObjectPath ::= GraphNodePath -/
inductive ObjectPath where
  | mk (g : GraphNodePath)
/-- [105] GraphNodePath ::= VarOrTerm | TriplesNodePath -/
inductive GraphNodePath where
  | varOrTerm (v : VarOrTerm)
  | triplesNodePath (t : TriplesNodePath)
/-- [100] TriplesNodePath ::= CollectionPath | BlankNodePropertyListPath -/
inductive TriplesNodePath where
  | collectionPath (c : CollectionPath)
  | blankNodePropertyListPath (b : BlankNodePropertyListPath)
/-- [103] CollectionPath ::= '(' GraphNodePath+ ')' -/
inductive CollectionPath where
  | mk (nodes : NEList GraphNodePath)
/-- [101] BlankNodePropertyListPath ::= '[' PropertyListPathNotEmpty ']' -/
inductive BlankNodePropertyListPath where
  | mk (p : PropertyListPathNotEmpty)
end

/-- [55] TriplesBlock ::= TriplesSameSubjectPath ( '.' TriplesBlock? )? -/
inductive TriplesBlock where
  | mk (t : TriplesSameSubjectPath) (rest : Option (Option TriplesBlock))

/-! ## Inline data ([61]-[65]) -/

/-- [65] DataBlockValue ::= iri | RDFLiteral | NumericLiteral | BooleanLiteral | 'UNDEF' -/
inductive DataBlockValue where
  | iri (i : Iri)
  | rdfLiteral (l : RDFLiteral)
  | numericLiteral (n : NumericLiteral)
  | booleanLiteral (b : BooleanLiteral)
  | undef

/-- [63] InlineDataOneVar ::= Var '{' DataBlockValue* '}' -/
structure InlineDataOneVar where
  var : Var
  values : List DataBlockValue

/-- The variable list of [64]: `NIL | '(' Var* ')'`. -/
inductive InlineVars where
  | nil (t : Token .NIL)
  | vars (vs : List Var)

/-- A row of [64]: `'(' DataBlockValue* ')' | NIL`. -/
inductive InlineRow where
  | nil (t : Token .NIL)
  | row (vs : List DataBlockValue)

/-- [64] InlineDataFull ::= ( NIL | '(' Var* ')' ) '{' ( '(' DataBlockValue* ')' | NIL )* '}' -/
structure InlineDataFull where
  vars : InlineVars
  rows : List InlineRow

/-- [62] DataBlock ::= InlineDataOneVar | InlineDataFull -/
inductive DataBlock where
  | oneVar (d : InlineDataOneVar)
  | full (d : InlineDataFull)

/-- [28] ValuesClause ::= ( 'VALUES' DataBlock )? -/
structure ValuesClause where
  data : Option DataBlock

/-- [61] InlineData ::= 'VALUES' DataBlock -/
structure InlineData where
  data : DataBlock

/-- [26] LimitClause ::= 'LIMIT' INTEGER -/
structure LimitClause where
  n : Token .INTEGER
/-- [27] OffsetClause ::= 'OFFSET' INTEGER -/
structure OffsetClause where
  n : Token .INTEGER
/-- [25] LimitOffsetClauses ::= LimitClause OffsetClause? | OffsetClause LimitClause? -/
inductive LimitOffsetClauses where
  | limitFirst (l : LimitClause) (o : Option OffsetClause)
  | offsetFirst (o : OffsetClause) (l : Option LimitClause)

/-! ## Expressions, graph patterns and subqueries ([8]-[24], [53]-[72], [110]-[127]) -/

mutual
/-- [110] Expression ::= ConditionalOrExpression -/
inductive Expression where
  | mk (e : ConditionalOrExpression)
/-- [111] ConditionalOrExpression ::= ConditionalAndExpression ( '||' ConditionalAndExpression )* -/
inductive ConditionalOrExpression where
  | mk (first : ConditionalAndExpression) (rest : List ConditionalAndExpression)
/-- [112] ConditionalAndExpression ::= ValueLogical ( '&&' ValueLogical )* -/
inductive ConditionalAndExpression where
  | mk (first : ValueLogical) (rest : List ValueLogical)
/-- [113] ValueLogical ::= RelationalExpression -/
inductive ValueLogical where
  | mk (e : RelationalExpression)
/-- [114] RelationalExpression ::= NumericExpression ( '=' NumericExpression | '!=' NumericExpression | '<' NumericExpression | '>' NumericExpression | '<=' NumericExpression | '>=' NumericExpression | 'IN' ExpressionList | 'NOT' 'IN' ExpressionList )? -/
inductive RelationalExpression where
  | mk (lhs : NumericExpression) (tail : Option RelationalTail)
/-- The optional tail of [114]. -/
inductive RelationalTail where
  | eq (e : NumericExpression)
  | ne (e : NumericExpression)
  | lt (e : NumericExpression)
  | gt (e : NumericExpression)
  | le (e : NumericExpression)
  | ge (e : NumericExpression)
  | inList (l : ExpressionList)
  | notInList (l : ExpressionList)
/-- [115] NumericExpression ::= AdditiveExpression -/
inductive NumericExpression where
  | mk (e : AdditiveExpression)
/-- [116] AdditiveExpression ::= MultiplicativeExpression ( '+' MultiplicativeExpression | '-' MultiplicativeExpression | ( NumericLiteralPositive | NumericLiteralNegative ) ( ( '*' UnaryExpression ) | ( '/' UnaryExpression ) )* )* -/
inductive AdditiveExpression where
  | mk (first : MultiplicativeExpression) (rest : List AdditiveTail)
/-- An iteration of the star in [116]. -/
inductive AdditiveTail where
  | plus (e : MultiplicativeExpression)
  | minus (e : MultiplicativeExpression)
  | signedPositive (n : NumericLiteralPositive) (ops : List MulOp)
  | signedNegative (n : NumericLiteralNegative) (ops : List MulOp)
/-- `( '*' UnaryExpression ) | ( '/' UnaryExpression )` of [116] and [117]. -/
inductive MulOp where
  | times (e : UnaryExpression)
  | divide (e : UnaryExpression)
/-- [117] MultiplicativeExpression ::= UnaryExpression ( '*' UnaryExpression | '/' UnaryExpression )* -/
inductive MultiplicativeExpression where
  | mk (first : UnaryExpression) (rest : List MulOp)
/-- [118] UnaryExpression ::= '!' PrimaryExpression | '+' PrimaryExpression | '-' PrimaryExpression | PrimaryExpression -/
inductive UnaryExpression where
  | not (e : PrimaryExpression)
  | plus (e : PrimaryExpression)
  | minus (e : PrimaryExpression)
  | primary (e : PrimaryExpression)
/-- [119] PrimaryExpression ::= BrackettedExpression | BuiltInCall | iriOrFunction | RDFLiteral | NumericLiteral | BooleanLiteral | Var -/
inductive PrimaryExpression where
  | bracketted (e : BrackettedExpression)
  | builtInCall (b : BuiltInCall)
  | iriOrFunction (f : IriOrFunction)
  | rdfLiteral (l : RDFLiteral)
  | numericLiteral (n : NumericLiteral)
  | booleanLiteral (b : BooleanLiteral)
  | var (v : Var)
/-- [120] BrackettedExpression ::= '(' Expression ')' -/
inductive BrackettedExpression where
  | mk (e : Expression)
/-- [72] ExpressionList ::= NIL | '(' Expression ( ',' Expression )* ')' -/
inductive ExpressionList where
  | nil (t : Token .NIL)
  | list (first : Expression) (rest : List Expression)
/-- [71] ArgList ::= NIL | '(' 'DISTINCT'? Expression ( ',' Expression )* ')' -/
inductive ArgList where
  | nil (t : Token .NIL)
  | args (distinct : Bool) (first : Expression) (rest : List Expression)
/-- [128] iriOrFunction ::= iri ArgList? -/
inductive IriOrFunction where
  | mk (i : Iri) (args : Option ArgList)
/-- [70] FunctionCall ::= iri ArgList -/
inductive FunctionCall where
  | mk (i : Iri) (args : ArgList)
/-- [122] RegexExpression ::= 'REGEX' '(' Expression ',' Expression ( ',' Expression )? ')' -/
inductive RegexExpression where
  | mk (text pattern : Expression) (flags : Option Expression)
/-- [123] SubstringExpression ::= 'SUBSTR' '(' Expression ',' Expression ( ',' Expression )? ')' -/
inductive SubstringExpression where
  | mk (source start : Expression) (length : Option Expression)
/-- [124] StrReplaceExpression ::= 'REPLACE' '(' Expression ',' Expression ',' Expression ( ',' Expression )? ')' -/
inductive StrReplaceExpression where
  | mk (arg pattern replacement : Expression) (flags : Option Expression)
/-- [125] ExistsFunc ::= 'EXISTS' GroupGraphPattern -/
inductive ExistsFunc where
  | mk (g : GroupGraphPattern)
/-- [126] NotExistsFunc ::= 'NOT' 'EXISTS' GroupGraphPattern -/
inductive NotExistsFunc where
  | mk (g : GroupGraphPattern)
/-- The argument of COUNT in [127]: `'*' | Expression`. -/
inductive CountArg where
  | star
  | expr (e : Expression)
/-- [127] Aggregate -/
inductive Aggregate where
  | count (distinct : Bool) (arg : CountArg)
  | sum (distinct : Bool) (e : Expression)
  | min (distinct : Bool) (e : Expression)
  | max (distinct : Bool) (e : Expression)
  | avg (distinct : Bool) (e : Expression)
  | sample (distinct : Bool) (e : Expression)
  | groupConcat (distinct : Bool) (e : Expression) (separator : Option StringLit)
/-- [121] BuiltInCall -/
inductive BuiltInCall where
  | aggregate (a : Aggregate)
  | str (e : Expression)
  | lang (e : Expression)
  | langMatches (a b : Expression)
  | datatype (e : Expression)
  | bound (v : Var)
  | iri (e : Expression)
  | uri (e : Expression)
  | bnode (e : Expression)
  | bnodeNil (t : Token .NIL)
  | rand (t : Token .NIL)
  | abs (e : Expression)
  | ceil (e : Expression)
  | floor (e : Expression)
  | round (e : Expression)
  | concat (l : ExpressionList)
  | substr (s : SubstringExpression)
  | strlen (e : Expression)
  | replace (r : StrReplaceExpression)
  | ucase (e : Expression)
  | lcase (e : Expression)
  | encodeForUri (e : Expression)
  | contains (a b : Expression)
  | strstarts (a b : Expression)
  | strends (a b : Expression)
  | strbefore (a b : Expression)
  | strafter (a b : Expression)
  | year (e : Expression)
  | month (e : Expression)
  | day (e : Expression)
  | hours (e : Expression)
  | minutes (e : Expression)
  | seconds (e : Expression)
  | timezone (e : Expression)
  | tz (e : Expression)
  | now (t : Token .NIL)
  | uuid (t : Token .NIL)
  | struuid (t : Token .NIL)
  | md5 (e : Expression)
  | sha1 (e : Expression)
  | sha256 (e : Expression)
  | sha384 (e : Expression)
  | sha512 (e : Expression)
  | coalesce (l : ExpressionList)
  | ifE (c t e : Expression)
  | strlang (a b : Expression)
  | strdt (a b : Expression)
  | sameTerm (a b : Expression)
  | isIri (e : Expression)
  | isUri (e : Expression)
  | isBlank (e : Expression)
  | isLiteral (e : Expression)
  | isNumeric (e : Expression)
  | regex (r : RegexExpression)
  | exists (e : ExistsFunc)
  | notExists (e : NotExistsFunc)
/-- [69] Constraint ::= BrackettedExpression | BuiltInCall | FunctionCall -/
inductive Constraint where
  | bracketted (e : BrackettedExpression)
  | builtInCall (b : BuiltInCall)
  | functionCall (f : FunctionCall)
/-- [53] GroupGraphPattern ::= '{' ( SubSelect | GroupGraphPatternSub ) '}' -/
inductive GroupGraphPattern where
  | subSelect (s : SubSelect)
  | patterns (g : GroupGraphPatternSub)
/-- [54] GroupGraphPatternSub ::= TriplesBlock? ( GraphPatternNotTriples '.'? TriplesBlock? )* -/
inductive GroupGraphPatternSub where
  | mk (first : Option TriplesBlock) (rest : List GGPItem)
/-- An iteration of the star in [54]. -/
inductive GGPItem where
  | mk (g : GraphPatternNotTriples) (dot : Bool) (triples : Option TriplesBlock)
/-- [56] GraphPatternNotTriples ::= GroupOrUnionGraphPattern | OptionalGraphPattern | MinusGraphPattern | GraphGraphPattern | ServiceGraphPattern | Filter | Bind | InlineData -/
inductive GraphPatternNotTriples where
  | groupOrUnion (g : GroupOrUnionGraphPattern)
  | optional (g : OptionalGraphPattern)
  | minus (g : MinusGraphPattern)
  | graph (g : GraphGraphPattern)
  | service (g : ServiceGraphPattern)
  | filter (f : FilterClause)
  | bind (b : BindClause)
  | inlineData (d : InlineData)
/-- [57] OptionalGraphPattern ::= 'OPTIONAL' GroupGraphPattern -/
inductive OptionalGraphPattern where
  | mk (g : GroupGraphPattern)
/-- [58] GraphGraphPattern ::= 'GRAPH' VarOrIri GroupGraphPattern -/
inductive GraphGraphPattern where
  | mk (name : VarOrIri) (g : GroupGraphPattern)
/-- [59] ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern -/
inductive ServiceGraphPattern where
  | mk (silent : Bool) (name : VarOrIri) (g : GroupGraphPattern)
/-- [60] Bind ::= 'BIND' '(' Expression 'AS' Var ')' -/
inductive BindClause where
  | mk (e : Expression) (v : Var)
/-- [66] MinusGraphPattern ::= 'MINUS' GroupGraphPattern -/
inductive MinusGraphPattern where
  | mk (g : GroupGraphPattern)
/-- [67] GroupOrUnionGraphPattern ::= GroupGraphPattern ( 'UNION' GroupGraphPattern )* -/
inductive GroupOrUnionGraphPattern where
  | mk (first : GroupGraphPattern) (rest : List GroupGraphPattern)
/-- [68] Filter ::= 'FILTER' Constraint -/
inductive FilterClause where
  | mk (c : Constraint)
/-- [8] SubSelect ::= SelectClause WhereClause SolutionModifier ValuesClause -/
inductive SubSelect where
  | mk (select : SelectClause) (where_ : WhereClause) (modifier : SolutionModifier) (values : ValuesClause)
/-- 'DISTINCT' | 'REDUCED' of [9]. -/
inductive SelectModifier where
  | distinct | reduced
/-- One item of the projection list of [9]: `Var | '(' Expression 'AS' Var ')'`. -/
inductive SelectItem where
  | var (v : Var)
  | expr (e : Expression) (v : Var)
/-- The projection of [9]: `( ... )+ | '*'`. -/
inductive SelectProjection where
  | items (l : NEList SelectItem)
  | star
/-- [9] SelectClause ::= 'SELECT' ( 'DISTINCT' | 'REDUCED' )? ( ( Var | ( '(' Expression 'AS' Var ')' ) )+ | '*' ) -/
inductive SelectClause where
  | mk (modifier : Option SelectModifier) (projection : SelectProjection)
/-- [17] WhereClause ::= 'WHERE'? GroupGraphPattern -/
inductive WhereClause where
  | mk (whereKeyword : Bool) (g : GroupGraphPattern)
/-- [18] SolutionModifier ::= GroupClause? HavingClause? OrderClause? LimitOffsetClauses? -/
inductive SolutionModifier where
  | mk (group : Option GroupClause) (having : Option HavingClause) (order : Option OrderClause)
      (limitOffset : Option LimitOffsetClauses)
/-- [19] GroupClause ::= 'GROUP' 'BY' GroupCondition+ -/
inductive GroupClause where
  | mk (conds : NEList GroupCondition)
/-- [20] GroupCondition ::= BuiltInCall | FunctionCall | '(' Expression ( 'AS' Var )? ')' | Var -/
inductive GroupCondition where
  | builtInCall (b : BuiltInCall)
  | functionCall (f : FunctionCall)
  | expr (e : Expression) (v : Option Var)
  | var (v : Var)
/-- [21] HavingClause ::= 'HAVING' HavingCondition+ -/
inductive HavingClause where
  | mk (conds : NEList HavingCondition)
/-- [22] HavingCondition ::= Constraint -/
inductive HavingCondition where
  | mk (c : Constraint)
/-- [23] OrderClause ::= 'ORDER' 'BY' OrderCondition+ -/
inductive OrderClause where
  | mk (conds : NEList OrderCondition)
/-- [24] OrderCondition ::= ( ( 'ASC' | 'DESC' ) BrackettedExpression ) | ( Constraint | Var ) -/
inductive OrderCondition where
  | asc (e : BrackettedExpression)
  | desc (e : BrackettedExpression)
  | constraint (c : Constraint)
  | var (v : Var)
end

end Owl2Verify.SemWeb.Full.SparqlExpressions
