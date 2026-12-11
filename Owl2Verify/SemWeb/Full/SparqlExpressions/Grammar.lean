import Owl2Verify.SemWeb.Full.SparqlExpressions.Lexical
import Owl2Verify.SemWeb.Full.SparqlExpressions.Lit
/-
  SPARQL 1.1 Query Language, section 19 (part 3): the grammar as data, a tokenizer and a recogniser.

  19.8 gives the grammar [1]-[138] in EBNF.  Here every one of these 138 productions is a value
  `prod nt : G` of an EBNF datatype (sequence, alternative, `?`, `*`, `+`, keyword, terminal).  The
  terminal productions [139]-[173] are the recognisers of `Lexical`.  The tokenizer implements
  19.2 (codepoint escapes before parsing), 19.3 (white space), 19.4 (comments), the keyword rules and
  "When tokenizing the input and choosing grammar rules, the longest match is chosen."  The recogniser
  is a set-of-end-positions interpreter of the EBNF (it decides membership; it builds no parse tree
  and so does not need the LL(1) property, which is checked separately where stated).
  Recursion is bounded by fuel; the fuel is stated as a modelling note at each function.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

/-! ## The EBNF datatype -/

/-- Right-hand sides of the EBNF of 19.8 (XML 1.1 section 6 notation). -/
inductive NT where
  | QueryUnit | Query | UpdateUnit | Prologue | BaseDecl | PrefixDecl | SelectQuery | SubSelect
  | SelectClause | ConstructQuery | DescribeQuery | AskQuery | DatasetClause | DefaultGraphClause
  | NamedGraphClause | SourceSelector | WhereClause | SolutionModifier | GroupClause | GroupCondition
  | HavingClause | HavingCondition | OrderClause | OrderCondition | LimitOffsetClauses | LimitClause
  | OffsetClause | ValuesClause | Update | Update1 | Load | Clear | Drop | Create | Add | Move | Copy
  | InsertData | DeleteData | DeleteWhere | Modify | DeleteClause | InsertClause | UsingClause
  | GraphOrDefault | GraphRef | GraphRefAll | QuadPattern | QuadData | Quads | QuadsNotTriples
  | TriplesTemplate | GroupGraphPattern | GroupGraphPatternSub | TriplesBlock | GraphPatternNotTriples
  | OptionalGraphPattern | GraphGraphPattern | ServiceGraphPattern | Bind | InlineData | DataBlock
  | InlineDataOneVar | InlineDataFull | DataBlockValue | MinusGraphPattern | GroupOrUnionGraphPattern
  | Filter | Constraint | FunctionCall | ArgList | ExpressionList | ConstructTemplate
  | ConstructTriples | TriplesSameSubject | PropertyList | PropertyListNotEmpty | Verb | ObjectList
  | Object | TriplesSameSubjectPath | PropertyListPath | PropertyListPathNotEmpty | VerbPath
  | VerbSimple | ObjectListPath | ObjectPath | Path | PathAlternative | PathSequence | PathElt
  | PathEltOrInverse | PathMod | PathPrimary | PathNegatedPropertySet | PathOneInPropertySet
  | Integer | TriplesNode | BlankNodePropertyList | TriplesNodePath | BlankNodePropertyListPath
  | Collection | CollectionPath | GraphNode | GraphNodePath | VarOrTerm | VarOrIri | Var | GraphTerm
  | Expression | ConditionalOrExpression | ConditionalAndExpression | ValueLogical
  | RelationalExpression | NumericExpression | AdditiveExpression | MultiplicativeExpression
  | UnaryExpression | PrimaryExpression | BrackettedExpression | BuiltInCall | RegexExpression
  | SubstringExpression | StrReplaceExpression | ExistsFunc | NotExistsFunc | Aggregate
  | iriOrFunction | RDFLiteral | NumericLiteral | NumericLiteralUnsigned | NumericLiteralPositive
  | NumericLiteralNegative | BooleanLiteral | String | iri | PrefixedName | BlankNode
  deriving DecidableEq, Repr

/-- The nonterminals in the order of the productions [1]-[138]. -/
def NT.all : List NT :=
  [ .QueryUnit, .Query, .UpdateUnit, .Prologue, .BaseDecl, .PrefixDecl, .SelectQuery, .SubSelect,
    .SelectClause, .ConstructQuery, .DescribeQuery, .AskQuery, .DatasetClause, .DefaultGraphClause,
    .NamedGraphClause, .SourceSelector, .WhereClause, .SolutionModifier, .GroupClause, .GroupCondition,
    .HavingClause, .HavingCondition, .OrderClause, .OrderCondition, .LimitOffsetClauses, .LimitClause,
    .OffsetClause, .ValuesClause, .Update, .Update1, .Load, .Clear, .Drop, .Create, .Add, .Move, .Copy,
    .InsertData, .DeleteData, .DeleteWhere, .Modify, .DeleteClause, .InsertClause, .UsingClause,
    .GraphOrDefault, .GraphRef, .GraphRefAll, .QuadPattern, .QuadData, .Quads, .QuadsNotTriples,
    .TriplesTemplate, .GroupGraphPattern, .GroupGraphPatternSub, .TriplesBlock, .GraphPatternNotTriples,
    .OptionalGraphPattern, .GraphGraphPattern, .ServiceGraphPattern, .Bind, .InlineData, .DataBlock,
    .InlineDataOneVar, .InlineDataFull, .DataBlockValue, .MinusGraphPattern, .GroupOrUnionGraphPattern,
    .Filter, .Constraint, .FunctionCall, .ArgList, .ExpressionList, .ConstructTemplate,
    .ConstructTriples, .TriplesSameSubject, .PropertyList, .PropertyListNotEmpty, .Verb, .ObjectList,
    .Object, .TriplesSameSubjectPath, .PropertyListPath, .PropertyListPathNotEmpty, .VerbPath,
    .VerbSimple, .ObjectListPath, .ObjectPath, .Path, .PathAlternative, .PathSequence, .PathElt,
    .PathEltOrInverse, .PathMod, .PathPrimary, .PathNegatedPropertySet, .PathOneInPropertySet,
    .Integer, .TriplesNode, .BlankNodePropertyList, .TriplesNodePath, .BlankNodePropertyListPath,
    .Collection, .CollectionPath, .GraphNode, .GraphNodePath, .VarOrTerm, .VarOrIri, .Var, .GraphTerm,
    .Expression, .ConditionalOrExpression, .ConditionalAndExpression, .ValueLogical,
    .RelationalExpression, .NumericExpression, .AdditiveExpression, .MultiplicativeExpression,
    .UnaryExpression, .PrimaryExpression, .BrackettedExpression, .BuiltInCall, .RegexExpression,
    .SubstringExpression, .StrReplaceExpression, .ExistsFunc, .NotExistsFunc, .Aggregate,
    .iriOrFunction, .RDFLiteral, .NumericLiteral, .NumericLiteralUnsigned, .NumericLiteralPositive,
    .NumericLiteralNegative, .BooleanLiteral, .String, .iri, .PrefixedName, .BlankNode ]

/-- The number of the production in 19.8 ("[n]"). -/
def NT.num (n : NT) : Nat := (NT.all.findIdx (fun m => decide (m = n))) + 1

/-- Right-hand sides of the EBNF: `lit` is a quoted keyword or punctuation, `tk` a terminal production
of [139]-[173], `nt` a nonterminal; `seq`, `alt`, `opt` (`?`), `star` (`*`), `plus` (`+`). -/
inductive G where
  | eps
  | lit (s : Lit)
  | tk (k : TokenKind)
  | nt (n : NT)
  | seq (a b : G)
  | alt (a b : G)
  | opt (a : G)
  | star (a : G)
  | plus (a : G)

def sq : List G → G
  | [] => .eps
  | [x] => x
  | x :: r => .seq x (sq r)
def al : List G → G
  | [] => .eps
  | [x] => x
  | x :: r => .alt x (al r)

abbrev L (s : Lit) : G := .lit s
abbrev T (k : TokenKind) : G := .tk k
abbrev N (n : NT) : G := .nt n
abbrev S (l : List G) : G := sq l
abbrev A (l : List G) : G := al l
abbrev O (g : G) : G := .opt g
abbrev St (g : G) : G := .star g
abbrev Pl (g : G) : G := .plus g

/-- `'KW' '(' Expression ')'` -/
def call1 (kw : Lit) : G := S [L kw, L .lparen, N .Expression, L .rparen]
/-- `'KW' '(' Expression ',' Expression ')'` -/
def call2 (kw : Lit) : G := S [L kw, L .lparen, N .Expression, L .comma, N .Expression, L .rparen]
/-- `'KW' NIL` -/
def callNil (kw : Lit) : G := S [L kw, T .NIL]
/-- `'KW' ExpressionList` -/
def callList (kw : Lit) : G := S [L kw, N .ExpressionList]
/-- `'KW' '(' 'DISTINCT'? Expression ')'` -/
def aggr (kw : Lit) : G := S [L kw, L .lparen, O (L .DISTINCT), N .Expression, L .rparen]

/-- The productions [1]-[138] of 19.8, as transcribed from the document (rule [83] as corrected
by errata-query-3). -/
def prod : NT → G
  | .QueryUnit => N .Query
  | .Query => S [N .Prologue, A [N .SelectQuery, N .ConstructQuery, N .DescribeQuery, N .AskQuery], N .ValuesClause]
  | .UpdateUnit => N .Update
  | .Prologue => St (A [N .BaseDecl, N .PrefixDecl])
  | .BaseDecl => S [L .BASE, T .IRIREF]
  | .PrefixDecl => S [L .PREFIX, T .PNAME_NS, T .IRIREF]
  | .SelectQuery => S [N .SelectClause, St (N .DatasetClause), N .WhereClause, N .SolutionModifier]
  | .SubSelect => S [N .SelectClause, N .WhereClause, N .SolutionModifier, N .ValuesClause]
  | .SelectClause =>
      S [L .SELECT, O (A [L .DISTINCT, L .REDUCED]),
         A [Pl (A [N .Var, S [L .lparen, N .Expression, L .AS, N .Var, L .rparen]]), L .star]]
  | .ConstructQuery =>
      S [L .CONSTRUCT,
         A [S [N .ConstructTemplate, St (N .DatasetClause), N .WhereClause, N .SolutionModifier],
            S [St (N .DatasetClause), L .WHERE, L .lbrace, O (N .TriplesTemplate), L .rbrace, N .SolutionModifier]]]
  | .DescribeQuery =>
      S [L .DESCRIBE, A [Pl (N .VarOrIri), L .star], St (N .DatasetClause), O (N .WhereClause), N .SolutionModifier]
  | .AskQuery => S [L .ASK, St (N .DatasetClause), N .WhereClause, N .SolutionModifier]
  | .DatasetClause => S [L .FROM, A [N .DefaultGraphClause, N .NamedGraphClause]]
  | .DefaultGraphClause => N .SourceSelector
  | .NamedGraphClause => S [L .NAMED, N .SourceSelector]
  | .SourceSelector => N .iri
  | .WhereClause => S [O (L .WHERE), N .GroupGraphPattern]
  | .SolutionModifier => S [O (N .GroupClause), O (N .HavingClause), O (N .OrderClause), O (N .LimitOffsetClauses)]
  | .GroupClause => S [L .GROUP, L .BY, Pl (N .GroupCondition)]
  | .GroupCondition =>
      A [N .BuiltInCall, N .FunctionCall, S [L .lparen, N .Expression, O (S [L .AS, N .Var]), L .rparen], N .Var]
  | .HavingClause => S [L .HAVING, Pl (N .HavingCondition)]
  | .HavingCondition => N .Constraint
  | .OrderClause => S [L .ORDER, L .BY, Pl (N .OrderCondition)]
  | .OrderCondition => A [S [A [L .ASC, L .DESC], N .BrackettedExpression], A [N .Constraint, N .Var]]
  | .LimitOffsetClauses =>
      A [S [N .LimitClause, O (N .OffsetClause)], S [N .OffsetClause, O (N .LimitClause)]]
  | .LimitClause => S [L .LIMIT, T .INTEGER]
  | .OffsetClause => S [L .OFFSET, T .INTEGER]
  | .ValuesClause => O (S [L .VALUES, N .DataBlock])
  | .Update => S [N .Prologue, O (S [N .Update1, O (S [L .semi, N .Update])])]
  | .Update1 =>
      A [N .Load, N .Clear, N .Drop, N .Add, N .Move, N .Copy, N .Create, N .InsertData, N .DeleteData,
         N .DeleteWhere, N .Modify]
  | .Load => S [L .LOAD, O (L .SILENT), N .iri, O (S [L .INTO, N .GraphRef])]
  | .Clear => S [L .CLEAR, O (L .SILENT), N .GraphRefAll]
  | .Drop => S [L .DROP, O (L .SILENT), N .GraphRefAll]
  | .Create => S [L .CREATE, O (L .SILENT), N .GraphRef]
  | .Add => S [L .ADD, O (L .SILENT), N .GraphOrDefault, L .TO, N .GraphOrDefault]
  | .Move => S [L .MOVE, O (L .SILENT), N .GraphOrDefault, L .TO, N .GraphOrDefault]
  | .Copy => S [L .COPY, O (L .SILENT), N .GraphOrDefault, L .TO, N .GraphOrDefault]
  | .InsertData => S [L .INSERT_DATA, N .QuadData]
  | .DeleteData => S [L .DELETE_DATA, N .QuadData]
  | .DeleteWhere => S [L .DELETE_WHERE, N .QuadPattern]
  | .Modify =>
      S [O (S [L .WITH, N .iri]), A [S [N .DeleteClause, O (N .InsertClause)], N .InsertClause],
         St (N .UsingClause), L .WHERE, N .GroupGraphPattern]
  | .DeleteClause => S [L .DELETE, N .QuadPattern]
  | .InsertClause => S [L .INSERT, N .QuadPattern]
  | .UsingClause => S [L .USING, A [N .iri, S [L .NAMED, N .iri]]]
  | .GraphOrDefault => A [L .DEFAULT, S [O (L .GRAPH), N .iri]]
  | .GraphRef => S [L .GRAPH, N .iri]
  | .GraphRefAll => A [N .GraphRef, L .DEFAULT, L .NAMED, L .ALL]
  | .QuadPattern => S [L .lbrace, N .Quads, L .rbrace]
  | .QuadData => S [L .lbrace, N .Quads, L .rbrace]
  | .Quads => S [O (N .TriplesTemplate), St (S [N .QuadsNotTriples, O (L .dot), O (N .TriplesTemplate)])]
  | .QuadsNotTriples => S [L .GRAPH, N .VarOrIri, L .lbrace, O (N .TriplesTemplate), L .rbrace]
  | .TriplesTemplate => S [N .TriplesSameSubject, O (S [L .dot, O (N .TriplesTemplate)])]
  | .GroupGraphPattern => S [L .lbrace, A [N .SubSelect, N .GroupGraphPatternSub], L .rbrace]
  | .GroupGraphPatternSub =>
      S [O (N .TriplesBlock), St (S [N .GraphPatternNotTriples, O (L .dot), O (N .TriplesBlock)])]
  | .TriplesBlock => S [N .TriplesSameSubjectPath, O (S [L .dot, O (N .TriplesBlock)])]
  | .GraphPatternNotTriples =>
      A [N .GroupOrUnionGraphPattern, N .OptionalGraphPattern, N .MinusGraphPattern, N .GraphGraphPattern,
         N .ServiceGraphPattern, N .Filter, N .Bind, N .InlineData]
  | .OptionalGraphPattern => S [L .OPTIONAL, N .GroupGraphPattern]
  | .GraphGraphPattern => S [L .GRAPH, N .VarOrIri, N .GroupGraphPattern]
  | .ServiceGraphPattern => S [L .SERVICE, O (L .SILENT), N .VarOrIri, N .GroupGraphPattern]
  | .Bind => S [L .BIND, L .lparen, N .Expression, L .AS, N .Var, L .rparen]
  | .InlineData => S [L .VALUES, N .DataBlock]
  | .DataBlock => A [N .InlineDataOneVar, N .InlineDataFull]
  | .InlineDataOneVar => S [N .Var, L .lbrace, St (N .DataBlockValue), L .rbrace]
  | .InlineDataFull =>
      S [A [T .NIL, S [L .lparen, St (N .Var), L .rparen]], L .lbrace,
         St (A [S [L .lparen, St (N .DataBlockValue), L .rparen], T .NIL]), L .rbrace]
  | .DataBlockValue => A [N .iri, N .RDFLiteral, N .NumericLiteral, N .BooleanLiteral, L .UNDEF]
  | .MinusGraphPattern => S [L .MINUS, N .GroupGraphPattern]
  | .GroupOrUnionGraphPattern => S [N .GroupGraphPattern, St (S [L .UNION, N .GroupGraphPattern])]
  | .Filter => S [L .FILTER, N .Constraint]
  | .Constraint => A [N .BrackettedExpression, N .BuiltInCall, N .FunctionCall]
  | .FunctionCall => S [N .iri, N .ArgList]
  | .ArgList =>
      A [T .NIL, S [L .lparen, O (L .DISTINCT), N .Expression, St (S [L .comma, N .Expression]), L .rparen]]
  | .ExpressionList => A [T .NIL, S [L .lparen, N .Expression, St (S [L .comma, N .Expression]), L .rparen]]
  | .ConstructTemplate => S [L .lbrace, O (N .ConstructTriples), L .rbrace]
  | .ConstructTriples => S [N .TriplesSameSubject, O (S [L .dot, O (N .ConstructTriples)])]
  | .TriplesSameSubject =>
      A [S [N .VarOrTerm, N .PropertyListNotEmpty], S [N .TriplesNode, N .PropertyList]]
  | .PropertyList => O (N .PropertyListNotEmpty)
  | .PropertyListNotEmpty =>
      S [N .Verb, N .ObjectList, St (S [L .semi, O (S [N .Verb, N .ObjectList])])]
  | .Verb => A [N .VarOrIri, L .kA]
  | .ObjectList => S [N .Object, St (S [L .comma, N .Object])]
  | .Object => N .GraphNode
  | .TriplesSameSubjectPath =>
      A [S [N .VarOrTerm, N .PropertyListPathNotEmpty], S [N .TriplesNodePath, N .PropertyListPath]]
  | .PropertyListPath => O (N .PropertyListPathNotEmpty)
  | .PropertyListPathNotEmpty =>
      S [A [N .VerbPath, N .VerbSimple], N .ObjectListPath,
         St (S [L .semi, O (S [A [N .VerbPath, N .VerbSimple], N .ObjectListPath])])]
  | .VerbPath => N .Path
  | .VerbSimple => N .Var
  | .ObjectListPath => S [N .ObjectPath, St (S [L .comma, N .ObjectPath])]
  | .ObjectPath => N .GraphNodePath
  | .Path => N .PathAlternative
  | .PathAlternative => S [N .PathSequence, St (S [L .bar, N .PathSequence])]
  | .PathSequence => S [N .PathEltOrInverse, St (S [L .slash, N .PathEltOrInverse])]
  | .PathElt => S [N .PathPrimary, O (N .PathMod)]
  | .PathEltOrInverse => A [N .PathElt, S [L .caret, N .PathElt]]
  | .PathMod => A [L .qmark, L .star, L .plus]
  | .PathPrimary => A [N .iri, L .kA, S [L .bang, N .PathNegatedPropertySet], S [L .lparen, N .Path, L .rparen]]
  | .PathNegatedPropertySet =>
      A [N .PathOneInPropertySet,
         S [L .lparen, O (S [N .PathOneInPropertySet, St (S [L .bar, N .PathOneInPropertySet])]), L .rparen]]
  | .PathOneInPropertySet => A [N .iri, L .kA, S [L .caret, A [N .iri, L .kA]]]
  | .Integer => T .INTEGER
  | .TriplesNode => A [N .Collection, N .BlankNodePropertyList]
  | .BlankNodePropertyList => S [L .lbrack, N .PropertyListNotEmpty, L .rbrack]
  | .TriplesNodePath => A [N .CollectionPath, N .BlankNodePropertyListPath]
  | .BlankNodePropertyListPath => S [L .lbrack, N .PropertyListPathNotEmpty, L .rbrack]
  | .Collection => S [L .lparen, Pl (N .GraphNode), L .rparen]
  | .CollectionPath => S [L .lparen, Pl (N .GraphNodePath), L .rparen]
  | .GraphNode => A [N .VarOrTerm, N .TriplesNode]
  | .GraphNodePath => A [N .VarOrTerm, N .TriplesNodePath]
  | .VarOrTerm => A [N .Var, N .GraphTerm]
  | .VarOrIri => A [N .Var, N .iri]
  | .Var => A [T .VAR1, T .VAR2]
  | .GraphTerm => A [N .iri, N .RDFLiteral, N .NumericLiteral, N .BooleanLiteral, N .BlankNode, T .NIL]
  | .Expression => N .ConditionalOrExpression
  | .ConditionalOrExpression => S [N .ConditionalAndExpression, St (S [L .oror, N .ConditionalAndExpression])]
  | .ConditionalAndExpression => S [N .ValueLogical, St (S [L .andand, N .ValueLogical])]
  | .ValueLogical => N .RelationalExpression
  | .RelationalExpression =>
      S [N .NumericExpression,
         O (A [S [L .eq, N .NumericExpression], S [L .ne, N .NumericExpression],
               S [L .lt, N .NumericExpression], S [L .gt, N .NumericExpression],
               S [L .le, N .NumericExpression], S [L .ge, N .NumericExpression],
               S [L .IN, N .ExpressionList], S [L .NOT, L .IN, N .ExpressionList]])]
  | .NumericExpression => N .AdditiveExpression
  | .AdditiveExpression =>
      S [N .MultiplicativeExpression,
         St (A [S [L .plus, N .MultiplicativeExpression], S [L .minus, N .MultiplicativeExpression],
                S [A [N .NumericLiteralPositive, N .NumericLiteralNegative],
                   St (A [S [L .star, N .UnaryExpression], S [L .slash, N .UnaryExpression]])]])]
  | .MultiplicativeExpression =>
      S [N .UnaryExpression, St (A [S [L .star, N .UnaryExpression], S [L .slash, N .UnaryExpression]])]
  | .UnaryExpression =>
      A [S [L .bang, N .PrimaryExpression], S [L .plus, N .PrimaryExpression], S [L .minus, N .PrimaryExpression],
         N .PrimaryExpression]
  | .PrimaryExpression =>
      A [N .BrackettedExpression, N .BuiltInCall, N .iriOrFunction, N .RDFLiteral, N .NumericLiteral,
         N .BooleanLiteral, N .Var]
  | .BrackettedExpression => S [L .lparen, N .Expression, L .rparen]
  | .BuiltInCall =>
      A [N .Aggregate, call1 .STR, call1 .LANG, call2 .LANGMATCHES, call1 .DATATYPE,
         S [L .BOUND, L .lparen, N .Var, L .rparen], call1 .IRI, call1 .URI,
         S [L .BNODE, A [S [L .lparen, N .Expression, L .rparen], T .NIL]], callNil .RAND, call1 .ABS,
         call1 .CEIL, call1 .FLOOR, call1 .ROUND, callList .CONCAT, N .SubstringExpression,
         call1 .STRLEN, N .StrReplaceExpression, call1 .UCASE, call1 .LCASE, call1 .ENCODE_FOR_URI,
         call2 .CONTAINS, call2 .STRSTARTS, call2 .STRENDS, call2 .STRBEFORE, call2 .STRAFTER,
         call1 .YEAR, call1 .MONTH, call1 .DAY, call1 .HOURS, call1 .MINUTES, call1 .SECONDS,
         call1 .TIMEZONE, call1 .TZ, callNil .NOW, callNil .UUID, callNil .STRUUID, call1 .MD5,
         call1 .SHA1, call1 .SHA256, call1 .SHA384, call1 .SHA512, callList .COALESCE,
         S [L .IF, L .lparen, N .Expression, L .comma, N .Expression, L .comma, N .Expression, L .rparen],
         call2 .STRLANG, call2 .STRDT, call2 .sameTerm, call1 .isIRI, call1 .isURI, call1 .isBLANK,
         call1 .isLITERAL, call1 .isNUMERIC, N .RegexExpression, N .ExistsFunc, N .NotExistsFunc]
  | .RegexExpression =>
      S [L .REGEX, L .lparen, N .Expression, L .comma, N .Expression, O (S [L .comma, N .Expression]), L .rparen]
  | .SubstringExpression =>
      S [L .SUBSTR, L .lparen, N .Expression, L .comma, N .Expression, O (S [L .comma, N .Expression]), L .rparen]
  | .StrReplaceExpression =>
      S [L .REPLACE, L .lparen, N .Expression, L .comma, N .Expression, L .comma, N .Expression,
         O (S [L .comma, N .Expression]), L .rparen]
  | .ExistsFunc => S [L .EXISTS, N .GroupGraphPattern]
  | .NotExistsFunc => S [L .NOT, L .EXISTS, N .GroupGraphPattern]
  | .Aggregate =>
      A [S [L .COUNT, L .lparen, O (L .DISTINCT), A [L .star, N .Expression], L .rparen],
         aggr .SUM, aggr .MIN, aggr .MAX, aggr .AVG, aggr .SAMPLE,
         S [L .GROUP_CONCAT, L .lparen, O (L .DISTINCT), N .Expression,
            O (S [L .semi, L .SEPARATOR, L .eq, N .String]), L .rparen]]
  | .iriOrFunction => S [N .iri, O (N .ArgList)]
  | .RDFLiteral => S [N .String, O (A [T .LANGTAG, S [L .hathat, N .iri]])]
  | .NumericLiteral => A [N .NumericLiteralUnsigned, N .NumericLiteralPositive, N .NumericLiteralNegative]
  | .NumericLiteralUnsigned => A [T .INTEGER, T .DECIMAL, T .DOUBLE]
  | .NumericLiteralPositive => A [T .INTEGER_POSITIVE, T .DECIMAL_POSITIVE, T .DOUBLE_POSITIVE]
  | .NumericLiteralNegative => A [T .INTEGER_NEGATIVE, T .DECIMAL_NEGATIVE, T .DOUBLE_NEGATIVE]
  | .BooleanLiteral => A [L .kTrue, L .kFalse]
  | .String => A [T .STRING_LITERAL1, T .STRING_LITERAL2, T .STRING_LITERAL_LONG1, T .STRING_LITERAL_LONG2]
  | .iri => A [T .IRIREF, N .PrefixedName]
  | .PrefixedName => A [T .PNAME_LN, T .PNAME_NS]
  | .BlankNode => A [T .BLANK_NODE_LABEL, T .ANON]

/-- All keywords and punctuation quoted in the productions. -/
def litsOf : G → List Lit
  | .eps => []
  | .lit s => [s]
  | .tk _ => []
  | .nt _ => []
  | .seq a b => litsOf a ++ litsOf b
  | .alt a b => litsOf a ++ litsOf b
  | .opt a => litsOf a
  | .star a => litsOf a
  | .plus a => litsOf a

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
