/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.LL1

  SPARQL 1.1 Query 19.8 note 4: "The SPARQL grammar is LL(1) when the rules with uppercased
  names are used as terminals." Added in the completion pass (December 2026).

  * `grammar` transcribes the productions [1]-[138] of 19.8 as EBNF expressions, one per
    rule, in rule order (nonterminal `n` is rule [n+1]); the comment above each is the rule
    as printed in the saved Recommendation text. Terminals are the quoted strings of the
    grammar (keywords and punctuation, including the two-word tokens 'INSERT DATA',
    'DELETE DATA', 'DELETE WHERE' of note 7) and the rules with upper-case names [139]-[173];
    terminal 0 is the end of the input. The data was generated mechanically from the saved
    text (the names are in `terminalNames` and `nonterminalNames`) and every rule was
    compared with the printed rule.
  * Rule [83] is transcribed as printed in the Recommendation (second object list
    `ObjectList`), not as corrected by errata-query-3 (`ObjectListPath`); `grammarErrata`
    is the corrected grammar. Both are checked.
  * `nullable`/`FIRST` are computed as a least fixpoint, `FOLLOW` likewise (start symbols
    QueryUnit and UpdateUnit, followed by the end of input), with terminal sets as bit masks
    (`Nat`); the fixpoint iteration has fuel and reports `none` if it did not converge.
    For the full SPARQL grammar the kernel cannot run this iteration within the memory
    limit; the theorems check fixpoint tables instead (see "19.8 note 4" below).
  * `conflicts` checks the LL(1) conditions for EBNF at every decision point: alternatives
    have pairwise disjoint look-ahead sets (FIRST, plus FOLLOW for a nullable alternative),
    and for `X?`, `X*`, `X+` the body is not nullable and FIRST(X) is disjoint from what may
    follow the construct.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.LL1

/-- EBNF expressions (XML 1.1 section 6 notation, as used by 19.8), with binary sequence and
choice. -/
inductive E where
  | eps
  | t (n : Nat)
  | nt (n : Nat)
  | seq (a b : E)
  | alt (a b : E)
  | opt (a : E)
  | star (a : E)
  | plus (a : E)
  deriving Repr

/-- The productions [1]-[138] of 19.8, nonterminal `n` being rule [n+1]. -/
def grammar : List E := [
  /- [1] QueryUnit ::= Query -/
  (.nt 1),
  /- [2] Query ::= Prologue ( SelectQuery | ConstructQuery | DescribeQuery | AskQuery ) ValuesClause -/
  (.seq (.nt 3) (.seq (.alt (.nt 6) (.alt (.nt 9) (.alt (.nt 10) (.nt 11)))) (.nt 27))),
  /- [3] UpdateUnit ::= Update -/
  (.nt 28),
  /- [4] Prologue ::= ( BaseDecl | PrefixDecl )* -/
  (.star (.alt (.nt 4) (.nt 5))),
  /- [5] BaseDecl ::= 'BASE' IRIREF -/
  (.seq (.t 1) (.t 2)),
  /- [6] PrefixDecl ::= 'PREFIX' PNAME_NS IRIREF -/
  (.seq (.t 3) (.seq (.t 4) (.t 2))),
  /- [7] SelectQuery ::= SelectClause DatasetClause* WhereClause SolutionModifier -/
  (.seq (.nt 8) (.seq (.star (.nt 12)) (.seq (.nt 16) (.nt 17)))),
  /- [8] SubSelect ::= SelectClause WhereClause SolutionModifier ValuesClause -/
  (.seq (.nt 8) (.seq (.nt 16) (.seq (.nt 17) (.nt 27)))),
  /- [9] SelectClause ::= 'SELECT' ( 'DISTINCT' | 'REDUCED' )? ( ( Var | ( '(' Expression 'AS' Var ')' ) )+ | '*' ) -/
  (.seq (.t 5) (.seq (.opt (.alt (.t 6) (.t 7))) (.alt (.plus (.alt (.nt 107) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 9) (.seq (.nt 107) (.t 10))))))) (.t 11)))),
  /- [10] ConstructQuery ::= 'CONSTRUCT' ( ConstructTemplate DatasetClause* WhereClause SolutionModifier | DatasetClause* 'WHERE' '{' TriplesTemplate? '}' SolutionModifier ) -/
  (.seq (.t 12) (.alt (.seq (.nt 72) (.seq (.star (.nt 12)) (.seq (.nt 16) (.nt 17)))) (.seq (.star (.nt 12)) (.seq (.t 13) (.seq (.t 14) (.seq (.opt (.nt 51)) (.seq (.t 15) (.nt 17)))))))),
  /- [11] DescribeQuery ::= 'DESCRIBE' ( VarOrIri+ | '*' ) DatasetClause* WhereClause? SolutionModifier -/
  (.seq (.t 16) (.seq (.alt (.plus (.nt 106)) (.t 11)) (.seq (.star (.nt 12)) (.seq (.opt (.nt 16)) (.nt 17))))),
  /- [12] AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier -/
  (.seq (.t 17) (.seq (.star (.nt 12)) (.seq (.nt 16) (.nt 17)))),
  /- [13] DatasetClause ::= 'FROM' ( DefaultGraphClause | NamedGraphClause ) -/
  (.seq (.t 18) (.alt (.nt 13) (.nt 14))),
  /- [14] DefaultGraphClause ::= SourceSelector -/
  (.nt 15),
  /- [15] NamedGraphClause ::= 'NAMED' SourceSelector -/
  (.seq (.t 19) (.nt 15)),
  /- [16] SourceSelector ::= iri -/
  (.nt 135),
  /- [17] WhereClause ::= 'WHERE'? GroupGraphPattern -/
  (.seq (.opt (.t 13)) (.nt 52)),
  /- [18] SolutionModifier ::= GroupClause? HavingClause? OrderClause? LimitOffsetClauses? -/
  (.seq (.opt (.nt 18)) (.seq (.opt (.nt 20)) (.seq (.opt (.nt 22)) (.opt (.nt 24))))),
  /- [19] GroupClause ::= 'GROUP' 'BY' GroupCondition+ -/
  (.seq (.t 20) (.seq (.t 21) (.plus (.nt 19)))),
  /- [20] GroupCondition ::= BuiltInCall | FunctionCall | '(' Expression ( 'AS' Var )? ')' | Var -/
  (.alt (.nt 120) (.alt (.nt 69) (.alt (.seq (.t 8) (.seq (.nt 109) (.seq (.opt (.seq (.t 9) (.nt 107))) (.t 10)))) (.nt 107)))),
  /- [21] HavingClause ::= 'HAVING' HavingCondition+ -/
  (.seq (.t 22) (.plus (.nt 21))),
  /- [22] HavingCondition ::= Constraint -/
  (.nt 68),
  /- [23] OrderClause ::= 'ORDER' 'BY' OrderCondition+ -/
  (.seq (.t 23) (.seq (.t 21) (.plus (.nt 23)))),
  /- [24] OrderCondition ::= ( ( 'ASC' | 'DESC' ) BrackettedExpression ) | ( Constraint | Var ) -/
  (.alt (.seq (.alt (.t 24) (.t 25)) (.nt 119)) (.alt (.nt 68) (.nt 107))),
  /- [25] LimitOffsetClauses ::= LimitClause OffsetClause? | OffsetClause LimitClause? -/
  (.alt (.seq (.nt 25) (.opt (.nt 26))) (.seq (.nt 26) (.opt (.nt 25)))),
  /- [26] LimitClause ::= 'LIMIT' INTEGER -/
  (.seq (.t 26) (.t 27)),
  /- [27] OffsetClause ::= 'OFFSET' INTEGER -/
  (.seq (.t 28) (.t 27)),
  /- [28] ValuesClause ::= ( 'VALUES' DataBlock )? -/
  (.opt (.seq (.t 29) (.nt 61))),
  /- [29] Update ::= Prologue ( Update1 ( ';' Update )? )? -/
  (.seq (.nt 3) (.opt (.seq (.nt 29) (.opt (.seq (.t 30) (.nt 28)))))),
  /- [30] Update1 ::= Load | Clear | Drop | Add | Move | Copy | Create | InsertData | DeleteData | DeleteWhere | Modify -/
  (.alt (.nt 30) (.alt (.nt 31) (.alt (.nt 32) (.alt (.nt 34) (.alt (.nt 35) (.alt (.nt 36) (.alt (.nt 33) (.alt (.nt 37) (.alt (.nt 38) (.alt (.nt 39) (.nt 40))))))))))),
  /- [31] Load ::= 'LOAD' 'SILENT'? iri ( 'INTO' GraphRef )? -/
  (.seq (.t 31) (.seq (.opt (.t 32)) (.seq (.nt 135) (.opt (.seq (.t 33) (.nt 45)))))),
  /- [32] Clear ::= 'CLEAR' 'SILENT'? GraphRefAll -/
  (.seq (.t 34) (.seq (.opt (.t 32)) (.nt 46))),
  /- [33] Drop ::= 'DROP' 'SILENT'? GraphRefAll -/
  (.seq (.t 35) (.seq (.opt (.t 32)) (.nt 46))),
  /- [34] Create ::= 'CREATE' 'SILENT'? GraphRef -/
  (.seq (.t 36) (.seq (.opt (.t 32)) (.nt 45))),
  /- [35] Add ::= 'ADD' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  (.seq (.t 37) (.seq (.opt (.t 32)) (.seq (.nt 44) (.seq (.t 38) (.nt 44))))),
  /- [36] Move ::= 'MOVE' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  (.seq (.t 39) (.seq (.opt (.t 32)) (.seq (.nt 44) (.seq (.t 38) (.nt 44))))),
  /- [37] Copy ::= 'COPY' 'SILENT'? GraphOrDefault 'TO' GraphOrDefault -/
  (.seq (.t 40) (.seq (.opt (.t 32)) (.seq (.nt 44) (.seq (.t 38) (.nt 44))))),
  /- [38] InsertData ::= 'INSERT DATA' QuadData -/
  (.seq (.t 41) (.nt 48)),
  /- [39] DeleteData ::= 'DELETE DATA' QuadData -/
  (.seq (.t 42) (.nt 48)),
  /- [40] DeleteWhere ::= 'DELETE WHERE' QuadPattern -/
  (.seq (.t 43) (.nt 47)),
  /- [41] Modify ::= ( 'WITH' iri )? ( DeleteClause InsertClause? | InsertClause ) UsingClause* 'WHERE' GroupGraphPattern -/
  (.seq (.opt (.seq (.t 44) (.nt 135))) (.seq (.alt (.seq (.nt 41) (.opt (.nt 42))) (.nt 42)) (.seq (.star (.nt 43)) (.seq (.t 13) (.nt 52))))),
  /- [42] DeleteClause ::= 'DELETE' QuadPattern -/
  (.seq (.t 45) (.nt 47)),
  /- [43] InsertClause ::= 'INSERT' QuadPattern -/
  (.seq (.t 46) (.nt 47)),
  /- [44] UsingClause ::= 'USING' ( iri | 'NAMED' iri ) -/
  (.seq (.t 47) (.alt (.nt 135) (.seq (.t 19) (.nt 135)))),
  /- [45] GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri -/
  (.alt (.t 48) (.seq (.opt (.t 49)) (.nt 135))),
  /- [46] GraphRef ::= 'GRAPH' iri -/
  (.seq (.t 49) (.nt 135)),
  /- [47] GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL' -/
  (.alt (.nt 45) (.alt (.t 48) (.alt (.t 19) (.t 50)))),
  /- [48] QuadPattern ::= '{' Quads '}' -/
  (.seq (.t 14) (.seq (.nt 49) (.t 15))),
  /- [49] QuadData ::= '{' Quads '}' -/
  (.seq (.t 14) (.seq (.nt 49) (.t 15))),
  /- [50] Quads ::= TriplesTemplate? ( QuadsNotTriples '.'? TriplesTemplate? )* -/
  (.seq (.opt (.nt 51)) (.star (.seq (.nt 50) (.seq (.opt (.t 51)) (.opt (.nt 51)))))),
  /- [51] QuadsNotTriples ::= 'GRAPH' VarOrIri '{' TriplesTemplate? '}' -/
  (.seq (.t 49) (.seq (.nt 106) (.seq (.t 14) (.seq (.opt (.nt 51)) (.t 15))))),
  /- [52] TriplesTemplate ::= TriplesSameSubject ( '.' TriplesTemplate? )? -/
  (.seq (.nt 74) (.opt (.seq (.t 51) (.opt (.nt 51))))),
  /- [53] GroupGraphPattern ::= '{' ( SubSelect | GroupGraphPatternSub ) '}' -/
  (.seq (.t 14) (.seq (.alt (.nt 7) (.nt 53)) (.t 15))),
  /- [54] GroupGraphPatternSub ::= TriplesBlock? ( GraphPatternNotTriples '.'? TriplesBlock? )* -/
  (.seq (.opt (.nt 54)) (.star (.seq (.nt 55) (.seq (.opt (.t 51)) (.opt (.nt 54)))))),
  /- [55] TriplesBlock ::= TriplesSameSubjectPath ( '.' TriplesBlock? )? -/
  (.seq (.nt 80) (.opt (.seq (.t 51) (.opt (.nt 54))))),
  /- [56] GraphPatternNotTriples ::= GroupOrUnionGraphPattern | OptionalGraphPattern | MinusGraphPattern | GraphGraphPattern | ServiceGraphPattern | Filter | Bind | InlineData -/
  (.alt (.nt 66) (.alt (.nt 56) (.alt (.nt 65) (.alt (.nt 57) (.alt (.nt 58) (.alt (.nt 67) (.alt (.nt 59) (.nt 60)))))))),
  /- [57] OptionalGraphPattern ::= 'OPTIONAL' GroupGraphPattern -/
  (.seq (.t 52) (.nt 52)),
  /- [58] GraphGraphPattern ::= 'GRAPH' VarOrIri GroupGraphPattern -/
  (.seq (.t 49) (.seq (.nt 106) (.nt 52))),
  /- [59] ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern -/
  (.seq (.t 53) (.seq (.opt (.t 32)) (.seq (.nt 106) (.nt 52)))),
  /- [60] Bind ::= 'BIND' '(' Expression 'AS' Var ')' -/
  (.seq (.t 54) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 9) (.seq (.nt 107) (.t 10)))))),
  /- [61] InlineData ::= 'VALUES' DataBlock -/
  (.seq (.t 29) (.nt 61)),
  /- [62] DataBlock ::= InlineDataOneVar | InlineDataFull -/
  (.alt (.nt 62) (.nt 63)),
  /- [63] InlineDataOneVar ::= Var '{' DataBlockValue* '}' -/
  (.seq (.nt 107) (.seq (.t 14) (.seq (.star (.nt 64)) (.t 15)))),
  /- [64] InlineDataFull ::= ( NIL | '(' Var* ')' ) '{' ( '(' DataBlockValue* ')' | NIL )* '}' -/
  (.seq (.alt (.t 55) (.seq (.t 8) (.seq (.star (.nt 107)) (.t 10)))) (.seq (.t 14) (.seq (.star (.alt (.seq (.t 8) (.seq (.star (.nt 64)) (.t 10))) (.t 55))) (.t 15)))),
  /- [65] DataBlockValue ::= iri | RDFLiteral | NumericLiteral | BooleanLiteral | 'UNDEF' -/
  (.alt (.nt 135) (.alt (.nt 128) (.alt (.nt 129) (.alt (.nt 133) (.t 56))))),
  /- [66] MinusGraphPattern ::= 'MINUS' GroupGraphPattern -/
  (.seq (.t 57) (.nt 52)),
  /- [67] GroupOrUnionGraphPattern ::= GroupGraphPattern ( 'UNION' GroupGraphPattern )* -/
  (.seq (.nt 52) (.star (.seq (.t 58) (.nt 52)))),
  /- [68] Filter ::= 'FILTER' Constraint -/
  (.seq (.t 59) (.nt 68)),
  /- [69] Constraint ::= BrackettedExpression | BuiltInCall | FunctionCall -/
  (.alt (.nt 119) (.alt (.nt 120) (.nt 69))),
  /- [70] FunctionCall ::= iri ArgList -/
  (.seq (.nt 135) (.nt 70)),
  /- [71] ArgList ::= NIL | '(' 'DISTINCT'? Expression ( ',' Expression )* ')' -/
  (.alt (.t 55) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.seq (.star (.seq (.t 60) (.nt 109))) (.t 10)))))),
  /- [72] ExpressionList ::= NIL | '(' Expression ( ',' Expression )* ')' -/
  (.alt (.t 55) (.seq (.t 8) (.seq (.nt 109) (.seq (.star (.seq (.t 60) (.nt 109))) (.t 10))))),
  /- [73] ConstructTemplate ::= '{' ConstructTriples? '}' -/
  (.seq (.t 14) (.seq (.opt (.nt 73)) (.t 15))),
  /- [74] ConstructTriples ::= TriplesSameSubject ( '.' ConstructTriples? )? -/
  (.seq (.nt 74) (.opt (.seq (.t 51) (.opt (.nt 73))))),
  /- [75] TriplesSameSubject ::= VarOrTerm PropertyListNotEmpty | TriplesNode PropertyList -/
  (.alt (.seq (.nt 105) (.nt 76)) (.seq (.nt 97) (.nt 75))),
  /- [76] PropertyList ::= PropertyListNotEmpty? -/
  (.opt (.nt 76)),
  /- [77] PropertyListNotEmpty ::= Verb ObjectList ( ';' ( Verb ObjectList )? )* -/
  (.seq (.nt 77) (.seq (.nt 78) (.star (.seq (.t 30) (.opt (.seq (.nt 77) (.nt 78))))))),
  /- [78] Verb ::= VarOrIri | 'a' -/
  (.alt (.nt 106) (.t 61)),
  /- [79] ObjectList ::= Object ( ',' Object )* -/
  (.seq (.nt 79) (.star (.seq (.t 60) (.nt 79)))),
  /- [80] Object ::= GraphNode -/
  (.nt 103),
  /- [81] TriplesSameSubjectPath ::= VarOrTerm PropertyListPathNotEmpty | TriplesNodePath PropertyListPath -/
  (.alt (.seq (.nt 105) (.nt 82)) (.seq (.nt 99) (.nt 81))),
  /- [82] PropertyListPath ::= PropertyListPathNotEmpty? -/
  (.opt (.nt 82)),
  /- [83] PropertyListPathNotEmpty ::= ( VerbPath | VerbSimple ) ObjectListPath ( ';' ( ( VerbPath | VerbSimple ) ObjectList )? )* -/
  (.seq (.alt (.nt 83) (.nt 84)) (.seq (.nt 85) (.star (.seq (.t 30) (.opt (.seq (.alt (.nt 83) (.nt 84)) (.nt 78))))))),
  /- [84] VerbPath ::= Path -/
  (.nt 87),
  /- [85] VerbSimple ::= Var -/
  (.nt 107),
  /- [86] ObjectListPath ::= ObjectPath ( ',' ObjectPath )* -/
  (.seq (.nt 86) (.star (.seq (.t 60) (.nt 86)))),
  /- [87] ObjectPath ::= GraphNodePath -/
  (.nt 104),
  /- [88] Path ::= PathAlternative -/
  (.nt 88),
  /- [89] PathAlternative ::= PathSequence ( '|' PathSequence )* -/
  (.seq (.nt 89) (.star (.seq (.t 62) (.nt 89)))),
  /- [90] PathSequence ::= PathEltOrInverse ( '/' PathEltOrInverse )* -/
  (.seq (.nt 91) (.star (.seq (.t 63) (.nt 91)))),
  /- [91] PathElt ::= PathPrimary PathMod? -/
  (.seq (.nt 93) (.opt (.nt 92))),
  /- [92] PathEltOrInverse ::= PathElt | '^' PathElt -/
  (.alt (.nt 90) (.seq (.t 64) (.nt 90))),
  /- [93] PathMod ::= '?' | '*' | '+' -/
  (.alt (.t 65) (.alt (.t 11) (.t 66))),
  /- [94] PathPrimary ::= iri | 'a' | '!' PathNegatedPropertySet | '(' Path ')' -/
  (.alt (.nt 135) (.alt (.t 61) (.alt (.seq (.t 67) (.nt 94)) (.seq (.t 8) (.seq (.nt 87) (.t 10)))))),
  /- [95] PathNegatedPropertySet ::= PathOneInPropertySet | '(' ( PathOneInPropertySet ( '|' PathOneInPropertySet )* )? ')' -/
  (.alt (.nt 95) (.seq (.t 8) (.seq (.opt (.seq (.nt 95) (.star (.seq (.t 62) (.nt 95))))) (.t 10)))),
  /- [96] PathOneInPropertySet ::= iri | 'a' | '^' ( iri | 'a' ) -/
  (.alt (.nt 135) (.alt (.t 61) (.seq (.t 64) (.alt (.nt 135) (.t 61))))),
  /- [97] Integer ::= INTEGER -/
  (.t 27),
  /- [98] TriplesNode ::= Collection | BlankNodePropertyList -/
  (.alt (.nt 101) (.nt 98)),
  /- [99] BlankNodePropertyList ::= '[' PropertyListNotEmpty ']' -/
  (.seq (.t 68) (.seq (.nt 76) (.t 69))),
  /- [100] TriplesNodePath ::= CollectionPath | BlankNodePropertyListPath -/
  (.alt (.nt 102) (.nt 100)),
  /- [101] BlankNodePropertyListPath ::= '[' PropertyListPathNotEmpty ']' -/
  (.seq (.t 68) (.seq (.nt 82) (.t 69))),
  /- [102] Collection ::= '(' GraphNode+ ')' -/
  (.seq (.t 8) (.seq (.plus (.nt 103)) (.t 10))),
  /- [103] CollectionPath ::= '(' GraphNodePath+ ')' -/
  (.seq (.t 8) (.seq (.plus (.nt 104)) (.t 10))),
  /- [104] GraphNode ::= VarOrTerm | TriplesNode -/
  (.alt (.nt 105) (.nt 97)),
  /- [105] GraphNodePath ::= VarOrTerm | TriplesNodePath -/
  (.alt (.nt 105) (.nt 99)),
  /- [106] VarOrTerm ::= Var | GraphTerm -/
  (.alt (.nt 107) (.nt 108)),
  /- [107] VarOrIri ::= Var | iri -/
  (.alt (.nt 107) (.nt 135)),
  /- [108] Var ::= VAR1 | VAR2 -/
  (.alt (.t 70) (.t 71)),
  /- [109] GraphTerm ::= iri | RDFLiteral | NumericLiteral | BooleanLiteral | BlankNode | NIL -/
  (.alt (.nt 135) (.alt (.nt 128) (.alt (.nt 129) (.alt (.nt 133) (.alt (.nt 137) (.t 55)))))),
  /- [110] Expression ::= ConditionalOrExpression -/
  (.nt 110),
  /- [111] ConditionalOrExpression ::= ConditionalAndExpression ( '||' ConditionalAndExpression )* -/
  (.seq (.nt 111) (.star (.seq (.t 72) (.nt 111)))),
  /- [112] ConditionalAndExpression ::= ValueLogical ( '&&' ValueLogical )* -/
  (.seq (.nt 112) (.star (.seq (.t 73) (.nt 112)))),
  /- [113] ValueLogical ::= RelationalExpression -/
  (.nt 113),
  /- [114] RelationalExpression ::= NumericExpression ( '=' NumericExpression | '!=' NumericExpression | '<' NumericExpression | '>' NumericExpression | '<=' NumericExpression | '>=' NumericExpression | 'IN' ExpressionList | 'NOT' 'IN' ExpressionList )? -/
  (.seq (.nt 114) (.opt (.alt (.seq (.t 74) (.nt 114)) (.alt (.seq (.t 75) (.nt 114)) (.alt (.seq (.t 76) (.nt 114)) (.alt (.seq (.t 77) (.nt 114)) (.alt (.seq (.t 78) (.nt 114)) (.alt (.seq (.t 79) (.nt 114)) (.alt (.seq (.t 80) (.nt 71)) (.seq (.t 81) (.seq (.t 80) (.nt 71)))))))))))),
  /- [115] NumericExpression ::= AdditiveExpression -/
  (.nt 115),
  /- [116] AdditiveExpression ::= MultiplicativeExpression ( '+' MultiplicativeExpression | '-' MultiplicativeExpression | ( NumericLiteralPositive | NumericLiteralNegative ) ( ( '*' UnaryExpression ) | ( '/' UnaryExpression ) )* )* -/
  (.seq (.nt 116) (.star (.alt (.seq (.t 66) (.nt 116)) (.alt (.seq (.t 82) (.nt 116)) (.seq (.alt (.nt 131) (.nt 132)) (.star (.alt (.seq (.t 11) (.nt 117)) (.seq (.t 63) (.nt 117))))))))),
  /- [117] MultiplicativeExpression ::= UnaryExpression ( '*' UnaryExpression | '/' UnaryExpression )* -/
  (.seq (.nt 117) (.star (.alt (.seq (.t 11) (.nt 117)) (.seq (.t 63) (.nt 117))))),
  /- [118] UnaryExpression ::= '!' PrimaryExpression | '+' PrimaryExpression | '-' PrimaryExpression | PrimaryExpression -/
  (.alt (.seq (.t 67) (.nt 118)) (.alt (.seq (.t 66) (.nt 118)) (.alt (.seq (.t 82) (.nt 118)) (.nt 118)))),
  /- [119] PrimaryExpression ::= BrackettedExpression | BuiltInCall | iriOrFunction | RDFLiteral | NumericLiteral | BooleanLiteral | Var -/
  (.alt (.nt 119) (.alt (.nt 120) (.alt (.nt 127) (.alt (.nt 128) (.alt (.nt 129) (.alt (.nt 133) (.nt 107))))))),
  /- [120] BrackettedExpression ::= '(' Expression ')' -/
  (.seq (.t 8) (.seq (.nt 109) (.t 10))),
  /- [121] BuiltInCall ::= Aggregate | 'STR' '(' Expression ')' | 'LANG' '(' Expression ')' | 'LANGMATCHES' '(' Expression ',' Expression ')' | 'DATATYPE' '(' Expression ')' | 'BOUND' '(' Var ')' | 'IRI' '(' Expression ')' | 'URI' '(' Expression ')' | 'BNODE' ( '(' Expression ')' | NIL ) | 'RAND' NIL | 'ABS' '(' Expression ')' | 'CEIL' '(' Expression ')' | 'FLOOR' '(' Expression ')' | 'ROUND' '(' Expression ')' | 'CONCAT' ExpressionList | SubstringExpression | 'STRLEN' '(' Expression ')' | StrReplaceExpression | 'UCASE' '(' Expression ')' | 'LCASE' '(' Expression ')' | 'ENCODE_FOR_URI' '(' Expression ')' | 'CONTAINS' '(' Expression ',' Expression ')' | 'STRSTARTS' '(' Expression ',' Expression ')' | 'STRENDS' '(' Expression ',' Expression ')' | 'STRBEFORE' '(' Expression ',' Expression ')' | 'STRAFTER' '(' Expression ',' Expression ')' | 'YEAR' '(' Expression ')' | 'MONTH' '(' Expression ')' | 'DAY' '(' Expression ')' | 'HOURS' '(' Expression ')' | 'MINUTES' '(' Expression ')' | 'SECONDS' '(' Expression ')' | 'TIMEZONE' '(' Expression ')' | 'TZ' '(' Expression ')' | 'NOW' NIL | 'UUID' NIL | 'STRUUID' NIL | 'MD5' '(' Expression ')' | 'SHA1' '(' Expression ')' | 'SHA256' '(' Expression ')' | 'SHA384' '(' Expression ')' | 'SHA512' '(' Expression ')' | 'COALESCE' ExpressionList | 'IF' '(' Expression ',' Expression ',' Expression ')' | 'STRLANG' '(' Expression ',' Expression ')' | 'STRDT' '(' Expression ',' Expression ')' | 'sameTerm' '(' Expression ',' Expression ')' | 'isIRI' '(' Expression ')' | 'isURI' '(' Expression ')' | 'isBLANK' '(' Expression ')' | 'isLITERAL' '(' Expression ')' | 'isNUMERIC' '(' Expression ')' | RegexExpression | ExistsFunc | NotExistsFunc -/
  (.alt (.nt 126) (.alt (.seq (.t 83) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 84) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 85) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 86) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 87) (.seq (.t 8) (.seq (.nt 107) (.t 10)))) (.alt (.seq (.t 88) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 89) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 90) (.alt (.seq (.t 8) (.seq (.nt 109) (.t 10))) (.t 55))) (.alt (.seq (.t 91) (.t 55)) (.alt (.seq (.t 92) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 93) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 94) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 95) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 96) (.nt 71)) (.alt (.nt 122) (.alt (.seq (.t 97) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.nt 123) (.alt (.seq (.t 98) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 99) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 100) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 101) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 102) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 103) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 104) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 105) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 106) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 107) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 108) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 109) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 110) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 111) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 112) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 113) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 114) (.t 55)) (.alt (.seq (.t 115) (.t 55)) (.alt (.seq (.t 116) (.t 55)) (.alt (.seq (.t 117) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 118) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 119) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 120) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 121) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 122) (.nt 71)) (.alt (.seq (.t 123) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))))) (.alt (.seq (.t 124) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 125) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 126) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.t 10)))))) (.alt (.seq (.t 127) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 128) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 129) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 130) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.seq (.t 131) (.seq (.t 8) (.seq (.nt 109) (.t 10)))) (.alt (.nt 121) (.alt (.nt 124) (.nt 125))))))))))))))))))))))))))))))))))))))))))))))))))))))),
  /- [122] RegexExpression ::= 'REGEX' '(' Expression ',' Expression ( ',' Expression )? ')' -/
  (.seq (.t 132) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.seq (.opt (.seq (.t 60) (.nt 109))) (.t 10))))))),
  /- [123] SubstringExpression ::= 'SUBSTR' '(' Expression ',' Expression ( ',' Expression )? ')' -/
  (.seq (.t 133) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.seq (.opt (.seq (.t 60) (.nt 109))) (.t 10))))))),
  /- [124] StrReplaceExpression ::= 'REPLACE' '(' Expression ',' Expression ',' Expression ( ',' Expression )? ')' -/
  (.seq (.t 134) (.seq (.t 8) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.seq (.t 60) (.seq (.nt 109) (.seq (.opt (.seq (.t 60) (.nt 109))) (.t 10))))))))),
  /- [125] ExistsFunc ::= 'EXISTS' GroupGraphPattern -/
  (.seq (.t 135) (.nt 52)),
  /- [126] NotExistsFunc ::= 'NOT' 'EXISTS' GroupGraphPattern -/
  (.seq (.t 81) (.seq (.t 135) (.nt 52))),
  /- [127] Aggregate ::= 'COUNT' '(' 'DISTINCT'? ( '*' | Expression ) ')' | 'SUM' '(' 'DISTINCT'? Expression ')' | 'MIN' '(' 'DISTINCT'? Expression ')' | 'MAX' '(' 'DISTINCT'? Expression ')' | 'AVG' '(' 'DISTINCT'? Expression ')' | 'SAMPLE' '(' 'DISTINCT'? Expression ')' | 'GROUP_CONCAT' '(' 'DISTINCT'? Expression ( ';' 'SEPARATOR' '=' String )? ')' -/
  (.alt (.seq (.t 136) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.alt (.t 11) (.nt 109)) (.t 10))))) (.alt (.seq (.t 137) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.t 10))))) (.alt (.seq (.t 138) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.t 10))))) (.alt (.seq (.t 139) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.t 10))))) (.alt (.seq (.t 140) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.t 10))))) (.alt (.seq (.t 141) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.t 10))))) (.seq (.t 142) (.seq (.t 8) (.seq (.opt (.t 6)) (.seq (.nt 109) (.seq (.opt (.seq (.t 30) (.seq (.t 143) (.seq (.t 74) (.nt 134))))) (.t 10)))))))))))),
  /- [128] iriOrFunction ::= iri ArgList? -/
  (.seq (.nt 135) (.opt (.nt 70))),
  /- [129] RDFLiteral ::= String ( LANGTAG | ( '^^' iri ) )? -/
  (.seq (.nt 134) (.opt (.alt (.t 144) (.seq (.t 145) (.nt 135))))),
  /- [130] NumericLiteral ::= NumericLiteralUnsigned | NumericLiteralPositive | NumericLiteralNegative -/
  (.alt (.nt 130) (.alt (.nt 131) (.nt 132))),
  /- [131] NumericLiteralUnsigned ::= INTEGER | DECIMAL | DOUBLE -/
  (.alt (.t 27) (.alt (.t 146) (.t 147))),
  /- [132] NumericLiteralPositive ::= INTEGER_POSITIVE | DECIMAL_POSITIVE | DOUBLE_POSITIVE -/
  (.alt (.t 148) (.alt (.t 149) (.t 150))),
  /- [133] NumericLiteralNegative ::= INTEGER_NEGATIVE | DECIMAL_NEGATIVE | DOUBLE_NEGATIVE -/
  (.alt (.t 151) (.alt (.t 152) (.t 153))),
  /- [134] BooleanLiteral ::= 'true' | 'false' -/
  (.alt (.t 154) (.t 155)),
  /- [135] String ::= STRING_LITERAL1 | STRING_LITERAL2 | STRING_LITERAL_LONG1 | STRING_LITERAL_LONG2 -/
  (.alt (.t 156) (.alt (.t 157) (.alt (.t 158) (.t 159)))),
  /- [136] iri ::= IRIREF | PrefixedName -/
  (.alt (.t 2) (.nt 136)),
  /- [137] PrefixedName ::= PNAME_LN | PNAME_NS -/
  (.alt (.t 160) (.t 4)),
  /- [138] BlankNode ::= BLANK_NODE_LABEL | ANON -/
  (.alt (.t 161) (.t 162))
]

/-- Terminal names (index = terminal number; 0 is the end of input). -/
def terminalNames : List String := ["$", "BASE", "IRIREF", "PREFIX", "PNAME_NS", "SELECT", "DISTINCT", "REDUCED", "(", "AS", ")", "*", "CONSTRUCT", "WHERE", "{", "}", "DESCRIBE", "ASK", "FROM", "NAMED", "GROUP", "BY", "HAVING", "ORDER", "ASC", "DESC", "LIMIT", "INTEGER", "OFFSET", "VALUES", ";", "LOAD", "SILENT", "INTO", "CLEAR", "DROP", "CREATE", "ADD", "TO", "MOVE", "COPY", "INSERT DATA", "DELETE DATA", "DELETE WHERE", "WITH", "DELETE", "INSERT", "USING", "DEFAULT", "GRAPH", "ALL", ".", "OPTIONAL", "SERVICE", "BIND", "NIL", "UNDEF", "MINUS", "UNION", "FILTER", ",", "a", "|", "/", "^", "?", "+", "!", "[", "]", "VAR1", "VAR2", "||", "&&", "=", "!=", "<", ">", "<=", ">=", "IN", "NOT", "-", "STR", "LANG", "LANGMATCHES", "DATATYPE", "BOUND", "IRI", "URI", "BNODE", "RAND", "ABS", "CEIL", "FLOOR", "ROUND", "CONCAT", "STRLEN", "UCASE", "LCASE", "ENCODE_FOR_URI", "CONTAINS", "STRSTARTS", "STRENDS", "STRBEFORE", "STRAFTER", "YEAR", "MONTH", "DAY", "HOURS", "MINUTES", "SECONDS", "TIMEZONE", "TZ", "NOW", "UUID", "STRUUID", "MD5", "SHA1", "SHA256", "SHA384", "SHA512", "COALESCE", "IF", "STRLANG", "STRDT", "sameTerm", "isIRI", "isURI", "isBLANK", "isLITERAL", "isNUMERIC", "REGEX", "SUBSTR", "REPLACE", "EXISTS", "COUNT", "SUM", "MIN", "MAX", "AVG", "SAMPLE", "GROUP_CONCAT", "SEPARATOR", "LANGTAG", "^^", "DECIMAL", "DOUBLE", "INTEGER_POSITIVE", "DECIMAL_POSITIVE", "DOUBLE_POSITIVE", "INTEGER_NEGATIVE", "DECIMAL_NEGATIVE", "DOUBLE_NEGATIVE", "true", "false", "STRING_LITERAL1", "STRING_LITERAL2", "STRING_LITERAL_LONG1", "STRING_LITERAL_LONG2", "PNAME_LN", "BLANK_NODE_LABEL", "ANON"]

/-- Nonterminal names (index = nonterminal number = rule number - 1). -/
def nonterminalNames : List String := ["QueryUnit", "Query", "UpdateUnit", "Prologue", "BaseDecl", "PrefixDecl", "SelectQuery", "SubSelect", "SelectClause", "ConstructQuery", "DescribeQuery", "AskQuery", "DatasetClause", "DefaultGraphClause", "NamedGraphClause", "SourceSelector", "WhereClause", "SolutionModifier", "GroupClause", "GroupCondition", "HavingClause", "HavingCondition", "OrderClause", "OrderCondition", "LimitOffsetClauses", "LimitClause", "OffsetClause", "ValuesClause", "Update", "Update1", "Load", "Clear", "Drop", "Create", "Add", "Move", "Copy", "InsertData", "DeleteData", "DeleteWhere", "Modify", "DeleteClause", "InsertClause", "UsingClause", "GraphOrDefault", "GraphRef", "GraphRefAll", "QuadPattern", "QuadData", "Quads", "QuadsNotTriples", "TriplesTemplate", "GroupGraphPattern", "GroupGraphPatternSub", "TriplesBlock", "GraphPatternNotTriples", "OptionalGraphPattern", "GraphGraphPattern", "ServiceGraphPattern", "Bind", "InlineData", "DataBlock", "InlineDataOneVar", "InlineDataFull", "DataBlockValue", "MinusGraphPattern", "GroupOrUnionGraphPattern", "Filter", "Constraint", "FunctionCall", "ArgList", "ExpressionList", "ConstructTemplate", "ConstructTriples", "TriplesSameSubject", "PropertyList", "PropertyListNotEmpty", "Verb", "ObjectList", "Object", "TriplesSameSubjectPath", "PropertyListPath", "PropertyListPathNotEmpty", "VerbPath", "VerbSimple", "ObjectListPath", "ObjectPath", "Path", "PathAlternative", "PathSequence", "PathElt", "PathEltOrInverse", "PathMod", "PathPrimary", "PathNegatedPropertySet", "PathOneInPropertySet", "Integer", "TriplesNode", "BlankNodePropertyList", "TriplesNodePath", "BlankNodePropertyListPath", "Collection", "CollectionPath", "GraphNode", "GraphNodePath", "VarOrTerm", "VarOrIri", "Var", "GraphTerm", "Expression", "ConditionalOrExpression", "ConditionalAndExpression", "ValueLogical", "RelationalExpression", "NumericExpression", "AdditiveExpression", "MultiplicativeExpression", "UnaryExpression", "PrimaryExpression", "BrackettedExpression", "BuiltInCall", "RegexExpression", "SubstringExpression", "StrReplaceExpression", "ExistsFunc", "NotExistsFunc", "Aggregate", "iriOrFunction", "RDFLiteral", "NumericLiteral", "NumericLiteralUnsigned", "NumericLiteralPositive", "NumericLiteralNegative", "BooleanLiteral", "String", "iri", "PrefixedName", "BlankNode"]

/-! ## Nullable, FIRST, FOLLOW -/

/-- The bit mask of terminal `n`. -/
def bit (n : Nat) : Nat := 2 ^ n

/-- Disjointness of two terminal sets. -/
def disj (a b : Nat) : Bool := a &&& b == 0

/-- Nullable and FIRST of a nonterminal. -/
structure Info where
  nul : Bool
  fst : Nat
  deriving DecidableEq, Repr

def look (tb : List Info) (n : Nat) : Info := tb.getD n ⟨false, 0⟩

def nulE (tb : List Info) : E → Bool
  | .eps => true
  | .t _ => false
  | .nt n => (look tb n).nul
  | .seq a b => nulE tb a && nulE tb b
  | .alt a b => nulE tb a || nulE tb b
  | .opt _ => true
  | .star _ => true
  | .plus a => nulE tb a

def fstE (tb : List Info) : E → Nat
  | .eps => 0
  | .t n => bit n
  | .nt n => (look tb n).fst
  | .seq a b => fstE tb a ||| (if nulE tb a then fstE tb b else 0)
  | .alt a b => fstE tb a ||| fstE tb b
  | .opt a => fstE tb a
  | .star a => fstE tb a
  | .plus a => fstE tb a

/-- Least fixpoint of nullable/FIRST, from all-false/empty. -/
def infoFix (g : List E) : Nat → List Info → Option (List Info)
  | 0, _ => none
  | k + 1, tb =>
    let tb' := g.map fun e => (⟨nulE tb e, fstE tb e⟩ : Info)
    if tb' == tb then some tb else infoFix g k tb'

/-- What follows each nonterminal occurrence in `e`, given that `F` may follow `e`. -/
def walk (tb : List Info) : E → Nat → List (Nat × Nat)
  | .eps, _ => []
  | .t _, _ => []
  | .nt n, F => [(n, F)]
  | .seq a b, F => walk tb a (fstE tb b ||| (if nulE tb b then F else 0)) ++ walk tb b F
  | .alt a b, F => walk tb a F ++ walk tb b F
  | .opt a, F => walk tb a F
  | .star a, F => walk tb a (fstE tb a ||| F)
  | .plus a, F => walk tb a (fstE tb a ||| F)

/-- One FOLLOW step: add every contribution of every rule. -/
def followStep (g : List E) (tb : List Info) (fo : List Nat) : List Nat :=
  let contribs := (g.zip fo).flatMap fun (e, f) => walk tb e f
  contribs.foldl (fun acc (n, s) => acc.modify n (· ||| s)) fo

/-- Least fixpoint of FOLLOW. -/
def followFix (g : List E) (tb : List Info) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | k + 1, fo =>
    let fo' := followStep g tb fo
    if fo' == fo then some fo else followFix g tb k fo'

/-- Start symbols QueryUnit ([1], nonterminal 0) and UpdateUnit ([3], nonterminal 2) are
followed by the end of input. -/
def followInit (g : List E) : List Nat :=
  (List.range g.length).map fun i => if i == 0 || i == 2 then bit 0 else 0

/-! ## The LL(1) conditions -/

/-- Kinds of conflict: 0 alternatives, 1 optional, 2 repetition. -/
def checkE (tb : List Info) (rule : Nat) : E → Nat → List (Nat × Nat)
  | .seq a b, F => checkE tb rule a (fstE tb b ||| (if nulE tb b then F else 0)) ++ checkE tb rule b F
  | .alt a b, F =>
    let la (x : E) : Nat := fstE tb x ||| (if nulE tb x then F else 0)
    (if disj (la a) (la b) then [] else [(rule, 0)]) ++ checkE tb rule a F ++ checkE tb rule b F
  | .opt a, F =>
    (if !nulE tb a && disj (fstE tb a) F then [] else [(rule, 1)]) ++ checkE tb rule a F
  | .star a, F =>
    (if !nulE tb a && disj (fstE tb a) F then [] else [(rule, 2)]) ++
      checkE tb rule a (fstE tb a ||| F)
  | .plus a, F =>
    (if !nulE tb a && disj (fstE tb a) F then [] else [(rule, 2)]) ++
      checkE tb rule a (fstE tb a ||| F)
  | _, _ => []

/-- The LL(1) conflicts of every rule, given nullable/FIRST and FOLLOW tables. -/
def checkAll (g : List E) (tb : List Info) (fo : List Nat) : List (Nat × Nat) :=
  (g.zip ((List.range g.length).zip fo)).flatMap fun (e, (i, f)) => checkE tb i e f

/-- The initial nullable/FIRST table (all false / empty). -/
def infoInit (g : List E) : List Info := g.map fun _ => ⟨false, 0⟩

/-- All LL(1) conflicts of a grammar, as (nonterminal, kind); `none` if a fixpoint did not
converge within the fuel (300 iterations, far more than the 138 nonterminals need). -/
def conflicts (g : List E) : Option (List (Nat × Nat)) := do
  let tb ← infoFix g 300 (infoInit g)
  let fo ← followFix g tb 300 (followInit g)
  return checkAll g tb fo

/-- errata-query-3: rule [83] with `ObjectListPath` in place of the second `ObjectList`. -/
def grammarErrata : List E :=
  grammar.modify 82 fun _ =>
    .seq (.alt (.nt 83) (.nt 84)) (.seq (.nt 85)
      (.star (.seq (.t 30) (.opt (.seq (.alt (.nt 83) (.nt 84)) (.nt 85))))))

/-! ## Checks -/

/-- Sanity checks of the checker on two small grammars that are not LL(1): a choice whose
alternatives both start with terminal 1, and an optional terminal 1 followed by terminal 1. -/
example : conflicts [.alt (.t 1) (.seq (.t 1) (.t 2))] = some [(0, 0)] := by decide +kernel
example : conflicts [.seq (.opt (.t 1)) (.t 1)] = some [(0, 1)] := by decide +kernel
/-- A nullable body of a repetition is a conflict (and so is the inner optional, which can
be followed by its own first terminal). -/
example : conflicts [.star (.opt (.t 1))] = some [(0, 2), (0, 1)] := by decide +kernel

/-! ## 19.8 note 4 on the SPARQL grammar

Kernel evaluation of the fixpoint iterations of `conflicts grammar` from the empty tables
exhausts memory, so the check is split. `infoTable` and `followTable` below are tables
(generated by evaluating `infoFix` and `followFix`; that they are the results of those
iterations is not kernel-checked) of which the following IS kernel-checked:

* `infoTable` is a fixpoint of the nullable/FIRST step on `grammar`;
* `followTable` is a fixpoint of the FOLLOW step (with `infoTable`) and contains the end of
  input for QueryUnit and UpdateUnit;
* `checkAll grammar infoTable followTable = []`: no LL(1) conflict.

Why this establishes note 4 (argument, not a Lean proof): the true nullable/FIRST/FOLLOW
sets are the least fixpoints, hence contained in any fixpoint (Knaster-Tarski; both steps
are monotone), and every condition of `checkE` (disjointness, non-nullability) is preserved
when the sets shrink. So no conflict with these tables implies no conflict with the true
sets. -/

def infoTable : List Info := [
  ⟨false, 200746⟩,
  ⟨false, 200746⟩,
  ⟨true, 140447578062858⟩,
  ⟨true, 10⟩,
  ⟨false, 2⟩,
  ⟨false, 8⟩,
  ⟨false, 32⟩,
  ⟨false, 32⟩,
  ⟨false, 32⟩,
  ⟨false, 4096⟩,
  ⟨false, 65536⟩,
  ⟨false, 131072⟩,
  ⟨false, 262144⟩,
  ⟨false, 1461501637330902918203684832716283019655932542996⟩,
  ⟨false, 524288⟩,
  ⟨false, 1461501637330902918203684832716283019655932542996⟩,
  ⟨false, 24576⟩,
  ⟨true, 349175808⟩,
  ⟨false, 1048576⟩,
  ⟨false, 1461512787703502183515248350562276518213871206676⟩,
  ⟨false, 4194304⟩,
  ⟨false, 1461512787703502183515248347020501656061637296404⟩,
  ⟨false, 8388608⟩,
  ⟨false, 1461512787703502183515248350562276518213921538324⟩,
  ⟨false, 335544320⟩,
  ⟨false, 67108864⟩,
  ⟨false, 268435456⟩,
  ⟨true, 536870912⟩,
  ⟨true, 140447578062858⟩,
  ⟨false, 140447578062848⟩,
  ⟨false, 2147483648⟩,
  ⟨false, 17179869184⟩,
  ⟨false, 34359738368⟩,
  ⟨false, 68719476736⟩,
  ⟨false, 137438953472⟩,
  ⟨false, 549755813888⟩,
  ⟨false, 1099511627776⟩,
  ⟨false, 2199023255552⟩,
  ⟨false, 4398046511104⟩,
  ⟨false, 8796093022208⟩,
  ⟨false, 123145302310912⟩,
  ⟨false, 35184372088832⟩,
  ⟨false, 70368744177664⟩,
  ⟨false, 140737488355328⟩,
  ⟨false, 1461501637330902918203684832716283864080862674964⟩,
  ⟨false, 562949953421312⟩,
  ⟨false, 1970324837498880⟩,
  ⟨false, 16384⟩,
  ⟨false, 16384⟩,
  ⟨true, 11691923895666429223136912522694132922880129761556⟩,
  ⟨false, 562949953421312⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 16384⟩,
  ⟨true, 11691923895666429223136912522694885024018437521684⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 752664088261181440⟩,
  ⟨false, 4503599627370496⟩,
  ⟨false, 562949953421312⟩,
  ⟨false, 9007199254740992⟩,
  ⟨false, 18014398509481984⟩,
  ⟨false, 536870912⟩,
  ⟨false, 3541810890949252874496⟩,
  ⟨false, 3541774862152233910272⟩,
  ⟨false, 36028797018964224⟩,
  ⟨false, 2922914071681011713914803522559547503460013309972⟩,
  ⟨false, 144115188075855872⟩,
  ⟨false, 16384⟩,
  ⟨false, 576460752303423488⟩,
  ⟨false, 1461512787703502183515248347020501656061637296404⟩,
  ⟨false, 1461501637330902918203684832716283019655932542996⟩,
  ⟨false, 36028797018964224⟩,
  ⟨false, 36028797018964224⟩,
  ⟨false, 16384⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨true, 1461501637330902918203684836260363724817380147220⟩,
  ⟨false, 1461501637330902918203684836260363724817380147220⟩,
  ⟨false, 1461501637330902918203684836260363724817380147220⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨true, 1461501637330902918203684836426384421480766112020⟩,
  ⟨false, 1461501637330902918203684836426384421480766112020⟩,
  ⟨false, 1461501637330902918203684832884609559328532201748⟩,
  ⟨false, 3541774862152233910272⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 1461501637330902918203684832884609559328532201748⟩,
  ⟨false, 1461501637330902918203684832884609559328532201748⟩,
  ⟨false, 1461501637330902918203684832884609559328532201748⟩,
  ⟨false, 1461501637330902918203684832866162815254822650132⟩,
  ⟨false, 1461501637330902918203684832884609559328532201748⟩,
  ⟨false, 110680464442257311744⟩,
  ⟨false, 1461501637330902918203684832866162815254822650132⟩,
  ⟨false, 1461501637330902918203684832737035606738855788820⟩,
  ⟨false, 1461501637330902918203684832737035606738855788564⟩,
  ⟨false, 134217728⟩,
  ⟨false, 295147905179352826112⟩,
  ⟨false, 295147905179352825856⟩,
  ⟨false, 295147905179352826112⟩,
  ⟨false, 295147905179352825856⟩,
  ⟨false, 256⟩,
  ⟨false, 256⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522694132359930176340244⟩,
  ⟨false, 11691923895666429223136912522398984454750823514132⟩,
  ⟨false, 1461501637330902918203684836258057881808166453268⟩,
  ⟨false, 3541774862152233910272⟩,
  ⟨false, 11691923895666429223136912518857209592598589603860⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226371876330108331825127489812⟩,
  ⟨false, 2922925222053610979226367040405468944423914045716⟩,
  ⟨false, 256⟩,
  ⟨false, 11150372599265311563514304218636405704753152⟩,
  ⟨false, 5444517870735015415413993718908291383296⟩,
  ⟨false, 10889035741470030830827987437816582766592⟩,
  ⟨false, 21778071482940061661655974875633165533184⟩,
  ⟨false, 43556142965880123323311949751266331066368⟩,
  ⟨false, 2417851639229258349412352⟩,
  ⟨false, 11063260313333551324121235236821648090857472⟩,
  ⟨false, 1461501637330902918203684832716283019655932542996⟩,
  ⟨false, 1370157784997721485815954530671515330927436759040⟩,
  ⟨false, 22746760102501235604366432638101328736234242048⟩,
  ⟨false, 267608942382367477698428619271780338205982720⟩,
  ⟨false, 2497683462235429791852000446536616488669806592⟩,
  ⟨false, 19981467697883438334816003572292931909358452736⟩,
  ⟨false, 68507889249886074290797726533575766546371837952⟩,
  ⟨false, 1370157784997721485815954530671515330927436759040⟩,
  ⟨false, 1461501637330902918203684832716283019655932542996⟩,
  ⟨false, 1461501637330902918203684832716283019655932542992⟩,
  ⟨false, 8769009823985417509222108996297698117935595257856⟩]

def followTable : List Nat := [
  1,
  1,
  1,
  140447578263585,
  140447578263595,
  140447578263595,
  536870913,
  32768,
  286720,
  536870913,
  536870913,
  536870913,
  886333441,
  886333441,
  886333441,
  886333441,
  886079489,
  536903681,
  885030913,
  1461512787703502183515248350562276518214756237589,
  880836609,
  1461512787703502183515248347020501656062518133013,
  872448001,
  1461512787703502183515248350562276518214793986325,
  536903681,
  805339137,
  604012545,
  32769,
  1,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  211106232541184,
  140737488363520,
  140737488363520,
  275951648769,
  1073741825,
  1073741825,
  211107306283009,
  1073741825,
  32768,
  11691923895666429223136912522694135174679943479572,
  562949953454080,
  11691935046039028488448483285916108617343283810069,
  32768,
  752664088261214208,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239701,
  11691923895666429223136912522694887275818251239701,
  11691923895666429223136912522694887275818251239701,
  2922914071681011713914803522559547503460013343764,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691935046039028488448476036999105912224350257429,
  11691935046039028488448476036999105912224354451733,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  286720,
  32768,
  2814749767139328,
  2814749767139328,
  590298625108472791040,
  11691923895666429223136912522694132359930176340244,
  591050726247854292992,
  592203647752461139968,
  754915888074899456,
  754915888074899456,
  591050726246780551168,
  11691923895666429223136912522694132359930176340244,
  11691923895666429223136912522694132359930176340244,
  591050726247854292992,
  592203647752461139968,
  11691923895666429223136912522694132359930176341268,
  11691923895666429223136912522694132359930176341268,
  11691923895666429223136912522698744045948603729172,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522818647882427715816724,
  11691923895666429223136912522818647882427715816724,
  11691923895666429223136912522818647882427715816724,
  0,
  11691923895666429223136912523288641850691851175188,
  11691923895666429223136912523288641850691851175188,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523288641850691851175188,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523286336007682637481236,
  11691923895666429223136912523286336007682637481236,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912522694132359931062673685,
  11691935046039028488448483286674442736998437678869,
  11691923895666429223136912523454662547355237139732,
  1152921505680590336,
  1152921505680590336,
  4723519404375325804032,
  14168252370114616231424,
  14168252370114616231424,
  4830982064897152734201344,
  4830982064897152734201344,
  22479151160118868126677670777959880362299491840,
  22479151160118868126677670787183252399154269696,
  22479151160118868126677670787183252399154269696,
  11691935046039028488448483285915820386967126855445,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  22479151160118868126677670787183252399154269696,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691990797902024815006346797376753332529238429460,
  11691923895666429223136922190263440808184988888853,
  11691923895666429223136922190263440808184988888853,
  11691923895666429223136912523454662547355237139732]

def followTableErrata : List Nat := [
  1,
  1,
  1,
  140447578263585,
  140447578263595,
  140447578263595,
  536870913,
  32768,
  286720,
  536870913,
  536870913,
  536870913,
  886333441,
  886333441,
  886333441,
  886333441,
  886079489,
  536903681,
  885030913,
  1461512787703502183515248350562276518214756237589,
  880836609,
  1461512787703502183515248347020501656062518133013,
  872448001,
  1461512787703502183515248350562276518214793986325,
  536903681,
  805339137,
  604012545,
  32769,
  1,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  1073741825,
  211106232541184,
  140737488363520,
  140737488363520,
  275951648769,
  1073741825,
  1073741825,
  211107306283009,
  1073741825,
  32768,
  11691923895666429223136912522694135174679943479572,
  562949953454080,
  11691935046039028488448483285916108617343283810069,
  32768,
  752664088261214208,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239701,
  11691923895666429223136912522694887275818251239701,
  11691923895666429223136912522694887275818251239701,
  2922914071681011713914803522559547503460013343764,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691923895666429223136912522694887275818251239700,
  11691935046039028488448476036999105912224350257429,
  11691935046039028488448476036999105912224354451733,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  286720,
  32768,
  2814749767139328,
  2814749767139328,
  590298625108472791040,
  11691923895666429223136912522694132359930176340244,
  590298625109546532864,
  591451546614153379840,
  754915888074899456,
  754915888074899456,
  591050726246780551168,
  11691923895666429223136912522694132359930176340244,
  11691923895666429223136912522694132359930176340244,
  591050726247854292992,
  592203647752461139968,
  11691923895666429223136912522694132359930176341268,
  11691923895666429223136912522694132359930176341268,
  11691923895666429223136912522698744045948603729172,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522707967417985458504980,
  11691923895666429223136912522818647882427715816724,
  11691923895666429223136912522818647882427715816724,
  11691923895666429223136912522818647882427715816724,
  0,
  11691923895666429223136912523287889749553543415060,
  11691923895666429223136912523287889749553543415060,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523287889749553543415060,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912523285583906544329721108,
  11691923895666429223136912523286336007682637481236,
  11691923895666429223136912523454662547355237139732,
  11691923895666429223136912522694132359931062673685,
  11691935046039028488448483286674442736998437678869,
  11691923895666429223136912523454662547355237139732,
  1152921505680590336,
  1152921505680590336,
  4723519404375325804032,
  14168252370114616231424,
  14168252370114616231424,
  4830982064897152734201344,
  4830982064897152734201344,
  22479151160118868126677670777959880362299491840,
  22479151160118868126677670787183252399154269696,
  22479151160118868126677670787183252399154269696,
  11691935046039028488448483285915820386967126855445,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  11691935046039028488448483285915820386967131049749,
  22479151160118868126677670787183252399154269696,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691923895666429223136922190221935387444720488212,
  11691990797902024815006346797376753332529238429460,
  11691923895666429223136922190263440808184988888853,
  11691923895666429223136922190263440808184988888853,
  11691923895666429223136912523454662547355237139732]

/-- `infoTable` is a fixpoint of the nullable/FIRST step. -/
theorem infoTable_fixpoint :
    grammar.map (fun e => (⟨nulE infoTable e, fstE infoTable e⟩ : Info)) = infoTable := by
  decide +kernel

/-- Nullable nonterminals include [4] Prologue, [18] SolutionModifier, [28] ValuesClause,
[29] Update and [76] PropertyList; [2] Query and [53] GroupGraphPattern are not nullable. -/
example : [3, 17, 27, 28, 75, 1, 52].map (fun n => (look infoTable n).nul) =
    [true, true, true, true, true, false, false] := by decide +kernel

/-- `followTable` is a fixpoint of the FOLLOW step and has the end of input (bit 0) after
QueryUnit and UpdateUnit. -/
theorem followTable_fixpoint :
    followStep grammar infoTable followTable = followTable ∧
    followTable.getD 0 0 % 2 = 1 ∧ followTable.getD 2 0 % 2 = 1 := by decide +kernel

/-- 19.8 note 4, grammar as printed in the Recommendation (rule [83] with `ObjectList`): no
LL(1) conflict at any decision point. -/
theorem grammar_LL1 : checkAll grammar infoTable followTable = [] := by decide +kernel

/-- errata-query-3 (rule [83] with `ObjectListPath`): nullable/FIRST are unchanged, FOLLOW
is `followTableErrata`; no LL(1) conflict either. -/
theorem grammarErrata_fixpoints :
    grammarErrata.map (fun e => (⟨nulE infoTable e, fstE infoTable e⟩ : Info)) = infoTable ∧
    followStep grammarErrata infoTable followTableErrata = followTableErrata ∧
    followTableErrata.getD 0 0 % 2 = 1 ∧ followTableErrata.getD 2 0 % 2 = 1 := by
  decide +kernel

theorem grammarErrata_LL1 : checkAll grammarErrata infoTable followTableErrata = [] := by
  decide +kernel

/-- The role of note 7 in note 4: if 'DELETE WHERE' ([40]) were the two terminals 'DELETE'
'WHERE', the choice of [30] Update1 between DeleteWhere and Modify (whose DeleteClause also
starts with 'DELETE') would be a conflict. Checked on the look-ahead sets: FIRST of
'DELETE' 'WHERE' QuadPattern and FIRST of [41] Modify (nonterminal 40) meet. -/
example : disj (fstE infoTable (.seq (.t 45) (.seq (.t 13) (.nt 47))))
    (look infoTable 40).fst = false := by decide +kernel
/-- With the single terminal 'DELETE WHERE' they do not. -/
example : disj (look infoTable 39).fst (look infoTable 40).fst = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.LL1
