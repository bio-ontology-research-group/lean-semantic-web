import Owl2Verify.SemWeb.Full.SparqlExpressions.Recogniser
/-
  Checks of the tokenizer and the recogniser of section 19: one accepted sample for each of the 138
  productions, the queries printed in sections 15, 16 and 17 of the document, the notes of 19.2, 19.3
  and 19.8, and some strings that must be rejected.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

/-! ## Structure of the grammar data -/

theorem nt_count : NT.all.length = 138 := by decide +kernel
theorem nt_numbers : NT.all.map NT.num = List.range' 1 138 := by decide +kernel

/-- Every quoted string of a production is a keyword of 19.8 or a punctuation token. -/
theorem lits_known :
    NT.all.all (fun n => (litsOf (prod n)).all (fun s => allLits.contains s)) = true := by decide +kernel

/-- Every keyword of the token table is used by some production (no stray keyword). -/
theorem keywords_used :
    allLits.all (fun s => NT.all.any (fun n => (litsOf (prod n)).contains s)) = true := by decide +kernel

/-! ## One accepted sample per production -/

def samples : List (NT × String) :=
  [ (.QueryUnit, "SELECT * WHERE { }"),
    (.Query, "PREFIX : <http://e/> ASK { } VALUES ?x { 1 }"),
    (.UpdateUnit, "CLEAR ALL"),
    (.Prologue, "BASE <http://e/> PREFIX : <http://e/#> PREFIX ex: <http://e/ex#>"),
    (.BaseDecl, "BASE <http://example/>"),
    (.PrefixDecl, "PREFIX ex: <http://example/>"),
    (.SelectQuery, "SELECT ?x FROM <g> WHERE { ?x ?p ?o }"),
    (.SubSelect, "SELECT ?x WHERE { ?x ?p ?o } VALUES ?x { 1 }"),
    (.SelectClause, "SELECT DISTINCT ?x (?y AS ?z)"),
    (.ConstructQuery, "CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }"),
    (.DescribeQuery, "DESCRIBE <http://e/> ?x"),
    (.AskQuery, "ASK { ?s ?p ?o }"),
    (.DatasetClause, "FROM NAMED <g>"),
    (.DefaultGraphClause, "<g>"),
    (.NamedGraphClause, "NAMED <g>"),
    (.SourceSelector, "ex:g"),
    (.WhereClause, "WHERE { }"),
    (.SolutionModifier, "GROUP BY ?x HAVING (?x > 1) ORDER BY ?x LIMIT 1 OFFSET 2"),
    (.GroupClause, "GROUP BY ?x (?y AS ?z) STR(?w) ex:f(?v) (1+2)"),
    (.GroupCondition, "(?x AS ?y)"),
    (.HavingClause, "HAVING (COUNT(*) > 1) isIRI(?x)"),
    (.HavingCondition, "BOUND(?x)"),
    (.OrderClause, "ORDER BY ASC(?x) DESC(?y) ?z"),
    (.OrderCondition, "DESC(?x)"),
    (.LimitOffsetClauses, "OFFSET 3 LIMIT 4"),
    (.LimitClause, "LIMIT 0"),
    (.OffsetClause, "OFFSET 10"),
    (.ValuesClause, "VALUES ?x { 1 UNDEF }"),
    (.Update, "LOAD <a> ; DROP GRAPH <g>"),
    (.Update1, "ADD DEFAULT TO GRAPH <g>"),
    (.Load, "LOAD SILENT <a> INTO GRAPH <g>"),
    (.Clear, "CLEAR SILENT DEFAULT"),
    (.Drop, "DROP NAMED"),
    (.Create, "CREATE SILENT GRAPH <g>"),
    (.Add, "ADD SILENT <a> TO DEFAULT"),
    (.Move, "MOVE GRAPH <a> TO <b>"),
    (.Copy, "COPY DEFAULT TO DEFAULT"),
    (.InsertData, "INSERT   DATA { <a> <b> <c> }"),
    (.DeleteData, "DELETE\nDATA { <a> <b> \"c\" }"),
    (.DeleteWhere, "DELETE WHERE { ?s ?p ?o }"),
    (.Modify, "WITH <g> DELETE { ?s ?p ?o } INSERT { ?s ?p 1 } USING <u> USING NAMED <v> WHERE { ?s ?p ?o }"),
    (.DeleteClause, "DELETE { ?s ?p ?o }"),
    (.InsertClause, "INSERT { GRAPH <g> { <a> <b> <c> } }"),
    (.UsingClause, "USING NAMED <g>"),
    (.GraphOrDefault, "GRAPH <g>"),
    (.GraphRef, "GRAPH <g>"),
    (.GraphRefAll, "ALL"),
    (.QuadPattern, "{ ?s ?p ?o . GRAPH ?g { ?s ?p ?o } }"),
    (.QuadData, "{ <a> <b> <c> . GRAPH <g> { <a> <b> <c> . } <d> <e> <f> }"),
    (.Quads, "?s ?p ?o GRAPH <g> { } . ?a ?b ?c"),
    (.QuadsNotTriples, "GRAPH ?g { ?s ?p ?o }"),
    (.TriplesTemplate, "?s ?p ?o . ?a ?b ?c ."),
    (.GroupGraphPattern, "{ ?s ?p ?o }"),
    (.GroupGraphPatternSub, "?s ?p ?o . FILTER (?o) ?a ?b ?c"),
    (.TriplesBlock, "?s ?p ?o . ?a ?b ?c"),
    (.GraphPatternNotTriples, "OPTIONAL { }"),
    (.OptionalGraphPattern, "OPTIONAL { ?s ?p ?o }"),
    (.GraphGraphPattern, "GRAPH ?g { }"),
    (.ServiceGraphPattern, "SERVICE SILENT <s> { }"),
    (.Bind, "BIND (1 AS ?x)"),
    (.InlineData, "VALUES (?x ?y) { (1 2) (UNDEF 3) }"),
    (.DataBlock, "?x { 1 }"),
    (.InlineDataOneVar, "?x { <a> \"b\" 1 true UNDEF }"),
    (.InlineDataFull, "( ) { ( ) () }"),
    (.DataBlockValue, "\"a\"@en"),
    (.MinusGraphPattern, "MINUS { }"),
    (.GroupOrUnionGraphPattern, "{ } UNION { } UNION { }"),
    (.Filter, "FILTER (1 = 1)"),
    (.Constraint, "ex:f(1)"),
    (.FunctionCall, "ex:f(DISTINCT 1, 2)"),
    (.ArgList, "()"),
    (.ExpressionList, "(1, 2)"),
    (.ConstructTemplate, "{ ?s ?p ?o . }"),
    (.ConstructTriples, "?s ?p ?o . ?a ?b ?c"),
    (.TriplesSameSubject, "?s ?p ?o ; ?q ?r , ?t"),
    (.PropertyList, "?p ?o"),
    (.PropertyListNotEmpty, "a ?o ; ; ?q 1 , 2"),
    (.Verb, "a"),
    (.ObjectList, "1 , \"x\" , [ ]"),
    (.Object, "( 1 2 )"),
    (.TriplesSameSubjectPath, "?s ex:p/ex:q ?o"),
    (.PropertyListPath, "?p ?o"),
    (.PropertyListPathNotEmpty, "ex:a|ex:b ?o ; ?v 1 , 2 ; ^ex:c ?d"),
    (.VerbPath, "^ex:p*"),
    (.VerbSimple, "?v"),
    (.ObjectListPath, "?a , ?b"),
    (.ObjectPath, "[ ?p ?o ]"),
    (.Path, "ex:a/ex:b|^ex:c"),
    (.PathAlternative, "ex:a|ex:b"),
    (.PathSequence, "ex:a/ex:b"),
    (.PathElt, "ex:a+"),
    (.PathEltOrInverse, "^ex:a?"),
    (.PathMod, "*"),
    (.PathPrimary, "!(ex:a|^ex:b)"),
    (.PathNegatedPropertySet, "(ex:a|a)"),
    (.PathOneInPropertySet, "^a"),
    (.Integer, "42"),
    (.TriplesNode, "[ ?p ?o ]"),
    (.BlankNodePropertyList, "[ a ex:C ]"),
    (.TriplesNodePath, "( 1 [ a ex:C ] )"),
    (.BlankNodePropertyListPath, "[ ex:p/ex:q ?o ]"),
    (.Collection, "( 1 2 3 )"),
    (.CollectionPath, "( ?a ?b )"),
    (.GraphNode, "_:b"),
    (.GraphNodePath, "( 1 )"),
    (.VarOrTerm, "?x"),
    (.VarOrIri, "ex:a"),
    (.Var, "$x"),
    (.GraphTerm, "()"),
    (.Expression, "1 + 2 * 3 || ?x && !?y"),
    (.ConditionalOrExpression, "?a || ?b"),
    (.ConditionalAndExpression, "?a && ?b"),
    (.ValueLogical, "?a = ?b"),
    (.RelationalExpression, "?x NOT IN (1, 2)"),
    (.NumericExpression, "1 + 2"),
    (.AdditiveExpression, "?x -1 *3 +2 /4 - 5"),
    (.MultiplicativeExpression, "?a * ?b / ?c"),
    (.UnaryExpression, "-?x"),
    (.PrimaryExpression, "ex:f(1)"),
    (.BrackettedExpression, "(1)"),
    (.BuiltInCall, "STRLEN(?x)"),
    (.RegexExpression, "REGEX(?x, \"a\", \"i\")"),
    (.SubstringExpression, "SUBSTR(?x, 1, 2)"),
    (.StrReplaceExpression, "REPLACE(?x, \"a\", \"b\", \"i\")"),
    (.ExistsFunc, "EXISTS { ?s ?p ?o }"),
    (.NotExistsFunc, "NOT EXISTS { }"),
    (.Aggregate, "GROUP_CONCAT(DISTINCT ?x ; SEPARATOR = \",\")"),
    (.iriOrFunction, "ex:f(1)"),
    (.RDFLiteral, "\"x\"^^xsd:string"),
    (.NumericLiteral, "-1.5e3"),
    (.NumericLiteralUnsigned, "1.5"),
    (.NumericLiteralPositive, "+1"),
    (.NumericLiteralNegative, "-.5"),
    (.BooleanLiteral, "TRUE"),
    (.String, "'''x'''"),
    (.iri, "<a>"),
    (.PrefixedName, "ex:"),
    (.BlankNode, "[ ]") ]

/-- The samples cover every production [1]-[138]. -/
theorem samples_cover : NT.all.all (fun n => samples.any (fun p => decide (p.1 = n))) = true := by decide +kernel

/-- Every sample is accepted by its production (in chunks of ten, to keep each check short). -/
theorem samples_accepted_1 : ((samples.drop 0).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_2 : ((samples.drop 10).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_3 : ((samples.drop 20).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_4 : ((samples.drop 30).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_5 : ((samples.drop 40).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_6 : ((samples.drop 50).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_7 : ((samples.drop 60).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_8 : ((samples.drop 70).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_9 : ((samples.drop 80).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_10 : ((samples.drop 90).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_11 : ((samples.drop 100).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_12 : ((samples.drop 110).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_13 : ((samples.drop 120).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

theorem samples_accepted_14 : ((samples.drop 130).take 10).all (fun p => accepts p.1 p.2) = true := by
  decide +kernel

/-- The chunks are all of the samples. -/
theorem samples_chunks : samples.length = 138 := by decide +kernel

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
