import Owl2Verify.SemWeb.Full.SparqlExpressions.Recogniser
/-
  Checks of the tokenizer and the recogniser against the queries printed in sections 15, 16 and 17
  of the document, and against the rules of 19.2, 19.3, 19.4 and the notes of 19.8.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

/-! ## Queries of the document (sections 15, 16, 17) -/

def docQueries : List String :=
  [ -- 15.1
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE { ?x foaf:name ?name }\nORDER BY ?name",
    "PREFIX     :    <http://example.org/ns#>\nPREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE { ?x foaf:name ?name ; :empId ?emp }\nORDER BY DESC(?emp)",
    "PREFIX     :    <http://example.org/ns#>\nPREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE { ?x foaf:name ?name ; :empId ?emp }\nORDER BY ?name DESC(?emp)",
    -- 15.2 to 15.5
    "PREFIX foaf:       <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE\n { ?x foaf:name ?name }",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT DISTINCT ?name WHERE { ?x foaf:name ?name }",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT REDUCED ?name WHERE { ?x foaf:name ?name }",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT  ?name\nWHERE   { ?x foaf:name ?name }\nORDER BY ?name\nLIMIT   5\nOFFSET  10",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE { ?x foaf:name ?name }\nLIMIT 20",
    -- 16.1
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nSELECT ?nameX ?nameY ?nickY\nWHERE\n  { ?x foaf:knows ?y ;\n       foaf:name ?nameX .\n    ?y foaf:name ?nameY .\n    OPTIONAL { ?y foaf:nick ?nickY }\n  }",
    "PREFIX  dc:  <http://purl.org/dc/elements/1.1/>\nPREFIX  ns:  <http://example.org/ns#>\nSELECT  ?title (?p*(1-?discount) AS ?price)\n{ ?x ns:price ?p .\n  ?x dc:title ?title . \n  ?x ns:discount ?discount \n}",
    "PREFIX  dc:  <http://purl.org/dc/elements/1.1/>\nPREFIX  ns:  <http://example.org/ns#>\nSELECT  ?title (?p AS ?fullPrice) (?fullPrice*(1-?discount) AS ?customerPrice)\n{ ?x ns:price ?p .\n   ?x dc:title ?title . \n   ?x ns:discount ?discount \n}",
    -- 16.2
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nPREFIX vcard:   <http://www.w3.org/2001/vcard-rdf/3.0#>\nCONSTRUCT   { <http://example.org/person#Alice> vcard:FN ?name }\nWHERE       { ?x foaf:name ?name }",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nPREFIX vcard:   <http://www.w3.org/2001/vcard-rdf/3.0#>\nCONSTRUCT { ?x  vcard:N _:v .\n            _:v vcard:givenName ?gname .\n            _:v vcard:familyName ?fname }\nWHERE\n {\n    { ?x foaf:firstname ?gname } UNION  { ?x foaf:givenname   ?gname } .\n    { ?x foaf:surname   ?fname } UNION  { ?x foaf:family_name ?fname } .\n }",
    "CONSTRUCT { ?s ?p ?o } WHERE { GRAPH <http://example.org/aGraph> { ?s ?p ?o } . }",
    "PREFIX  dc: <http://purl.org/dc/elements/1.1/>\nPREFIX app: <http://example.org/ns#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\nCONSTRUCT { ?s ?p ?o } WHERE\n {\n   GRAPH ?g { ?s ?p ?o } .\n   ?g dc:publisher <http://www.w3.org/> .\n   ?g dc:date ?date .\n   FILTER ( app:customDate(?date) > \"2005-02-28T00:00:00Z\"^^xsd:dateTime ) .\n }",
    "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX site: <http://example.org/stats#>\nCONSTRUCT { [] foaf:name ?name }\nWHERE\n{ [] foaf:name ?name ;\n     site:hits ?hits .\n}\nORDER BY desc(?hits)\nLIMIT 2",
    "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nCONSTRUCT WHERE { ?x foaf:name ?name } ",
    "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nCONSTRUCT { ?x foaf:name ?name } \nWHERE\n{ ?x foaf:name ?name }",
    -- 16.3
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nASK  { ?x foaf:name  \"Alice\" }",
    "PREFIX foaf:    <http://xmlns.com/foaf/0.1/>\nASK  { ?x foaf:name  \"Alice\" ;\n          foaf:mbox  <mailto:alice@work.example> }",
    -- 16.4
    "DESCRIBE <http://example.org/>",
    "PREFIX foaf:   <http://xmlns.com/foaf/0.1/>\nDESCRIBE ?x\nWHERE    { ?x foaf:mbox <mailto:alice@org> }",
    "PREFIX foaf:   <http://xmlns.com/foaf/0.1/>\nDESCRIBE ?x ?y <http://example.org/>\nWHERE    {?x foaf:knows ?y}",
    "PREFIX ent:  <http://org.example.com/employees#>\nDESCRIBE ?x WHERE { ?x ent:employeeId \"1234\" }",
    -- 17.4.3.13 and 17.4.3.14
    "PREFIX dc: <http://purl.org/dc/elements/1.1/>\nSELECT ?title\n WHERE { ?x dc:title  \"That Seventies Show\"@en ;\n            dc:title  ?title .\n         FILTER langMatches( lang(?title), \"FR\" ) }",
    "PREFIX dc: <http://purl.org/dc/elements/1.1/>\nSELECT ?title\n WHERE { ?x dc:title  ?title .\n         FILTER langMatches( lang(?title), \"*\" ) }",
    "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nSELECT ?name\n WHERE { ?x foaf:name  ?name\n         FILTER regex(?name, \"^ali\", \"i\") }" ]

theorem doc_queries_1 : (docQueries.take 9).all (fun q => isQueryString q) = true := by decide +kernel
theorem doc_queries_2 : ((docQueries.drop 9).take 6).all (fun q => isQueryString q) = true := by decide +kernel
theorem doc_queries_3 : ((docQueries.drop 15).take 6).all (fun q => isQueryString q) = true := by decide +kernel
theorem doc_queries_4 : (docQueries.drop 21).all (fun q => isQueryString q) = true := by decide +kernel
theorem doc_queries_count : docQueries.length = 27 := by decide +kernel

/-! ## 19.2 codepoint escapes -/

/-- "<abéxy>" is the IRIREF `<abéxy>`. -/
theorem escape_iri :
    tokenizeRequest "ASK { ?s <ab\\u00E9xy> ?o }" =
      some [.lit .ASK, .lit .lbrace, .term .VAR1 "?s", .term .IRIREF "<abéxy>", .term .VAR1 "?o", .lit .rbrace] := by
  decide +kernel
/-- "a:b" is the prefixed name `a:b` (the escape stands for the colon). -/
theorem escape_colon : tokenizeRequest "a\\u003Ab" = some [.term .PNAME_LN "a:b"] := by decide +kernel
/-- "α:a" is the prefixed name `α:a`. -/
theorem escape_alpha : tokenizeRequest "\\u03B1:a" = some [.term .PNAME_LN "α:a"] := by decide +kernel
/-- "\U0000003A" is the colon too (eight hexadecimal digits). -/
theorem escape_long : tokenizeRequest "a\\U0000003Ab" = some [.term .PNAME_LN "a:b"] := by decide +kernel
/-- The document's counter-example: `?x y` is not legal (the escape is a space, so `y` starts a
token that no production allows). -/
theorem escape_illegal : isQueryString "SELECT ?x\\u0020y WHERE { }" = false := by decide +kernel
/-- A space written as an escape between tokens is legal. -/
theorem escape_space_between : isQueryString "SELECT\\u0020* WHERE { }" = true := by decide +kernel
/-- Escapes are case sensitive: `\u` and `\U` only; `\X` is not an escape. -/
theorem escape_case : tokenizeRequest "\\x0041" = none := by decide +kernel

/-! ## 19.3 white space and 19.4 comments -/

/-- The document's example: `?a<?b&&?c>?d` is a variable, the IRI `<?b&&?c>` and a variable. -/
theorem ws_example_19_3 :
    tokenizeRequest "?a<?b&&?c>?d" = some [.term .VAR1 "?a", .term .IRIREF "<?b&&?c>", .term .VAR1 "?d"] := by
  decide +kernel
/-- With white space the operators are recognised. -/
theorem ws_operators :
    tokenizeRequest "?a < ?b && ?c > ?d" =
      some [.term .VAR1 "?a", .lit .lt, .term .VAR1 "?b", .lit .andand, .term .VAR1 "?c", .lit .gt, .term .VAR1 "?d"] := by
  decide +kernel
theorem ws_expression_rejected : accepts .Expression "?a<?b&&?c>?d" = false := by decide +kernel
theorem ws_expression_accepted : accepts .Expression "?a < ?b && ?c > ?d" = true := by decide +kernel
/-- 19.4: a comment runs to the end of the line and is white space. -/
theorem comment_line : tokenizeRequest "ASK # a comment { } \n{ }" = some [.lit .ASK, .lit .lbrace, .lit .rbrace] := by
  decide +kernel
theorem comment_cr : tokenizeRequest "ASK # a comment\r{ }" = some [.lit .ASK, .lit .lbrace, .lit .rbrace] := by
  decide +kernel
/-- A comment at the end of the file without a line end. -/
theorem comment_eof : tokenizeRequest "ASK { } # end" = some [.lit .ASK, .lit .lbrace, .lit .rbrace] := by
  decide +kernel
/-- `#` inside an IRI or a string is not a comment. -/
theorem hash_in_iri : tokenizeRequest "<a#b>" = some [.term .IRIREF "<a#b>"] := by decide +kernel
theorem hash_in_string : tokenizeRequest "\"a # b\"" = some [.term .STRING_LITERAL2 "\"a # b\""] := by decide +kernel
/-- White space is significant in strings. -/
theorem ws_in_string : tokenizeRequest "'a  b'" = some [.term .STRING_LITERAL1 "'a  b'"] := by decide +kernel

/-! ## 19.8 notes -/

/-- Keywords are case-insensitive. -/
theorem keywords_case : isQueryString "select * Where { ?s ?p ?o } limit 1" = true := by decide +kernel
/-- ... except `a`. -/
theorem a_case_sensitive : isQueryString "SELECT * { ?s A ?o }" = false := by decide +kernel
theorem a_is_rdf_type : isQueryString "SELECT * { ?s a ?o }" = true := by decide +kernel
/-- Longest match: `a:b` is a prefixed name, not the keyword `a` followed by `:b`. -/
theorem longest_match_a : tokenizeRequest "a:b" = some [.term .PNAME_LN "a:b"] := by decide +kernel
/-- Longest match: `INSERT` is not `IN` followed by `SERT`; `ASK` not `AS` + `K`. -/
theorem longest_match_keywords : tokenizeRequest "INSERT DELETE ASK ASC" =
    some [.lit .INSERT, .lit .DELETE, .lit .ASK, .lit .ASC] := by decide +kernel
/-- "In signed numbers, no white space is allowed between the sign and the number." -/
theorem signed_no_space : tokenizeRequest "?x -1" = some [.term .VAR1 "?x", .term .INTEGER_NEGATIVE "-1"] := by decide +kernel
theorem signed_with_space : tokenizeRequest "?x - 1" = some [.term .VAR1 "?x", .lit .minus, .term .INTEGER "1"] := by decide +kernel
/-- The AdditiveExpression rule covers an expression followed by a signed number. -/
theorem signed_additive : accepts .Expression "?x -1" = true := by decide +kernel
theorem signed_additive_mul : accepts .Expression "?x -1*3" = true := by decide +kernel
theorem signed_additive_plus : accepts .Expression "?x +1 /2" = true := by decide +kernel
/-- "INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of white space between the words." -/
theorem insert_data_ws : tokenizeRequest "INSERT \n\t  DATA" = some [.lit .INSERT_DATA] := by decide +kernel
theorem delete_where_ws : tokenizeRequest "delete where" = some [.lit .DELETE_WHERE] := by decide +kernel
/-- "Any amount of white space" read as one or more characters (Observation 20, review XQS-4:
the text also admits zero, and Jena, RDF4J and Oxigraph accept `INSERTDATA`). -/
theorem insert_data_joined : tokenizeRequest "INSERTDATA" = none := by decide +kernel
/-- 19.4 "Comments are treated as white space": a comment may stand between the words
(Observation 22, refuted by review XQS-6). -/
theorem insert_data_comment : tokenizeRequest "INSERT # c\nDATA" = some [.lit .INSERT_DATA] := by decide +kernel
theorem insert_data_comment_only : tokenizeRequest "INSERT#c\nDATA" = some [.lit .INSERT_DATA] := by decide +kernel
theorem delete_where_comment : tokenizeRequest "DELETE #x\r WHERE" = some [.lit .DELETE_WHERE] := by decide +kernel
theorem insert_data_comment_updates : isUpdateString "INSERT # c\n DATA { <a> <b> <c> }" = true := by decide +kernel
theorem insert_then_data_updates : isUpdateString "INSERT DATA { <a> <b> <c> }" = true := by decide +kernel
/-- QuadData "must not allow variables": the grammar accepts them (the restriction is a note, see
`Update1.wf`). -/
theorem insert_data_vars_grammar : isUpdateString "INSERT DATA { ?s <b> <c> }" = true := by decide +kernel
/-- "A limit may not be negative": `LIMIT -1` is not a LIMIT clause (`-1` is an INTEGER_NEGATIVE). -/
theorem limit_negative : isQueryString "SELECT * { } LIMIT -1" = false := by decide +kernel
theorem limit_decimal : isQueryString "SELECT * { } LIMIT 1.5" = false := by decide +kernel
theorem limit_zero : isQueryString "SELECT * { } LIMIT 0" = true := by decide +kernel
/-- Grammar [12] lets an ASK query carry modifiers; 15.1 says it does not (Observation 3). -/
theorem ask_modifiers_grammar : isQueryString "ASK { ?s ?p ?o } ORDER BY ?s LIMIT 1 OFFSET 2" = true := by decide +kernel
/-- Rule [83] as corrected by errata-query-3: a path in the object position of a `;` continuation. -/
theorem rule83_errata : isQueryString "SELECT * { ?s <p> ?o ; <q>/<r> ?x }" = true := by decide +kernel
/-- Nothing is accepted from the empty or incomplete text. -/
theorem reject_empty : isQueryString "" = false := by decide +kernel
theorem reject_incomplete : isQueryString "SELECT * WHERE" = false := by decide +kernel
theorem reject_unbalanced : isQueryString "SELECT * { ?s ?p ?o" = false := by decide +kernel
theorem reject_group_by_empty : isQueryString "SELECT * { } GROUP BY" = false := by decide +kernel
theorem reject_bad_token : isQueryString "SELECT * { ?s ?p ?o } %" = false := by decide +kernel
/-- `SELECT` needs a variable list or `*`. -/
theorem reject_select_empty : isQueryString "SELECT WHERE { }" = false := by decide +kernel
/-- Two entry points: an update is not a query and the converse (except the empty update). -/
theorem entry_points : isQueryString "CLEAR ALL" = false ∧ isUpdateString "ASK { }" = false := by decide +kernel
theorem empty_update : isUpdateString "" = true := by decide +kernel
/-- Built-in calls without arguments use the NIL token. -/
theorem nil_calls : isQueryString "SELECT (BNODE() AS ?b) (RAND( ) AS ?r) (NOW() AS ?n) { }" = true := by decide +kernel

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
