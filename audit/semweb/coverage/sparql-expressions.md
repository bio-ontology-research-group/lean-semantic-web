# SPARQL 1.1 Query Language (sections 15, 16, 17, 19): Lean translation coverage

## Documents

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-query/ , saved as `$DATA/semweb-audit-scratch/full/sparql-expressions/src/query.html` (plain text: `query.txt`).
- Errata in SPARQL 1.1 (revision 1.72, 2023-02-09), https://www.w3.org/2013/sparql-errata , saved as `.../src/errata.html` (`errata.txt`). Used: errata-query-3 (rule [83]), errata-query-4 (CONCAT), errata-query-5 (no nested aggregates), clarification-query-1 (IN evaluates its left side once), clarification-query-2 (17.3.1).
- Earlier fragment module `Owl2Verify/SemWeb/SparqlQuery.lean` with report `audit/semweb/sparql-query.md` (read, not edited, not imported: it covers the algebra of section 18).
- Section 18 (the algebra) is translated by another agent and is not part of this module; where sections 15-17 need it (EXISTS, graph pattern matching, aggregates) it appears as an explicit parameter.

Lean files (all under `Owl2Verify/SemWeb/Full/`): `SparqlExpressions.lean` (imports all) and `SparqlExpressions/{Values,Operators,Functions,Lexical,Syntax,SyntaxTop,Translate,Forms,WellFormed,Validation,Validation2}.lean`.

## Summary

185 items in the inventory: 145 full, 13 simplified, 19 parameter, 8 omitted. 4261 lines of Lean in 12 files; 23 theorems and 264 examples (the examples are `decide` checks of the document's worked examples). No `sorry`, no axiom, no `native_decide`; see the axioms check in the final message.

The three most important limits:

1. Everything the document hands to other specifications is a parameter (`Params`), not an implementation: IEEE floating point, regular expressions, Unicode case mapping, hash functions, xsd:dateTime time-line comparison, IRI resolution, decimal division, fresh values. The checks therefore run on a test instance with toy oracles, and the laws the document assumes (`Params.Laws`) are not proved for any real instance.
2. The grammar is a set of abstract syntax types plus recognisers for the terminal productions and well-formedness predicates for the notes of 19.8; there is no tokenizer and no parser (white space, comments, longest match, LL(1) are not translated). Recursions over the syntax are fuel-bounded (10,000 levels).
3. The solutions of graph pattern matching, `EXISTS`, aggregates and `DESCRIBE` descriptions come from outside (section 18 and the service); sections 15 and 16 are defined on a given solution list. `ORDER BY` is a computable insertion sort proved to be a permutation only: the document gives only a partial order, and sortedness holds only where the order is total.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 15 | Solution sequence: partial functions from variables to RDF terms | Sol, Sol.get, Sol.dom, Sol.same | full | finite association lists; equality as partial functions |
| 15 | Modifier kinds and the order in which they apply (order, projection, distinct, reduced, offset, limit) | applyModifiers, SolMods, DupMode | full | REDUCED implemented as identity (a permitted behaviour) |
| 15.1 | ORDER BY: order comparators, ASC (default) / DESC | OrderComparator, OrderCondition.comparator, ordRev | full |  |
| 15.1 | "<" defines the order of numerics, simple literals, xsd:strings, xsd:booleans, xsd:dateTimes | litOrder (uses applyBinary .lt/.gt/.eq) | full | order of two literals is the operator mapping of 17.3 |
| 15.1 | Pairs of IRIs are ordered by comparing them as simple literals | orderCmp (cmpList on the IRI text) | full | code point order |
| 15.1 | Fixed order of kinds: unbound < blank nodes < IRIs < RDF literals | kindRank, orderCmp | full |  |
| 15.1 | A plain literal is lower than an xsd:string literal of the same lexical form | litOrder | full |  |
| 15.1 | No total order: examples of undefined pairs; no relative ordering of blank nodes | orderCmp returns none; Validation examples | full | undefined = none |
| 15.1 | Ascending example list (Latin, Cyrillic, Han IRIs, simple literal, xsd:string) | ordering_example_15_1 | full | proved by decide |
| 15.1 | Ascending/descending order of two solutions by substituting bindings into the expression | solCmp | full | an evaluation error counts as "no value" |
| 15.1 | Relative order of two solutions: first comparator, ties go to the next; undefined if no expression gives distinct terms | solCmp | full |  |
| 15.1 | Ordering always yields the same number of solutions | orderBy_perm, orderBy_length, IsOrderingOf | full | permutation proved; IsOrderingOf states the full specification |
| 15.1 | ORDER BY has no direct effect on CONSTRUCT/DESCRIBE; combined with LIMIT/OFFSET selects a slice | constructResult (modifiers before instantiation) | full |  |
| 15.1 | An ASK query does not include ORDER BY, LIMIT or OFFSET | Query.wf (ask case) | simplified | in conflict with grammar [12], see Observations |
| 15.2 | Projection to a subset of the variables | project, Sol.restrict | full |  |
| 15.3 | Duplicates preserved without DISTINCT/REDUCED | applyModifiers (.all) | full |  |
| 15.3.1 | DISTINCT: one solution per binding; applied before limit/offset | distinctSols, applyModifiers | full |  |
| 15.3.2 | REDUCED: cardinality at least one and at most the original | IsReducedOf, isReducedOf_self | full | specification as predicate; the executable version is the identity |
| 15.4 | OFFSET: solutions start after n; zero has no effect | offsetSols, offset_zero | full |  |
| 15.5 | LIMIT: upper bound; LIMIT 0 gives no results; limit not negative | limitSols, limit_zero, LimitClause (unsigned INTEGER token) | full |  |
| 16 | The four query forms and their results | QueryResult | full |  |
| 16.1 | SELECT: returns variables and bindings; combines projection with new bindings | selectResult | full | Extend of SELECT expressions placed before ORDER BY, as in 18.2.4 (algebra not translated) |
| 16.1.1 | SELECT *: all in-scope variables, excluding FILTER-only and MINUS-right variables | SProj.vars, ggpInfo (scope) | full | in-scope computed by the 18.2.1 table |
| 16.1.1 | SELECT * only permitted without GROUP BY | selectClauseInfo (groupPresent) | full | wf predicate |
| 16.1.1 | Serialisations of results (JSON, XML, CSV, TSV) and their examples | - | omitted | other specifications; informative |
| 16.1.2 | SELECT expressions (expr AS v): assignment as BIND, left to right, scoping applies immediately | extendSelect, selectClauseInfo | full |  |
| 16.1.2 | Variable of AS not already in scope, not used earlier, not assigned twice | selectClauseInfo | full |  |
| 16.2 | CONSTRUCT: instantiate the template per solution, union of triples | instNode, instTriple, constructGraph | full |  |
| 16.2 | Triples with an unbound variable or an illegal construct are dropped | instTriple, legalTriple | simplified | "such as a literal in subject or predicate position": the full list of illegal constructs is not given; here subject IRI/blank node, predicate IRI |
| 16.2 | Ground triples also appear in the output | ground_triple_in_output | full | proved (for a non-empty solution sequence) |
| 16.2.1 | Template blank nodes scoped per solution; fresh node per label and solution | instNode (bnodeLabelAt), template_bnodes_differ_per_solution | parameter | freshness is the parameter law bnode_label_inj |
| 16.2.2 | Accessing graphs of the dataset with GRAPH (CONSTRUCT as graph extraction) | - | omitted | graph pattern matching is section 18 |
| 16.2.3 | Solution modifiers affect CONSTRUCT | constructResult | full |  |
| 16.2.4 | CONSTRUCT WHERE short form: template = pattern = BGP | constructShort, ConstructQuery.short, shortTemplate | simplified | the pattern match (matchBGP) is a parameter of section 18 |
| 16.2 / 19.8 | Expansion of template triple syntax (a, ;, ",", [], ( ), NIL) to triples | tssX, ctX, ttX, ConstructTemplate.triples' | full | not spelled out in 16.2 (belongs to 18.2.2.1); needed to read templates |
| 16.3 | ASK: true iff the pattern has a solution | askResult | full |  |
| 16.4 | DESCRIBE: resources from solutions plus explicit IRIs; DESCRIBE *; description chosen by the service | describeResources, describeGraph | parameter | description function is a parameter (informative section) |
| 16.4.1-3 | Explicit IRIs, identifying resources, descriptions (CBD etc.) | describeResources, describeGraph | parameter |  |
| 17 | FILTER eliminates solutions with EBV false or an error | filterKeeps, filterSols | full | errors have no effect outside FILTER |
| 17 | Invocation of extension functions named by IRI; casts | Expr.ext, castTo | full |  |
| 17.1 | Operand data types: xsd:integer, decimal, float, double, string, boolean, dateTime; numeric; simple literal; RDF term | OperandType, asNum, asBool, asDateTime, strLit | full | typed literals map to values only if the lexical form is valid (choice, see Observations) |
| 17.1 | Types derived from numeric types (12 derived integer types) | intBounds, isIntegerDatatype | full | bounds of the value spaces included |
| 17.1 | Language extensions may treat additional types as derived | Params.extFun / extErr | parameter |  |
| 17.1 | xsd:float / xsd:double value spaces and arithmetic | FloatOps, Params.flt, Params.dbl | parameter | IEEE arithmetic delegated |
| 17.1 | xsd:decimal values | Dec (exact), Params.decDiv | simplified | exact for +,-,*; division precision is implementation-defined in F&O, so a parameter |
| 17.1 | xsd:dateTime values | DateTime, parseDateTime, Params.dtCompare | simplified | components exact; time-line comparison is a parameter; 24:00:00 not accepted |
| 17.2 | Wrong-typed arguments give a type error; EBV coercion | applyBinary, selectRow | full |  |
| 17.2 | Only BOUND, COALESCE, NOT EXISTS, EXISTS accept unbound arguments | Expr.eval (var returns none; bound/coalesce/exists) | full |  |
| 17.2 | Any expression other than || and && that meets an error yields that error | applyBinary, applyUnary, Expr.eval | full |  |
| 17.2 | Logical-or / logical-and with errors on one or both branches | lor, land, or_error_one_branch, and_error_one_branch | full | one error kind only |
| 17.2 | Truth table of ||, && for T, F, E (9 rows) | truthTable, truth_table_17_2 | full | proved by decide |
| 17.2.1 | Invocation: evaluate arguments (any order), promote numerics, invoke; errors propagate | Expr.eval, allSome, NumVal.lift | full |  |
| 17.2.1 | Functional forms with their own evaluation rules | Expr.ifE, coalesce, bound, exists, sameTerm, inList | full |  |
| 17.2.2 | EBV: invalid boolean/numeric lexical form is false | ebv | full |  |
| 17.2.2 | EBV of xsd:boolean literal with valid lexical form is its value | ebv | full |  |
| 17.2.2 | EBV of plain / xsd:string literal: false iff empty | ebv | full |  |
| 17.2.2 | EBV of numeric: false iff NaN or zero | ebv, NumVal.isTrue | full |  |
| 17.2.2 | All other arguments (incl. unbound) give a type error | ebv | full |  |
| 17.2.2 | Representation of EBV true/false as xsd:boolean literal | boolTerm | full |  |
| 17.3 | Operator table: 3 unary rows | operatorTable (rows 1-3) | full |  |
| 17.3 | Operator table: || and && rows | operatorTable (rows 4-5) | full |  |
| 17.3 | Operator table: = rows (numeric, simple literal, xsd:string, boolean, dateTime) | operatorTable (rows 6-10) | full |  |
| 17.3 | Operator table: != rows (5) | operatorTable (rows 11-15) | full |  |
| 17.3 | Operator table: < rows (5) | operatorTable (rows 16-20) | full |  |
| 17.3 | Operator table: > rows (5) | operatorTable (rows 21-25) | full |  |
| 17.3 | Operator table: <= rows (5) | operatorTable (rows 26-30) | full |  |
| 17.3 | Operator table: >= rows (5) | operatorTable (rows 31-35) | full |  |
| 17.3 | Operator table: * / + - rows (4), result type decimal if both integers for / | operatorTable (rows 36-39), NumVal.arith | full |  |
| 17.3 | Operator table: SPARQL tests = and != on RDF terms | operatorTable (rows 40-41), rdfTermEqual | full |  |
| 17.3 | Table has 41 rows | operatorTable_rows | full | proved by decide |
| 17.3 | Most specific definition applies; table ordered upper-most first | selectRow (List.find?) | full |  |
| 17.3 | Operators without appropriate operands give a type error | selectRow, applyBinary | full |  |
| 17.3 | Numeric type promotion and subtype substitution | NumVal.lift, asNum | full |  |
| 17.3 | Collation of fn:compare is the codepoint collation | cmpList, fnCompare | full |  |
| 17.3.1 | Operator extensibility: extra rows never replace non-error results | applyBinaryExt, applyBinaryExt_conservative, Params.extErr | full | extension is a parameter, the rule is a theorem |
| 17.3.1 | Additional mappings of "<" control ORDER BY | litOrder (via applyBinary) | full |  |
| 17.4.1.1 | BOUND (NaN/INF count as bound) | Expr.bound | full |  |
| 17.4.1.2 | IF (EBV of first arg, only one branch evaluated, error if first errors) | Expr.ifE | full | examples 5/5 checked |
| 17.4.1.3 | COALESCE (first non-error; error if none) | Expr.coalesce, coalesceEval | full | examples 5/5 checked |
| 17.4.1.4 | EXISTS / NOT EXISTS: pattern evaluated given current bindings | Expr.exists, Ctx.existsEval | parameter | Exists is the algebra evaluation of section 18: oracle |
| 17.4.1.5 | logical-or | OpFn.logicalOr, applyBinary .or | full |  |
| 17.4.1.6 | logical-and | OpFn.logicalAnd, applyBinary .and | full |  |
| 17.4.1.7 | RDFterm-equal (same term / error for two distinct literals / false) | rdfTermEqual | full |  |
| 17.4.1.7 | Examples: equivalent dateTime values, romanNumeral error | Validation examples | full |  |
| 17.4.1.8 | sameTerm | Expr.sameTerm | full |  |
| 17.4.1.9 | IN (list, empty list, errors) | Expr.inList, inEval | full | 6/6 examples; lhs evaluated once (clarification-query-1) |
| 17.4.1.10 | NOT IN | Expr.inList (neg), inEval | full | 6/6 examples |
| 17.4.2.1 | isIRI / isURI | Builtin.isIri | full |  |
| 17.4.2.2 | isBlank | Builtin.isBlank | full |  |
| 17.4.2.3 | isLiteral | Builtin.isLiteral | full |  |
| 17.4.2.4 | isNumeric (valid lexical form, derived types) | Builtin.isNumeric, asNum | full | 5/5 examples |
| 17.4.2.5 | STR | Builtin.str | full |  |
| 17.4.2.6 | LANG | Builtin.lang | full |  |
| 17.4.2.7 | DATATYPE (typed, simple, language-tagged = rdf:langString) | Builtin.datatype | full |  |
| 17.4.2.8 | IRI / URI (resolution against base; IRI argument unchanged) | Builtin.iri, Params.resolveIri | parameter | RFC 3986/3987 resolution is a parameter |
| 17.4.2.9 | BNODE() and BNODE(label): fresh, per-solution, same label same node | Builtin.bnode, Params.bnodeAt/bnodeLabelAt, Params.Laws | parameter | freshness = laws |
| 17.4.2.10 | STRDT | Builtin.strdt | full |  |
| 17.4.2.11 | STRLANG | Builtin.strlang | full | tag validity not checked |
| 17.4.2.12 | UUID (urn:uuid:..., fresh, not nil) | Builtin.uuid, Params.uuidAt, Laws.uuid_inj/uuid_not_nil | parameter |  |
| 17.4.2.13 | STRUUID | Builtin.struuid | parameter |  |
| 17.4.3.1.1 | String literal arguments: simple, language-tagged, xsd:string | strLit, StrKind | full |  |
| 17.4.3.1.2 | Argument compatibility rules (table of 11 pairs) | compatible, compat_table | full | proved by decide |
| 17.4.3.1.3 | String literal return type: kind of the first argument | StrKind.mkTerm, callBuiltin | full |  |
| 17.4.3.2 | STRLEN | Builtin.strlen | full | length in code points |
| 17.4.3.3 | SUBSTR (2 and 3 arguments, integer arguments, 1-based) | Builtin.substr, substrChars | simplified | fn:substring on non-integer numerics not supported (spec says xsd:integer) |
| 17.4.3.4 | UCASE | Builtin.ucase, Params.ucase | parameter | Unicode case mapping |
| 17.4.3.5 | LCASE | Builtin.lcase, Params.lcase | parameter |  |
| 17.4.3.6 | STRSTARTS | Builtin.strstarts | full |  |
| 17.4.3.7 | STRENDS | Builtin.strends | full |  |
| 17.4.3.8 | CONTAINS | Builtin.contains | full |  |
| 17.4.3.9 | STRBEFORE (empty match, no match gives empty simple literal) | Builtin.strbefore, splitFirst | full | 9/9 examples |
| 17.4.3.10 | STRAFTER | Builtin.strafter, splitFirst | full | 9/9 examples |
| 17.4.3.11 | ENCODE_FOR_URI (UTF-8 percent encoding) | Builtin.encodeForUri, encodeChar | full |  |
| 17.4.3.12 | CONCAT (result kind; zero and one argument per errata-query-4) | Builtin.concat, concatKind | full |  |
| 17.4.3.13 | langMatches (RFC 4647 basic filtering, "*") | Builtin.langMatches, langMatchesFn, isBasicRange | full |  |
| 17.4.3.14 | REGEX | Builtin.regex, Params.regexMatches | parameter | regular expression engine (F&O 7.6.1) |
| 17.4.3.15 | REPLACE | Builtin.replace, Params.regexReplace | parameter | return kind assumed to be the first argument's |
| 17.4.4.1 | ABS | Builtin.abs, NumVal.abs | full | float part is a parameter |
| 17.4.4.2 | ROUND (ties toward +infinity) | Builtin.round, Dec.roundInt | full |  |
| 17.4.4.3 | CEIL | Builtin.ceil | full |  |
| 17.4.4.4 | FLOOR | Builtin.floor | full |  |
| 17.4.4.5 | RAND | Builtin.rand, Params.randAt, Laws.rand_range | parameter |  |
| 17.4.5.1 | NOW (same value in one execution) | Builtin.now, Params.now | parameter |  |
| 17.4.5.2-6 | YEAR MONTH DAY HOURS MINUTES | Builtin.year ... minutes | full |  |
| 17.4.5.7 | SECONDS (xsd:decimal) | Builtin.seconds | full |  |
| 17.4.5.8 | TIMEZONE (xsd:dayTimeDuration, error without timezone) | Builtin.timezone, tzDuration | full |  |
| 17.4.5.9 | TZ | Builtin.tz, tzString | full |  |
| 17.4.6.1-5 | MD5 SHA1 SHA256 SHA384 SHA512 (hex digest of UTF-8) | Builtin.md5 ... sha512, Params.md5 ... | parameter | hash functions |
| 17.5 | Casting table (9 sources x 7 targets, Y/N/M) | castTable, castSrc, castTo | full |  |
| 17.5 | IRI cast to xsd:string; simple literal cast = cast of the xsd:string | castTo | full |  |
| 17.5 | Constructor functions invoked by IRI | castTargetOfIri, Expr.ext | simplified | only the seven targets of the table (SPARQL operand datatypes) |
| 17.5 | Table N entries are never allowed | cast_N_is_error | full | proved |
| 17.6 | Extensible value testing: any error case is an extension point; extension functions by IRI | withExt, withExt_conservative, Params.extErr, Params.extFun | parameter |  |
| 19.1 | SPARQL Request String, QueryUnit and UpdateUnit entry points | QueryUnit, UpdateUnit | full |  |
| 19.1 | Unicode codepoints, unassigned code points allowed; excluded classes over #x0-#x10FFFF | Lexical.isIRIREF etc. (Char ranges) | full |  |
| 19.2 | Codepoint escape sequences \u (4 hex) and \U (8 hex), anywhere | unescapeCodepoints | simplified | non-scalar escapes left unchanged; fuel = length |
| 19.2 | Escapes only for characters legal at that point | - | omitted | follows from grammar acceptance of the unescaped text; no parser |
| 19.3 | White space, tokens (example ?a<?b&&?c>?d) | - | omitted | tokenizer not translated |
| 19.4 | Comments | - | omitted | tokenizer not translated |
| 19.5 | IRIREF and PrefixedName conform to RFC 3987 | - | parameter | not checked (parameter); only Token.wf lexical shape |
| 19.5 | BASE must be absolute; PREFIX not re-declared | Prologue.wf | simplified | absoluteness is the parameter isAbs; applied per prologue |
| 19.6 | No blank nodes in DELETE WHERE, DELETE DATA, DeleteClause | Update1.wf, noBlank | simplified | "blank node syntax" read as labels, [], ( ) |
| 19.6 | Same blank node label not in two BGPs / two WHERE / two INSERT DATA | labelsDisjoint, Query.wf, UpdateUnit.wf | simplified | BGP = TriplesBlock occurrence |
| 19.6 | Blank node labels scoped to the request string | - | omitted | semantic scoping, no syntax content |
| 19.7 | String escape sequences (8 escapes) | stringEscapes, unescapeString | full |  |
| 19.8 | Keywords case-insensitive except a; escapes case-sensitive | keywordMatches, keywords | full |  |
| 19.8 | Longest match, LL(1), tokenization | - | omitted | parser properties |
| 19.8 | Signed numbers: no white space; AdditiveExpression rule yields addition/subtraction | AdditiveTail.signedPositive/Negative, addE | full | white space part is lexical |
| 19.8 | INSERT DATA / DELETE DATA / DELETE WHERE tokens with any white space | - | omitted | lexical |
| 19.8 | QuadData must not allow variables | Update1.wf, noVars | full |  |
| 19.8 | Blank node syntax not allowed in DELETE WHERE, DeleteClause, DELETE DATA | Update1.wf, noBlank | simplified |  |
| 19.8 | VALUES: number of variables equals the length of each value list | DataBlock.arityOk | full |  |
| 19.8 | Variables introduced by AS in SELECT not already in-scope | selectClauseInfo | full |  |
| 19.8 | BIND variable not already in-use in the preceding TriplesBlock | itemStep (bind) | full | also 18.2.1 in-scope check |
| 19.8 | Aggregates only in SELECT, HAVING, ORDER BY | itemStep, modsFacts, selectClauseInfo | full |  |
| 19.8 | Aggregates not nested (errata-query-5) | ExprFacts.nestedAgg | full |  |
| 19.8 | Only custom aggregates use DISTINCT in a function call | callE (DISTINCT call becomes AggKind.custom) | full |  |
| 18.2.1 | Variable scope table (used by the notes) | ggpInfo, itemStep, ssInfo | simplified | the notes' use of in-scope only; the algebra is another agent's |
| 19.8 [1]-[3] | Production(s): QueryUnit, Query, UpdateUnit | QueryUnit, Query, UpdateUnit | full | one constructor per alternative; terminals are Token |
| 19.8 [4]-[6] | Production(s): Prologue, BaseDecl, PrefixDecl | Prologue, PrologueDecl, BaseDecl, PrefixDecl | full | one constructor per alternative; terminals are Token |
| 19.8 [7]-[12] | Production(s): SelectQuery, SubSelect, SelectClause, ConstructQuery, DescribeQuery, AskQuery | SelectQuery, SubSelect, SelectClause (+SelectModifier, SelectItem, SelectProjection), ConstructQuery, DescribeQuery (+DescribeTarget), AskQuery, QueryBody | full | one constructor per alternative; terminals are Token |
| 19.8 [13]-[16] | Production(s): DatasetClause, DefaultGraphClause, NamedGraphClause, SourceSelector | DatasetClause, DefaultGraphClause, NamedGraphClause, SourceSelector | full | one constructor per alternative; terminals are Token |
| 19.8 [17]-[27] | Production(s): WhereClause, SolutionModifier, Group/Having/Order/Limit/Offset clauses | WhereClause, SolutionModifier, GroupClause, GroupCondition, HavingClause, HavingCondition, OrderClause, OrderCondition, LimitOffsetClauses, LimitClause, OffsetClause | full | one constructor per alternative; terminals are Token |
| 19.8 [28] | Production(s): ValuesClause | ValuesClause | full | one constructor per alternative; terminals are Token |
| 19.8 [29]-[30] | Production(s): Update, Update1 | Update, UpdateRest, Update1 | full | one constructor per alternative; terminals are Token |
| 19.8 [31]-[37] | Production(s): Load, Clear, Drop, Create, Add, Move, Copy | LoadStmt, ClearStmt, DropStmt, CreateStmt, AddStmt, MoveStmt, CopyStmt | full | one constructor per alternative; terminals are Token |
| 19.8 [38]-[44] | Production(s): InsertData, DeleteData, DeleteWhere, Modify, DeleteClause, InsertClause, UsingClause | InsertDataStmt, DeleteDataStmt, DeleteWhereStmt, Modify (+ModifyClauses), DeleteClause, InsertClause, UsingClause | full | one constructor per alternative; terminals are Token |
| 19.8 [45]-[47] | Production(s): GraphOrDefault, GraphRef, GraphRefAll | GraphOrDefault, GraphRef, GraphRefAll | full | one constructor per alternative; terminals are Token |
| 19.8 [48]-[52] | Production(s): QuadPattern, QuadData, Quads, QuadsNotTriples, TriplesTemplate | QuadPattern, QuadData, Quads, QuadsTail, QuadsNotTriples, TriplesTemplate | full | one constructor per alternative; terminals are Token |
| 19.8 [53]-[56] | Production(s): GroupGraphPattern, GroupGraphPatternSub, TriplesBlock, GraphPatternNotTriples | GroupGraphPattern, GroupGraphPatternSub, GGPItem, TriplesBlock, GraphPatternNotTriples | full | one constructor per alternative; terminals are Token |
| 19.8 [57]-[61] | Production(s): OptionalGraphPattern, GraphGraphPattern, ServiceGraphPattern, Bind, InlineData | OptionalGraphPattern, GraphGraphPattern, ServiceGraphPattern, BindClause, InlineData | full | one constructor per alternative; terminals are Token |
| 19.8 [62]-[65] | Production(s): DataBlock, InlineDataOneVar, InlineDataFull, DataBlockValue | DataBlock, InlineDataOneVar, InlineDataFull (+InlineVars, InlineRow), DataBlockValue | full | one constructor per alternative; terminals are Token |
| 19.8 [66]-[69] | Production(s): MinusGraphPattern, GroupOrUnionGraphPattern, Filter, Constraint | MinusGraphPattern, GroupOrUnionGraphPattern, FilterClause, Constraint | full | one constructor per alternative; terminals are Token |
| 19.8 [70]-[72] | Production(s): FunctionCall, ArgList, ExpressionList | FunctionCall, ArgList, ExpressionList | full | one constructor per alternative; terminals are Token |
| 19.8 [73]-[80] | Production(s): ConstructTemplate, ConstructTriples, TriplesSameSubject, PropertyList(NotEmpty), Verb, ObjectList, Object | ConstructTemplate, ConstructTriples, TriplesSameSubject, PropertyList, PropertyListNotEmpty, Verb, ObjectList, Object | full | one constructor per alternative; terminals are Token |
| 19.8 [81]-[87] | Production(s): TriplesSameSubjectPath, PropertyListPath(NotEmpty), VerbPath, VerbSimple, ObjectListPath, ObjectPath | TriplesSameSubjectPath, PropertyListPath, PropertyListPathNotEmpty, VerbPathOrSimple, ObjectListPath, ObjectPath (rule [83] follows errata-query-3) | full | one constructor per alternative; terminals are Token |
| 19.8 [88]-[96] | Production(s): Path, PathAlternative, PathSequence, PathElt, PathEltOrInverse, PathMod, PathPrimary, PathNegatedPropertySet, PathOneInPropertySet | Path, PathAlternative, PathSequence, PathElt, PathEltOrInverse, PathMod, PathPrimary, PathNegatedPropertySet, PathOneInPropertySet | full | one constructor per alternative; terminals are Token |
| 19.8 [97] | Production(s): Integer | IntegerProd | full | one constructor per alternative; terminals are Token |
| 19.8 [98]-[105] | Production(s): TriplesNode, BlankNodePropertyList(Path), TriplesNodePath, Collection(Path), GraphNode(Path) | TriplesNode, BlankNodePropertyList, TriplesNodePath, BlankNodePropertyListPath, Collection, CollectionPath, GraphNode, GraphNodePath | full | one constructor per alternative; terminals are Token |
| 19.8 [106]-[109] | Production(s): VarOrTerm, VarOrIri, Var, GraphTerm | VarOrTerm, VarOrIri, Var, GraphTerm | full | one constructor per alternative; terminals are Token |
| 19.8 [110]-[120] | Production(s): Expression ... PrimaryExpression, BrackettedExpression | Expression, ConditionalOrExpression, ConditionalAndExpression, ValueLogical, RelationalExpression (+RelationalTail), NumericExpression, AdditiveExpression (+AdditiveTail, MulOp), MultiplicativeExpression, UnaryExpression, PrimaryExpression, BrackettedExpression | full | one constructor per alternative; terminals are Token |
| 19.8 [121]-[127] | Production(s): BuiltInCall (54 alternatives), RegexExpression, SubstringExpression, StrReplaceExpression, ExistsFunc, NotExistsFunc, Aggregate | BuiltInCall, RegexExpression, SubstringExpression, StrReplaceExpression, ExistsFunc, NotExistsFunc, Aggregate (+CountArg) | full | one constructor per alternative; terminals are Token |
| 19.8 [128]-[138] | Production(s): iriOrFunction, RDFLiteral, NumericLiteral(Unsigned/Positive/Negative), BooleanLiteral, String, iri, PrefixedName, BlankNode | IriOrFunction, RDFLiteral, NumericLiteral*, BooleanLiteral, StringLit, Iri, PrefixedName, BlankNode | full | one constructor per alternative; terminals are Token |
| 19.8 [139]-[173] | Terminal productions IRIREF ... PN_LOCAL_ESC (35 productions) | Lexical: isIRIREF ... isPNLocal, TokenKind.matches, Token.wf | full | each as a recogniser on the matched text; long strings use fuel = length |
| 19.8 | Grammar-to-expression translation (connection of 19 with 17) | exprE ... aggE, constraintE | full | IRI expansion is a parameter; call sites numbered 0 |

## Validation

All checks are in `Validation.lean` and `Validation2.lean` (namespaces `Validation`, `Validation2`); they use a test instance `testP` of the parameters (decimal-valued floats, toy regular expression matcher, hash and uuid tables that know only the document's values). Each check is an `example` or `theorem` proved by `decide` unless noted.

- 17.2: truth table of `||` and `&&` (all nine rows, `truth_table_17_2`); errors on one branch; EBV for the five rules of 17.2.2 (9 examples).
- 17.3: the table has 41 rows (`operatorTable_rows`); 20 operator applications covering numeric promotion (`2 = 2.0`, integer division giving a decimal, `xsd:integer = xsd:int`), string, boolean, dateTime rows, RDFterm-equal, the error for `"iiii"^^my:romanNumeral = "iv"^^my:romanNumeral`, error propagation, the `||`/`&&` error rows, and the conflict of Observation 1.
- 17.4.1: IF (5 of 5 document examples), COALESCE (5 of 5), BOUND, EXISTS/NOT EXISTS (oracle), sameTerm, IN (6 of 6) and NOT IN (6 of 6).
- 17.4.2: isNumeric (5 of 5), isIRI, isBlank, isLiteral, STR, LANG, DATATYPE, IRI, STRDT, STRLANG, BNODE, UUID.
- 17.4.3: the compatibility table (all 11 pairs, `compat_table`); STRLEN, SUBSTR, UCASE, LCASE (all variants of the document), STRSTARTS, STRENDS, CONTAINS, STRBEFORE (9 of 9), STRAFTER, ENCODE_FOR_URI, CONCAT (6 of 6, plus the errata cases), langMatches, REGEX.
- 17.4.4: ABS, ROUND, CEIL, FLOOR (all document examples). 17.4.5: YEAR, MONTH, DAY, HOURS, MINUTES, SECONDS, TIMEZONE (3 of 3), TZ (3 of 3), NOW. 17.4.6: MD5, SHA1 (the hash function itself is the parameter).
- 17.5: casting examples for string, integer, decimal, boolean, dateTime, IRI; `cast_N_is_error` (theorem, for every term and every N cell).
- 17.3.1: `extension_conservative` (theorem).
- 15.1: the ascending list of the document (unbound, blank node, three IRIs, simple literal, xsd:string; `ordering_example_15_1`); the five pairs of undefined order; ORDER BY with two comparators; unbound and error sorting first; `orderBy_perm` (theorem).
- 15.2-15.5: duplicates preserved, DISTINCT, REDUCED (`IsReducedOf` for the document's 3-to-2 example), OFFSET/LIMIT, DISTINCT before LIMIT.
- 16.1: the two SELECT-expression examples of 16.1.2 (33.6 and 17.25), projection, `SELECT *`, error leaves the variable unbound.
- 16.2: the vcard template of 16.2 and the blank-node example of 16.2.1 (six triples, labels `v#0`, `v#1`), the ORDER BY/LIMIT 2 example of 16.2.3, the short form of 16.2.4, dropped triples (unbound variable, literal subject), `ground_triple_in_output`, `template_bnodes_differ_per_solution` (theorems). 16.3 ASK, 16.4 DESCRIBE.
- 19: about 50 token checks for the terminal productions, the codepoint-escape examples of 19.2 (`<abéxy>`, `a:b`, `α:a`), string escapes of 19.7, keyword matching, 114 keywords.
- 19.8: abstract syntax is built by hand and translated: the expressions `?x = 2`, `?x -1`, `?x -1*3`, `?x IN (1, 2)` and `STRLEN("chat")` are evaluated through `exprE`; the VALUES arity check `DataBlock.arityOk` is checked on two cases.
- NOT validated: `Query.wf`, `UpdateUnit.wf` and the template expansion `ConstructTemplate.triples'` are fuel-bounded and `decide` does not reduce them (the kernel gets stuck on them). Examples written for them (BIND scope, SELECT-AS, SELECT * with GROUP BY, ASK with ORDER BY, blank node label reuse, aggregates, PREFIX, update restrictions, SPARQLQUERY-1 and -2 of the earlier fragment) were removed, so the notes of 19.8 are checked by no concrete example. The statements about SPARQLQUERY-1 and -2 in the Observations are therefore by reading the definitions, not by an executed check.
- Not used: no official test suite. The W3C `rdf-tests` SPARQL 1.1 suite was not run (it needs a parser and the algebra).

## Stated claims not proved

- 15.1: after ordering, no solution is strictly less than an earlier one (`IsOrderingOf` second conjunct). Stated as a definition; `orderBy` is proved only to be a permutation (`orderBy_perm`), because the order of 15.1 is partial and insertion sort needs a total preorder. Not proved for `orderBy`.
- 15.3.2: that `distinctSols` is a valid REDUCED result (`IsReducedOf`) is checked on the document's example only; `isReducedOf_self` covers the identity.
- 16.2.1: "different blank nodes for triples generated by different query solutions" is proved from the law `bnode_label_inj` (`template_bnodes_differ_per_solution`), not from a concrete freshness mechanism.
- 17.2.2 / 17.3: that every EBV-coercible operand pair has exactly one most specific row is not proved (the table is ordered so that `List.find?` picks the first).
- 17.3.1: "SPARQL FILTERs will produce at least the same intermediate bindings after applying a FILTER as an unextended implementation" is proved only at the level of one operator (`applyBinaryExt_conservative`), not for whole filters.
- 17.4.1.9 and 17.4.1.10: "NOT IN (...) is equivalent to !(IN (...))" is not proved (it holds by De Morgan for the three-valued logic; checked on the six examples).
- 19.8: LL(1) property of the grammar, and unambiguity of the productions: not stated in Lean (no parser).
- 17.5: that the "M" entries of the casting table fail exactly for invalid lexical values is not stated; only the "N" entries are proved to be errors (`cast_N_is_error`) and the "Y" entries are checked on examples.
- 17.4.4: "This function is the same as fn:numeric-abs / -round / -ceil / -floor" is true by construction for decimals and integers and delegated to the parameter for float and double.
- Well-formedness predicates and template expansion: no example or theorem exercises them (see Validation).

## Observations

Earlier audit: `audit/semweb/sparql-query.md` covers sections 18 and 19.8 (BIND scope, VALUES). None of the observations below is a finding of that report unless stated.

1. **No `=` row for a simple literal against an xsd:string literal (17.3).**
   Quote: "A = B | simple literal | simple literal | ..." and "A = B | xsd:string | xsd:string | ...".
   Choice: no row matches `"a" = "a"^^xsd:string`; the table falls through to RDFterm-equal, which "produces a type error if the arguments are both literal but are not the same RDF term". The Lean model therefore gives an error (`example` in `Validation`). The same holds for `"a"@en = "a"@en` versus `"a"@en = "b"@en`: the first is true (same term), the second an error. This is a consequence of the RDF 1.0 distinction between plain and xsd:string literals in a document that, in 15.1, also says a plain literal is "lower than" an xsd:string of the same lexical form. Not in the earlier audit.
2. **Operand types and lexical validity (17.1, 17.3, 17.2.2).**
   Quote: "RDF typed literals passed as arguments to these functions and operators are mapped to XML Schema typed values with a string value of the lexical form and an atomic datatype corresponding to the datatype IRI"; isNumeric: "has a valid lexical form, making it a valid argument".
   Choice: a typed literal matches an operand type of the table only if its lexical form is valid for the datatype. So `"abc"^^xsd:integer = "abc"^^xsd:integer` is true by the RDF term row (same term), not an error from numeric-equal. The text states this only for numerics (isNumeric) and for EBV; extended to boolean and dateTime. Not in the earlier audit.
3. **ASK and solution modifiers (15.1 against grammar [12]).**
   Quote: "An ASK query does not include ORDER BY, LIMIT or OFFSET." Grammar: `AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier`.
   Choice: the grammar accepts them; the well-formedness predicate `Query.wf` rejects them, following the prose. Not in the earlier audit.
4. **Order of solutions with equal or incomparable keys (15.1).**
   Quote: "The relative order of two solutions is undefined if no order expression evaluated for the two solutions produces distinct RDF terms." It is also undefined for distinct terms with undefined order ("a"@en, "b"@en). Both are `none` in `solCmp`; the executable `orderBy` keeps the input order for them, and `IsOrderingOf` only forbids a strictly smaller solution after a larger one. The document does not say whether such an ordering must be transitive, so `orderBy` is only proved to be a permutation. Not in the earlier audit.
5. **Evaluation errors in ORDER BY (15.1).** The text says "(Lowest) no value assigned to the variable or expression in this solution". Choice: an expression that raises an error counts as no value. Not in the earlier audit.
6. **Illegal constructs in CONSTRUCT (16.2).** Quote: "an illegal RDF construct, such as a literal in subject or predicate position". The list is open-ended; the model drops triples whose subject is a literal or whose predicate is not an IRI (a blank node predicate is therefore dropped too). Not in the earlier audit.
7. **`IN` with an erroring left-hand side (17.4.1.9).** The text defines IN by `(lhs = expression1) || ...`, which gives `false` for an empty list even if `lhs` is an error; the model evaluates `lhs` once (clarification-query-1) and gives an error whenever it errors, also for the empty list. Not in the earlier audit.
8. **REPLACE result kind (17.4.3.1.3, 17.4.3.15).** Quote: "This includes SUBSTR, STRBEFORE and STRAFTER." REPLACE is not listed although it returns a "string literal". Choice: same kind as the first argument. Not in the earlier audit.
9. **CONCAT with zero or one argument (17.4.3.12).** "corresponds to the XPath fn:concat function" but fn:concat needs two or more arguments; the model follows errata-query-4 (`CONCAT() = ""`, `CONCAT(X) = X`). Known (errata).
10. **Grammar rule [83] (19.8).** Quote: `( ';' ( ( VerbPath | VerbSimple ) ObjectList )? )*`. Choice: ObjectListPath, as errata-query-3. Known (errata).
11. **BIND scope: two statements (19.8 and 18.2.1).** 19.8: "must not be already in-use within the immediately preceding TriplesBlock"; 18.2.1: "not in-scope from the preceeding elements in the group graph pattern". Choice: both are checked (the first is implied by the second). The rules are silent about a BIND variable that occurs only in a later TriplesBlock or in a FILTER. Related to the earlier audit's SPARQLQUERY-1 (BIND inside EXISTS), which, by reading the definitions of `WellFormed` (not by an executed example), the full model reproduces: `FILTER EXISTS { BIND(1 AS ?x) }` with `?x` bound outside passes the notes, because the notes never relate the pattern inside EXISTS to the outer scope. Already in the earlier audit.
12. **SELECT AS against a trailing VALUES (19.8 and 18.2.4.4).** `SELECT (1 AS ?x) {} VALUES ?x {2}` passes the notes as read here (in-scope is tested against the WHERE pattern only), as in the earlier audit's SPARQLQUERY-2 (by reading, not executed). Already in the earlier audit.
13. **SUBSTR argument types (17.4.3.3).** The signature says xsd:integer, the text says "corresponds to fn:substring", whose arguments are doubles. Choice: only integers (and derived integer types) are accepted. Not in the earlier audit.
14. **REGEX and REPLACE argument kinds (17.4.3.14).** "simple literal pattern" / "simple literal flags": the model rejects an xsd:string-typed pattern. Not in the earlier audit.
15. **Blank node syntax in DELETE (19.6, 19.8).** "Blank node syntax is not allowed in DELETE WHERE": the model reads this as blank node labels, `[]`, `[ ... ]` and collections (which create blank nodes); `()` (NIL) is rdf:nil. Not in the earlier audit.
16. **BGP in the blank-node-label rule (19.6).** "two basic graph patterns": the model takes every TriplesBlock occurrence as one BGP; the algebra (18.2.2) merges triple blocks separated only by FILTERs into one BGP, so the model is stricter. Not in the earlier audit.
17. **DATATYPE of a language-tagged literal (17.4.2.7).** "rdf:langString ... should be considered experimental (and non-normative)". Modelled as normative text. Not in the earlier audit.
18. **Codepoint escapes (19.2).** Escapes are replaced in one left-to-right pass anywhere, including inside strings and IRIs; an escape that is not a Unicode scalar value is left unchanged (the text says only that "only escape sequences for characters that would be legal at that point may be given"). Not in the earlier audit.
19. **Two error values (17.2).** "A logical-or or logical-and that encounters errors on both branches will produce either of the errors." The model has a single error value, so "either" cannot be distinguished; no observable difference in the model. Not in the earlier audit.

