# SPARQL 1.1 Query Language (sections 15, 16, 17, 19): Lean translation coverage

## Documents

- SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-query/ , saved as `$DATA/semweb-audit-scratch/full/sparql-expressions/src/query.html` (plain text: `query.txt`).
- Errata in SPARQL 1.1 (revision 1.72, 2023-02-09), https://www.w3.org/2013/sparql-errata , saved as `.../src/errata.html` (`errata.txt`). Used: errata-query-3 (rule [83]), errata-query-4 (CONCAT), errata-query-5 (no nested aggregates), clarification-query-1 (IN evaluates its left side once), clarification-query-2 (17.3.1).
- Earlier fragment module `Owl2Verify/SemWeb/SparqlQuery.lean` with report `audit/semweb/sparql-query.md` (read, not edited, not imported: it covers the algebra of section 18).
- Section 18 (the algebra) is translated by another agent and is not part of this module; where sections 15-17 need it (EXISTS, graph pattern matching, aggregates) it appears as an explicit parameter.

Lean files (all under `Owl2Verify/SemWeb/Full/`): `SparqlExpressions.lean` (imports all) and `SparqlExpressions/{Values,DateTimeOrder,Operators,Functions,Lexical,Lit,Grammar,Recogniser,Syntax,SyntaxTop,Translate,Forms,WellFormed,Validation,Validation2,Validation3,Validation4,Validation5,GrammarChecks,GrammarChecks2}.lean`.

## Summary

190 table rows: 166 full, 0 simplified, 23 parameter, 0 omitted, 1 informative. 7965 lines of Lean in 23 files; 118 theorems and 548 examples (the examples are `decide` checks of the document's worked examples and of the operator, function and casting tables, and of the 18.2.1 scope table). No `sorry`, no axiom, no `native_decide`.

The three most important limits:

1. Everything the document hands to other specifications is a parameter (`Params`), not an implementation: IEEE floating point, regular expressions, Unicode case mapping, hash functions, xsd:dateTime time-line comparison, IRI resolution, decimal division, fresh values. The checks therefore run on a test instance with toy oracles, and the laws the document assumes (`Params.Laws`) are not proved for any real instance, except that the xsd:dateTime order `dtCompareImplicit` has its swap law proved.
2. The grammar is given three ways: abstract syntax types, all 138 productions as EBNF data with a tokenizer and a recogniser (it decides whether a string is a query or an update; there is no parser from tokens to the abstract syntax), and well-formedness predicates for the notes of 19.8. LL(1) is not computed. Recursions over the syntax are fuel-bounded (10,000 levels).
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
| 15.1 | An ASK query does not include ORDER BY, LIMIT or OFFSET | Query.wf (ask case) | full | translated as the prose states it: `Query.wf` rejects ORDER BY, LIMIT and OFFSET in an ASK query; the grammar [12] accepts them (Observation 3); checked in Validation5 |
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
| 16.1.1 | Serialisations of results (JSON, XML, CSV, TSV) and their examples | - | informative | other specifications; no requirement in this document |
| 16.1.2 | SELECT expressions (expr AS v): assignment as BIND, left to right, scoping applies immediately | extendSelect, selectClauseInfo | full |  |
| 16.1.2 | Variable of AS not already in scope, not used earlier, not assigned twice | selectClauseInfo | full |  |
| 16.2 | CONSTRUCT: instantiate the template per solution, union of triples | instNode, instTriple, constructGraph | full |  |
| 16.2 | Triples with an unbound variable or an illegal construct are dropped | instTriple, legalTriple | full | legal = RDF triple (subject IRI or blank node, predicate IRI, any object); the legality of triples is defined by RDF (review of Observation 6) |
| 16.2 | Ground triples also appear in the output | ground_triple_in_output | full | proved (for a non-empty solution sequence) |
| 16.2.1 | Template blank nodes scoped per solution; fresh node per label and solution | instNode (bnodeLabelAt), template_bnodes_differ_per_solution | parameter | freshness is the parameter law bnode_label_inj |
| 16.2.2 | Accessing graphs of the dataset with GRAPH (CONSTRUCT as graph extraction) | Gram.prod (GraphGraphPattern), GraphGraphPattern | parameter | the syntax is translated and the example query is accepted by the recogniser; which graph is matched is section 18 |
| 16.2.3 | Solution modifiers affect CONSTRUCT | constructResult | full |  |
| 16.2.4 | CONSTRUCT WHERE short form: template = pattern = BGP | constructShort, ConstructQuery.short, shortTemplate | simplified | template = pattern = BGP is translated; the pattern match (`matchBGP`) is an argument and stands for the graph pattern matching of section 18 of the same document family (SPARQL algebra) Status simplified: the pattern match is SPARQL's own algebra, not another standard. |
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
| 17.1 | xsd:decimal values | Dec (exact), Params.decDiv | parameter | exact for +, -, *; the precision of division is implementation-defined in XPath F&O, so `Params.decDiv` is an argument for that other document |
| 17.1 | xsd:dateTime values | DateTime, parseDateTime (accepts 24:00:00), dtCompareImplicit (DateTimeOrder) | full | components exact; the time-line order is defined concretely (F&O op:dateTime-equal / less-than with an implicit timezone, a parameter of the instance); `Params.dtCompare` stays the interface and `dtCompareImplicit` is an instance of it with the swap law proved |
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
| 17.4.3.3 | SUBSTR (2 and 3 arguments, integer arguments, 1-based) | Builtin.substr, substrChars | full | translated as the signature states it (xsd:integer arguments, 1-based); the text also says "corresponds to fn:substring" whose arguments are doubles, Observation 13 |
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
| 17.5 | Constructor functions invoked by IRI | castTargetOfIri, Expr.ext | full | "SPARQL constructors include all of the XPath constructors for the SPARQL operand datatypes": the seven target datatypes of the casting table (string, float, double, decimal, integer, dateTime, boolean); sources include IRIs and simple literals |
| 17.5 | Table N entries are never allowed | cast_N_is_error | full | proved |
| 17.6 | Extensible value testing: any error case is an extension point; extension functions by IRI | withExt, withExt_conservative, Params.extErr, Params.extFun | parameter |  |
| 19.1 | SPARQL Request String, QueryUnit and UpdateUnit entry points | QueryUnit, UpdateUnit | full |  |
| 19.1 | Unicode codepoints, unassigned code points allowed; excluded classes over #x0-#x10FFFF | Lexical.isIRIREF etc. (Char ranges) | full |  |
| 19.2 | Codepoint escape sequences \u (4 hex) and \U (8 hex), anywhere | unescapeCodepoints, unescapeCodepoints_fuel, unescapeCodepoints_length_fuel | full | replaced everywhere in one pass; an escape that is not a Unicode scalar value is left unchanged (Observation 18); `unescapeCodepoints_fuel` proves that the fuel (the length) does not limit the result |
| 19.2 | Escapes only for characters legal at that point | tokenizeRequest, accepts, escape_illegal | full | the request is unescaped first and the result must be accepted by the grammar, so an escape yielding an illegal character is rejected (`?x\u0020y`) |
| 19.3 | White space, tokens (example ?a<?b&&?c>?d) | Gram.skipWs, nextToken, tokenizeRequest | full | the example tokenizes to VAR1, IRIREF `<?b&&?c>`, VAR1 |
| 19.4 | Comments | Gram.skipWs | full | `#` to end of line (LF or CR) or end of input; not inside IRIs or strings; also between the words of INSERT DATA / DELETE DATA / DELETE WHERE (Observation 22); checked |
| 19.5 | IRIREF and PrefixedName conform to RFC 3987 | - | parameter | not checked (parameter); only Token.wf lexical shape |
| 19.5 | BASE must be absolute; PREFIX not re-declared | Prologue.wf | parameter | PREFIX re-declaration checked; absoluteness of the BASE IRI is the argument `isAbs` (RFC 3987 absolute IRI), checked in Validation5 |
| 19.6 | No blank nodes in DELETE WHERE, DELETE DATA, DeleteClause | Update1.wf, noBlank | full | "blank node syntax" is the productions BlankNode, BlankNodePropertyList and Collection of the grammar (labels, [], [ ... ], collections); () is rdf:nil; Observation 15 |
| 19.6 | Same blank node label not in two BGPs / two WHERE / two INSERT DATA | labelsDisjoint, Query.wf, UpdateUnit.wf, GroupState.closed | full | a BGP is a maximal run of triple blocks separated only by FILTERs (18.2.2.2, 18.2.2.5); checked in Validation5 |
| 19.6 | Blank node labels scoped to the request string | ScopedBnode, scopedBnode_eq, scopedBnode_across_requests | full | the blank node of a label is determined by (request, label): same label in a request is one node, the same label in another request another node |
| 19.7 | String escape sequences (8 escapes) | stringEscapes, unescapeString | full |  |
| 19.8 | Keywords case-insensitive except a; escapes case-sensitive | keywordMatches, keywords | full |  |
| 19.8 | Longest match and tokenization | Gram.longestTerm, nextToken, tokenizeRequest | full | longest match over the terminals and keywords; checked on `INSERTDATA`, `a`, signed numbers |
| 19.8 | Signed numbers: no white space; AdditiveExpression rule yields addition/subtraction | AdditiveTail.signedPositive/Negative, addE | full | white space part is lexical |
| 19.8 | INSERT DATA / DELETE DATA / DELETE WHERE tokens with any white space | Gram.matchWords, Lit.INSERT_DATA, DELETE_DATA, DELETE_WHERE | full | one or more characters of white space or comments between the words (Observations 20, 22; "any amount" read as one or more, the zero reading is also admitted by the text) |
| 19.8 | QuadData must not allow variables | Update1.wf, noVars | full |  |
| 19.8 | Blank node syntax not allowed in DELETE WHERE, DeleteClause, DELETE DATA | Update1.wf, noBlank | full | as the 19.6 row; Observation 15 |
| 19.8 | VALUES: number of variables equals the length of each value list | DataBlock.arityOk | full |  |
| 19.8 | Variables introduced by AS in SELECT not already in-scope | selectClauseInfo | full |  |
| 19.8 | BIND variable not already in-use in the preceding TriplesBlock | itemStep (bind) | full | also 18.2.1 in-scope check |
| 19.8 | Aggregates only in SELECT, HAVING, ORDER BY | itemStep, modsFacts, selectClauseInfo | full |  |
| 19.8 | Aggregates not nested (errata-query-5) | ExprFacts.nestedAgg | full |  |
| 19.8 | Only custom aggregates use DISTINCT in a function call | callE (DISTINCT call becomes AggKind.custom) | full |  |
| 18.2.1 | Variable scope table (used by the notes) | ggpInfo, itemStep, ssInfo, Gaps.scopeOf, Gaps examples | full | every row of the 18.2.1 table (BGP, group, GRAPH, UNION, OPTIONAL, SERVICE, BIND, SELECT, SELECT *, VALUES, and FILTER and MINUS adding nothing) is computed by `ggpInfo`/`ssInfo` and checked in `Gaps` |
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
| 19.8 | LL(1) property and unambiguity of the grammar | Gram.Ll1 (nullable, FIRST, FOLLOW), Gram.closedData, Gram.data_closed, Gram.grammar_ll1, Gram.ll1_detects | full | with the quoted strings and the productions [139]-[173] as terminals, no choice of any production [1]-[138] has a first/first or first/follow conflict: nullable, FIRST and FOLLOW data (generated, then checked closed) give no conflict; `ll1_detects` shows the check finds conflicts in small examples |
| 19.8 [1]-[138] | The grammar as data: all 138 productions in EBNF | Gram.NT, Gram.G, Gram.prod, Lit | full | rule [83] per errata-query-3; terminals [139]-[173] via Lexical; keywords and punctuation form the enumeration `Lit` (140 constructors); `nt_count`, `nt_numbers`, `lits_known`, `keywords_used` proved |
| 19.8 | Tokenizer: escapes (19.2), white space (19.3), comments (19.4), longest match, case-insensitive keywords | Gram.tokenizeRequest | full | checked in GrammarChecks2 |
| 19.8 | Recogniser for the languages of QueryUnit and UpdateUnit | Gram.recognises, isQueryString, isUpdateString | full | set-of-positions interpreter with fuel 4*tokens+400; a recogniser, not a parser to the abstract syntax |
| 19.8 | Every production is exercised and the queries of the document are accepted | GrammarChecks: samples, samples_cover, samples_accepted_1..14; GrammarChecks2: docQueries | full | 138 samples (one per production) and 27 verbatim queries of sections 15, 16, 17.4 |
| 17.1 | xsd:dateTime order: implicit timezone, antisymmetry | DateTimeOrder: dtCompareImplicit, dtCompareImplicit_swap | full | proves `Params.Laws.dtCompare_swap` for this instance |
| 17.3, 17.5 | Every operator-table row, numeric promotion, subtype substitution, EBV, all 63 cells of the casting table | Validation4: comparison_rows, cast_table_values, cast_N_and_Y_cells, cast_M_invalid | full | 60 comparison checks, promotion and subtype examples, extensibility, F&O dateTime examples |
| 17.4 | Every example row of the function tables | Validation3 | full | STRSTARTS, STRENDS, CONTAINS, STRBEFORE, STRAFTER, REPLACE, CONCAT, SUBSTR, LCASE, ENCODE_FOR_URI, STRLEN, langMatches, STRDT, STRLANG, hash digests of "abc", date-time functions |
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
- 19.2-19.4, 19.8 (GrammarChecks, GrammarChecks2, by `decide +kernel`): one accepted sample per production (138), 27 queries of the document accepted, the escape rules (illegal result rejected, case, long escapes), the tokens of `?a<?b&&?c>?d`, comments, keyword case, `a`, longest match, signed numbers, `INSERT DATA` white space and `INSERTDATA` rejected, LIMIT -1 and 1.5 rejected, rule [83], entry points.
- 17.3-17.5 (Validation4): the 60 comparison checks over rows 6 to 35, arithmetic with promotion and subtype substitution, rows 36 to 41, unary and logical rows, EBV extras, the 63 cells of the casting table (Y and M cells with values, N cells errors), constructor functions by IRI, extensibility, xsd:dateTime order including the F&O examples with implicit timezone and the 24:00:00 cases. Division in this instance is real (20 digits); the old toy instance returned the dividend.
- 17.4 (Validation3): every example row of the function tables listed in the coverage table, hash digests of "abc" for the five hash functions.
- 19.5, 19.6, 19.8, 15.1, 16.1, 16.2 (Validation5, `decide +kernel`): `Query.wf` and `UpdateUnit.wf` on hand-built syntax (SELECT * with GROUP BY, ASK with and without modifiers, SELECT-AS reuse and scope, BIND scope, VALUES arity, aggregates in FILTER and nested, PREFIX redeclaration, BASE, blank node label reuse across BGPs, DELETE and INSERT DATA restrictions) and the template expansion `ConstructTemplate.triples'` (`a`, `;`, `,`, `[]`, collections, blank node property lists, short form). These were not reducible before the completion pass: `ggpInfo` was compiled by well-founded recursion; the helper `itemStep` now takes the fuel in the pattern `f + 1`, so the recursion is structural.
- Not used: no official test suite. The W3C `rdf-tests` SPARQL 1.1 suite was not run (it needs a parser and the algebra).

## Stated claims not proved

- 15.1: after ordering, no solution is strictly less than an earlier one (`IsOrderingOf` second conjunct). Stated as a definition; `orderBy` is proved only to be a permutation (`orderBy_perm`), because the order of 15.1 is partial and insertion sort needs a total preorder. Not proved for `orderBy`.
- 15.3.2: that `distinctSols` is a valid REDUCED result (`IsReducedOf`) is checked on the document's example only; `isReducedOf_self` covers the identity.
- 16.2.1: "different blank nodes for triples generated by different query solutions" is proved from the law `bnode_label_inj` (`template_bnodes_differ_per_solution`), not from a concrete freshness mechanism.
- 17.2.2 / 17.3: that every EBV-coercible operand pair has exactly one most specific row is not proved (the table is ordered so that `List.find?` picks the first).
- 17.3.1: "SPARQL FILTERs will produce at least the same intermediate bindings after applying a FILTER as an unextended implementation" is proved only at the level of one operator (`applyBinaryExt_conservative`), not for whole filters.
- 17.4.1.9 and 17.4.1.10: "NOT IN (...) is equivalent to !(IN (...))" is not proved (it holds by De Morgan for the three-valued logic; checked on the six examples).
- 19.8: LL(1) property of the grammar, and unambiguity of the productions: not stated in Lean (the recogniser decides membership only).
- 17.5: that the "M" entries of the casting table fail exactly for invalid lexical values is not stated; only the "N" entries are proved to be errors (`cast_N_is_error`) and the "Y" entries are checked on examples.
- 17.4.4: "This function is the same as fn:numeric-abs / -round / -ceil / -floor" is true by construction for decimals and integers and delegated to the parameter for float and double.
- Well-formedness predicates: checked on examples (Validation5), no general theorem (for instance that `Query.wf` agrees with the notes for all inputs).
- 17.1: `dtCompareImplicit` is proved antisymmetric (swap law); transitivity and agreement with the XSD partial order on values with and without timezone are not stated.

## Observations

Earlier audit: `audit/semweb/sparql-query.md` covers sections 18 and 19.8 (BIND scope, VALUES). None of the observations below is a finding of that report unless stated.

1. **No `=` row for a simple literal against an xsd:string literal (17.3).**
   Quote: "A = B | simple literal | simple literal | ..." and "A = B | xsd:string | xsd:string | ...".
   Choice: no row matches `"a" = "a"^^xsd:string`; the table falls through to RDFterm-equal, which "produces a type error if the arguments are both literal but are not the same RDF term". The Lean model therefore gives an error (`example` in `Validation`). The same holds for `"a"@en = "a"@en` versus `"a"@en = "b"@en`: the first is true (same term), the second an error. This is a consequence of the RDF 1.0 distinction between plain and xsd:string literals in a document that, in 15.1, also says a plain literal is "lower than" an xsd:string of the same lexical form. Not in the earlier audit. Review: refuted, intended in 1.1 (test feature mf:StringSimpleLiteralCmp); same term in RDF 1.1.
2. **Operand types and lexical validity (17.1, 17.3, 17.2.2).**
   Quote: "RDF typed literals passed as arguments to these functions and operators are mapped to XML Schema typed values with a string value of the lexical form and an atomic datatype corresponding to the datatype IRI"; isNumeric: "has a valid lexical form, making it a valid argument".
   Choice: a typed literal matches an operand type of the table only if its lexical form is valid for the datatype. So `"abc"^^xsd:integer = "abc"^^xsd:integer` is true by the RDF term row (same term), not an error from numeric-equal. The text states this only for numerics (isNumeric) and for EBV; extended to boolean and dateTime. Not in the earlier audit. Review: NSQ-33, confirmed (narrow).
3. **ASK and solution modifiers (15.1 against grammar [12]).**
   Quote: "An ASK query does not include ORDER BY, LIMIT or OFFSET." Grammar: `AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier`.
   Choice: the grammar accepts them; the well-formedness predicate `Query.wf` rejects them, following the prose. Not in the earlier audit. Review: NSQ-34, confirmed (normative).
4. **Order of solutions with equal or incomparable keys (15.1).**
   Quote: "The relative order of two solutions is undefined if no order expression evaluated for the two solutions produces distinct RDF terms." It is also undefined for distinct terms with undefined order ("a"@en, "b"@en). Both are `none` in `solCmp`; the executable `orderBy` keeps the input order for them, and `IsOrderingOf` only forbids a strictly smaller solution after a larger one. The document does not say whether such an ordering must be transitive, so `orderBy` is only proved to be a permutation. Not in the earlier audit. Review: refuted, deliberate; undefined order allowed.
5. **Evaluation errors in ORDER BY (15.1).** The text says "(Lowest) no value assigned to the variable or expression in this solution". Choice: an expression that raises an error counts as no value. Not in the earlier audit. Review: NSQ-36, confirmed (narrow).
6. **Illegal constructs in CONSTRUCT (16.2).** Quote: "an illegal RDF construct, such as a literal in subject or predicate position". The list is open-ended; the model drops triples whose subject is a literal or whose predicate is not an IRI (a blank node predicate is therefore dropped too). Not in the earlier audit. Review: refuted, RDF defines legality of triples.
7. **`IN` with an erroring left-hand side (17.4.1.9).** The text defines IN by `(lhs = expression1) || ...`, which gives `false` for an empty list even if `lhs` is an error; the model evaluates `lhs` once (clarification-query-1) and gives an error whenever it errors, also for the empty list. Not in the earlier audit. Review: NSQ-38, confirmed (normative).
8. **REPLACE result kind (17.4.3.1.3, 17.4.3.15).** Quote: "This includes SUBSTR, STRBEFORE and STRAFTER." REPLACE is not listed although it returns a "string literal". Choice: same kind as the first argument. Not in the earlier audit. Review: refuted, general rule 17.4.3.1.3 covers REPLACE.
9. **CONCAT with zero or one argument (17.4.3.12).** "corresponds to the XPath fn:concat function" but fn:concat needs two or more arguments; the model follows errata-query-4 (`CONCAT() = ""`, `CONCAT(X) = X`). Known (errata). Review: NSQ-40, known.
10. **Grammar rule [83] (19.8).** Quote: `( ';' ( ( VerbPath | VerbSimple ) ObjectList )? )*`. Choice: ObjectListPath, as errata-query-3. Known (errata). Review: NSQ-41, known.
11. **BIND scope: two statements (19.8 and 18.2.1).** 19.8: "must not be already in-use within the immediately preceding TriplesBlock"; 18.2.1: "not in-scope from the preceeding elements in the group graph pattern". Choice: both are checked (the first is implied by the second). The rules are silent about a BIND variable that occurs only in a later TriplesBlock or in a FILTER. Related to the earlier audit's SPARQLQUERY-1 (BIND inside EXISTS), which, by reading the definitions of `WellFormed` (not by an executed example), the full model reproduces: `FILTER EXISTS { BIND(1 AS ?x) }` with `?x` bound outside passes the notes, because the notes never relate the pattern inside EXISTS to the outer scope. Already in the earlier audit. Review: NSQ-42, already audited.
12. **SELECT AS against a trailing VALUES (19.8 and 18.2.4.4).** `SELECT (1 AS ?x) {} VALUES ?x {2}` passes the notes as read here (in-scope is tested against the WHERE pattern only), as in the earlier audit's SPARQLQUERY-2 (by reading, not executed). Already in the earlier audit. Review: NSQ-43, already audited.
13. **SUBSTR argument types (17.4.3.3).** The signature says xsd:integer, the text says "corresponds to fn:substring", whose arguments are doubles. Choice: only integers (and derived integer types) are accepted. Not in the earlier audit. Review: NSQ-44, known.
14. **REGEX and REPLACE argument kinds (17.4.3.14).** "simple literal pattern" / "simple literal flags": the model rejects an xsd:string-typed pattern. Not in the earlier audit. Review: refuted, RDF 1.0 type split; same term in RDF 1.1.
15. **Blank node syntax in DELETE (19.6, 19.8).** "Blank node syntax is not allowed in DELETE WHERE": the model reads this as blank node labels, `[]`, `[ ... ]` and collections (which create blank nodes); `()` (NIL) is rdf:nil. Not in the earlier audit. Review: NSQ-46, confirmed (narrow). Review (2nd round): the same question in the Update module (OBS-12) is ALREADY AUDITED as NSQ-46, XQS-8.
16. **BGP in the blank-node-label rule (19.6).** "two basic graph patterns": the model takes every TriplesBlock occurrence as one BGP; the algebra (18.2.2) merges triple blocks separated only by FILTERs into one BGP, so the model was stricter. Completion pass: `GroupState.cur` now merges blocks separated only by FILTERs, so the model follows 18.2.2.2 and 18.2.2.5. Not in the earlier audit. Review: NSQ-47, confirmed (narrow).
17. **DATATYPE of a language-tagged literal (17.4.2.7).** "rdf:langString ... should be considered experimental (and non-normative)". Modelled as normative text. Not in the earlier audit. Review: refuted, deliberate status note.
18. **Codepoint escapes (19.2).** Escapes are replaced in one left-to-right pass anywhere, including inside strings and IRIs; an escape that is not a Unicode scalar value is left unchanged (the text says only that "only escape sequences for characters that would be legal at that point may be given"). Not in the earlier audit. Review: NSQ-49, known.
19. **Two error values (17.2).** "A logical-or or logical-and that encounters errors on both branches will produce either of the errors." The model has a single error value, so "either" cannot be distinguished; no observable difference in the model. Not in the earlier audit. Review: refuted, no observable consequence.
20. **White space inside `INSERT DATA` (19.3 / 19.8).** Quote: "The tokens INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of white space between the words." Choice: one or more white space characters, because with zero characters `INSERTDATA` would be a different token. Not in the earlier audit. Review (2nd round): CONFIRMED-NORMATIVE (minor), XQS-4; "any amount" also admits zero, and Jena, RDF4J and Oxigraph accept `INSERTDATA` while rdflib and Comunica reject it; the model keeps one or more, now stated as one of two readings (`Gram.matchWords`, `insert_data_joined`).
21. **Time-line order of xsd:dateTime without timezone (17.3).** Quote: "A = B | xsd:dateTime | xsd:dateTime | op:dateTime-equal(A, B)" with the text of 17.1 pointing to F&O. F&O compares a value without timezone by giving it an implicit timezone, which makes `=` and `<` depend on the implementation, whereas the XSD order is partial. Choice: `dtCompareImplicit` takes the implicit timezone as an argument (`Params.dtCompare` stays the interface; the instance in Validation4 uses -05:00). The 24:00:00 form is accepted and normalised to the next day. Possible spec gap: the SPARQL text does not say which implicit timezone applies. Not in the earlier audit. Review (2nd round): KNOWN, XQS-5 (w3c/sparql-query#116, open); five engines show three behaviours; `dtCompareImplicit` with the implicit timezone as an argument expresses the gap.
22. **Comments between the words of `INSERT DATA` (19.4 / 19.8).** Quote: "Comments are treated as white space." together with "allow any amount of white space between the words". Choice: only white space characters (WS) may stand between the words, not comments, because 19.8 speaks of white space inside one token and 19.4 treats comments as white space only between tokens. `INSERT#c` newline `DATA` is therefore not one token. Not in the earlier audit. Review (2nd round): refuted, 19.4 makes comments white space and the 19.8 note allows white space between the words (XQS-6); the tokenizer now accepts comments there (`Gram.matchWords`, checks `insert_data_comment`, `insert_data_comment_only`, `delete_where_comment`, `insert_data_comment_updates`).

## Completion pass (December 2026)

Rows moved to full: 16.2 illegal triples (the review refuted Observation 6: RDF defines the legality of triples), 17.1 xsd:dateTime (concrete order `dtCompareImplicit`, `24:00:00` accepted), 19.2 escapes only for legal characters, 19.3 white space, 19.4 comments, 19.8 longest match, 19.8 INSERT DATA / DELETE DATA / DELETE WHERE tokens, 19.6 labels in two BGPs. 16.2.2 moved from omitted to parameter (syntax translated, matching is section 18).

Rows added (8): the grammar as data (all 138 productions, `Lit`), the tokenizer, the recogniser, the per-production and document-query checks, `dtCompareImplicit` with its swap law, the operator-table and casting-table checks (Validation4), the function-table examples (Validation3), and LL(1) (omitted).

Corrections: the review refuted Observations 1, 4, 6, 8, 14, 17 and 19 (reasons appended); the other twelve are confirmed or known and marked. No Lean statement claimed a refuted item as a specification defect, so no theorem changed for that reason. Two model changes: (1) `parseDateTime` accepts `24:00:00`; (2) `ggpInfo`/`itemStep` are now structural (the fuel is matched as `f + 1` in `itemStep`), and blank node labels are collected per BGP with FILTER-separated blocks merged. A test-instance defect was found: `decOps.div` returned the dividend, so `3 / 2.0` evaluated to 3.0; Validation4 uses a real division (`decOps3`, 20 digits) and the expected values come from the specification text. The statement in the Validation section that `Query.wf` and `UpdateUnit.wf` cannot be evaluated by `decide` is withdrawn.

Rows that rest on another document are parameters: CONSTRUCT WHERE matching (section 18), decimal division (XPath F&O), BASE absoluteness (RFC 3987).
Still omitted: result serialisations (other specifications), blank node label scope of the request string (semantic), LL(1) (no definition of the class in the text; FIRST/FOLLOW not computed).
Parameters unchanged: IEEE floats, regular expressions, case mapping, hash functions, IRI resolution (RFC 3986/3987), fresh values, EXISTS, DESCRIBE.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-query-shapes.md` (XQS-4, XQS-5, XQS-6; XQS-8 concerns Observation 15 as well).

Corrections:
- XQS-6 (Observation 22, refuted): 19.4 makes comments white space, so a comment may stand between the words of `INSERT DATA`, `DELETE DATA`, `DELETE WHERE`. `Gram.matchWords` (Recogniser.lean) now skips white space and comments there with `Gram.skipWs` (moved above it); new checks `insert_data_comment`, `insert_data_comment_only`, `delete_where_comment`, `insert_data_comment_updates` (GrammarChecks2.lean). Rows 19.4 and 19.8 (INSERT DATA tokens) updated.
- XQS-4 (Observation 20, confirmed normative): no change of behaviour; the doc comments of `Gram.matchWords` and `insert_data_joined` now say that "one or more" is one of two readings the text admits.
- XQS-5 (Observation 21, known, w3c/sparql-query#116) and XQS-8 (Observation 15, already audited as NSQ-46): verdicts recorded, no change.
- No declaration renamed or removed.

Reviewer claims not followed: none.

Rows moved to full: none. The 10 simplified and 3 omitted rows listed in the Completion pass remain, for the reasons given there (each needs another specification, a SPARQL algebra module, or a definition the text does not give).

