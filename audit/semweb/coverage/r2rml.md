# R2RML: RDB to RDF Mapping Language: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| R2RML: RDB to RDF Mapping Language | W3C Recommendation 27 September 2012 | https://www.w3.org/TR/r2rml/ | `semweb-audit-scratch/full/r2rml/src/r2rml.html` (text: `r2rml.txt`) |
| RDB2RDF Errata | $Id 2012/09/13; R2RML section empty | https://www.w3.org/2001/sw/rdb2rdf/errata.html | `semweb-audit-scratch/full/r2rml/src/errata.html` |
| RFC 3987 (IRIs), for `iunreserved` / `ucschar` | January 2005 | https://www.rfc-editor.org/rfc/rfc3987.txt | `semweb-audit-scratch/full/r2rml/src/rfc3987.txt` |
| RFC 3986 (URI generic syntax), §5.2–§5.4 and Appendix B, for the §4 resolution claim | January 2005 | https://www.rfc-editor.org/rfc/rfc3986.txt | `semweb-audit-scratch/full/r2rml/src/rfc3986.txt` |
| R2RML and Direct Mapping Test Cases (sample D000, D001, D012, D013) | test suite, 2012 | https://www.w3.org/2001/sw/rdb2rdf/test-cases/ (files at dvcs.w3.org/hg/rdb2rdf-tests) | `semweb-audit-scratch/full/r2rml/complete/tc/` |

Lean: `Owl2Verify/SemWeb/Full/R2rml.lean` importing `R2rml/Core.lean`, `R2rml/Mapping.lean`,
`R2rml/Output.lean`, `R2rml/Graph.lean`, `R2rml/Examples.lean`, `R2rml/Resolve.lean`,
`R2rml/Completion.lean` (namespace `Owl2Verify.SemWeb.Full.R2rml`; the last file uses
`...R2rml.Completion`).

## Summary

- 133 inventory rows: 113 full, 1 simplified, 17 parameter, 0 omitted, 2 informative (permissions).
  The one simplified row is the §4.3 data-error abort (whole-dataset abort; "as early as possible" is not modelled).
- 3,555 lines of Lean in eight files; 110 theorems (no `example`s), all closed with `decide`,
  `rfl`, `simp` or short structural proofs; axioms used: `propext`, `Classical.choice`,
  `Quot.sound` only. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`.
- The whole pipeline is executable: an R2RML mapping graph (a list of RDF triples) is read
  into an abstract mapping (`readMapping`, with shortcut expansion), checked against the MUST
  clauses (`checkMapping`), and run against a database through a SQL-connection parameter
  (`generate`, `outputDataset`, `dataValidator`). The §2 running example produces exactly the
  §2.2 output.
- Three most important limits:
  1. SQL itself is a parameter: query evaluation (`SqlConnection.exec`), SQL query
     validity, the SQL `<identifier>` grammar beyond the informative §5 summary (reserved
     words, full Unicode classes), and SQL-to-string conversion (`SqlValueEnv`). The
     examples use a toy evaluator; R2RML views are given by their recorded results, and the
     §7.7 `same-term` query is not evaluated by the toy.
  2. IRI and language-tag syntax (RFC 3987 absolute IRI, BCP 47) and XSD lexical spaces are
     parameters; the examples use approximate checks. The IRI-safe version (§7.3) is,
     however, a full transcription of RFC 3987 `iunreserved` plus UTF-8 percent-encoding.
  3. Turtle (§4.2) is not parsed; mapping documents are given as RDF graphs. Default mapping
     generators (§4.4) are modelled with the Direct Graph as a parameter, since the Direct
     Mapping is another specification.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| §1.1 | Namespace prefixes rr, rdf, rdfs, xsd | `rrNs`, `rdfNs`, `rdfsNs`, `xsdNs`, `rr`, `xsd`, `rdfType` | full | `ex:` in `Examples.ex` |
| §3 | R2RML defined for Core SQL 2008; processors may deviate | `SqlConnection` | parameter | SQL dialect is whatever `exec` implements |
| §3 | SQL version identifiers indicate the SQL version | `LogicalTable.r2rmlView` (`sqlVersions`) | full | |
| §4 | "An R2RML mapping ... consists of one or more triples maps" | `Mapping`, `checkMapping`, `readMapping` | full | |
| §4 | Input database; R2RML processor provides access to the output dataset | `generate`, `outputDataset` | full | |
| §4 | Execution environment: SQL connection (read privileges, default catalog and schema) | `SqlConnection` | parameter | privileges/authentication out of scope (spec says so) |
| §4 | Base IRI MUST be valid IRI; SHOULD NOT contain ?/#; SHOULD end in / | `baseIRIMust`, `baseIRIShould`, `shouldWarnings` | full | IRI validity is a parameter |
| §4 | Relative IRIs made absolute by concatenation | `termGenerationRules` (IRI branch) | full | |
| §4 | Concatenation equals RFC 3986 §5.2 resolution under four conditions | `concatEqualsResolution`, `rfc3986Resolve`, `concat_eq_resolution_cases`, `concat_ne_resolution_colon`, `concat_ne_resolution_dotbase` | full | both algorithms and the conditions transcribed; equivalence checked on 10 cases, not proved in general; fails for a colon in the first segment (O14) |
| §4 | Data validator MUST report all data errors raised while generating the output | `dataValidator` | full | |
| §4 | Processor MAY include a data validator | `dataValidator` | informative | a permission; the validator itself is `dataValidator` |
| §4.1 | Mapping graph = RDF graph representing a mapping | `readMapping` | full | |
| §4.1 | R2RML vocabulary = rr: IRIs defined in the spec | `rrVocabulary`, `rrVocabulary_size` | full | 12 classes + 25 properties + 5 other terms |
| §4.1 | SHOULD NOT include undefined rr: IRIs | `undefinedRrIRIs` | full | |
| §4.1 | SHOULD NOT use rr: IRIs where not allowed | `disallowedRrUses`, `example_4_1_disallowed` | full | allowed uses collected from every clause of §5–§9, §11, B.3 (properties as predicates; classes as rdf:type objects; term types; rr:SQL2008; rr:defaultGraph via rr:graph or as a graph map's constant) |
| §4.1 | SHOULD contain only mapping components referenced by some triples map | `unusedComponents`, `reachable` | full | reachability with fuel = number of triples + 1 (sufficient) |
| §4.1 | MAY contain other triples; MAY name and reuse components | `readMapping` (node-based reading ignores non-rr triples) | full | |
| §4.1 | The 12 R2RML classes and their subclass statements | `RrClass`, `subClassAxioms` | full | |
| §4.1 | Explicit typing is OPTIONAL and has no effect on processors | `readMapping` never reads rdf:type; `stripRrTyping`, `objs_stripRrTyping`, `typing_has_no_effect_2` | full | property lookups proved unaffected in general; end-to-end equality checked on the §2 mapping with eight typings; no general `readMapping` theorem |
| §4.1 | Resource SHOULD NOT be typed with a class whose definition it does not meet | `badTypings`, `meetsClass` | full | |
| §4.2 | Mapping document = Turtle; media type text/turtle; .ttl; processors SHOULD accept Turtle | `mappingMediaType`, `recommendedContentType`, `mappingFileExtension`, `readMappingDocument`, `AcceptsTurtle`, `readMappingDocument_accepts` | parameter | Turtle parsing (the other standard) is the argument `parseTurtle`; the SHOULD is the predicate `AcceptsTurtle` on processors; the MAY on other syntaxes restricts nothing |
| §4.3 | Data error definition and its two conditions (invalid IRI, ill-typed override) | `DataError`, `termGenerationRules` | full | |
| §4.3 | Processor MUST abort operations touching a data error; MAY give partial access; SHOULD report early | `outputDataset`, `generate` (`.ds` = partial access) | simplified | whole-dataset abort; "as early as possible" not modelled |
| §4.3 | Data errors do not make a mapping non-conforming | `checkMapping` (data-independent) | full | |
| §4.4 | Default mapping generator; SHOULD produce the Direct Graph; MAY reuse blank nodes for duplicate rows | `DefaultMappingGenerator`, `ShouldGiveDirectGraph` | parameter | the Direct Graph [DM] and the processor run are parameters; duplicate-row relaxation = non-injective blank-node relabelling allowed |
| §4.4 | Generators MUST document whether duplicate rows are preserved | `DefaultMappingGenerator.preservesDuplicateRows` | full | the documented answer is a field and governs `ShouldGiveDirectGraph` |
| §5 | Logical table = SQL base table or view, or R2RML view | `LogicalTable` | full | |
| §5 | Every logical table has an effective SQL query | `LogicalTable.effectiveSqlQuery`, `SqlQuery.render` | full | |
| §5 | Logical table row | `Row`, `ResultSet.toRows` | full | |
| §5 | Column name MUST be a valid SQL identifier, unqualified | `isValidIdent`, `checkTermMap` | full | |
| §5 | SQL identifier MUST match `<identifier>` of [SQL2]; comparison by [SQL2] rules | `parseIdent`, `SqlIdent.normal`, `identEq`, `IdentClasses` (`isReserved`), `example_5_reserved` | parameter | informative §5 summary transcribed; reserved words, Unicode classes and case folding are parameters ([SQL2] is not freely available; ASCII instance) |
| §5.1 | SQL base table or view: exactly one rr:tableName | `readLogicalTable` | full | |
| §5.1 | rr:tableName MUST be a valid schema-qualified name naming an existing table | `parseSchemaQualified`, `checkLogicalTable` | full | existence = `exec` succeeds |
| §5.1 | Schema-qualified name: 1–3 identifiers; defaults from the connection | `splitDots`, `parseSchemaQualified`, `resolveSchemaQualified` | full | |
| §5.1 | Effective SQL query `SELECT * FROM {table}` | `SqlQuery.selectStarFrom` | full | |
| §5.2 | R2RML view: exactly one rr:sqlQuery, a literal | `readLogicalTable` | full | |
| §5.2 | SQL query MUST conform to `<direct select statement: multiple rows>` and be executable | `SqlSyntaxEnv.isDirectSelectMultipleRows`, `checkSqlQuerySyntax`, `checkLogicalTable` (exec succeeds) | parameter | SQL grammar is [SQL2]; parameter |
| §5.2 | OPTIONAL trailing semicolon and OPTIONAL surrounding white space ([TURTLE] WS) | `turtleWS`, `sqlQueryBody`, `example_5_2_body` | full | white space before the semicolon also removed (SQL separator) |
| §5.2 | Result MUST NOT have duplicate column names | `noDuplicateColumns`, `checkLogicalTable` | full | |
| §5.2 | Derived columns SHOULD be named (COUNT example SHOULD NOT be used) | `SqlSyntaxEnv.unnamedDerivedColumns`, `derivedColumnWarnings`, `example_5_2_unnamed` | parameter | recognising unnamed derived columns needs an SQL parser |
| §5.2 | Unqualified objects in the query use default catalog/schema | `SqlConnection.defaultCatalog/defaultSchema` | parameter | |
| §5.2 | rr:sqlVersion MAY, values MUST be IRIs; rr:SQL2008 | `readLogicalTable`, `checkLogicalTable`, `rrOtherTerms` | full | |
| §5.2 | Effective SQL query of an R2RML view = value of rr:sqlQuery | `SqlQuery.text` | full | |
| §6 | Triples map MUST have exactly one rr:logicalTable | `readTriplesMap` | full | |
| §6 | Exactly one subject map (rr:subjectMap or rr:subject) | `readTriplesMap` after `expandShortcuts` | full | |
| §6 | Zero or more rr:predicateObjectMap, values MUST be predicate-object maps | `readTriplesMap`, `readPOM` | full | |
| §6 | Referenced columns of all term maps MUST exist in the logical table | `checkTermMap` | full | |
| §6.1 | Subject map is a term map | `SubjectMap.tm` | full | |
| §6.2 | rr:class MAY; values MUST be IRIs; rdf:type triples per class | `SubjectMap.classes`, `readSubjectMap`, `checkTriplesMap`, `rowStep` | full | |
| §6.3 | One or more predicate maps (rr:predicateMap or rr:predicate) | `readPOM`, `checkTriplesMap` | full | |
| §6.3 | One or more object maps / referencing object maps (rr:objectMap or rr:object) | `readPOM`, `readObjectMap` | full | |
| §6.3 | Predicate map and object map are term maps | `PredicateObjectMap` | full | |
| §7 | RDF term = IRI, blank node or literal | `Term` | full | RDF 2004 plain/typed literals |
| §7 | Term map is a function from a row to its generated RDF term | `generatedRdfTerm` | full | |
| §7 | Subject / predicate / object / graph maps | `Position` | full | |
| §7 | Term map MUST be exactly one of constant / column / template valued | `TermMapValue`, `readTermMap` | full | |
| §7 | Referenced columns of a term map | `TermMap.referencedColumns` | full | |
| §7.1 | Constant-valued: exactly one rr:constant; constant value | `TermMapValue.constant`, `readTermMap` | full | |
| §7.1 | Constant MUST be IRI (subject, predicate, graph) or IRI/literal (object) | `checkTermMap` | full | |
| §7.1 | Referenced columns of constant-valued term map = ∅ | `TermMap.referencedColumns` | full | |
| §7.1 | Constant shortcut table (4 rows) | `shortcutTable`, `expandShortcuts`, `freshOk` | full | fresh blank nodes `r2rml-shortcut-i` |
| §7.1 | Constant term map ignores the row | `constant_ignores_row` | full | proved |
| §7.2 | Column-valued: exactly one rr:column; MUST be valid column name; column value | `readTermMap`, `checkTermMap`, `columnValue` | full | |
| §7.2 | Referenced columns = {rr:column value} | `TermMap.referencedColumns` | full | |
| §7.3 | Template-valued: exactly one rr:template; MUST be a valid string template | `readTermMap`, `isValidTemplate` | full | |
| §7.3 | Template syntax: braces enclose valid column names; escaped braces; escaped backslashes | `parseTemplateAux`, `parseTemplate` | full | |
| §7.3 | SHOULD have at least one pair of unescaped braces | `templateHasBraces`, `shouldWarnings` | full | |
| §7.3 | SHOULD separate pairs by a safe separator | `safeSeparatorsOk` | full | data-dependent check over given values |
| §7.3 | Template value algorithm | `templateValueSegs`, `templateValue` | full | |
| §7.3 | IRI-safe version (non-`iunreserved` chars → UTF-8 → percent-encode) | `isUcschar`, `isIunreserved`, `pctOctet`, `iriSafe`; `TermEnv.iriSafeFn` | full | concrete RFC 3987 transcription, used through a parameter field |
| §7.3 | Sub-delims are safe separators for IRIs | `example_7_3_subdelims` | full | |
| §7.3 | Referenced columns of a template | `TermMap.referencedColumns` | full | |
| §7.4 | Term type from rr:termType; MUST be IRI and one of the allowed values per position | `TermType`, `allowedTermTypes`, `TermMap.termTypeOf`, `checkTermMap` | full | |
| §7.4 | Default term type (Literal for object maps that are column-valued / have language / datatype; else IRI) | `TermMap.termTypeOf` | full | "column-based" read as column-valued (O7) |
| §7.4 | Constant-valued term maps have no term type; rr:termType has no effect | `TermMap.termTypeOf` (= `none`), `generatedRdfTerm` | full | |
| §7.4 | rr:IRI term maps cause data errors on invalid IRIs | `termGenerationRules` | full | |
| §7.5 | Specified language tag MAY on Literal term maps; MUST be valid language tag | `TermMap.language`, `checkTermMap` | full | tag validity is a parameter; "only on rr:Literal" check is derived |
| §7.5 | Language tag produces language-tagged plain literals | `termGenerationRules` | full | |
| §7.6 | Datatypeable term map | `TermMap.isDatatypeable` | full | |
| §7.6 | rr:datatype MAY; MUST be IRI; ≤ 1; MUST NOT on non-datatypeable | `TermMap.datatype` (Option), `readTermMap`, `checkTermMap` | full | |
| §7.6 | Implicit SQL datatype (CHARACTER VARYING for templates, column type otherwise) | `implicitSqlDatatype` | full | |
| §7.7 | Inverse expression: string template; OPTIONAL; ≤ 1; on column/template term maps | `TermMap.inverseExpression`, `readTermMap`, `checkTermMap` | full | |
| §7.7 | Column references MUST be valid column names existing in t | `inverseColumnRefs`, `checkTermMap` | full | |
| §7.7 | instantiation(r) | `instantiation` | full | NULL rendered as `NULL` |
| §7.7 | same-term(r) query `SELECT * FROM ({query}) AS tmp WHERE {expr}` | `sameTermQuery`, `SqlQuery.selectWhere` | full | |
| §7.7 | MUST condition: same-term(r) = rows with the same generated term | `InverseExpressionHolds` | full | Prop; not evaluated in examples (toy SQL has no WHERE) |
| §7.7 | Quoted and escaped data value (`<literal>` / `<null specification>`) | `SqlValueEnv.quoteAndEscape` | parameter | |
| §8 | Referencing object map: exactly one rr:parentTriplesMap (MUST be a triples map); MAY rr:joinCondition | `RefObjectMap`, `readObjectMap`, `checkTriplesMap` | full | |
| §8 | Join condition: exactly one rr:child / rr:parent; MUST exist in child / parent logical tables | `JoinCondition`, `readJoin`, `checkTriplesMap` | full | |
| §8 | Child query, parent query | `childQuery`, `parentQuery` | full | wording "term map containing" read as triples map (O3) |
| §8 | MUST have ≥ 1 join condition if child and parent queries differ | `checkTriplesMap` | full | "identical" = same rendered string |
| §8 | Joint SQL query (with / without join conditions) | `jointSqlQuery`, `SqlQuery.render` | full | |
| §9 | Subject maps and POMs MAY have graph maps (rr:graphMap / rr:graph) | `SubjectMap.graphMaps`, `PredicateObjectMap.graphMaps`, readers | full | |
| §9 | Graph maps are term maps; target graphs from graph maps | `rowStep`, `pomStep`, `romRowStep` | full | |
| §9 | rr:defaultGraph → default graph | `addToTargets` | full | |
| §9.1 | Blank nodes scoped to a single graph | `Dataset` (separate graphs) | full | identifiers are per graph by representation |
| §10.2 | Natural RDF literal (character types, table, cast to string fallback) | `naturalRdfLiteralWith`, `naturalRdfLiteral` | full | |
| §10.2 | Natural-mapping table (9 rows incl. INTERVAL undefined) | `SqlType`, `naturalTableRow` | full | |
| §10.2 | Lexical-form choice; MUST be consistent; MAY be canonical | `SqlValueEnv.lexicalForm`, `Consistent`, `ChoosesCanonical` | parameter | stated as hypotheses |
| §10.2 | Extensions behave as additional table rows | `SqlValueEnv.extensionRow`, `SqlValueEnv.tableRow`, `naturalRdfDatatypeE`, `example_10_2_extension` | parameter | extension rows are implementation-defined; used by the natural literal and by the §11.2 datatype comparison |
| §10.2 | Lexical transformation column (informative): hexBinary mapping, lower-case booleans, TIMESTAMP space → T | `hexBinaryLex`, `booleanLex`, `timestampLex`, `example_10_5` | full | informative; the `lexicalForm` parameter remains the normative hook |
| §10.2 | Natural RDF datatype | `naturalRdfDatatype` | full | |
| §10.2 | Natural RDF lexical form (SHOULD canonical) | `naturalRdfLexicalForm` | full | |
| §10.2 | Canonical RDF lexical form (MUST canonical) | `canonicalRdfLexicalForm`, `natural_eq_canonical_of_choosesCanonical` | full | |
| §10.2 | Cast to string (implementation-dependent, undefined for some kinds) | `SqlValueEnv.castToString`, `CharIsString` | parameter | |
| §10.3 | Datatype-override RDF literal; ill-typed → data error | `datatypeOverrideLiteral` | full | |
| §10.3 | Ill-typed typed literal | `XsdEnv.illTyped` | full | lexical spaces are a parameter |
| §10.3 | Validatable datatypes include the table's (MAY more) | `XsdEnv.validatable`, `IncludesTable` | parameter | |
| §10.4 | Mapping authors SHOULD NOT use non-string columns in string contexts (three contexts) | `stringContextIssuesT`, `stringContextWarningsT`, `example_10_4_typed`, `stringContextIssues`, `stringContextWarnings`, `example_10_4` | parameter | the SQL datatype of each column is the argument `colType` (from the schema; SQL standard); the row-based variant that reads types from values is kept |
| §11 | Output dataset = generated triples of all triples maps; nothing else | `generate`, `outputDataset` | full | |
| §11 | Processors MAY expose additional triples | — | informative | a permission |
| §11 | Processors MAY rename blank nodes; bijective label function | `renameDataset`, `IsBlankRenaming`, `LabelFunctionOk`, `renameDataset_noEmpty`, `example_11_renaming` | full | renaming injective per graph; used to compare test-suite outputs |
| §11 | Identifiers matching `[a-zA-Z_][a-zA-Z_0-9-]*` are valid in all syntaxes | `isPortableBNodeLabel`, `portable_label_examples` | full | |
| §11 | R2RML cannot generate empty named graphs | `output_no_empty_named_graph` | full | proved |
| §11.1 | Algorithm: sm, rows, classes, sgm | `generatedTriples` | full | |
| §11.1 | Class triples (target rr:defaultgraph / subject_graphs) | `rowStep` | full | `Reading` switch for the lower-case g (O1) |
| §11.1 | Predicate-object triples (combinations, target-graph rule) | `pomStep` | full | |
| §11.1 | Referencing-object-map triples (joint query, child_row / parent_row) | `romStep`, `romRowStep`, `parentRowOf` | full | `Reading` switch for the parent row (O2) |
| §11.1 | "Add triples to the output dataset" process | `addTriples`, `addToTargets` | full | errors recorded and skipped (O10) |
| §11.1 | Duplicate triples have no effect | `Graph.insert`, `Graph.insert_idem` | full | proved |
| §11.2 | Outcomes: empty, RDF term, data error | `Gen` | full | plus `undefined` for cases the spec leaves open (O9) |
| §11.2 | Generated term per kind of term map | `generatedRdfTerm`, `generated_empty_of_null_column` | full | |
| §11.2 | Term generation rules: rr:IRI (absolute, base-prefixed, else data error) | `termGenerationRules` | full | absolute-IRI check is a parameter |
| §11.2 | Term generation rules: rr:BlankNode | `termGenerationRules` | full | label = natural lexical form (O8) |
| §11.2 | Term generation rules: rr:Literal (language, override, natural) | `termGenerationRules` | full | |
| App. B.1 | Minimum class conditions (12 rows) | `meetsClass` | full | evaluated on the graph as written |
| App. B.1 | Disjoint classes (TermMap/RefObjectMap; BaseTableOrView/"rr:SQLQuery"; three term map kinds) | `disjointnessViolations` | full | rr:SQLQuery read as rr:R2RMLView (O6) |
| App. B.2 | Property table (25 rows, context, cardinality, "!") | `RrProperty`, `rrProperties` | full | cardinalities enforced by the reader |
| App. B.3 | Other terms (5 rows) | `rrOtherTerms` | full | |
| RFC 3987 (ref.) | IRI syntax, valid absolute IRI | `SyntaxEnv`, `approxAbsoluteIRI` | parameter | approximate instance for examples |
| BCP 47 (ref.) | Valid language tag | `SyntaxEnv.isLanguageTag`, `approxLanguageTag` | parameter | approximate instance |
| [SQL2] (ref.) | SQL query evaluation | `SqlConnection.exec` | parameter | toy evaluators `Examples.toyExec`, `Completion.toyExec2` |
| RFC 3986 (ref.) | §5.2 relative resolution: Appendix B parse, transform references, merge, remove_dot_segments, §5.3 recomposition | `parseUriRef`, `transformReference`, `mergePaths`, `removeDotSegments`, `UriRef.recompose`, `rfc3986Resolve` | full | strict parser; fuel for remove_dot_segments = path length + 1; all 23 §5.4.1 examples checked |

Informative parts (§1 prose, §2 examples, §10.1, §10.5, Appendix A, C, D) have no rows;
§2 and §10.5 examples are used for validation, Appendix A terms are realised by `Term`,
`Triple`, `Graph`, `Dataset`.

## Validation

All in `R2rml/Examples.lean`, proved by `decide` (kernel evaluation of the whole pipeline):

- §2.2–§2.5 running example: the mapping graph is read, passes `checkMapping` and the §4.1
  SHOULD checks, and produces exactly the seven §2.2 triples (`example_2_complete`,
  `example_2_conforms`, `example_2_graph_shoulds`); §2.3 alone gives its two triples
  (`example_2_3`).
- §2.6 both many-to-many mappings (`example_2_6_a`, `example_2_6_b`); §2.7 CASE view
  (`example_2_7`).
- §5 the five valid column names, identifier equivalences, delimited-identifier unescaping,
  schema-qualified names with defaults, effective query text, duplicate-column rejection
  (`example_5_valid_names`, `example_5_equivalence`, `example_5_delimited_body`,
  `example_5_1`, `example_5_1_effective`, `example_5_2_duplicate`).
- §6.2 class triple (`example_6_2`); §7.1 shortcut equivalence (`example_7_1`).
- §7.2 column value "APPSERVER" (`example_7_2`); §7.3 template values `.../department/10` and
  `.../site/NEW%20YORK`, all five rows of the IRI-safe table, sub-delims, the backslash
  "fancy title" example, template syntax, safe separators (`example_7_3_*`).
- §7.4 default term types, data error on `NEW YORK`, relative IRIs, blank nodes
  (`example_7_4_defaults`, `example_7_4_data_error`, `example_relative_iri`,
  `example_blank_node`).
- §7.5 `en-us` (`example_7_5`); §7.6 `xsd:positiveInteger` override, natural integer literal,
  `{MY_COLUMN}` plain literal, MUST NOT on non-datatypeable (`example_7_6*`).
- §7.7 instantiation of the DEPTID inverse expression and the same-term query text, quoted
  values `27`, `'foo'`, `'foo''bar'`, `TRUE` (`example_7_7`, `example_7_7_quoting`).
- §8 joint query text with and without join conditions (`example_8_joint`); the
  departments/sites example (`example_8_no_join_intended`, `example_8_no_join_literal`,
  `example_8_as_published`).
- §9 job-title graphs, rr:graph shortcut equivalence, rr:defaultGraph, union of graphs,
  §9.1 per-graph blank nodes, NULL graph map (`example_9_*`, `example_null_graph_drops_triple`).
- §10.2 table rows, INTERVAL undefined; §10.3 `"X"^^xsd:boolean` ill-typed and raised as a
  data error (`example_10_2`, `example_10_3`); §4/§4.3 data validator and abort
  (`example_data_validator`).
- Appendix B.1 class conditions; §4.1 wrong typing and undefined rr: IRI reported
  (`example_B1`, `example_4_1_typing`).
- Structural facts proved in general: `Graph.insert_idem` (§11.1 duplicates),
  `output_no_empty_named_graph` (§11), `constant_ignores_row` (§7.1),
  `generated_empty_of_null_column` (§11.2), `natural_eq_canonical_of_choosesCanonical`
  (§10.2), `rrVocabulary_size`; parameter instances satisfy their hypotheses
  (`valEnv_consistent`, `valEnv_canonical`, `xsdEnv0_includesTable`).
- Official R2RML test suite [TC], sample transcribed by hand from the downloaded files
  (`Completion.lean`, a second toy connection with DOUBLE values and delimited names):
  R2RMLTC0000 (empty table, `tc0000`), R2RMLTC0001a and 0001b (`tc0001a_out`,
  `tc0001b_out`), R2RMLTC0012a and 0012b (duplicate rows and two tables share blank nodes,
  compared with `mapped*.nq` up to blank-node renaming: `tc0012a_out`, `tc0012b_out`),
  R2RMLTC0013a (NULL in a template column, `tc0013a_out`). The rest of the suite needs SQL
  features the toy connection lacks (views, joins over SQL text, other datatypes).
- Completion pass checks: RFC 3986 Appendix B parse, the two §5.2.4 traces and all 23
  §5.4.1 resolution examples (`rfc3986_*`); the R2RML §4 equivalence on 10 cases and its
  counterexample (`concat_eq_resolution_cases`, `concat_ne_resolution_colon`,
  `concat_ne_resolution_when_conditions_fail`); §5.2 query text and the R2RML view with
  rr:sqlVersion, the unnamed COUNT column (`example_5_2_body`, `example_5_2_sqlVersion`,
  `example_5_2_unnamed`); reserved words (`example_5_reserved`); §6 triples-map example
  (`example_6`); §7.7 NULL quoting (`example_7_7_null`); §10.2 extension rows
  (`example_10_2_extension`) and binary values (`naturalRdfLiteralWith_binary`); §10.4
  (`example_10_4`); §10.5 lexical forms (`example_10_5`); §4.1 typing and disallowed uses
  (`typing_has_no_effect_2`, `objs_stripRrTyping`, `example_4_1_disallowed`); §11 renaming
  and portable identifiers (`example_11_renaming`, `portable_label_examples`,
  `renameDataset_noEmpty`).
- Earlier fragment module `Owl2Verify/SemWeb/RdfModel.lean` (report `rdf-model.md`): its
  ASCII-only IRI-safe encoding `ue` agrees with the full `iriSafe` on all 128 ASCII
  characters and on the §7.3 table and the RDFMODEL-3 witness string `ref-addr`
  (`iriSafe_agrees_with_RdfModel_on_ascii`, `iriSafe_agrees_with_RdfModel_on_table`); it
  differs on characters outside `iunreserved` above U+007F, e.g. private-use U+E000, which
  the spec percent-encodes (`iriSafe_differs_from_RdfModel_on_private_use`). The earlier
  module states this simplification ("except a few ranges we never use"), so this is a
  confirmation of its stated limit, not a defect.

## Stated claims not proved

- §4: concatenation and RFC 3986 §5.2 resolution are equivalent under the four listed
  conditions (both transcribed; checked on 10 cases, not proved in general; false for a
  colon in the first segment, O14).
- §4: concatenation "ensures that the original database value can be reconstructed from the
  generated absolute IRI" (injectivity of `iriSafe` / prefixing not proved).
- §4.1: explicit typing has no effect (proved for property lookups, `objs_stripRrTyping`;
  checked end to end on the §2 mapping; no general theorem about `readMapping`, whose
  shortcut expansion numbers fresh blank nodes by position).
- §6: "The RDF triples generated from one row in the logical table all share the same
  subject" (not proved; note §9.1 makes blank-node subjects in different graphs distinct).
- §7.1: shortcut properties and their expansion are equivalent (checked on the §7.1 and §9
  examples only).
- §7.3: R2RML "always performs percent-encoding when IRIs are generated from string
  templates" (true by the definition of `templateValueSegs`; no separate theorem).
- §11.1: "R2RML processors MAY use other means than implementing this algorithm ... as long
  as the result is the same" (no alternative implementation).
- §11: "If a table or column is not explicitly referenced in a triples map, then no RDF
  triples will be generated for that table or column" (not proved).
- §11: a bijective function from values to portable blank node identifiers exists
  (`LabelFunctionOk` is stated; no instance is given).

## Observations

- **O1 (new).** §11.1 class triples: "Target graphs: If sgm is empty: rr:defaultgraph;
  otherwise: subject_graphs", while the "Add triples" step tests "If the set of target graphs
  includes rr:defaultGraph". Taken literally, class triples go to a named graph
  `http://www.w3.org/ns/r2rml#defaultgraph`. Choice: `Reading.intended` uses
  rr:defaultGraph; `example_2_literal_reading_differs` shows the literal text does not give
  the §2.2 output. Typo in normative text; not in the earlier audit.
- **O2 (new, possible defect).** §8 joint SQL query without join condition is
  "SELECT * FROM ({child-query}) AS tmp", which has only the child's n columns, but §11.1
  says "Let parent_row be the logical table row derived by taking all but the first n
  columns of row" and "Let object be the generated RDF term that results from applying psm
  to parent_row". The parent row is then empty, so the parent subject map references
  columns that do not exist. The §8 example ("this mapping would result in four triples")
  needs the parent row to be the child row. Choice: `Reading.intended` uses the child row
  when there are no join conditions; `example_8_no_join_literal` shows the literal text
  loses the `ex:location` triple. Not in the earlier audit; the errata page has no R2RML
  entries.
- **O3 (new, wording).** §8 "The child query of a referencing object map is the effective
  SQL query of the logical table of the term map containing the referencing object map." A
  referencing object map is not a term map and is not contained in one. Choice: the triples
  map containing it (`childQuery`).
- **O4 (new, informative example).** §8 site example writes `rr:objectMap [ ex:column "LOC" ]`;
  with `ex:` the object map has none of rr:constant/rr:column/rr:template, so the graph is
  not a valid mapping (`example_8_as_published`). Choice: rr:column for the validation.
- **O5 (new, informative example).** §6.2: template `http://data.example.com/employee/{EMPNO}`
  but stated output `<http://data.example.com/emp/7369> rdf:type ex:Employee.`
  (`example_6_2` proves the template gives `.../employee/7369`).
- **O6 (new).** Appendix B.1: "the following classes are disjoint: ... rr:BaseTableOrView and
  rr:SQLQuery". rr:SQLQuery is not in the R2RML vocabulary (and §4.1 says mapping graphs
  SHOULD NOT contain undefined rr: IRIs). Choice: read as rr:R2RMLView.
- **O7 (new, wording).** §7.4 "It is a column-based term map." The defined term is
  "column-valued term map". Choice: column-valued.
- **O8 (new, ambiguity).** §11.2 rr:BlankNode: "Return a blank node that is unique to the
  natural RDF lexical form corresponding to value." Read literally, equal values from
  different term maps or tables give the same blank node in a graph
  (`example_blank_node_shared`: EMP.DEPTNO 10 and DEPT.DEPTNO 10 become one node). Choice:
  literal (label = lexical form). Whether sharing across term maps is intended is not stated.
  Not checked against the RDB2RDF issue tracker. Review: refuted, the literal reading is the
  intended one (W3C tests R2RMLTC0012a/b share blank nodes across duplicate rows and across
  two tables; all four implementations tried do the same); `tc0012b_out` now checks it.
- **O9 (new).** §4.3 lists exactly two data-error conditions; §10.2 leaves INTERVAL
  "undefined" and cast to string "undefined" for binary, collection, row and some
  user-defined types, but §11.2's outcomes are only "Empty", "An RDF term", "A data error".
  Choice: a fourth outcome `Gen.undefined`, which also blocks `outputDataset`.
  Correction from review: binary types are not affected, because the §10.2 table maps them
  to xsd:hexBinary before the cast-to-string fallback is reached (proved:
  `naturalRdfLiteralWith_binary`); the gap concerns INTERVAL, collection, row, reference and
  user-defined types without a string CAST.
- **O10 (new, minor).** §11.1 "Add triples" takes "Subject, an IRI or blank node or empty"
  etc. and has no case for a data error in its inputs (only §4.3 says to abort operations
  touching it). Choice: record the error (`Out.errors`) and add nothing. Review: refuted,
  §4.3 ("MUST abort any operation that requires inspecting or returning an RDF term whose
  generation would give rise to a data error") covers the case; the Lean behaviour (record,
  add nothing, `outputDataset` aborts) follows §4.3.
- **O11 (new, minor).** §9 "Each triple generated from an R2RML mapping is placed into one or
  more graphs" versus §11.1: when sgm is non-empty but every graph map yields NULL, the
  target set is empty and the triple goes nowhere (`example_null_graph_drops_triple`).
  Choice: literal §11.1.
- **O12 (new, informative table).** Appendix B.2 gives rr:predicate and rr:object cardinality
  "1…∞" in context "predicate-object map" without the "!" mark, while §6.3 allows them to
  be absent when rr:predicateMap / rr:objectMap is used. The rows rr:graphMap,
  rr:objectMap, rr:predicateMap and rr:subjectMap have empty context and cardinality cells.
  Choice: §6.3 governs; the table is stored as published (`rrProperties`).
- **O13 (minor).** §11.2 compares the specified datatype with "the natural RDF datatype
  corresponding to the term map's implicit SQL datatype", but character string types have
  no row in the §10.2 table, so their natural RDF datatype is undefined; any rr:datatype on
  a template or string column (even xsd:string) gives a datatype-override literal. Choice:
  natural datatype `none` for unlisted types (`naturalRdfDatatype`).
- Earlier audit (`rdf-model.md`) touches R2RML §7.3 and §10.2 only for the Direct Mapping
  findings; none of O1–O13 is in it.
- **O14 (new, completion pass, minor).** §4: "Both algorithms are equivalent if all of the
  following are true: The base IRI does not contain question marks or hashes, the base IRI
  ends in a slash, the relative IRI does not start with a slash, and the relative IRI does
  not contain any “.” or “..” path segments." A value whose first segment contains a colon
  but that is not an absolute IRI (e.g. `1:x`, from a template such as `{ID}:{NAME}`) meets
  all four conditions; §11.2 concatenates (`http://example.com/1:x`), while `1:x` is not a
  relative reference under RFC 3986 §4.2 and its Appendix B parse takes `1` as a scheme, so
  §5.2 resolution gives `1:x` (`concat_ne_resolution_colon`). Choice: concatenation, as
  §11.2 prescribes; the equivalence sentence is motivation and needs a fifth condition (no
  colon in the first segment). Not in the earlier audit or the review. Second round: the claim is false also for a base IRI with dot segments (`http://example.com/a/../` + `r/1`: concatenation keeps `a/..`, RFC 3986 removes it; `concat_ne_resolution_dotbase`), so the sentence needs two more conditions (no dot segments in the base, no colon in the relative IRI's first segment). §11.2 fixes processor behaviour, so conformant processors do not differ. Review (2nd round): CONFIRMED-NARROW, XMAP-5.

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/rdb.md`):
- O8 refuted (the shared blank node is intended; W3C tests R2RMLTC0012a/b): "Review: refuted"
  added; the doc comment of `example_blank_node_shared` no longer presents it as a defect;
  R2RMLTC0012b is now checked (`tc0012b_out`).
- O10 refuted (§4.3 covers data errors in "Add triples"): "Review: refuted" added; the Lean
  already follows §4.3.
- O9 corrected: binary types are never undefined (the §10.2 table row comes first); proved as
  `naturalRdfLiteralWith_binary`, O9 text amended.
- No other Lean change was asked for: O1, O2, O11 were judged faithful transcriptions.

Rows moved from simplified/omitted:
- §4 concatenation vs RFC 3986 resolution: simplified → full (RFC 3986 §5.2 transcribed in
  `Resolve.lean`; equivalence checked on cases; new observation O14).
- §4.1 disallowed rr: uses: simplified → full (allowed uses derived from the clauses;
  rr:constant rr:defaultGraph now allowed only in graph maps).
- §4.1 typing has no effect: simplified → full (`objs_stripRrTyping`, end-to-end check).
- §4.4 default mapping generator: omitted → parameter (Direct Graph is a parameter).
- §5 SQL identifiers: simplified → parameter (reserved words added as parameter
  `IdentClasses.isReserved`; changes `parseIdent`; `asciiIdentClasses` keeps no reserved
  words, so all earlier checks are unchanged).
- §5.2 unnamed derived columns: omitted → parameter (`SqlSyntaxEnv`).
- §10.2 extension rows: simplified → parameter (`SqlValueEnv.extensionRow`, default none;
  `naturalRdfLiteralWith` and the §11.2 datatype comparison in `termGenerationRules` now use
  the extended table through `SqlValueEnv.tableRow` / `naturalRdfDatatypeE`; `Consistent`
  now refers to `naturalRdfDatatypeE`).
- §10.4 non-string columns in string contexts: omitted → simplified (`stringContextWarnings`;
  column type read from values).
- §11 blank-node renaming: omitted → full (`IsBlankRenaming`, `LabelFunctionOk`).

Rows added on re-inventory (all full): §4.4 MUST document duplicate-row preservation; §5.2
optional trailing semicolon and white space (`sqlQueryBody`); §10.2 lexical-transformation
column (informative, `hexBinaryLex`, `booleanLex`, `timestampLex`); §11 portable blank node
identifiers (`isPortableBNodeLabel`); RFC 3986 §5.2 resolution (`rfc3986Resolve`).

New validation: six W3C test cases (R2RMLTC0000, 0001a, 0001b, 0012a, 0012b, 0013a), the
RFC 3986 examples, the §5.2, §6, §7.7, §10.2, §10.4, §10.5 and §11 checks listed under
Validation. No declaration was renamed or deleted. New files: `R2rml/Resolve.lean`,
`R2rml/Completion.lean`.

Still simplified or omitted, and why:
- §4.3 abort and "report as early as possible": simplified; the specification does not define
  what an "operation" on the output dataset is, and timing has no formal content, so the
  whole dataset is withheld when any data error occurs.
- §10.4: simplified; the SQL connection parameter gives no column types.
- §4 processor MAY include a data validator; §11 processors MAY expose additional triples:
  omitted, permissions without formal content.
- §4.2 Turtle syntax and media type: omitted; parsing Turtle is another specification in full.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-map.md` (ids XMAP-*).
- XMAP-5 (O14): CONFIRMED-NARROW. The reviewer's stronger counterexample (dot segments in the base IRI) added as theorem `concat_ne_resolution_dotbase` in `R2rml/Resolve.lean`; doc comment of `concat_ne_resolution_colon` re-worded (no longer "a fifth condition"); O14 extended and annotated. No reviewer claim was rejected.
- XMAP-6, 7, 9 (O8, O9 correction, O10): ALREADY AUDITED in the first round; no change.
- Side point of XMAP-5 (§11.2 "valid absolute IRI [RFC3987]" against IRIs with a fragment): outside this report's verdicts, not acted on.
- Declarations: no rename or deletion; one theorem added. Recompiled `R2rml/Resolve.lean`, `R2rml/Completion.lean`, `R2rml.lean`.
- Rows moved to full: none. Still simplified: §4.3 abort timing and §10.4 (no column types from the SQL connection); omitted: the two MAY permissions and §4.2 Turtle parsing; reasons as in the completion pass.

