# R2RML: RDB to RDF Mapping Language: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| R2RML: RDB to RDF Mapping Language | W3C Recommendation 27 September 2012 | https://www.w3.org/TR/r2rml/ | `semweb-audit-scratch/full/r2rml/src/r2rml.html` (text: `r2rml.txt`) |
| RDB2RDF Errata | $Id 2012/09/13; R2RML section empty | https://www.w3.org/2001/sw/rdb2rdf/errata.html | `semweb-audit-scratch/full/r2rml/src/errata.html` |
| RFC 3987 (IRIs), for `iunreserved` / `ucschar` | January 2005 | https://www.rfc-editor.org/rfc/rfc3987.txt | `semweb-audit-scratch/full/r2rml/src/rfc3987.txt` |

Lean: `Owl2Verify/SemWeb/Full/R2rml.lean` importing `R2rml/Core.lean`, `R2rml/Mapping.lean`,
`R2rml/Output.lean`, `R2rml/Graph.lean`, `R2rml/Examples.lean` (namespace
`Owl2Verify.SemWeb.Full.R2rml`).

## Summary

- 128 normative items in the inventory: 104 full, 6 simplified, 11 parameter, 7 omitted.
- 2,606 lines of Lean in six files; 74 theorems (no `example`s), all closed with `decide`, `rfl`,
  `simp` or short structural proofs; axioms used: `propext`, `Classical.choice`, `Quot.sound`
  only. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`.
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
     generators (§4.4, which needs the Direct Mapping) and blank-node renaming (§11) are not
     modelled.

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
| §4 | Concatenation equals RFC 3986 §5.2 resolution under four conditions | `concatEqualsResolution` | simplified | conditions defined; equivalence not proved (RFC 3986 resolution not transcribed) |
| §4 | Data validator MUST report all data errors raised while generating the output | `dataValidator` | full | |
| §4 | Processor MAY include a data validator | — | omitted | permission without formal content |
| §4.1 | Mapping graph = RDF graph representing a mapping | `readMapping` | full | |
| §4.1 | R2RML vocabulary = rr: IRIs defined in the spec | `rrVocabulary`, `rrVocabulary_size` | full | 12 classes + 25 properties + 5 other terms |
| §4.1 | SHOULD NOT include undefined rr: IRIs | `undefinedRrIRIs` | full | |
| §4.1 | SHOULD NOT use rr: IRIs where not allowed | `disallowedRrUses` | simplified | allowed uses enumerated by hand (properties as predicates; classes as rdf:type objects; term types; rr:SQL2008; rr:defaultGraph) |
| §4.1 | SHOULD contain only mapping components referenced by some triples map | `unusedComponents`, `reachable` | full | reachability with fuel = number of triples + 1 (sufficient) |
| §4.1 | MAY contain other triples; MAY name and reuse components | `readMapping` (node-based reading ignores non-rr triples) | full | |
| §4.1 | The 12 R2RML classes and their subclass statements | `RrClass`, `subClassAxioms` | full | |
| §4.1 | Explicit typing is OPTIONAL and has no effect on processors | `readMapping` never reads rdf:type; `stripRrTyping` | simplified | true by construction; no general theorem `readMapping g = readMapping (stripRrTyping g)` |
| §4.1 | Resource SHOULD NOT be typed with a class whose definition it does not meet | `badTypings`, `meetsClass` | full | |
| §4.2 | Mapping document = Turtle; media type text/turtle; .ttl; processors SHOULD accept Turtle | — | omitted | Turtle parsing out of scope; graphs given as triples |
| §4.3 | Data error definition and its two conditions (invalid IRI, ill-typed override) | `DataError`, `termGenerationRules` | full | |
| §4.3 | Processor MUST abort operations touching a data error; MAY give partial access; SHOULD report early | `outputDataset`, `generate` (`.ds` = partial access) | simplified | whole-dataset abort; "as early as possible" not modelled |
| §4.3 | Data errors do not make a mapping non-conforming | `checkMapping` (data-independent) | full | |
| §4.4 | Default mapping generator; SHOULD produce the Direct Graph; duplicate-row documentation | — | omitted | needs the Direct Mapping specification (fragment in `RdfModel`) |
| §5 | Logical table = SQL base table or view, or R2RML view | `LogicalTable` | full | |
| §5 | Every logical table has an effective SQL query | `LogicalTable.effectiveSqlQuery`, `SqlQuery.render` | full | |
| §5 | Logical table row | `Row`, `ResultSet.toRows` | full | |
| §5 | Column name MUST be a valid SQL identifier, unqualified | `isValidIdent`, `checkTermMap` | full | |
| §5 | SQL identifier MUST match `<identifier>` of [SQL2]; comparison by [SQL2] rules | `parseIdent`, `SqlIdent.normal`, `identEq`, `IdentClasses` | simplified | informative §5 summary only; reserved words not excluded; Unicode classes and case folding are parameters (ASCII instance) |
| §5.1 | SQL base table or view: exactly one rr:tableName | `readLogicalTable` | full | |
| §5.1 | rr:tableName MUST be a valid schema-qualified name naming an existing table | `parseSchemaQualified`, `checkLogicalTable` | full | existence = `exec` succeeds |
| §5.1 | Schema-qualified name: 1–3 identifiers; defaults from the connection | `splitDots`, `parseSchemaQualified`, `resolveSchemaQualified` | full | |
| §5.1 | Effective SQL query `SELECT * FROM {table}` | `SqlQuery.selectStarFrom` | full | |
| §5.2 | R2RML view: exactly one rr:sqlQuery, a literal | `readLogicalTable` | full | |
| §5.2 | SQL query MUST conform to `<direct select statement: multiple rows>` (optional `;`, white space) and be executable | `checkLogicalTable` (exec succeeds) | parameter | SQL grammar not transcribed |
| §5.2 | Result MUST NOT have duplicate column names | `noDuplicateColumns`, `checkLogicalTable` | full | |
| §5.2 | Derived columns SHOULD be named | — | omitted | needs SQL parsing |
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
| §10.2 | Extensions behave as additional table rows | `SqlType.other` | simplified | extension rows not modelled; `other` types fall back on cast to string |
| §10.2 | Natural RDF datatype | `naturalRdfDatatype` | full | |
| §10.2 | Natural RDF lexical form (SHOULD canonical) | `naturalRdfLexicalForm` | full | |
| §10.2 | Canonical RDF lexical form (MUST canonical) | `canonicalRdfLexicalForm`, `natural_eq_canonical_of_choosesCanonical` | full | |
| §10.2 | Cast to string (implementation-dependent, undefined for some kinds) | `SqlValueEnv.castToString`, `CharIsString` | parameter | |
| §10.3 | Datatype-override RDF literal; ill-typed → data error | `datatypeOverrideLiteral` | full | |
| §10.3 | Ill-typed typed literal | `XsdEnv.illTyped` | full | lexical spaces are a parameter |
| §10.3 | Validatable datatypes include the table's (MAY more) | `XsdEnv.validatable`, `IncludesTable` | parameter | |
| §10.4 | Mapping authors SHOULD NOT use non-string columns in string contexts | — | omitted | needs column SQL types in the checker; not implemented |
| §11 | Output dataset = generated triples of all triples maps; nothing else | `generate`, `outputDataset` | full | |
| §11 | Processors MAY expose additional triples | — | omitted | permission without formal content |
| §11 | Processors MAY rename blank nodes; bijective label function | — | omitted | identity labels used |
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
| [SQL2] (ref.) | SQL query evaluation | `SqlConnection.exec` | parameter | toy evaluator in `Examples.toyExec` |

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
- The official R2RML test suite [TC] was not run (no SQL engine in core Lean).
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
  conditions (RFC 3986 resolution not transcribed).
- §4: concatenation "ensures that the original database value can be reconstructed from the
  generated absolute IRI" (injectivity of `iriSafe` / prefixing not proved).
- §4.1: explicit typing has no effect (true by construction of `readMapping`; no theorem).
- §6: "The RDF triples generated from one row in the logical table all share the same
  subject" (not proved; note §9.1 makes blank-node subjects in different graphs distinct).
- §7.1: shortcut properties and their expansion are equivalent (checked on the §7.1 and §9
  examples only).
- §7.3: R2RML "always performs percent-encoding when IRIs are generated from string
  templates" (true by the definition of `templateValueSegs`; no separate theorem).
- §11.1: "R2RML processors MAY use other means than implementing this algorithm ... as long
  as the result is the same" (no alternative implementation).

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
  Not checked against the RDB2RDF issue tracker.
- **O9 (new).** §4.3 lists exactly two data-error conditions; §10.2 leaves INTERVAL
  "undefined" and cast to string "undefined" for binary, collection, row and some
  user-defined types, but §11.2's outcomes are only "Empty", "An RDF term", "A data error".
  Choice: a fourth outcome `Gen.undefined`, which also blocks `outputDataset`.
- **O10 (new, minor).** §11.1 "Add triples" takes "Subject, an IRI or blank node or empty"
  etc. and has no case for a data error in its inputs (only §4.3 says to abort operations
  touching it). Choice: record the error (`Out.errors`) and add nothing.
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
