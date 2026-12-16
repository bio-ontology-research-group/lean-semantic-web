# RDF Mapping Language (RML): Lean translation coverage

## Documents

All five KG-Construction documents are **Draft Community Group Reports** of the W3C Knowledge
Graph Construction Community Group: not W3C Standards, not on the Standards Track, and still
changing (two carry editor's notes and TODOs). The versions saved on 11 December 2026 are the
ones translated. Saved files are under `semweb-audit-scratch/full/rml/src/` (HTML as fetched,
plus a text rendering `*.txt`).

| Title | Version / date | URL | Saved file | Role |
|---|---|---|---|---|
| RML-Core | Draft CG Report, 16 March 2026 | https://kg-construct.github.io/rml-core/spec/docs/ | `rml-core.html` | main document |
| RML-IO | Draft CG Report, 16 March 2026 | https://kg-construct.github.io/rml-io/spec/docs/ | `rml-io.html` | secondary |
| RML-CC: Collections and Containers in RML | Draft CG Report, 25 February 2025 | https://kg-construct.github.io/rml-cc/spec/docs/ | `rml-cc.html` | secondary |
| RML-FNML | Draft CG Report, 07 December 2026 | https://kg-construct.github.io/rml-fnml/spec/docs/ | `rml-fnml.html` | secondary |
| RML-star | Draft CG Report, 10 May 2023 | https://kg-construct.github.io/rml-star/spec/docs/ | `rml-star.html` | secondary |
| RDF Mapping Language (RML), rml.io | Unofficial Draft v1.1.2, 20 June 2024 | https://rml.io/specs/rml/ | `rml-original.html` | comparison only |

No errata pages exist. The RML-IO-Registry (natural mappings, reference formulations), FnO and
RDF-star documents are referenced but not translated: what they define is a parameter.

Lean: `Owl2Verify/SemWeb/Full/Rml.lean` importing thirteen parts in
`Owl2Verify/SemWeb/Full/Rml/` (namespace `Owl2Verify.SemWeb.Full.Rml`; example files use
sub-namespaces `...Rml.CoreExamples`, `...GraphExamples`, `...IoExamples`, `...CcExamples`,
`...FnmlExamples`, `...StarExamples`, `...Original`, `...Toy`):
`Rdf`, `Syntax`, `Eval`, `Output`, `Toy`, `CoreExamples`, `Graph`, `GraphExamples`, `Io`, `Cc`,
`Fnml`, `Star`, `Original`. Nothing from other `Owl2Verify/SemWeb/Full/` modules is imported;
the RFC 3987 `ucschar` / `iunreserved` table, the percent-encoding helper, the string helpers, the
`Graph.insert` / `addNamed` dataset helpers and the approximate IRI / language-tag checks of the
toy model were copied from `Owl2Verify/SemWeb/Full/R2rml/Core.lean` and `R2rml/Examples.lean`.
There is no earlier fragment module or audit report for RML.

## Summary

- 247 normative items in the table: 211 full, 14 simplified, 21 parameter, 1 omitted (the original
  RML, comparison only: its vocabulary is mapped and one example migrated); 13 further rows are
  informative.
- 4,080 lines of Lean in fourteen files; 101 theorems and examples, almost all closed by
  `decide` / `decide +kernel` on the worked examples, plus a few structural lemmas (Cartesian
  product, empty named graphs, `rml:condition` = `rml-fn:IF`, idempotent insertion). Axioms of
  the main theorems: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom`,
  `native_decide`, `partial`, `opaque`, `unsafe`.
- The whole pipeline is executable: an RML mapping graph (a list of RDF triples) is read into an
  abstract mapping with shortcut expansion (`readMapping`), checked against the MUST clauses of
  all modules (`mappingErrors`), and run against an environment (`outputDataset`,
  `dataValidator`, `exportedTo`). RML-Core Examples 2–4 give exactly the Example 2 output, both
  from the abstract syntax and from the RDF form of the mapping.
- Three most important limits:
  1. Data access is a parameter. Reference formulations (JSONPath, XPath, CSV, SQL), iteration
     of logical sources, decompression and decoding, and the natural mappings of source values
     (cast to string, natural datatype) are fields of the environment, as RML-Core delegates them
     to RML-IO and the RML-IO-Registry. The examples give each logical iteration as a table from
     reference expressions to values, read off the example inputs by hand.
  2. IRI, URI and language-tag syntax (RFC 3987, RFC 3986, BCP 47) and XSD lexical spaces are
     parameters; the examples use approximate checks. The IRI-safe and URI-safe encodings
     (§8.3.1) are transcribed fully. Turtle (§3.3) is not parsed: mapping documents are given as
     RDF graphs.
  3. Where the text is ambiguous the model takes one reading and says so: join conditions hold
     when some child value equals some parent value (Observation 3); a referencing object map may
     have zero join conditions when the logical sources are effectively equal (Observation 2);
     multi-valued FNML conditions filter pointwise (Observation 22); fresh blank nodes are
     deterministic identifiers; nesting of term maps is bounded by a fuel argument (12 in the
     examples).

## Coverage table

Abbreviations: Core = RML-Core, IO = RML-IO, CC = RML-CC, FNML = RML-FNML, star = RML-star.

### RML-Core

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Core §3.1 | An RML mapping consists of one or more triples maps | `Mapping`, `mappingErrors` ("§3.1 no triples map") | full | |
| Core §3.1 | The input is the input data source | `Env.iterations` | parameter | data access delegated to IO |
| Core §3.2 | A mapping is represented as an RDF graph (mapping graph) | `readMapping` | full | |
| Core §3.2 | RML vocabulary = rml: IRIs defined, namespace http://w3id.org/rml/ | `rmlNs`, `rmlVocabulary`, `rmlVocabularyIRIs`, `isRmlVocab` | full | all five modules |
| Core §3.2 | SHOULD NOT include undefined rml: IRIs | `undefinedRmlIRIs` | full | |
| Core §3.2 | SHOULD NOT use vocabulary IRIs where not allowed by a clause | `misusedRmlIRIs` | simplified | positional misuse only |
| Core §3.2 | SHOULD contain only components referenced by some triples map | `unusedComponents`, `reachable` | full | |
| Core §3.2 | MAY contain additional non-RML triples (documentation) | `readMapping` (ignores them) | full | |
| Core §3.2 | MAY name components by IRI or blank node, reuse them | `readMapping` (nodes are shared) | full | |
| Core §3.2 | RML classes (10 listed) | `coreVocab` | full | plus classes named in other sections |
| Core §3.2 | Members of the classes are mapping components | `meetsClass` | full | |
| Core §3.2 | Explicit typing OPTIONAL, no effect | `readMapping` (ignores `rdf:type` except star classes) | full | |
| Core §3.2 | SHOULD NOT type a resource with a class whose definition it does not meet | `mistypedResources`, `meetsClass` | simplified | minimal defining properties per class |
| Core §3.3 | Mapping document = Turtle document encoding a mapping graph | `encodesMappingGraph`, `readMappingDocument` | parameter | Turtle parsing is a function argument; mapping graph read from what it returns |
| Core §3.3 | Media type text/turtle, charset SHOULD, .ttl SHOULD | `mappingMediaType`, `mappingFileExtension` | full | constants |
| Core §3.3 | Processor SHOULD accept Turtle, MAY accept other syntaxes | — | omitted | no formal content beyond parsing Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| Core §4.1 | RML processor: mapping + input → access to output dataset | `outputDataset` | full | |
| Core §4.1 | RML mapping process | `generateAll` | full | |
| Core §4.1 | No constraints on access method (MAY materialise) | — | informative | permission (MAY); states no requirement |
| Core §4.1 | Execution environment: logical source, base IRI | `Env` | parameter | |
| Core §4.1.1 | Base IRI MUST be defined per triples map or in the environment | `TriplesMap.baseIRI`, `Env.baseIRI`, `baseOf` | full | |
| Core §4.1.1 | Base IRI MUST be a valid IRI | `baseIRIMust`, `mappingErrors` | full | IRI validity is a parameter |
| Core §4.1.1 | SHOULD NOT contain ? or #, SHOULD end in / | `baseIRIShould` | full | |
| Core §4.1.1 | Concatenation equals RFC 3986 resolution under four conditions | `concatEqualsResolution`, `ResolutionAgreesWithConcat` | parameter | RFC 3986 resolution is an argument; the four conditions are stated as when it agrees with concatenation |
| Core §4.1.1 | Default base IRI MUST be http://example.org/ | `defaultBaseIRI`, `baseOf` | full | |
| Core §4.2 | Data validator MUST report any data errors | `dataValidator` | full | |
| Core §4.2 | Processor MAY include a validator | — | informative | permission (MAY); states no requirement |
| Core §4.3 | Data error: invalid IRI (term type rml:IRI) | `DataError.invalidIRI`, `iriRule` | full | also URIs |
| Core §4.3 | Data error: ill-typed datatype-override literal | `DataError.illTyped`, `datatypeOverride` | full | |
| Core §4.3 | MUST abort operations touching data errors; MAY give partial access; SHOULD report early | generation skips the term, error in `dataValidator` | simplified | operations on the output dataset are not modelled |
| Core §4.3 | Data errors do not make a mapping non-conforming | `mappingErrors` does not look at data | full | |
| Core §5 | Iterable: zero or one rml:referenceFormulation; MUST be inferred if absent | `LogicalSource.referenceFormulation`, `effectiveRefFormulation` | full | |
| Core §5 | Zero or one rml:iterator; default iterator MUST be associated | `LogicalSource.iterator`, `effectiveIteration` | full | defaults from IO §3.1 |
| Core §5 | Logical iteration | type parameter `I` | parameter | |
| Core §5 | Data source (file, database, service, ...) | `Access`, `Source` | parameter | access descriptions kept as data |
| Core §5 | Abstract logical source, subclass of iterable | `LogicalSource` | full | |
| Core §6 | Triples map: rules translating each iteration | `genIter`, `genTriplesMap` | full | |
| Core §6 | All triples from one iteration share the same subject | `genIter` | simplified | multi-valued subject maps give several subjects (Obs. 5) |
| Core §6 | Zero or one rml:logicalSource, value instance of a subclass of abstract logical source | `TriplesMap.logicalSource` | full | |
| Core §6 | Exactly one subject map (rml:subjectMap or rml:subject) | `TriplesMap.subjectMap`, `expandShortcuts` | full | |
| Core §6 | Zero or more predicate-object maps | `TriplesMap.predicateObjectMaps` | full | |
| Core §6 note | Logical source may be omitted when term maps are source-independent | `Env.noSource`, `itersOf` | full | |
| Core §6.1 | Subject map is a term map | `SubjectMap.tm` | full | |
| Core §6.2 | Class IRIs, rml:class MUST be IRIs, rdf:type triples per subject | `SubjectMap.classes`, `genIter` (class quads) | full | |
| Core §6.3 | POM: one or more predicate maps (rml:predicateMap / rml:predicate) | `PredicateObjectMap.predicateMaps`, `mappingErrors` | full | |
| Core §6.3 | POM: one or more object maps or referencing object maps (rml:objectMap / rml:object) | `PredicateObjectMap.objectMaps`, `ObjectMap`, `mappingErrors` | full | |
| Core §6.3 | Predicate maps and object maps are term maps | `TermMap` | full | |
| Core §7 | Expressions evaluated on a logical iteration | `evalValues` | full | |
| Core §7.1 | Expression map MUST have one of constant / reference / template / subclass property | `Expr` | full | one constructor per property |
| Core §7.1 | Expression evaluation result: naturally ordered list of values | `evalValues` | full | |
| Core §7.1 | Reference expression set | `Seg.refs` | full | |
| Core §7.1.1 | Constant-valued expression map, exactly one rml:constant | `Expr.constant` | full | |
| Core §7.1.1 | Constant value: singleton list | `evalValues` (constant branch) | full | |
| Core §7.1.1 | Reference expressions of a constant map: empty | `Expr.constant` | full | |
| Core §7.1.2 | Reference-valued expression map, exactly one rml:reference | `Expr.reference` | full | |
| Core §7.1.2 | Reference expression MUST be valid for the formulation | `Env.eval` returning `none`, `DataError.invalidReference` | parameter | validity decided by the formulation |
| Core §7.1.2 | Reference expression set: singleton | `Expr.reference` | full | |
| Core §7.1.2 | Reference value: result of evaluating the reference | `evalValues` (reference branch) | full | |
| Core §7.1.3 | Template-valued expression map; MUST be a valid string template | `Expr.template`, `parseTemplate`, `DataError.invalidTemplate`, `termMapErrors` | full | |
| Core §7.1.3 | Syntax: unescaped braces enclose references; braces escaped by \; backslashes escaped | `parseTplAux` | full | |
| Core §7.1.3 | SHOULD have at least one pair of unescaped braces | `templateShould` | full | |
| Core §7.1.3 | Reference expression set of a template | `Seg.refs` | full | |
| Core §7.1.3 | MAY define a reference value transforming function | `transformFor` | full | |
| Core §7.1.3 | Template value algorithm (5 steps) | `templateValue`, `fillTemplate` | full | duplicates share one product component (Obs. 6, 7) |
| Core §8 | RDF term: IRI, blank node, literal | `Term` | full | plus RDF-star quoted triples |
| Core §8 | Term map: rule generating an RDF term from a logical iteration | `genTerms` | full | |
| Core §8 | Term map is a subclass of expression map | `TermMap` (single type) | full | |
| Core §8 | Kinds of term maps by position (subject, predicate, object, graph, datatype) | `Position` | full | |
| Core §8 | Position constraints (subject IRI/blank node, predicate IRI, object any, graph SHOULD IRI, datatype IRI) | `termMapErrors`, `allowedTermType`, `DataError.datatypeNotIRI` | simplified | checked for constants and term types; generated terms not re-checked (Obs. 1) |
| Core §8 | 0 or 1 datatype map or 0 or 1 language map; 0 or 1 term type | `termMapErrors` ("both") | full | |
| Core §8.1 | Constant-valued term map; constant MUST be a valid RDF term | `constantOk`, `termMapErrors` | full | |
| Core §8.1 | The constant value is the generated term | `genTerms` (constant branch) | full | |
| Core §8.1.1 | Six constant shortcut properties | `shortcutTable`, `expandShortcuts` | full | |
| Core §8.2 | Reference-valued term map; one term per value; empty list → no term | `genTerms`, `termRules` | full | |
| Core §8.3 | Template-valued term map; empty template value → no term | `genTerms`, `templateValue` | full | |
| Core §8.3.1 | Term type rml:IRI MUST apply the IRI-safe transformation | `transformFor` | full | |
| Core §8.3.1 | IRI-safe version (RFC 3987 iunreserved, UTF-8, percent-encoding) | `iriSafe`, `isIunreserved`, `isUcschar`, `pctOctet` | full | |
| Core §8.3.1 | Term type rml:URI MUST apply the URI-safe transformation | `transformFor` | full | |
| Core §8.3.1 | URI-safe version (RFC 3986 unreserved) | `uriSafe`, `isUnreserved` | full | |
| Core §8.3.1 note | rml:UnsafeIRI: no percent-encoding | `transformFor` | full | see Obs. 9 |
| Core §8.4 | Term type determines the kind of generated term | `termRules` | full | |
| Core §8.4 | rml:termType value MUST be an IRI and one of the options per position | `readTermType`, `allowedTermType`, `termMapErrors` | full | Unsafe types admitted (Obs. 8) |
| Core §8.4.1 | Default term types | `defaultTermType`, `termTypeOf` | full | |
| Core §8.4.2 | Explicit blank node term type for subject / graph maps | `allowedTermType` | simplified | graph maps may be blank nodes (Obs. 1, 17) |
| Core §8.4.2 | Explicit term types of object maps | `allowedTermType` | full | |
| Core §8.4.2 | BlankNode term map MAY lack an expression; MUST generate a random value | `genTerms` (`Ctx.fresh`) | simplified | deterministic fresh identifiers |
| Core §8.4.2 note | Constant-valued term maps have no term type | `genTerms` (constant branch ignores `termType`) | full | |
| Core §8.4.2 note | Constants only IRIs and literals | `constantOk` | full | |
| Core §8.5 | Language-taggable term map (Literal, no datatype map) | `termMapErrors` | full | |
| Core §8.5 | MAY have a language map | `TermMap.languageMap` | full | |
| Core §8.5 | Language map is an expression map; tags MUST be BCP 47 well-formed | `literalRule`, `SyntaxEnv.isLangTag` | parameter | BCP 47 syntax delegated |
| Core §8.5 | T × L Cartesian product | `literalRule` | full | |
| Core §8.5 | Each combination → a language-tagged string | `literalRule`, `Term.langStr` | full | |
| Core §8.5 note | Correlated iteration out of scope (RML-LV) | — | informative | note that RML-LV is out of scope; no requirement |
| Core §8.6 | Datatypeable term map (Literal, no language map) | `termMapErrors` | full | |
| Core §8.6 | MUST generate literals: natural or datatype-override | `literalRule` | full | |
| Core §8.6 | Datatype map is a term map; MUST generate IRIs | `genTerms` (datatype position), `DataError.datatypeNotIRI` | full | |
| Core §8.6 | T × D Cartesian product | `literalRule` | full | |
| Core §8.6 | Zero or one datatype map (rml:datatypeMap / rml:datatype) | `TermMap.datatypeMap`, `shortcutTable` | full | |
| Core §8.6 | Non-datatypeable term map MUST NOT have a datatype map | `termMapErrors` | full | |
| Core §9 | Referencing object map uses the parent's subjects; joins not restricted to 1:1 | `genParentSubjects` | full | |
| Core §9.1 | Exactly one rml:parentTriplesMap, MUST be a triples map | `ObjectMap.ref`, `mappingErrors` | full | |
| Core §9.1 | One or more join conditions | `ObjectMap.ref` | simplified | zero allowed when sources effectively equal (Obs. 2) |
| Core §9.1 | Objects constructed from the parent's subject | `genParentSubjects` | full | |
| Core §9.2 | Join condition: exactly one child map and one parent map | `JoinCondition` | full | |
| Core §9.2 | Child map evaluated on the child source, parent map on the parent source | `joinOk` | full | |
| Core §9.2 | MUST have join conditions if logical sources not effectively equal | `mappingErrors` | full | |
| Core §9.2 | Join condition satisfied if results are equal | `joinValuesMatch` | simplified | "equal" read as overlap (Obs. 3) |
| Core §9.2 | All join conditions MUST be satisfied | `joinOk` | full | |
| Core §9.2 | Effective equality of mapping components | `effEq`, `effEqWith`, `effEqWith_default` | parameter | set of effective properties is an argument `eff`; `effEq` instantiates it with `isEffectiveProp` |
| Core §9.2 | Effective property | `isEffectiveProp`, `effPropsWith` | parameter | the spec defers effective properties to "this specification or other specifications"; the argument `eff` is that set |
| Core §9.2.1 | rml:child / rml:parent shortcuts | `shortcutTable`, `expandShortcuts` | full | |
| Core §10 | Triples placed in default graph, IRI-named or blank-node-named graphs | `Dataset`, `addTriples` | full | |
| Core §10 | Subject maps and POMs have zero or more graph maps (rml:graphMap / rml:graph) | `SubjectMap.graphMaps`, `PredicateObjectMap.graphMaps` | full | |
| Core §10 | Graph maps are term maps; target graphs from subject and POM graph maps | `genIter` | full | |
| Core §10 | rml:defaultGraph → default graph | `defaultGraphTerm`, `addTriples` | full | |
| Core §10.1 | Blank nodes scoped to one graph | `Dataset` (graphs kept separately) | full | |
| Core §11 | Natural mappings per reference formulation (registry) | `DataModel` | parameter | |
| Core §11.1 | Natural RDF literal | `literalRule` (`DataModel.lexical`, `DataModel.datatype`) | full | built from the parameters |
| Core §11.1 | Natural RDF lexical form, SHOULD canonical | `DataModel.lexical` | parameter | |
| Core §11.1 | Canonical RDF lexical form, XSD canonical mapping MUST | `DataModel.lexical` | parameter | XSD canonical mappings not transcribed |
| Core §11.1 | Cast to string (implementation-dependent) | `DataModel.lexical` | parameter | |
| Core §11.1 | Natural RDF datatype | `DataModel.datatype` | full | as a field; values from the registry |
| Core §11.2 | Datatype-override RDF literal; ill-typed → data error | `datatypeOverride` | full | |
| Core §11.2 | Ill-typed literal | `illTyped` | full | |
| Core §11.2 | Validatable datatypes include Table 1, MAY more | `SyntaxEnv.validatable`, `table1Datatypes`, `SyntaxEnv.ValidatableOk` | full | |
| Core §11.2 | Lexical spaces of XSD datatypes | `SyntaxEnv.inLexicalSpace` | full | as a field (values from XSD) |
| Core §11.3 | Table 1 lexical forms (non-normative) | — | informative | non-normative; canonical mappings are parameters |
| Core §12 | Output dataset contains the generated triples, MUST NOT contain others | `outputDataset` | full | |
| Core §12 | MAY give access to additional triples | — | informative | permission (MAY); states no requirement |
| Core §12 | MAY rename blank nodes; clients SHOULD NOT rely on identifiers | — | full | identifiers are arbitrary strings; no client modelled |
| Core §12 note | No empty named graphs | `outputDataset_noEmptyNamed` | full | proved |
| Core §12 note | Bijective mapping from values to blank node identifiers | `termRules` (identifier = lexical form) | informative | note: the mapping function is implementation-dependent and only "may be required" |
| Core §12.1 | Each generated triple MUST be placed into one or more graphs | `genIter` | simplified | dropped when all graph maps generate nothing (Obs. 29) |
| Core §12.1 | Algorithm: let sm, iterations, classes, sgm | `genIter`, `itersOf` | full | |
| Core §12.1 | Steps 1–4 (subject, subject graphs, class triples, POM triples) | `genIter` | full | per iteration |
| Core §12.1 | Referencing object map steps (joined iteration pairs) | `genIter`, `genParentSubjects`, `joinOk` | full | grouped by child iteration |
| Core §12.1 | MAY use alternative implementations | — | informative | permission (MAY); states no requirement |
| Core §12.1.1 | Add triples: 4 steps | `addTriples`, `addQuad`, `addTriples_empty_subject` | full | |
| Core §12.1.1 | No duplicate triples | `Graph.insert`, `Graph.insert_idem` | full | |
| Core §12.2 | Result: empty, RDF term, or data error | `TOut`, `DataError` | full | |
| Core §12.2 | Generated term: constant / reference / template cases | `genTerms` | full | |
| Core §12.2 | Term generation rule 1: null → no term | `genTerms` (filter), `isNullVal` | full | |
| Core §12.2 | Rule 2: rml:IRI / rml:UnsafeIRI (absolute, else base + value, else error) | `iriRule`, `termRules` | full | |
| Core §12.2 | Rule 3: rml:URI / rml:UnsafeURI | `iriRule`, `termRules` | full | |
| Core §12.2 | Rule 4: rml:BlankNode (from value, or fresh) | `termRules`, `genTerms` | full | |
| Core §12.2 | Rule 5: rml:Literal (language map, datatype map, natural literal) | `literalRule` | full | Cartesian reading (Obs. 28) |
| Core §13 | n-ary Cartesian product | `cartesian`, `cartesian_length_mem`, `cartesian_nil_factor` | full | |

### RML-IO

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| IO §3 | Namespace; classes rml:LogicalSource, rml:Source | `ioVocab` | full | |
| IO §3.1 | Logical source = abstract logical source for a triples map | `LogicalSource` | full | |
| IO §3.1 | MUST adhere to abstract logical source properties | `LogicalSource` | full | |
| IO §3.1 | Exactly one rml:source | `LogicalSource.source`, `lsHasOneSource` | full | |
| IO §3.1 | Reference formulation MUST be specified for RDB, CSV, TSV, XML, JSON | `refFormulationMust` | full | conflicts with defaults (Obs. 13) |
| IO §3.1 | Default reference formulations | `defaultRefFormulation`, `effectiveRefFormulation` | full | |
| IO §3.1 | CSV/TSV iterator is a row, must not be specified | `effectiveIteration`, `mappingErrors` | full | |
| IO §3.1 | XML / JSON iterator valid reference | `Env.iterations` | parameter | |
| IO §3.1 | SQL query or table; SELECT * FROM {table} | `sqlTableQuery`, `effectiveIteration` | full | |
| IO §3.1 | Each property MUST occur only once | `lsRepeatedProps` | full | graph check |
| IO §3.1 | rml:source domain/range table | `LogicalSource.source` | full | |
| IO §3.1.1 | Five reference formulations | `RefFormulation`, `readRefFormulation` | full | |
| IO §3.1.1 | XPath namespaces (rml:namespacePrefix, rml:namespaceURL) | `RefFormulation.xpath`, `readRefFormulation` | full | |
| IO §3.1.1 | Formulations defined in the registry | `Env.eval` | parameter | |
| IO §3.2 | Source properties take precedence over other descriptions | `sourcePrecedence`, `rml_encoding_over_csvw` | parameter | values of other descriptions (CSVW, DCAT) are arguments; RML value wins |
| IO §3.2 | Zero or one rml:encoding, default UTF-8 | `Source.encoding`, `Source.effectiveEncoding`, `sourceRepeatedProps` | full | |
| IO §3.2 / §3.2.1 | rml:null values, union with the data model's NULL | `Source.nulls`, `isNullVal` | full | |
| IO §3.2 | Zero or one rml:compression, default none | `Source.compression`, `Source.effectiveCompression` | full | |
| IO §3.2 | Property table (domains, ranges) | `Source` | full | |
| IO §3.2.2 | Compression formats (5, extensible) | `Compression`, `readCompression` | full | |
| IO §3.2.3 | Encodings (2, extensible) | `Encoding`, `readEncoding` | full | |
| IO §3.3 | rml:FilePath with roots CWD, mapping directory, literal | `Root`, `Access.filePath`, `readAccess` | full | |
| IO §3.3 | Absolute path of a relative path | `absolutePathWith`, `absolutePath`, `absolutePath_eq_with` | parameter | path resolution is an argument `resolve`; `absolutePath` instantiates it with `joinPath` |
| IO §3.3 | Default root: current working directory | `effectiveRoot` | full | |
| IO §4 | Logical target vocabulary | `ioVocab` | full | |
| IO §4.1 | rml:target MUST specify the target | `LogicalTarget.target` | full | |
| IO §4.2 | Target MAY have serialization (default N-Quads), compression, encoding | `LogicalTarget.effectiveSerialization`, `Target.effectiveCompression`, `Target.effectiveEncoding` | full | |
| IO §4.2 | Targets the same if effectively equal | `LogicalTarget` (`DecidableEq`) | full | |
| IO §4.2.1 | Serialization formats from the W3C formats namespace | `formats` | full | |
| IO §4.2.2 | Six modes, default rml:Write | `Mode`, `Target.effectiveMode`, `Mode.writes`, `Mode.truncates` | full | |
| IO §4.2.3 | Target compression formats | `Target.compression` | full | |
| IO §4.2.4 | Target encodings | `Target.encoding` | full | |
| IO §4.2.5 | rml:FilePath reused for targets | `Target.access` | full | |
| IO §6 | rml:logicalTarget on term maps | `TermMap.targets`, `readTermMap` | full | |
| IO §6 | Default target of the processor | `exportedTo none` | full | |
| IO §6 | Triple exported to every target of the term maps involved, else default | `Quad.targets`, `genIter`, `exportedTo` | full | |
| IO §6 | No targets in the document → default target | `exportedTo none` | full | |
| IO §7.1–7.6 | Subject, predicate, object, graph, language, datatype map targets | `genIter` (target collection) | full | |
| IO §7.7 | Function map targets | — | simplified | targets inside function executions not propagated |
| IO §7.4 | Graph map with a target without named-graph serialization: mapping invalid | `supportsNamedGraphs`, `graphTargetErrors` | full | reading in Obs. 15 |
| IO §7.4 | A named graph spread over targets must be combined | — | informative | no formal content |
| IO §8 | Multiple targets; written only once | `exportedTo` (`nub'`) | full | |
| IO §9 | Overriding by separate triples maps or FnO conditions | `TermMap.condition` | informative | section 9 is advice with examples; the behaviour is the target routing of §6 |

### RML-CC

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| CC §3.1 | Iterations | `itersOf` | full | |
| CC §3.2 | Multi-valued term map | `genTerms` (lists) | full | |
| CC §3.3 | Named collection or container | `Coll.named` | full | |
| CC §3.4 | Well-formed vs ill-formed | `illFormedNodes` | full | |
| CC §3.4 | RMLCCV MUST report ill-formed collections / containers | `rmlccv` | full | |
| CC §3.4 | Processor may include an RMLCCV | — | informative | permission (MAY); states no requirement |
| CC §5.1.1 | GatherMap: exactly one rml:gather, one rml:gatherAs, 0/1 rml:strategy | `Gather`, `readTermMap` | full | |
| CC §5.1.2 | rml:Strategy | `Strategy` | full | |
| CC §5.2.1 | rml:gather: non-empty list of term maps, may nest | `GatherMember`, `termMapErrors` | full | |
| CC §5.2.2 | Strategies append / Cartesian product; default append | `genGather` | full | |
| CC §5.2.3 | rml:gatherAs range rdf:Seq, Bag, Alt, List | `GatherAs`, `readGatherAs` | full | |
| CC §5.2.4 | rml:allowEmptyListAndContainer, default false | `Gather` (`allowEmpty`), `genGather` | full | |
| CC §5.3.1 | rml:append order = declaration order | `genGather` | full | |
| CC §5.3.2 | rml:cartesianProduct | `genGather`, `cartesian` | full | |
| CC §6.1 | Gather map in any term map; the head node is the generated term | `genTerms` (gather branch) | full | |
| CC §6.2 | No expression → new blank node head; expression → named head | `genGather` | full | |
| CC §6.3 | MUST concatenate named collections with the same head | `mergeColls` | full | |
| CC §6.3.1 | Order of iterations respected | `mergeColls` | full | |
| CC §7.1 | MUST replace an empty list's head by rdf:nil | `genGather` | full | |
| CC (RDF) | Rendering of collections and containers | `renderColl`, `listTriples` | simplified | `rdf:type` optional (Obs. 18); graph placement = graphs of the triple using the head |
| CC §7.3 | Referencing object maps inside a gather list | `GatherMember.refObjectMap`, `genParentSubjects` | full | |

### RML-FNML

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| FNML §3 | Expression map may have rml:functionExecution | `Expr.function` | full | |
| FNML §3 | Function-valued expression map; 0/1 rml:returnMap | `Expr.function` | full | |
| FNML §3 | Zero or one rml:condition | `TermMap.condition` | full | |
| FNML §3 | Processor MUST support functionExecution and condition | `evalValues`, `evalFunction` | full | |
| FNML §3.1 | Default term type Literal for function-valued object maps | `defaultTermType` | full | |
| FNML §4.1 | Values generated by executing an FnO function, capturing a return value | `evalFunction` | full | |
| FNML §4.1 | Exactly one rml:functionExecution, 0/1 rml:returnMap or rml:return | `Expr.function`, `readTermMap` | full | |
| FNML §4.1 | Property table | `Syntax` | full | |
| FNML §4.1.1 | Return map MUST generate an IRI; rml:return shortcut | `evalFunction`, `shortcutTable` | full | |
| FNML §4.1.1 | Default: first of fno:returns | `evalFunction`, `FnDecl.returns` | full | |
| FNML §4.2 | MAY rml:condition; MUST be an expression map; MUST return xsd:boolean | `TermMap.condition`, `DataModel.asBool` | full | |
| FNML §4.2.1 | Condition evaluated first; true → normal; false/null/error → no value | `applyCondition`, `evalValues` | simplified | multi-valued conditions (Obs. 22) |
| FNML §4.2.1 | Equivalent to wrapping in rml-fn:IF | `condition_eq_IF` | full | proved for single values |
| FNML §4.3 | Exactly one function map (rml:functionMap / rml:function), zero or more inputs | `FunctionExecution`, `shortcutTable` | full | |
| FNML §4.3 | Function map MUST generate an IRI | `evalFunction` | full | non-IRIs ignored |
| FNML §4.3.1 | Named vs anonymous executions (reuse) | `FunctionExecution` (`name`) | simplified | reuse is not observable for pure functions; spec has a TODO |
| FNML §4.3.2 | Dynamic function selection | `evalFunction` (function map is a term map) | full | |
| FNML §4.4 | Input: exactly one parameter map, exactly one input value map | `Input` | full | |
| FNML §4.4 | Parameter map MUST generate an IRI; rml:parameter shortcut | `evalFunction`, `shortcutTable` | full | |
| FNML §4.4 | rml:inputValue shortcut | `shortcutTable` | full | |
| FNML §4.4.1 | Dynamic parameter mapping | `evalFunction` | full | |
| FNML §4.4.2 | Input value map is a term map on the same iteration | `evalFunction` | full | |
| FNML §5.1 | FnO declarations (fno:expects, fno:returns lists) | `FnDecl`, `readFnDecl` | full | |
| FNML §5.1 | Function implementations | `Env.fnImpl` | parameter | FnO execution delegated |
| FNML §5.2 | MUST support rml-fn:isNull | `builtinImpl` | full | |
| FNML §5.2 | MUST support rml-fn:isNotNull | `builtinImpl` | full | |
| FNML §5.2 | MUST support rml-fn:equals (SPARQL operator semantics) | `builtinImpl` (`eq`) | parameter | SPARQL `=` is an argument |
| FNML §5.2 | MUST support rml-fn:notEquals | `builtinImpl` | full | |
| FNML §5.2 | MUST support rml-fn:IF | `builtinImpl` | full | |
| FNML §5.2 | Built-in declarations | `builtinDecls` | full | |
| FNML §6.3 | Multi-value processing: evaluate per value | `evalFunction` (Cartesian product of inputs) | full | |
| FNML §6.1 | Execution reuse semantics | — | informative | editor's TODO; nothing is specified |

### RML-star

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| star §3 | RML-star mapping; asserted / non-asserted triples maps | `Assertion`, `TriplesMap.assertion` | full | |
| star §3 | Output dataset is an RDF-star dataset | `outputDataset` with `Term.quoted` | full | |
| star §3 | MAY rename blank nodes | — | informative | permission (MAY); states no requirement |
| star §3 | Access to an SQL connection or an input data source | `Env` | parameter | |
| star §3 | Base IRI per R2RML | `baseOf`, `baseIRIShould` | full | |
| star §3 | Vocabulary (classes incl. RML-Core ones) | `starVocab`, `coreVocab` | full | |
| star §3.1 | Superclasses, domain/range of rml:quotedTriplesMap | `starSuperclass` | full | |
| star §4 | Star map in subject or object maps, linked by rml:quotedTriplesMap | `Expr.quoted`, `readTermMap`, `starMapsMisplaced`, `star_position` | full | star maps in predicate or graph maps are reported; subject and object maps allowed |
| star §4 | Quoted triples = triples of the quoted triples map (same iteration) | `genStar` | full | |
| star §4 | Asserted maps generate asserted triples; non-asserted do not | `assertedMaps` | full | |
| star §4 | Summary table | `starTable`, `starCell` | full | |
| star §4 | rml:NonAssertedTriplesMap must be quoted | `mappingErrors` | full | |
| star §5 | Join: Cartesian product filtered by join conditions | `genStar`, `joinOk` | full | |
| star §5 | Different logical sources → at least one join condition | `mappingErrors` | full | |
| star §5.1, §6 | Referencing object maps and nesting (no new semantics) | `genStar` → `genIter` | full | |

### Original RML (rml.io v1.1.2), comparison only

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| orig. §1–§9, §10 | Original language | `originalVocabulary`, `toNew`, `migrate` | omitted | not translated; vocabulary index (§10) mapped to the new vocabulary and the §3.1 example migrated and run |

## Validation

Each check is a theorem proved by kernel evaluation (`decide` or `decide +kernel`) unless noted.
Expected values are those printed in the documents; where the printed value cannot be produced by
the normative text, the theorem states what the text produces (and that it differs).

RML-Core (`CoreExamples.lean`, `GraphExamples.lean`):
- Examples 1–4: `example2` (complete output, default graph only, no data errors),
  `example3_images`, `example3_album`, `example2_valid` (MUST conditions);
  `example2_from_graph` (the RDF form of the mapping, read by `readMapping`).
- Example 5 (base IRI): `example5`; §4.1.1 default base: `default_base_iri`; SHOULDs:
  `base_iri_should`.
- Examples 6, 7, 8: `example6`, `example7`, `example8`.
- Example 9 (IRI-safe): `example9`; Example 10 (UnsafeIRI): `example10_data_error` (Obs. 9).
- Example 11 (escapes): `example11`; §7.1.3 syntax: `template_syntax`; template value with NULL:
  `template_value_cases`.
- §8.3.1 table, all five rows, IRI-safe and URI-safe: `iri_uri_safe_table`.
- Examples 12, 13, 14: `example12`, `example13` (Obs. 10), `example14`.
- §11.2 "X"^^xsd:boolean: `illtyped_boolean`; data validator: `illtyped_reported`.
- §8.4.1 defaults: `default_term_types`.
- Example 15: `example15` (Obs. 11); Example 16: `example16`; Example 17: `example17`,
  `example17_effectively_equal` (graph level, `rdfs:label` and blank node vs IRI); Example 18:
  `example16_eq_example18`, `shortcuts_expanded`; §9.2 MUST: `join_required`.
- Example 19 (three graph-map variants): `example19_constant`, `example19_template`,
  `example19_blank`.
- §13 example: `cartesian_example`; §6 note and §8.4.2: `no_logical_source`; §12 note:
  `outputDataset_noEmptyNamed` (proved for every environment and mapping).
- §3.2 SHOULDs: `graph_should_checks`, `vocabulary_facts`.

RML-IO (`Io.lean`): `io_defaults`, `source_defaults` (§3.2 "#JSON" example), `null_foo` (§3.2
NULL / "foo"), `relative_paths` (§3.3 three examples), `target_defaults`, `io_section6` (§6
Leverage example), `io_7_2`, `io_7_3`, `io_7_4` (incl. the invalid Turtle target), `io_7_5`,
`io_7_6`, `io_8_written_once` (§8, §8.5), `undeclared_target`.

RML-CC (`Cc.lean`): `cc_4_2`, `cc_4_3`, `cc_append` (§5.3.1), `cc_cartesian` (§5.3.2, §6.3.2
unnamed), `cc_6_2`, `cc_6_3_1_unnamed`, `cc_6_3_1_named`, `cc_6_3_2`, `cc_6_3_3` (append and
Cartesian), `cc_7_1` (three variants), `cc_7_2` (Obs. 19), `cc_7_3`, `cc_7_3_collision`
(Obs. 20), `cc_7_4`, `rmlccv_examples` (§3.4 both examples), `empty_gather_invalid`.

RML-FNML (`Fnml.lean`): `fnml_2_1` (§2.1 both outputs, §3.1 default term type),
`fnml_default_return` (§4.1.1), `fnml_4_5` (Example 2), `fnml_isNull`, `fnml_condition_vs_IF`
(§4.2, Obs. 23), `condition_eq_IF` (proved for all data models), `fnml_6_1`, `fnml_6_2`,
`fnml_6_3`, `fnml_6_4` (Obs. 24), `fnml_6_5`, `fnml_dynamic_function` (§4.3.2),
`fno_declaration` (§5.1 Example 3).

RML-star (`Star.lean`): `star_4_asserted`, `star_4_object`, `star_4_nonasserted` (with the §4
table), `nonasserted_must_be_quoted`, `star_5_join` (with the MUST), `star_5_1`,
`star_6_nested` (Obs. 26), `core_output_plain`.

Original RML (`Original.lean`): `original_vocabulary_mapping`, `original_3_1_migrated`.

No official test suite was used: the RML test cases (kg-construct `rml-core` test-cases) are
referenced by the document but were not fetched; all checks come from the documents' own
examples.

## Stated claims not proved

- Core §4.1.1 note: concatenation and RFC 3986 relative resolution are equivalent under the four
  conditions. The conditions are transcribed (`concatEqualsResolution`); RFC 3986 resolution is
  not, so the equivalence is neither checked nor proved here.
- Core §4.1.1 note: string concatenation "ensures that the original expression evaluation result
  can be reconstructed from the generated absolute IRI" — not stated or proved.
- Core §12.1: alternative implementations must give a "semantically equivalent" output dataset;
  no notion of semantic equivalence of datasets is defined here.
- Core §12 note: a bijective mapping from values to blank node identifiers may be required — the
  model uses the identity on lexical forms; bijectivity is not discussed.
- FNML §4.2.1: equivalence of `rml:condition` with an `rml-fn:IF` wrapper is proved only for one
  condition value and one expression value (`condition_eq_IF`), not for multi-valued results.
- FNML §6.1: "the ex:parseAddress function is executed only once per record iteration" — not
  modelled (only the output is), so not checked.
- CC §6.3: concatenation "avoid[s] generating ill-formed collections" — checked on the examples
  (`illFormedNodes g = []`), not proved in general.

## Observations

None of these appear in an earlier audit (there is no earlier RML audit).

1. Core §8 / §8.4 vs §10. "a graph map (rml:GraphMap) is a rule that SHOULD generate an IRI";
   §8.4 allows only "rml:IRI, rml:URI" for graph maps; but §10 says "Possible target graphs are
   the unnamed default graph, the IRI-named named graphs, and blank node named named graphs" and
   its third example uses `rml:termType rml:BlankNode` on a graph map; §12.1.1 then calls target
   graphs "a set of zero or more IRIs". Choice: blank node graph names allowed and added
   (`allowedTermType` keeps the §8.4 list for checks only on explicit term types except blank
   node graphs are accepted at generation; `addTriples` accepts IRIs and blank nodes). Possible
   defect in normative text.
2. Core §9.1 vs §9.2. "A referencing object map ... MUST have: ... one or more join condition
   (rml:joinCondition) properties", but §9.2 requires join conditions only "If the the logical
   source ... [is] not effectively equal", and Examples 15 and 17 have none. Choice: zero join
   conditions allowed; then the child iteration is joined with itself when the logical sources
   are effectively equal. Possible defect in normative text.
3. Core §9.2. "A join condition is satisfied if the result of evaluating the child map ... is
   equal to the result of evaluating the parent map". Results are lists; in Example 4 the child
   result is [116, 117] and the parent result [116], and the join must succeed. Choice: satisfied
   when some child value equals some parent value (`joinValuesMatch`). Possible defect in
   normative text.
4. Core §3.2 vs §9.1. §3.2 lists "rml:RefObjectMap is the class of referencing object maps";
   §9.1 writes "A referencing object map (rml:ReferencingObjectMap)". Choice: both kept in the
   vocabulary. Narrow (vocabulary naming).
5. Core §6 vs §12.1. "All RDF triples generated from one logical iteration in the logical source
   share the same subject" and "Let subject be the generated RDF term", but a reference-valued
   subject map can yield several values (§8.2 "For each value in the list, an RDF term is
   created"). Choice: one set of triples per generated subject. Narrow (ambiguity).
6. Core §7.1.3. "Let value be the value at the index of product corresponding with the index of
   value in template" — with a reference expression occurring twice in a template the product
   ranges over the reference expression *set*, so the index is not defined for the second
   occurrence. Choice: every occurrence of the same expression takes the same component. Narrow
   (ambiguity).
7. Core §7.1.3 steps 2.3.1 and 3. "For each value in values: Let value be the natural RDF lexical
   form corresponding to value" (rebinds the loop variable, the list is unchanged) and "Let result
   be the n-ary Cartesian product of result" (result is the reference expression set, not the
   value lists). Choice: the product of the lists of lexical forms. Narrow (ambiguity).
8. Core §8.3.1 / §12.2 vs §8.4. `rml:UnsafeIRI` (§8.3.1 note, §12.2) and `rml:UnsafeURI` (§12.2)
   are term types, but §8.4 "MUST be one of the following options" lists neither, and §3.2 does
   not mention them. Choice: admitted wherever rml:IRI / rml:URI are. Narrow (vocabulary).
9. Core §8.3.1 note and Example 10 vs §12.2. "If IRIs need to be generated without
   percent-encoding, then the term map MUST use rml:UnsafeIRI"; Example 10 prints
   `<http://data.example.com/author/Zoë Krüger>`. §12.2 step 2 returns an IRI only if the value
   (or base + value) "is a valid absolute IRI [RFC3987]", otherwise "raise a data error"; a
   space is not allowed in an RFC 3987 IRI, so Example 10 raises a data error
   (`example10_data_error`). An unencoded value that is not a valid IRI can never be generated,
   so `rml:UnsafeIRI` only differs from `rml:IRI` on values that are already valid. Possible
   defect in normative text.
10. Core Example 13. The object map is put in `<#ImageTriplesMap>` and the output subject is
    `image/116`, but `CreatedDate` and `DateFormat` exist only in `album.json`. Choice: run on the
    album iteration; the object `"2023-10-01"^^xsd:date` matches. Narrow (example).
11. Core Example 15. Printed output
    `<http://data.example.com/image/116> ex:hasThumbnail <http://data.example.com/image/116/thumbnail>`;
    the parent subject map is `rml:reference "$.Thumbnail.Url"`, whose value is
    `http://www.example.com/image/481989943` (`example15`). Examples 15 and 17 also write
    `rr:IRI` (see 30). Narrow (example).
12. Core examples vs IO §3.3. The RML-Core examples use `a rml:RelativePathSource`; RML-IO
    defines only `rml:FilePath`. Choice: read both as file paths. Narrow (vocabulary).
13. IO §3.1. "The reference formulation MUST be specified in the case that the data source is a
    relational database, CSV, TSV, XML, or JSON data sources." followed by "By default
    rml:SQL2008Query for databases, rml:CSV for CSV and TSV data sources ...", and the §3.3 CSV
    example and the §5 example omit it. Choice: both transcribed (`refFormulationMust`,
    `defaultRefFormulation`); generation uses the default. Possible defect in normative text.
14. IO §4.2. The property table gives `rml:serialization` the domain `rml:LogicalTarget`, while
    the text lists "The serialization format (rml:serialization)" among the properties a Target
    "MAY contain" and the examples put it on the logical target. Choice: a field of
    `LogicalTarget`. Narrow (vocabulary table).
15. IO §7.4. "When a Target contains a serialization format which does not support named graphs
    and a Graph Map is used, the mapping is considered invalid." It is unclear whether any graph
    map in the mapping or only one exported to that target counts. Choice: only graph maps that
    name the target (`graphTargetErrors`). Narrow (ambiguity).
16. IO §6 (and §5) example. The template is `http://example.com/{id}` but the printed output uses
    `<http://example.org/0>`, ...; the input has "Eliot Spender", the output "Eliot Spencer";
    the N-Triples dump is printed under `file:///data/dump1.nq`. Choice: routing checked with
    the IRIs the template generates. Narrow (example).
17. Core §8.4.2. "To change the default term type of a subject map or graph map to a blank node,
    the term type MUST be explicitly defined to be a rml:BlankNode or `rml:URI." A URI is not a
    blank node (garbled text). Choice: ignored. Narrow (editorial).
18. CC §6.2, §7.4 vs §7.2. The printed containers of §6.2 and §7.4 have no `rdf:type` triple;
    §7.2 prints `[ a rdf:Bag; ... ]`. Choice: an option `typeContainers` (false for §6.2 / §7.4,
    true for §7.2). Narrow (example; the generation of `rdf:type` is not specified).
19. CC §7.2. `rml:template "/person{ID}"` with base IRI `http://example.org/` (CC §2.2) is printed
    as `:person1` = `http://example.org/person1`; RML-Core concatenation (§12.2 step 2.3) gives
    `http://example.org//person1`, the §4.1.1 condition "the relative IRI does not start with a
    slash" being violated. Choice: Core's concatenation (`cc_7_2`). Narrow (example).
20. CC §7.3 "Continuing with the relational data example". Both `<#AuthorTM>` (§7.2) and
    `<#BookTM>` name their heads with `rml:reference "ID" ; rml:termType rml:BlankNode`, so the
    bag of `:person1` and the list of `:book1` share blank node "1" in the default graph and §6.3
    ("MUST concatenate") merges them (`cc_7_3_collision`). Narrow (example).
21. CC §7.2, §7.3. `rml:logicalTable [ rml:tableName "AUTHOR" ]` is R2RML vocabulary in the
    `rml:` namespace and is not defined by RML-Core or RML-IO. Choice: read as an SQL table source.
    Narrow (vocabulary).
22. FNML §4.2.1 vs §6.4. "If the condition evaluates to false ... the expression map generates no
    value for that iteration", but in §6.4 the condition yields three values for the three scores
    and filters them one by one. Choice: a single condition value governs all values; a
    condition with as many values as the expression filters pointwise; other shapes generate
    nothing (`applyCondition`). Possible defect in normative text.
23. FNML §4.2 vs §5.2. The `rml-fn:IF` rewriting binds `rml-fn:expressionParam`, but §5.2 gives
    IF the parameters "rml-fn:boolParam", "rml-fn:thenValue", "rml-fn:elseValue". As printed, the
    rewriting generates nothing; with `rml-fn:thenValue` it agrees with the condition
    (`fnml_condition_vs_IF`). Narrow (example).
24. FNML §6.4 (and IO §7). JSON numbers are printed as plain strings (`"10"`, `"33"`), while
    RML-Core Example 2 prints `ex:height 600` (an integer). Choice: the toy JSON natural mapping
    gives `xsd:integer`; §6.4 is checked on lexical forms. Narrow (example; natural mappings are in
    the registry).
25. RML-star §4–§6. Templates `http://example.com/{entity}` but outputs `ex:Alice` with
    `ex: = http://example.org/`; CSV values printed as decimals (`0.8`). Choice: IRIs as generated,
    CSV values as strings. Narrow (example).
26. RML-star §6. The input row "Alice , Giraffe , 1.0 , alpha" is printed as
    `<< << ex:Alice a ex:Giraffe >> ex:confidence 1.0 >> ex:predictedBy ex:beta .`
    (`star_6_nested` produces `alpha`). Narrow (example).
27. Core Example 5. The Turtle is malformed: `rml:source` is attached directly to the triples map
    and a stray `] ;` follows the iterator. Choice: read as a logical source on `album.json`.
    Narrow (example).
28. Core §12.2 step 5 vs §8.5. "evaluate the language map to obtain a language tag. If the result
    is a valid language tag ..." (one tag) vs §8.5 "the resulting terms are generated by the n-ary
    Cartesian product combination of T × L". Choice: Cartesian product (`literalRule`). Narrow
    (ambiguity).
29. Core §12.1. "Each generated triple MUST be placed into one or more graphs", but when sgm is
    non-empty and its graph maps generate no term for an iteration, the target-graph set
    `subject_graphs` is empty and §12.1.1 adds the triple nowhere. Choice: the triple is dropped.
    Narrow (edge case).
30. Core Examples 15, 17 write `rml:termType rr:IRI` (R2RML namespace). Choice: in the abstract
    syntax the intended `rml:IRI` is used; the reader would ignore `rr:IRI` (and the default is
    IRI anyway). Narrow (example).
31. FNML §5. The editor's note gives the prefix `fns: http://example.com/fns#` while the functions
    are `rml-fn:` (`http://w3id.org/rml/fn/`); §5.1 declares `grel:toUpperCase` while the
    examples call `grel:toUppercase`. Choice: `rml-fn:` and `grel:toUppercase`. Narrow (example).
32. CC §7.3. The mapping uses `ex:writtenBy`, the output `ex:writtenby`. Choice: `ex:writtenBy`.
    Narrow (example).
33. Core §12.2 rule 1 vs FNML §5.2. Core drops null values when generating terms; `rml-fn:isNull`
    "Returns true if the input is null or empty", which needs null values to reach function
    inputs. Choice: expression evaluation keeps nulls and term generation, joins and templates
    drop them (`fnml_isNull`). Narrow (ambiguity between modules).
