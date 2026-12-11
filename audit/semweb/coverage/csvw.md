# CSV on the Web (Model for Tabular Data, Metadata Vocabulary, csv2rdf, csv2json): Lean translation coverage

## Documents

* Model for Tabular Data and Metadata on the Web, W3C Recommendation 17 December 2015, `https://www.w3.org/TR/tabular-data-model/`, saved as `$DATA/semweb-audit-scratch/full/csvw/src/tabular-data-model.html` (text `tabular-data-model.txt`). Called "Model" below.
* Metadata Vocabulary for Tabular Data, W3C Recommendation 17 December 2015, `https://www.w3.org/TR/tabular-metadata/` (`src/tabular-metadata.{html,txt}`). Called "Metadata" below.
* Generating RDF from Tabular Data on the Web, W3C Recommendation 17 December 2015, `https://www.w3.org/TR/csv2rdf/` (`src/csv2rdf.{html,txt}`).
* Generating JSON from Tabular Data on the Web, W3C Recommendation 17 December 2015, `https://www.w3.org/TR/csv2json/` (`src/csv2json.{html,txt}`).
* The CSVW JSON-LD context `https://www.w3.org/ns/csvw.jsonld` (`src/csvw-context.jsonld`): the 41 predefined prefixes and the term definitions used for prefix expansion and URL compaction.
* XML Schema 1.1 Part 2 (`src/xmlschema11-2.{html,txt}`), consulted for the base types of the built-in datatypes and their lexical spaces.
* Errata: the errata page is filled in by JavaScript from GitHub; the GitHub issues with label "Errata" of `w3c/csvw` were saved as `src/errata-issues.json` (#801 commentPrefix default, #838 typos, #843 common property names, #849 uriTemplate, #855/#857 `[...]` in examples, #860 @context as "array property", #890 groupChar range).
* Test suite: `https://w3c.github.io/csvw/tests/` manifests `manifest-rdf.jsonld`, `manifest-validation.jsonld`, `manifest-json.jsonld` and about 90 test files (`src/tests/`; 35 downloads failed on a slow connection, listed in `src/tests/files.txt`).
* Lean: `Owl2Verify/SemWeb/Full/Csvw.lean` and the parts `Owl2Verify/SemWeb/Full/Csvw/{Core,Datatypes,Model,Parsing,ParsingExamples,Cells,Metadata,Annotate,Csv2Rdf,Csv2Json,JsonText,Examples,MetadataExamples,TestSuite}.lean`. The parts import no other module of the library (other agents were editing `Owl2Verify/SemWeb/Full/` at the same time): RDF terms, graphs and JSON values are defined in `Core.lean`.
* There is no earlier audit of these documents in `audit/semweb/`.
* Scratch material (compile scripts, evaluation files) is under `$DATA/semweb-audit-scratch/full/csvw/scratch/`.

## What is a parameter

Everything another specification defines and that is too large to transcribe is a field of the structure `Params` (`Core.lean`), or of `Web` (`Annotate.lean`) for HTTP. No `axiom` or `opaque` is used. Each field has a sample instance used by the examples (`sampleParams`):

| Parameter | Delegated to | Sample instance |
|---|---|---|
| `resolve` | RFC 3986 reference resolution | `resolveSimple`: absolute references, fragments, absolute paths and relative paths against the base directory; no dot-segment removal |
| `normalizeUrl` | Model §6.3 URL normalization (RFC 3987 §5.3) | identity |
| `expandTemplate` | RFC 6570 URI templates | `expandTemplateSimple`: levels 1 to 3 with the operators none, `+`, `#`, `.`, `/`, `;`, `?`, `&`, lists and empty lists; no prefix modifiers `:n`, no explode `*` |
| `regexMatch` | XML Schema regular expressions (format of string, duration and other types) | always `none` (format ignored, a warning) |
| `isLangTag` | BCP 47 well-formedness | `isLangTagSimple`: alphanumeric subtags of 1 to 8 characters, first subtag letters |
| `fetchJson` | retrieving a JSON document (object properties given as URLs, metadata files) | always `none`, or a table of documents in the examples |
| `percentEncode`, `percentDecode` | RFC 3986 percent-encoding | UTF-8 encoding of everything but unreserved characters; ASCII-only decoding |
| `numberPattern` | UAX 35 number patterns (`format.pattern` of numeric datatypes) | always `none` (the pattern is ignored with a warning; the default number grammar of Model §6.4.2 is used) |
| `Web.fetchText`, `linkHeaders`, `contentType`, `contentTypeParams`, `contentLanguage` | HTTP (RFC 7230-7235, RFC 5988 Link header) | a table from URL to text in each example |

Character decoding (the `encoding` flag) is not modelled: input is a Lean `String` (already decoded Unicode); the flag is carried but unused. Date and time format patterns (Model §6.4.4) are NOT a parameter: the fixed list of patterns of §6.4.4 is transcribed.

## Summary

* Inventory: 104 items. Full: 82; simplified: 7; parameter: 5; omitted: 10. The omitted items are non-normative or display text, recommendations to publishers, provenance, running transformation scripts, and the Metadata §5.5.2 foreign-key examples.
* Lean: 4753 lines in 15 files; 25 theorems and 71 examples checked by the kernel (`decide +kernel`, except `strings_are_unicode`, a short proof), and 40 build-time `#guard` checks (compiled evaluation, not proofs) for everything that runs metadata processing; about 454 definitions. No `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`, `extern`. Axioms checked with `#print axioms` on 11 representative kernel-checked theorems (in a scratch file outside the repository): only `propext`, `Classical.choice`, `Quot.sound` (two depend on none).
* The three most important limits: (1) everything that processes metadata (normalization, the error rules, annotation, and therefore all end-to-end runs of the worked examples and the test-suite sample) is checked only by build-time `#guard` evaluation, not by kernel proofs, because `processObject` is compiled by well-founded recursion that the kernel does not evaluate; (2) XML Schema regular expressions (format of strings, durations, other types) and UAX 35 number patterns are parameters whose sample instances do nothing, and the sample URL resolution has no dot-segment removal with URL normalization the identity; (3) value constraints on dates ignore time zones and compare durations component-wise, and the lexical checks for Name, NCName, language and base64 are ASCII approximations.
* Possible new specification defects (not in the errata list): P1 (the "read a quoted value" step of Model §8 never keeps the closing quote, so Example 20 fails when read literally), P3 (every row whose last field is quoted raises an error), C3 (Model Example 12 contradicts the cell-parsing steps for an empty cell with a default and a separator), M3 (the default dialect description sets trim to false, the trim property defaults to true), J1 (csv2json Example 11 uses property names that the metadata of Example 10 does not give), M6 (Metadata Examples 41, 44, 45, 48 are not JSON). P2, P4-P8, C1, C4, C5, L1, M1, M4, M5 are smaller.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Model 1-3 | Introduction, conformance, typographical conventions | - | omitted | no formal content beyond the MUST statements translated below |
| Model 4 | Annotations: core annotations and non-core annotations (any number, JSON-LD values) | `others` fields of `Cell`, `Column`, `Row`, `Table`, `TableGroup`, `Datatype` | full | non-core annotations are kept as normalized JSON |
| Model 4.1 | Group of tables: id, notes, tables | `TableGroup` | full |  |
| Model 4.2 | Table: columns, table direction, foreign keys, id, notes, rows, schema, suppress output, transformations, url | `Table` | full | the reference from a table to its group is implicit (position in `TableGroup.tables`) |
| Model 4.2 | "MUST have one or more columns", "MUST have one or more rows", order of columns/rows | `Table.wf` | simplified | the row requirement is a flag (`requireRows`) because the parsing algorithm produces tables without rows (Observation P8) |
| Model 4.3 | Column: about URL, cells, datatype, default, lang, name, null, number, ordered, property URL, required, separator, source number, suppress output, table, text direction, titles, value URL, virtual | `Column`, `Table.columnCells` | full | cells and table are back-references, represented by position (cell.column, row number) |
| Model 4.3 | "virtual columns MUST appear after all other non-virtual columns"; unique names | `virtualLast`, `Table.wf`, `kindChecks` | full |  |
| Model 4.4 | Row: cells, number, primary key, titles, referenced rows, source number, table | `Row`, `Row.cell?` | full | referenced rows are (foreign key index, (table index, row number)) |
| Model 4.5 | Cell: about URL, column, errors, ordered, property URL, row, string value, table, text direction, value, value URL | `Cell`, `CellValue`, `Atom` | full |  |
| Model 4.6 | Built-in datatypes (the 44 names of the diagram and the list), base types | `Builtin`, `Builtin.parent`, `ancestors`, `isA`, `builtin_count`, `all_reach_anyAtomicType` | full | base types checked against XML Schema 1.1 Part 2; the diagram is an image (outlined text), so the list in the text was used |
| Model 4.6 | Derived datatype annotations: id, base, format, length, minimum length, maximum length, minimum, maximum, minimum exclusive, maximum exclusive | `Datatype`, `toDatatype` | full |  |
| Model 4.6 | "If the id ... is that of a built-in datatype, the values of the other core annotations ... MUST be consistent" | `Datatype.consistent` | full |  |
| Model 4.6.1 | Length constraints (null 0, code points for strings, bytes for binary, per list element) | `valueLength`, `checkConstraints` | full |  |
| Model 4.6.2 | Value constraints (min/max inclusive/exclusive on numeric, date/time, duration values) | `OrdKey`, `ordKey`, `OrdKey.cmp`, `checkConstraints` | simplified | time zones ignored when comparing date/time values; durations compared component-wise (partial order of XSD not modelled) |
| Model 4.7 | "strings ... MUST contain only Unicode characters" (no surrogates) | `strings_are_unicode` | full | true of every Lean `String` |
| Model 5 | Order of precedence of metadata sources (overriding, Link header, site-wide, embedded) | `locate`, `processFromCsv` | full |  |
| Model 5.1 | Overriding metadata | `locate` (argument `user`) | full |  |
| Model 5.2 | Link header with rel="describedby" and JSON media types; the last valid link; describes the file | `locate`, `describesFile` | parameter | HTTP headers come from `Web.linkHeaders`; the selection logic is transcribed |
| Model 5.3 | /.well-known/csvm, one URI template per line, expansion with `url`, default `{+url}-metadata.json` and `csv-metadata.json` | `locate`, `defaultCsvm` | full | URI template expansion is a parameter |
| Model 5.3 | "If the metadata file found ... does not describe the tabular data file, it MUST be ignored" | `describesFile` | full |  |
| Model 5.4 | Embedded metadata (from the parsing algorithm) | `embeddedMetadata`, `parseTabular` | full |  |
| Model 6.1 | Creating annotated tables, starting from a tabular data file (steps 1-3) | `processFromCsv` | full |  |
| Model 6.1 | Starting from a metadata file: normalize, coerce into a group, for each table: dialect (3.1, 3.2 with HTTP headers), parse, embedded metadata, Content-Language (3.4), compatibility (3.5), annotate (3.6) | `processFromMetadata`, `dialectFor`, `annotateGroup` | full | step 3.6 "using the metadata" relies on the "becomes the annotation" sentences of Metadata (Observation M1) |
| Model 6.1 | Transformations are not applied | - | omitted | no formal content |
| Model 6.2 | Metadata compatibility (pointer to Metadata §5.3.3) | see Metadata 5.3.3 | full |  |
| Model 6.3 | URL normalization | `Params.normalizeUrl` | parameter | RFC 3987 §5.3; sample is the identity |
| Model 6.4 | Parsing cells, steps 1-9 (normalize whitespace unless string-like, strip/collapse, null, default, required, separator splitting, per-item parsing, language) | `parseCell`, `parseItems`, `parseItem`, `replaceWsL`, `collapseWsL`, `langOf` | full | null items in a list are not length-checked; `und` gives no language |
| Model 6.4 | URL annotations of a cell (about/property/value URL from templates; value URL null for null values) | `mkRow`, `expandUrl`, `tvalOf` | full |  |
| Model 6.4 | Error rules ("add an error to the errors annotation", value is the string with datatype string) | `parseAtom`, `Parsed`, `CellResult` | full |  |
| Model 6.4.1 | Parsing examples 9-12 | `Cells.lean` examples, `ex12_empty_cell_steps` | full | Example 12 contradicts the algorithm (Observation C3) |
| Model 6.4.2 | Numbers without a pattern: decimalChar, groupChar, sign, exponent, percent, per-mille, INF/NaN, integer/decimal restrictions, ranges | `parseNumberNoPattern`, `parseNumeric`, `numFormatParts` | full |  |
| Model 6.4.2 | Numbers with a UAX 35 pattern | `Params.numberPattern` | parameter | sample instance returns `none` (pattern ignored with a warning) |
| Model 6.4.3 | Booleans: formats giving the true and false strings separated by a vertical bar, default lexical forms | `parseBoolean` | full |  |
| Model 6.4.4 | Date, time, dateTime formats (the listed patterns, fractional seconds S..., time zone x/X/xx/XX/xxx/XXX), formats not recognised give a warning | `datePatterns`, `timePatternOk`, `dateTimePatternOk`, `matchDTAux`, `parseDateTimeFmt`, `parseDateTime` | full |  |
| Model 6.4.5 | Durations: format is a regular expression | `parseWithRegex`, `Params.regexMatch` | parameter |  |
| Model 6.4.6 | Other types: format is a regular expression | `parseWithRegex`, `Params.regexMatch` | parameter |  |
| Model 6.4 / XSD | Lexical spaces and canonical forms of the built-in types | `lexCanon` and the `lex*` checks | simplified | exact for numbers, boolean, hexBinary, date/time and durations (canonical forms of durations not normalized, `24:00:00` not mapped); ASCII approximation for Name, NCName, NMTOKEN, QName, language, base64Binary |
| Model 6.5 | Presenting tables, bidirectional tables, labelling | - | omitted | display guidance, no formal content |
| Model 6.6 | Validation: unique primary keys, unique referenced row for each foreign key, cell errors | `validationErrors`, `referencedRows`, `resolveForeignKeys`, `rowKey` | full |  |
| Model 6.6 | Validation: incompatible metadata is an error for validators | `processFromMetadata` (argument `validating`) | full |  |
| Model 6.7 | Converting tables (pointer to csv2rdf, csv2json) | see below | full |  |
| Model 7.1-7.4 | Best practice CSV: content type, UTF-8, CRLF, headers | - | omitted | recommendations to publishers (SHOULD), no constraint on processors |
| Model 7.5 | CSV grammar (ABNF) | `g_csv`, `g_records`, `g_record`, `g_field`, `g_qchars`, `g_SCHAR`, `g_WS` | full | recogniser; checked on three inputs |
| Model 8 | Dialect flags and their defaults | `Flags`, `TrimFlag` | full |  |
| Model 8 | Parsing algorithm steps 1-10 (skip rows with comments, header rows with titles, skip columns, data rows, blank rows, comments, source numbers) | `parseTabular`, `dataRows`, `headerOneRow`, `skipOneRow`, `iterate` | full | non-normative section; amended where literal reading fails (Observations P1-P7), both readings available via the `literal` flag where they differ |
| Model 8 | Reading a row, reading a quoted value, parsing a row, conditional trimming | `readRow`, `readQuoted`, `parseRow`, `condTrim` | full |  |
| Model 8.1 | Bidirectionality in CSV files | - | omitted | display |
| Model 8.2 | Examples 13-26 (tree-ops, empty and quoted cells, embedded annotations with naive and flag-based parsing, multiple header lines) | `ParsingExamples.lean` | full |  |
| Model App. B | Existing standards (RFC 4180, Excel, Google, Data Package) | - | omitted | informative |
| Metadata 4 | Annotating tables: errors and warnings, "MUST create annotated tables based on the algorithm defined here" | `Diag`, `annotateGroup` | simplified | no algorithm is given in §4 (Observation M1); the annotation is assembled from the property definitions |
| Metadata 5 | Metadata documents are JSON objects (table group or table description) | `processMetadata`, `topKind` | full |  |
| Metadata 5.1.1 | Array properties: non-array is a warning and an empty array; invalid items ignored | `processObject.processProp` (array case), `itemValid` | full |  |
| Metadata 5.1.2 | Link properties: resolved against the base URL; non-string is a warning and empty string | `processProp` (link case) | full |  |
| Metadata 5.1.3 | URI template properties: non-string is a warning; expansion with column variables and `_column`, `_sourceColumn`, `_row`, `_sourceRow`, `_name`; prefix expansion; resolution against the table url | `processProp` (template case), `mkRow`, `expandUrl` | full | RFC 6570 is a parameter |
| Metadata 5.1.4 | Column reference properties: string or non-empty array of strings naming columns; warning (primaryKey, rowTitles) or error (foreign keys) | `colRefNames`, `checkColumnRefs` | full |  |
| Metadata 5.1.5 | Object properties: object, or a URL fetched and normalized with its own @context, @id added | `processProp` (object case) | full | fetching is `Params.fetchJson` |
| Metadata 5.1.6 | Natural language properties: string, array of strings, or object from language tags to strings/arrays; invalid entries are warnings | `normNatLang` | full |  |
| Metadata 5.1.7 | Atomic properties: invalid value is a warning, default used or property ignored | `atomicOk`, `processProp` (atomic case) | full |  |
| Metadata 5.2 | Top-level @context: the csvw URL, or [URL, {@base, @language}]; errors and warnings | `processContext` | full |  |
| Metadata 5.3.1 | Table group: required `tables` (non-empty array) | `ownProps .tableGroup`, `kindChecks` | full |  |
| Metadata 5.3.2 | Table group optional properties: dialect, notes, tableDirection, tableSchema, transformations, @id, @type, inherited properties | `ownProps .tableGroup`, `inheritedProps` | full |  |
| Metadata 5.3.3 | Table group description compatibility | `groupsCompatible` | full |  |
| Metadata 5.4.1 | Table: required `url` | `ownProps .table` | full |  |
| Metadata 5.4.2 | Table optional properties: dialect, notes, suppressOutput, tableDirection, tableSchema, transformations, @id, @type | `ownProps .table`, `annotateTable` | full |  |
| Metadata 5.4.3 | Table description compatibility (normalized urls, compatible schemas) | `tablesCompatible` | full |  |
| Metadata 5.5 | Schema properties: columns, foreignKeys (columnReference, reference with resource or schemaReference, columnReference), primaryKey, rowTitles, @id, @type; unique names; virtual columns last | `ownProps .schema`, `.foreignKey`, `.reference`, `kindChecks`, `resolveForeignKeys` | full |  |
| Metadata 5.5.1 | Schema and column compatibility (names, titles with language matching by truncation, und, the non-validating relaxation) | `schemasCompatible`, `columnsCompatible`, `langMatch` | full | truncation by subtags |
| Metadata 5.5.2 | Examples 25-34 (foreign keys between tables and schemas, weak linking) | - | omitted | not run: the referenced files are not all given in the text; foreign keys are checked on test256 and test258 instead |
| Metadata 5.6 | Column properties: name (URI template variable syntax, no leading `_`), suppressOutput, titles, virtual, @id, @type, inherited properties | `ownProps .column`, `varnameOk` | full |  |
| Metadata 5.6 | Name annotation default: first title in the default language (percent-encoded), else `_col.[N]` | `columnName` | full |  |
| Metadata 5.6.1 | Example 35-37 (virtual columns) | events-listing example (csv2rdf §7.3) | full | the Metadata example itself is not run; the csv2rdf one has the same structure |
| Metadata 5.7 | Inherited properties aboutUrl, datatype, default, lang, null, ordered, propertyUrl, required, separator, textDirection, valueUrl, with types, defaults and precedence column > schema > table > group | `inheritedProps`, `inheritedValue`, `mkColumn` | full |  |
| Metadata 5.7.1 | Examples 38 and 39 and their equivalence | `ex38_about`, `ex39_equivalent` | full |  |
| Metadata 5.8 | Common properties allowed on groups, tables, schemas, columns (and transformations, datatypes) | `Kind.hasCommon`, `isCommonPropName` | full |  |
| Metadata 5.8.1 | Names of common properties: absolute URLs or prefixed names | `isCommonPropName`, `expandTerm`, `csvwPrefixes` | full |  |
| Metadata 5.8.2 | Values of common properties: JSON-LD dialect restrictions (@value with @type or @language, @type values, @id not blank, no other keywords) | `commonValueErrors`, `valueTypeOk`, `nodeTypeOk` | full |  |
| Metadata 5.9 | Dialect description properties with types and defaults; mapping to the parsing flags (header/headerRowCount, doubleQuote, quoteChar null, skipInitialSpace, trim) | `ownProps .dialect`, `dialectFlags` | full | defaults differ between the default description and the properties (Observations M2, M3) |
| Metadata 5.9 | Encoding labels | `encodingLabels` | simplified | 21 common labels, not the whole WHATWG list |
| Metadata 5.10 | Transformation definitions: url, scriptFormat, targetFormat (required), source, titles, @id, @type | `ownProps .transformation`, `itemValid` | full |  |
| Metadata 5.10.3 | Processing transformations | - | omitted | running scripts is out of scope |
| Metadata 5.11.1 | Built-in datatypes and aliases (number, binary, datetime, any) | `Builtin.ofName` | full |  |
| Metadata 5.11.2 | Derived datatypes: properties, string or object, errors (length/minLength/maxLength consistency, facets on wrong base types, min/max relations, minimum = minInclusive, @id not built-in) | `ownProps .datatype`, `datatypeErrors`, `processProp` (datatype case) | full |  |
| Metadata 6 | Normalization steps 1-7 | `normCommon`, `processObject`, `processProp`, `normNatLang` | full | normalization and checking are done in one pass |
| Metadata 6.1 | Examples 41-49 | `MetadataExamples.lean` | full | after repairing invalid JSON (Observation M6) |
| Metadata 7 | Security considerations | - | omitted | no formal content |
| Metadata A | JSON-LD dialect restrictions | `commonValueErrors` | full |  |
| Metadata A.1 | URL compaction | `compactUrl` | full |  |
| Metadata D | JSON-LD context (prefixes and terms) | `csvwPrefixes`, `csvwTerms` | full | transcribed from csvw.jsonld |
| csv2rdf 3-4.1 | Algorithm terms, modes (standard, minimal) | `Mode` | full |  |
| csv2rdf 4.2 | Steps 1-3: the group node G, csvw:TableGroup, notes and non-core annotations | `csv2rdf` | full |  |
| csv2rdf 4.2 | Step 4: tables (skip suppressed), node T, csvw:table, csvw:Table, csvw:url, notes and annotations | `csv2rdf` | full |  |
| csv2rdf 4.2 | Step 4.6: rows, csvw:row, csvw:Row, csvw:rownum, csvw:url with #row=, csvw:title with language, row annotations | `csv2rdf` | full |  |
| csv2rdf 4.2 | Step 4.6.8: cells (skip suppressed columns), subject from about URL or default, csvw:describes, predicate from property URL or url#name, value URL, ordered list (rdf:List), unordered values, single literal | `cellTriples`, `cellPredicate`, `rdfList` | full |  |
| csv2rdf 4.3 | Interpreting datatypes: id first, built-in base to XSD IRI, string with language to rdf:langString | `atomLiteral`, `csv2rdfIri` | full |  |
| csv2rdf 5 | Provenance (non-normative) | - | omitted |  |
| csv2rdf 6 | JSON-LD to RDF for notes and non-core annotations (steps 1-5) | `jsonldToRdf`, `emitAnnotations` | full |  |
| csv2rdf 7 | Examples (countries 7.1, tree-ops-ext 7.2, events 7.3, public sector roles 7.4) | `Examples.lean` | simplified | 7.1 and 7.3 are run and checked; 7.2 and 7.4 are not run |
| csv2json 4.2.1 | Minimal mode | `csv2jsonMinimal` | full |  |
| csv2json 4.2.2 | Standard mode (group @id, notes, tables, @id, url, annotations, row, rownum, url, titles, row annotations, describes) | `csv2jsonStandard` | full |  |
| csv2json 4.3 | Generating objects (subjects, @id, names from property URL compacted or decoded name, value URL, lists, single values, merging repeated names) | `generateObjects`, `mergeNames` | full |  |
| csv2json 4.4 | Generating nested objects (URL-list, forest, re-rooting, replacement of value URLs by objects) | `nestForest`, `renderTree`, `nestedObjects` | full |  |
| csv2json 4.5 | Interpreting datatypes (boolean, number, string) | `atomJson`, `csv2jsonPrim` | full | INF and NaN are output as strings (Observation J2) |
| csv2json 5 | JSON-LD to JSON (@value objects, @id objects, @type compaction) | `jsonldToJson` | full |  |
| csv2json 6 | Examples (countries 6.1, tree-ops-ext 6.2, events 6.3, public sector roles 6.4) | `Examples.lean` | simplified | 6.1 and 6.3 are run and checked; 6.2 and 6.4 are not run |

## Validation

Two kinds of check are used. CSV parsing (Model §8), cell parsing (§6.4), datatypes, templates, dialect flags, JSON reading, compatibility and URL compaction are kernel proofs (`decide +kernel`). Everything that runs metadata processing — the end-to-end runs in `Examples.lean` and `TestSuite.lean` and all metadata checks in `MetadataExamples.lean` (normalization Examples 41-49, the error rules, tree-ops Examples 38/39) — are build-time `#guard` checks, evaluated by compiled code, NOT kernel proofs. The reason: `processObject` and its local helpers are mutually recursive and Lean compiles them by well-founded recursion, which the kernel evaluates only partly and with very large memory (up to 18 GB, then failure). A `#guard` that evaluates to false stops the build (checked once with a deliberately false guard). Inputs are transcribed verbatim from the documents and the test suite; blank nodes of expected Turtle are renamed to the numbers the algorithm allocates, and JSON objects are compared with member order ignored (`jsonEquiv`).

Worked examples of the documents:

* Model §8.2 (`ParsingExamples.lean`): tree-ops (Example 13, §8.2.1: columns, source numbers, rows, cells, titles, no errors, well-formedness), empty and quoted cells (§8.2.2, both readings, Observation P1), embedded annotations with naive parsing and with flags (§8.2.3.1, §8.2.3.2), multiple header lines (§8.2.4), the tab-separated variant, and the §7.5 grammar on three inputs.
* Model §6.4 (`Cells.lean`): parsing Examples 9-12, number formats (percent, exponent, groupChar, decimalChar, consecutive groupChars, integers with a decimal separator, decimals with exponent or NaN), boolean formats, date/time formats (`M/d/yyyy`, `yyyyMMdd`, `d.M.yyyy`, `HH:mm:ss.SSS`, `HHmm`, dateTime with `T` and with a space, time zones `x`, `xxx`, `XXX`), and the unrecognised `M/D/YYYY`.
* Metadata §5.1.3 template examples, Model §5.3 Example 5 (`Core.lean`, `MetadataExamples.lean`).
* Metadata §5.7.1 Examples 38 and 39 on the tree-ops CSV (`MetadataExamples.lean`): subjects `#gid-1`, `#gid-2` for every cell, dates parsed with `M/d/yyyy`, primary key valid, Example 39 gives the same subjects and the same minimal RDF ("the equivalent effect"), and the table's common properties (dc:title with language "en", dc:license, dc:modified as xsd:date, the dc:publisher node) in standard mode.
* Metadata §6.1 Examples 41-49 (normalization of common properties, after repairing the JSON, Observation M6), error rules (invalid atomic value, missing url, invalid @context, datatype description errors, @list in a common property), language matching and column compatibility.
* csv2rdf §7.1 and csv2json §6.1, countries (`Examples.lean`): starting from the CSV file with no metadata found; minimal and standard RDF (Examples 4 and 5) and minimal and standard JSON (Examples 3 and 4) are equal to the documents' outputs.
* csv2rdf §7.3 and csv2json §6.3, events listing (`Examples.lean`): user metadata with five virtual columns, URI templates with `_row`, prefixed names, a `datetime` format; the minimal RDF (Example 12, 20 triples) is equal to the document's; the minimal JSON with nested place and offer objects equals Example 11 once its two wrong property names are corrected (Observation J1).

Test suite sample (`TestSuite.lean`), hand-transcribed from the downloaded files, run as a validator: test008 (no metadata, comma-separated values stay one string), test162 (consecutive groupChar: string value, validation error, table rdfs:label), test170 (decimal with percent: 1234.56789), test183 (boolean formats), test185 (boolean not matching its format: string value, validation error), test233 (two-column primary key, valid), test256 (two-column foreign key into countries.csv: one referenced row each, valid), test258 (foreign key with two referenced rows: two validation errors), and one constructed case (test233's metadata with a repeated key; test234.csv could not be downloaded). The suite's JSON tests and the remaining RDF and validation tests were not transcribed.

Not validated: csv2rdf §7.2 / csv2json §6.2 (tree-ops-ext, with notes and a rich schema) and §7.4 / §6.4 (four interrelated tables), the Metadata §5.5.2 foreign-key examples, and anything relying on the parameters' real behaviour (URL normalization, regular expressions, UAX 35 patterns, HTTP).

## Stated claims not proved

Only examples are checked; no general property of the algorithms is proved. In particular:

* That the parsing algorithm of Model §8 accepts exactly the language of the §7.5 grammar (with the default flags) is not proved; both are only run on the same inputs.
* That normalization (Metadata §6) is idempotent, and that the result does not depend on the order of properties, is not proved.
* Metadata §5.7 "the equivalent effect could be achieved" (Example 38 vs 39) is checked on that example only, not for inheritance in general.
* csv2json §4.4: that the nesting algorithm terminates with a forest (no cycles, "This clause in the algorithm prevents circular loops") is not proved; the Lean function uses fuel.
* csv2rdf §4.2 "the order of triples is not significant" / that the standard-mode graph contains the minimal-mode graph is not proved (it is true by construction of `csv2rdf`, which only adds triples in standard mode).
* Model §6.6: that a table produced by `annotateGroup` satisfies `Table.wf` is not proved.

## Observations

Each observation gives the text (verbatim), the choice made in Lean, and whether the errata list (GitHub issues labelled "Errata", saved in `src/errata-issues.json`) already has it. "Not in errata" means only that it is not in that list; the CSVW issue tracker has many more issues that were not searched.

* **P1 (Model §8, read a quoted value, step 3.3).** "If the next character is a quote character, return the value", with steps 3.1 and 3.2 having appended the characters read so far. Read literally, the closing quote is never appended to the value that parse-row then strips, so parse-row's "If the first character ... and the last character ... are quote characters" test fails and the cell keeps its opening quote; Example 20 (§8.2.2, `"Elm","Gingko"`) is then parsed wrongly. Proved: `ex_8_2_2_literal` (literal reading, `literal := true`) gives a different table from `ex_8_2_2` (amended reading, `literal := false`, which matches the document). Choice: the amended reading is the default for everything else. Not in errata.
* **P2 (Model §8, parse a row, step 3.1).** The escape handling turns the cell `""` into a one-character cell `"`, contradicting §4.5/§8.2.2 where `""` is an empty string. Proved: `empty_quoted_cell`. Kept as written. Not in errata.
* **P3 (Model §8, parse a row, step 3.3.2).** "If the next character is not the delimiter, raise an error": at the end of a row there is no next character, so every row whose last field is quoted gets an error (a warning in the pipeline). Proved: `quoted_last_cell_error`; visible as a warning in the countries example and in test162 and test256. Kept as written. Not in errata.
* **P4 (Model §8 step 7.3.2).** "If there is no column description at index i, create a new one" when a header cell is empty: the indices of the created descriptions and of the titles drift apart. Choice: pad with empty descriptions. Not in errata.
* **P5 (Model §8 step 10).** The row number is set but never incremented in the data-row loop. Choice: incremented (as in every example). Not in errata.
* **P6 (Model §8 step 8).** With header row count 0, "the current row" used to count columns is undefined. Choice: peek at the next row. Not in errata.
* **P7 (Model §8).** Step 1 sets `notes` "to false" (notes is an array); step 7.3.2.2 adds the value to the "title" property (the property is `titles`); §8.2.2 shows the value of an empty cell as null while the algorithm sets it to the string. Choices: empty array, `titles`, string (cell parsing turns it into null later). Not in errata.
* **P8 (Model §4.2).** "Tables MUST have one or more rows" while the parsing algorithm and embedded metadata produce tables with no rows. Choice: `Table.wf` takes a flag. Not in errata.
* **C1 (Model §6.4 step 5).** "set the list annotation" — there is no list annotation. Choice: the value is a list (`CellValue.list`). Not in errata.
* **C2 (Model §6.4.2).** The number grammar allows an exponent or a percent/per-mille sign, not both ("followed by an optional exponent ... or percent ..."); test170 has a percent sign only. Transcribed as written. Not in errata.
* **C3 (Model §6.4.1 Example 12).** The empty cell with default "5" and a separator gives the list `[5]` by steps 4-6, while the example says the result is an empty list. Proved: `ex12_empty_cell_steps`. Kept the algorithm. Not in errata.
* **C4 (Model §6.4.1 Example 13).** The canonical values shown ("1.0", "5.0", "7.0") are XML Schema 1.0 canonical decimals; the normative reference is XML Schema 1.1, whose canonical forms are "1", "5", "7". Choice: XSD 1.1. Not in errata.
* **C5 (Model, examples using `M/D/YYYY`).** `D` and `YYYY` are not among the patterns of §6.4.4, so the format is not recognised (a warning); the examples use it as if it were. Proved in `Cells.lean`. Not in errata.
* **L1 (Model §5.3 Example 5).** For the template `/csvm?file={url}` the text says the processor "will look for http://example.org/csvm?file=http://example.org/south-west/devon.csv.json": the `.json` is not in the template, and RFC 6570 simple expansion percent-encodes `:` and `/`. Proved with the sample expansion: `csvm_template`. Not in errata.
* **M1 (Metadata §4).** "All compliant applications MUST create annotated tables based on the algorithm defined here" — §4 defines no algorithm. Choice: annotations from the "becomes the ... annotation" sentences of §5. Not in errata.
* **M2 (Metadata §5.9 vs Model §8).** commentPrefix default "#" vs null. Proved: `comment_prefix_defaults`. In errata (#801).
* **M3 (Metadata §5.9).** The default dialect description lists `"trim": false` (and `"skipInitialSpace": false`), while the `trim` property's default is true and the Model's flag default is true; the two give different parses. Proved: `default_dialect_trim`. Choice: the default description is used when no dialect is given (Model §6.1 step 3.2). Not in errata.
* **M4 (csv2rdf §4.3, csv2json §4.5).** The datatype tables omit `NCName` (a built-in datatype of Model §4.6) and the aliases. Choice: XSD IRI for NCName, string in JSON. Not in errata.
* **M5 (Metadata A.1).** "separated by a : (U+0040)": U+0040 is `@`, the colon is U+003A. Choice: colon. Not in errata (#838 lists other typos).
* **M6 (Metadata §6.1 Examples 41, 44, 45, 48).** Examples 41 and 44 write the context as `{ "http://www.w3.org/ns/csvw", { "@language": "en" } }` (not JSON; must be an array), Example 45 lacks a comma between array items, Example 48 has a trailing comma. Proved: `ex41_not_json`, `ex48_not_json`. Choice: repaired copies are checked. The `[...]` placeholders are in errata (#855/#857); the other syntax errors are not.
* **M7 (Model §6.4 step 9 / csv2rdf §4.3).** A cell whose column has `lang` "und" (the default): it is not said whether "und" is a language. Choice: "und" means no language (xsd:string). Not a defect, a reading.
* **R1 (csv2rdf §7.2 note).** "exmple.org". Typo; not in errata.
* **J1 (csv2json §6.3 Example 11).** The expected output uses "schema:offer" both for the event-to-offer link and for the ticket URL, while the metadata (Example 10) says "schema:offers" and "schema:url" (csv2rdf §7.3 Example 12 has the right names). Checked by `#guard` (`events_json_minimal_differs`, `events_json_minimal`). Not in errata.
* **J2 (csv2json §4.5).** Doubles map to JSON numbers, but INF, -INF and NaN have no JSON number. Choice: output as strings. Not in errata.
* **J3 (csv2json §5).** The rule for `{"@id": ...}` is shown only for an object with that single member. Choice: only such objects are collapsed. A reading.
