# SPARQL Query Results formats (XML, JSON, CSV/TSV): Lean translation coverage

## Documents

- SPARQL Query Results XML Format (Second Edition), W3C Recommendation 21 March 2013, https://www.w3.org/TR/rdf-sparql-XMLres/ . Saved: `<scratch>/full/sparql-results/src/xml.html` (text: `xml.txt`). Normative schemas of section 4: `result.xsd`, `result.rnc`, `result.rng` (same directory, from https://www.w3.org/2007/SPARQL/). Examples of section 3: `output.srx`, `output2.srx`, `example.rq`, `example2.rq`, `data.n3` (from https://www.w3.org/2009/sparql/xml-results/).
- SPARQL 1.1 Query Results JSON Format, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-results-json/ . Saved: `src/json.html`, `src/json.txt`.
- SPARQL 1.1 Query Results CSV and TSV Formats, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-results-csv-tsv/ . Saved: `src/csv.html`, `src/csv.txt`.
- Errata: https://www.w3.org/2013/sparql-errata (all three documents link to it). Saved: `src/errata.html`, `src/errata.txt`. XML: errata-results-xml-1 ("Incorrect XML namespaces"), errata-results-xml-2 ("xsi:schemaLocation should be a pair of URIs"). JSON: errata-json-results-1 (tests use "typed-literal"), errata-json-results-2 (link for output.srx). CSV/TSV: none. (The XML errata link on the document, a 2001 `rf1/errata` URL, no longer exists.)
- Earlier fragment: none. The earlier audit has no module or report for the results formats (searched `Owl2Verify/SemWeb/*.lean` and `audit/semweb/*.md`), so there is nothing to reproduce.

Lean files (all under `Owl2Verify/SemWeb/Full/`): `SparqlResults.lean` (umbrella) and `SparqlResults/{Core,Xml,XmlExamples,Json,JsonExamples,Csv,CsvExamples,Tsv,TsvExamples,CrossFormat,MediaTypes}.lean`. RDF terms and solution sequences are defined locally in `Core`; no other `SemWeb.Full` module is imported.

## Summary

65 items in the inventory (XML 25, JSON 15, CSV/TSV 25, one per row of the coverage table below): 51 full, 8 simplified, 4 parameter, 2 omitted. 2,821 lines of Lean in 12 files, 186 theorems (about 100 of them check the specifications' own examples and rules on concrete data), no `sorry`, no new axioms (checked with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`).

Three main theorems per format where the document implies them: XML `fromXml_toXml` (round trip, exact), `xmlValid_toXml` (the serialiser's output is valid against the schema), JSON `fromJson_toJson` (exact), TSV `tsvRead_tsvWrite` and `tsv_roundtrip_equiv` (round trip up to the order of bindings inside a solution), CSV `csvRead_csvWrite` (the text round-trips to the table of cells) together with `csv_no_left_inverse` (no reader can recover the solutions: the CSV loss).

Three most important limits in plain words:
1. XML and JSON are proved at the level of the parsed tree (element tree, JSON value). Turning characters into the tree and back (entity escaping, number syntax, encodings) is a parameter with the single law "parse after print gives the tree"; I did not implement an XML or JSON parser.
2. The XML schema is hand-transcribed as an executable checker from `result.rnc`/`result.xsd`; the XSD datatypes `xs:NMTOKEN` and `xs:anyURI` are parameters (no Unicode name tables). The checker is not a general RELAX NG or XSD engine.
3. TSV round trip needs side conditions the document leaves implicit: variable names and blank-node labels without tab/newline/CR, and IRIs inside the Turtle IRIREF alphabet (the writer does not use `\u` escapes for IRIs). Turtle is not translated in full: prefixed names and `a` are not read; `true`/`false` are read but not written.

## Coverage table

Section numbers: X = XML document, J = JSON document, C = CSV/TSV document. Lean names are in namespace `Owl2Verify.SemWeb.Full.SparqlResults`.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| X 1 | Introduction: encodes SELECT and ASK results | `SrDoc`, `Body` (Core) | full | Common abstract document for all three formats. |
| X 2 | Definition: SPARQL Results Document = XML document valid w.r.t. the RELAX NG or XSD schema | `xmlValid` | simplified | Hand-coded checker of `result.rnc`; not a schema-language engine. |
| X 2 | Reference to XML 1.0 text syntax | `XmlCodec` | parameter | Law `parse_print`; theorem `xml_text_roundtrip`. |
| X 2.1 | Document element `sparql` in the `http://www.w3.org/2005/sparql-results#` namespace | `sparqlNs`, `toXml`, `fromXml` | full | Namespace-aware tree `XNode`. |
| X 2.1 | Inside `sparql`: `head` then `results` or `boolean`, in that order | `toXml`, `fromXml`, `xmlValid` | full | Tests: `results_before_head_rejected`, `results_and_boolean_rejected`. |
| X 2.2 | `head`: `variable` elements with `name`, in query order | `headToXml`, `variableToXml` | full | |
| X 2.2 | Variable order = SELECT order; undefined for `SELECT *` | none | omitted | A property of the query, not of a results document. |
| X 2.2 | Boolean results: no `variable` in head | `SrDoc.BooleanHeadOk`, `fromXml` | full | Reader rejects (`boolean_with_variable_rejected`); schema checker accepts (Observation 2). |
| X 2.2 | `link` with `href`, relative URI, after the `variable`s | `linkToXml`, `headFromXml`, `vHead` | full | Resolving against the base URI is not modelled (`href` kept as a string). Test `link_before_variable_rejected`. |
| X 2.3 | Second child `results` or `boolean`, written even if empty | `toXml` | full | |
| X 2.3.1 | `results` holds one `result` per solution, in order | `resultToXml`, `resultFromXml` | full | |
| X 2.3.1 | `binding` with `name`, children of `result` in no particular order | `bindingToXml`, `bindingFromXml` | full | Reader accepts any order; keeps document order. |
| X 2.3.1 | IRI term `<uri>U</uri>` | `termToXml` | full | `enc_uri` |
| X 2.3.1 | Plain literal `<literal>S</literal>` | `termToXml` | full | `enc_literal` |
| X 2.3.1 | Language literal `<literal xml:lang="L">S</literal>` | `termToXml` | full | `enc_lang` |
| X 2.3.1 | Typed literal `<literal datatype="D">S</literal>` | `termToXml` | full | `enc_typed` |
| X 2.3.1 | Blank node `<bnode>I</bnode>` | `termToXml` | full | `enc_bnode`; label scope is the document (labels are compared as strings inside one `SrDoc`). |
| X 2.3.1 | Unbound variable: no `binding` element | `resultToXml`, `ex231_friend_unbound` | full | |
| X 2.3.1 | Example solution (with `age`, `mbox`) | `ex231`, `ex231_reads`, `ex231_valid` | full | |
| X 2.3.2 | Boolean result `<boolean>true</boolean>` | `booleanToXml`, `parseXsBoolean` | full | Reader accepts the full `xs:boolean` lexical space (Observation 4). |
| X 3 | Examples 3.1 (`output.srx`) and 3.2 (`output2.srx`) | `outputSrx`, `output2Srx`, `output_reads`, `output2_reads` | full | The XQuery/XSLT scripts and XHTML outputs referenced are not transcribed (not normative). |
| X 4 | Schema: elements `sparql`, `head`, `variable`, `link`, `results`, `result`, `binding`, `uri`, `bnode`, `literal`, `boolean` | `xmlValid`, `vHead`, `vResults`, `vResult`, `vBinding`, `vTerm`, `vVariable`, `vLink`, `vBoolean` | simplified | Coded after `result.rnc`; mixed content of `literal`, `xsi:*` attributes, `index` attribute (Observation 3). Schema namespace is a parameter (Observation 1). |
| X 4 | Schema datatypes `xs:NMTOKEN`, `xs:anyURI`, `xs:boolean`, `xs:positiveInteger` | `XsdLex`, `parseXsBoolean`, `isPositiveInteger` | parameter | NMTOKEN and anyURI abstract; boolean and positiveInteger implemented. |
| X 4 | Serialiser output is schema-valid | `xmlValid_toXml` | full | Under lexical hypotheses `SrDoc.LexOk`. |
| X 5 | Media type `application/sparql-results+xml`, `.srx`, `TEXT`, `charset` parameter | `xmlMediaType` (MediaTypes) | simplified | Registration prose (security, interoperability) not transcribed. |
| J 1 | Complete representation of SELECT/ASK results | `toJson`, `fromJson_toJson` | full | Round trip theorem. |
| J 2 | Top-level object with `head` and `results` or `boolean`; other keys allowed | `toJson`, `fromJson`, `JsonConforms` | full | Reader ignores other keys. |
| J 2 | Examples: SELECT (seven books), ASK | `ex2Select`, `ex2Ask`, `ex2Select_reads`, `ex2Ask_reads` | full | |
| J 3 | SELECT results: array of bindings | `toJson` | full | |
| J 3.1 | `head` member with `vars` and `link` | `selectHeadToJson`, `askHeadToJson` | full | The text says `head` is an array (Observation 9); an object is used. |
| J 3.1.1 | `vars`: array of names, no `?`/`$`, order = SELECT order | `selectHeadToJson` | full | Order of `SELECT *` not modelled. |
| J 3.1.2 | `link`: optional array of URI strings | `linkMember`, `linksFromJson` | full | |
| J 3.2 | `results` is an object with the single key `bindings` | `toJson`, `fromJson` | full | Reader also accepts extra keys. |
| J 3.2.1 | `bindings`: array, one object per solution, keys are variables, unbound absent, order kept, empty array if no solution; keys appear in `vars` | `solutionToJson`, `Solution.WF`, `SrDoc.WF`, `toJson_conforms` | full | The "keys in vars" rule is `Solution.WF`, enforced by `JsonConforms` not by `fromJson`. |
| J 3.2.2 | Term table: IRI, literal, language literal, datatype literal, blank node | `termToJson`, `termFromJson` | full | `tbl_iri`, `tbl_lit`, `tbl_lang`, `tbl_typed`, `tbl_bnode`. |
| J 3.2.2 | Blank-node label scoped to the results object | `Term.bnode` | full | As in X 2.3.1. |
| J 4 | Boolean results: `head` (with `link`), `boolean` true/false | `askHeadToJson`, `toJson`, `fromJson` | full | `ex2Ask_*`, `ask_link`. |
| J 5 | Example (serialization of `output.srx`) | `ex5`, `ex5Doc`, `ex5_reads`, `ex5_conforms` | full | Not normative; differs from `output.srx` (Observation 11, `json5_ne_output_srx`). |
| J 6 | Media type `application/sparql-results+json`, `.srj`, `TEXT` | `jsonMediaType` | simplified | As X 5. |
| J A | JSON text syntax (RFC 4627) | `JsonCodec`, `isJsonNumber` | parameter | Law `parse_print`; theorem `json_text_roundtrip`. |
| C 1 | CSV is a lossy encoding of the result table | `csv_no_left_inverse`, `csv_iri_eq_literal`, `csv_plain_eq_lang`, `csv_plain_eq_typed`, `csv_iri_eq_bnode`, `csv_unbound_eq_empty_literal`, `csvWrite_determines_table` | full | The loss is exhibited as theorems. |
| C 1 | TSV encodes the details of RDF terms | `tsvRead_tsvWrite`, `tsv_keeps_kind`, `tsv_keeps_unbound` | full | |
| C 1.1 | Example table (8 rows, columns `x`, `literal`) | `table11Vars`, `table11Rows`, `table43Rows` | full | |
| C 2 | Content types `text/csv`, `text/tab-separated-values`, charset recommendation | `csvContentType`, `tsvContentType` | simplified | Strings only. |
| C 2 | End of line CRLF for CSV, LF for TSV | `csvEol`, `tsvEol`, `csvLineC`, `tsvLineC` | full | Every record, including the last, is terminated. |
| C 2 | Readers cope with CRLF and LF | `csvStep`, `stripCR` | full | Tests `crlf_tolerated`, `no_final_eol`. |
| C 2 | Conformance to RFC 4180 / IANA TSV | `csvParseC`, `csvLineC`, `tsvLineC` | simplified | The CSV reader is an RFC 4180 state machine with CRLF/LF leniency; RFC 4180's ABNF is not transcribed (a bare quote inside an unquoted field is accepted). |
| C 3 | CSV: header line then one line per solution | `csvTable`, `CsvTable.print`, `csvWrite` | full | |
| C 3.1 | Header: variable names without `?`, commas; header row mandatory; `header=present` | `CsvTable.print`, `csvHeaderParam` | full | |
| C 3.1 | Binding by position; unbound = empty field; same number of fields in each row | `csvRowCells`, `csvRead` | full | `csvRead` rejects rows of different length. |
| C 3.2 | Field = string of the term (STR) with no kind marker; blank node `_:label` | `csvTermStr`, `csvCell` | full | Lexical form kept (Observation 16). |
| C 3.2 | Quote fields containing `"`, `,`, LF, CR; quotes doubled; newlines inside quotes are data | `csvSpecial`, `csvEscape`, `csvFieldC` | full | Checks `quote_dquote`, `quote_comma`, `quote_lf`, `quote_cr`, `noquote_plain`, `newline_in_field`. |
| C 3.2 | Unbound and empty-string literal share one representation | `csv_unbound_eq_empty_literal` | full | |
| C 3.3 | Example of CSV-serialized results | `csvExample33`, `csv_example33`, `csv_example33_read` | full | |
| C 4 | TSV: header line then one line per solution; Turtle syntax for terms, no triple quotes | `tsvWrite`, `parseTermC`, `triple_quote_rejected` | simplified | Turtle is not translated in full (see 4.2). |
| C 4 | Escapes `\t`, `\n`, `\r` in strings | `escChar`, `tsvEscape`, `decodeUntil` | full | Also `\\` and `\"` (Observation 21); reader also reads `\b \f \' \uXXXX \UXXXXXXXX`. |
| C 4.1 | Header: variables as `?name`; rows tab-separated; unbound = empty field; equal number of fields | `varTsvC`, `joinTab`, `parseHeader`, `parseRow`, `rowFromCells` | full | |
| C 4.2 | IRI as `<...>` | `termTsvC` | simplified | No escaping of IRIs on output (needs `TsvSafeIri`); `\u` escapes are read. |
| C 4.2 | Literals in `"..."` or `'...'`, optional `@lang` or `^^`, quotes required | `termTsvC`, `parseTermC.parseQuoted` | full | Writer: double quotes; reader: both. |
| C 4.2 | Long (triple-quoted) forms must not be used | `triple_quote_rejected`, `triple_single_rejected` | full | |
| C 4.2 | Abbreviated forms for XSD integers, decimals, doubles | `classifyNumC`, `isIntegerC`, `isDecimalC`, `isDoubleC` | full | Productions INTEGER, DECIMAL, DOUBLE of Turtle; used only if the lexical form matches the declared type (Observation 23). |
| C 4.2 | Blank nodes `_:label` | `termTsvC`, `parseTermC` | full | |
| C 4.2 | Other Turtle/SPARQL term syntax (prefixed names, `a`, `true`/`false` writing, language-tag grammar, `$`-variables) | `parseBare` | omitted | `true`/`false` are read, not written; the rest is not read. |
| C 4.3 | Example of TSV-serialized results | `tsvExample43`, `tsv_example43`, `tsv_example43_read` | full | |
| C A | Delegated: RFC 4180 CSV, IANA TSV, Turtle, Unicode | `csvParseC`, `parseTermC` | parameter | Partly implemented (see rows above); the specifications themselves are not transcribed. |

## Validation

Specification examples, each as a proved theorem (`decide` unless noted):
- XML 2.2 head examples (`head22_reads`, `head22link_reads`), 2.3.1 solution (`ex231_reads`, `ex231_valid`), 2.3.2 (`ex232_reads`), 3.1 `output.srx` (`output_reads`, `output_valid`, round trip `output_roundtrip` by the general theorem), 3.2 `output2.srx` (`output2_reads`, `output2_valid`), the five term encodings (`enc_*`, by `rfl`).
- JSON 2 SELECT and ASK (`ex2Select_reads`, `ex2Select_written`, `ex2Ask_*`), 3.1 snippets (`ex31_reads`, `empty_bindings`, `ask_link`), 3.2.2 table (`tbl_*`), 5 (`ex5_reads`, `ex5_roundtrip`, `ex5_conforms`).
- CSV 3.3 (`csv_example33`: the serialiser reproduces the printed text exactly, with CRLF), and its reading (`csv_example33_read`).
- TSV 4.3 (`tsv_example43`, `tsv_example43_read`), the table of 1.1 (`tsv_table11_roundtrip`, `table11_canonical`).
- Rule checks: link before variable (`link_before_variable_*`), boolean with variable, results before head, both `results` and `boolean`; CSV quoting rules; TSV escapes, abbreviated numbers, triple quotes, UCHAR, single quotes, CRLF, missing final newline, short rows, header without `?`.
- Schema namespace mismatch exhibited on the specification's own example: `output_invalid_in_schemaTargetNs`.

No official test suite was used (the SPARQL 1.1 `json-res`, `csv-tsv-res` test directories were not fetched).

## Stated claims not proved

- The specifications state no theorems. Claims of the prose that are not formalised: the order of variables follows `SELECT` (X 2.2, J 3.1.1; a property of queries); blank-node labels have no meaning outside their document (X 2.3.1, J 3.2.2, C 3.2; the abstract document keeps labels as strings and says nothing about other documents); JSON 1 "designed to be a complete representation" is proved only for documents satisfying the head condition (`fromJson_toJson`); CSV 1 "guesses as to which elements are hyperlinks are made pragmatically" is not a normative claim.
- Converse of the schema theorem (every schema-valid tree is read by `fromXml`) is not proved. It is false for trees with variables in a boolean head, and for a literal carrying both `xml:lang` and `datatype`.
- TSV: reading an arbitrary TSV text and writing it back is not claimed (the writer is not an inverse on texts using prefixed names, single quotes, escapes, `true`).
- Round trip hypotheses: the XML and JSON theorems need `SrDoc.BooleanHeadOk`; the TSV theorems need field safety (`TsvSafeTerm`, variable names without tab/LF/CR); the CSV theorem needs a nonempty header.

## Observations

Earlier audit: none of these is in it (there is no earlier report for these formats). "W3C errata" means listed on https://www.w3.org/2013/sparql-errata.

1. **XML schema namespace differs from the prose.** Prose 2.1: "`<sparql xmlns="http://www.w3.org/2005/sparql-results#">`". `result.xsd`: `targetNamespace="http://www.w3.org/2007/SPARQL/results#"`; `result.rnc`: `namespace res = "http://www.w3.org/2007/SPARQL/results#"`. Taken literally, the specification's own `output.srx` is invalid against the normative schema. Choice: `xmlValid` takes the namespace as argument; theorems use the prose namespace; `output_invalid_in_schemaTargetNs` shows the mismatch. W3C errata (errata-results-xml-1, "Incorrect XML namespaces"); the erratum text does not say which side is wrong.
2. **Boolean head and variables.** Prose 2.2: "For a boolean query result, no elements are required inside head and variable must not be present." Schema: `head = element res:head { varName*, link* }` for both bodies. Choice: reader rejects (prose); `xmlValid` accepts (schema); `SrDoc.BooleanHeadOk` is the theorem precondition. New.
3. **`index` attribute.** Schema `result = element res:result { indexAttr?, binding* }` (`xs:positiveInteger`); the prose never mentions `index`. Choice: checker allows it, reader ignores it, writer never writes it. New.
4. **Boolean lexical space.** Prose 2.3.2: "containing either true or false". Schema: `xsd:boolean`, which also allows `1`, `0` and surrounding whitespace. Choice: the reader accepts the schema's space (`parseXsBoolean`). New.
5. **`xsi:schemaLocation`.** Section 4 shows `xsi:schemaLocation="http://www.w3.org/2007/SPARQL/result.xsd"` (one URI); `output.srx` uses `".../DataAccess/rf1/result2.xsd"`. `xsi:schemaLocation` is a list of namespace/URI pairs. Choice: any `xsi:*` attribute is allowed and ignored. W3C errata (errata-results-xml-2).
6. **Plain literals under RDF 1.1.** XML 2.3.1 lists "RDF Literal S" and "RDF Typed Literal S with datatype URI D"; JSON 3.2.2 likewise. In RDF 1.1 a simple literal has datatype `xsd:string` and a language-tagged literal has `rdf:langString`. Choice: three literal kinds (`plain`, `lang`, `typed`); `plain` and `typed xsd:string` are different values. A `literal` with both `xml:lang` and `datatype` (allowed by the schema: `datatypeAttr?, xmlLang?`) is rejected by both readers. New.
7. **Example inconsistency (XML 3.1).** `data.n3` has `"<p xmlns=...>My name is <em>Alice</em></p>"^^rdf:XMLLiteral` but `output.srx` shows `<b>alice</b>`; the sample `age` is bound only for Bob. Non-normative; encoded as printed. New.
8. **XML 2.3.1 element order.** "(in no particular order)" for bindings; the reader keeps the document order, the serialiser uses the solution's order, so the round trip is exact. No conflict.
9. **JSON head is an object, not an array.** JSON 3: "The value of the "head" key is an array of all variables projected in the query's SELECT clause." Sections 2, 3.1 and the examples show `"head": { "vars": [...] }`. Choice: object with `vars`. New.
10. **JSON 3.1 snippet typo.** `"head" { "vars" : [ ... ] , "link" : [ ... ] }` has no colon after `"head"`. Non-normative; ignored. New.
11. **JSON section 5 is not a serialization of `output.srx`.** The text says it "is a serialization of the XML document output.srx"; the JSON omits Bob's `age` of 30 (present in the XML) and has a different `link` (absolute URL). Choice: encoded as printed; `json5_ne_output_srx`, `json5_xml_second_solution_differs`. New. (W3C errata errata-json-results-2 concerns only the link to `output.srx`.)
12. **JSON `results` object keys.** 3.2: "an object with a single key, "bindings"" versus 2: "Other keys ... may be present in the JSON Results Object". Choice: top-level and `results`-level extra keys are accepted and ignored. New.
13. **`typed-literal`.** Not in the Recommendation; some tests used it (W3C errata errata-json-results-1, which concerns the tests only). The reader rejects it. Known upstream.
14. **ASK head in JSON.** 4.1 mentions only `link`; the XML text forbids `variable`. Choice: JSON reader accepts an absent or empty `vars` in an ASK document and rejects a nonempty one, for symmetry with XML. New.
15. **JSON duplicate keys and key order.** Not addressed; objects are ordered association lists, the reader takes the first member of a key for the term members. New.
16. **CSV numbers.** 3.: "Values in the results are strings ... together with numbers when the literals are of numeric XSD datatype." 3.2 says the field is the STR of the term, i.e. the lexical form. Choice: lexical form, no canonicalisation. New.
17. **CSV header quoting.** 3.1: "The header line consists of the variable names ... separated by commas." The quoting rule of 3.2 is stated for fields of values. Choice: header names go through the same quoting. New.
18. **CSV with no variables / one column.** A header of zero names is the empty line, which RFC 4180 reads as one empty field; a single-column row with an unbound value is an empty line. Choice: the theorem `csvRead_csvWrite` assumes a nonempty header; in a one-column table the empty line is a record with one empty field. New.
19. **CSV last line end.** Section 2: "The end-of-line in CSV is CRLF"; RFC 4180 makes the last one optional; the 3.3 example does not show it. Choice: every record ends in CRLF; the reader accepts a missing final one. New.
20. **TSV "single quoted".** Section 4: "A TSV format SPARQL result set must use the single quoted literal forms, together with any necessary escapes". 4.2: "literals are enclosed with double quotes "..." or single quotes '...'". "Single quoted" in section 4 means the non-triple forms. Choice: writer uses `"..."`, reader accepts both. New.
21. **TSV escapes of backslash and quote.** 4.2 lists only tab, LF, CR as escaped, but a lexical form containing a backslash or a quote cannot be read back without escaping them (the 4.3 example shows `\"`). Choice: also escape `\\` and `"`. New.
22. **TSV IRIs.** No rule for IRIs containing characters that Turtle's IRIREF excludes (`<>"{}|^`\` and code points up to U+0020). Choice: writer assumes none (precondition `TsvSafeIri`); reader decodes `\u` escapes. New.
23. **TSV numeric abbreviations.** 4.2: "The abbreviated forms for numbers (XSD integers, decimals and doubles) should be used." Abbreviating a literal whose lexical form belongs to a different numeric production (for example `"1"^^xsd:double` as `1`) would be read back as an integer. Choice: abbreviate only when the form matches the declared type (`classifyNumC`). New.
24. **Example tables.** C 1.1 writes the literal column inconsistently (`String`, `String-with-dquote"`, but `"String-with-lang"@en`), and 4.3 uses blank labels `blank0`/`blank1` where 3.3 uses `b0`/`b1`. Non-normative. New.
25. **TSV variables with `$`.** 4.1 says variables are written with `?`; SPARQL also allows `$`. Choice: `?` only (a `$` header is rejected). New.
26. **Typo in references.** CSV/TSV A.1/B.1 give RFC 4180 as "Internet RFC 3987" (the IRI RFC). Editorial. New.
